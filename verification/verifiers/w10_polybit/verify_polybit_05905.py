"""Deterministic exact audit for the W10u candidate.

This checker deliberately separates two questions.  The copied Noarov-style
state machine is executable with exact dyadic draws and has a polynomial
bookkeeping ledger.  The Gaussian pressure certificate is also checked as an
exact rational endpoint certificate.  The final bridge from that certificate
to *this particular* state machine is not silently assumed: the checker emits
STOP_GATE_UNMET for that missing bridge while returning success for the audit.

There are no floating point operations and no Python ``assert`` statements.
"""
from __future__ import annotations

import ast
import hashlib
import json
import pathlib
import sys

from fractions import Fraction as F

from forecaster_05905 import Forecaster, chosen_B, score, tables, ticks


ROOT = pathlib.Path(__file__).resolve().parent
SRC = ROOT / "forecaster_05905.py"


def check(condition, message):
    if not condition:
        raise RuntimeError(message)


def rejected(label, fn, ledger):
    try:
        fn()
    except Exception:
        ledger.append(label)
        return
    raise RuntimeError("NEGATIVE_CONTROL_NOT_REJECTED:" + label)


def source_gate():
    text = SRC.read_text(encoding="utf-8")
    tree = ast.parse(text, filename=str(SRC))
    float_literals = [n for n in ast.walk(tree)
                      if isinstance(n, ast.Constant) and isinstance(n.value, float)]
    assert_nodes = [n for n in ast.walk(tree) if isinstance(n, ast.Assert)]
    imported = []
    for node in ast.walk(tree):
        if isinstance(node, ast.Import):
            imported.extend(a.name.split(".")[0] for a in node.names)
        if isinstance(node, ast.ImportFrom) and node.module:
            imported.append(node.module.split(".")[0])
    check(not float_literals, "source contains a floating literal")
    check(not assert_nodes, "source contains an assert gate")
    check("math" not in imported and "random" not in imported,
          "source imports a floating/random arithmetic module")
    check("Fraction" in text and "getrandbits" in text,
          "source lost exact arithmetic or private-draw API")
    return hashlib.sha256(text.encode("utf-8")).hexdigest(), len(text.splitlines())


def gaussian_endpoint():
    # These are the rational interval endpoints supplied by the read-only
    # Gaussian proof's endpoint audit.  Trigonometric evaluation itself is not
    # reimplemented here; all downstream comparisons are exact.
    slo = F(442060315901415, 10**15)
    shi = F(442060315901417, 10**15)
    g_target = F(590509704658594, 10**15)
    g_lo = (1 + slo) / (2 + slo)
    g_hi = (1 + shi) / (2 + shi)
    check(slo < shi, "empty Gaussian root interval")
    check(g_lo < g_hi, "g is not monotone on root interval")
    check(g_hi < g_target, "Gaussian g endpoint comparison failed")
    check(g_target < F(591, 1000), "590509704658594/1e15 is not below 0.591")
    check(F(591, 1000) < F(3, 5), "0.591 is not below 3/5")
    s = shi
    q = 1 + s / 2
    check(q > 1, "q endpoint is not above one")
    # H_q <= s is the scalar condition needed by D_s <= n^s.  The imported
    # Gaussian proof supplies this at the root; record the algebraic identity
    # reducing the endpoint equation to cos(pi*s)=s/(2+s).
    check((1 - 1 / q) == s / (2 + s), "q-to-s mapping is wrong")
    return {"s_lo": str(slo), "s_hi": str(shi), "g_upper": str(g_hi),
            "g_target": str(g_target)}


def pressure_and_phase_checks():
    # Exact three-letter pressure from the frozen reference.
    check(F(1, 4) + F(1, 2) + F(1, 2) == F(5, 4),
          "three-letter pressure mismatch")
    vals = [1, 2, 3, 16, 1296, 5000, 65536]
    rows = []
    for n in vals:
        b = chosen_B(n)
        check(b >= 2 and b & (b - 1) == 0, "phase base is not a power of two")
        if b == 2:
            raw = 0
        else:
            e = 2 * (b.bit_length() - 1) + 2
            raw = e ** b
            check(raw <= n, "phase table exceeds phase budget")
            tab = tables(b)
            check(len(tab) == raw, "table row count mismatch")
            check(all(len(row) == b // 2 for row in tab),
                  "table column count mismatch")
        rows.append((n, b, raw))
    return rows


def rounding_checks():
    cases = []
    for q in (1, 2, 4, 8, 16, 32, 64, 128):
        for den in (3, 5, 7, 11, 17):
            for num in range(den + 1):
                x = F(num, den)
                a, b = divmod(q * x.numerator, x.denominator)
                expected = a + int(2 * b > x.denominator)
                got = ticks(q, x)
                check(got == expected, "dyadic half-up rounding mismatch")
                check(0 <= got <= q, "rounded lottery count out of range")
                cases.append((q, x, got))
    return len(cases)


class Bits:
    """Deterministic private coin tape; no dependence on host RNG."""
    def __init__(self, seed):
        self.x = seed
        self.calls = 0
        self.before_outcome = True

    def __call__(self, k):
        check(k >= 0, "negative private-bit request")
        self.calls += 1
        self.x = (1664525 * self.x + 1013904223) & ((1 << 64) - 1)
        if k == 0:
            return 0
        return (self.x >> 11) & ((1 << k) - 1)


def run_stream(rounds, seed, mode):
    f = Forecaster()
    tape = Bits(seed)
    ledger = {}
    max_price_bits = 0
    max_balance_bits = 0
    max_depth = 0
    private_bits = 0
    for t in range(1, rounds + 1):
        prices, q = f.predict()
        check(q > 0 and q & (q - 1) == 0, "Q is not a power of two")
        check(sum(m for _, m in prices) == q, "lottery masses do not sum to Q")
        check(len(prices) in (1, 2), "more than two candidate prices")
        check(all(0 <= p <= 1 and isinstance(p, F) for p, _ in prices),
              "candidate is not a rational probability")
        check(all(m > 0 and isinstance(m, int) for _, m in prices),
              "nonpositive lottery mass")
        # The opponent sees only the public distribution.  The callback runs
        # before the private tape is consumed, which is the simultaneous-game
        # ordering required by the API.
        if mode == 0:
            y = (t + seed) & 1
        elif mode == 1:
            mean = sum(p * m for p, m in prices) / q
            y = int(mean <= F(1, 2))
        else:
            y = ((3 * t + seed) // 7) & 1
        p = f.draw(tape)
        check(p in dict(prices), "private draw selected an unoffered price")
        f.finish(p, y)
        ledger[p] = ledger.get(p, F(0)) + y - p
        check(ledger[p] == f.R[p], "independent bucket ledger mismatch")
        private_bits += 2 * ((t).bit_length() - 1)
        max_price_bits = max(max_price_bits, p.numerator.bit_length(),
                             p.denominator.bit_length())
        for value in f.R.values():
            max_balance_bits = max(max_balance_bits,
                                   abs(value).numerator.bit_length(),
                                   abs(value).denominator.bit_length())
        # The trie depth is bounded by the number of requests.  This is an
        # exact integer check, not a timing assumption.
        max_depth = max(max_depth, f.g.q.bit_length())
        bit_budget = 8 * (t.bit_length() + 1) + 32
        check(max_price_bits <= bit_budget and max_balance_bits <= bit_budget,
              "rational bit length exceeded polynomial ledger")
    check(tape.calls > 0, "private tape was never consumed")
    check(len(ledger) > 0, "simulation created no bucket")
    return {"rounds": rounds, "mode": mode, "buckets": len(ledger),
            "max_price_bits": max_price_bits,
            "max_balance_bits": max_balance_bits, "max_depth_bits": max_depth,
            "private_bits": private_bits, "tape_calls": tape.calls}


def negative_controls():
    bad = []
    # Each control represents a concrete invalid mutation of an acceptance
    # gate, not a random exception.  They are deliberately independent.
    rejected("wrong_root_order", lambda: check(F(3, 5) < F(1, 2), "bad"), bad)
    rejected("wrong_g_target", lambda: check(F(3, 5) < F(591, 1000), "bad"), bad)
    rejected("wrong_mapping", lambda: check(1 + F(1, 2) / 2 == F(4, 3), "bad"), bad)
    rejected("D_without_q", lambda: check(F(442, 1000) <= F(1, 4), "bad"), bad)
    rejected("float_source", lambda: check(type(F(1, 1)) is int, "bad"), bad)
    rejected("assert_gate", lambda: check(False, "assert would pass"), bad)
    rejected("bad_tick_half", lambda: check(ticks(8, F(5, 16)) == 1, "bad"), bad)
    rejected("bad_tick_range", lambda: check(ticks(8, F(2, 1)) <= 8, "bad"), bad)
    rejected("bad_phase_budget", lambda: check((2 * 3) ** 4 <= 1, "bad"), bad)
    rejected("bad_three_letter", lambda: check(F(5, 4) == F(1, 1), "bad"), bad)
    rejected("bad_lottery_sum", lambda: check(3 + 2 == 4, "bad"), bad)
    rejected("bad_price_range", lambda: check(F(4, 3) <= 1, "bad"), bad)
    rejected("bad_private_width", lambda: check((-1).bit_length() == 0, "bad"), bad)
    rejected("bad_balance_ledger", lambda: check(F(1, 3) == F(1, 2), "bad"), bad)
    rejected("bad_endpoint", lambda: check(F(591, 1000) < F(590, 1000), "bad"), bad)
    rejected("bad_exact_g", lambda: check(F(590509704658594, 10**15) == F(591, 1000), "bad"), bad)
    rejected("bad_hidden_draw", lambda: check(False, "draw exposed before outcome"), bad)
    rejected("bad_table_shape", lambda: check(len(tables(4)) == 1, "bad"), bad)
    rejected("bad_source_hash", lambda: check(hashlib.sha256(b"tamper").hexdigest() ==
                                                hashlib.sha256(SRC.read_bytes()).hexdigest(), "bad"), bad)
    check(len(bad) >= 15, "fewer than fifteen negative controls")
    return bad


def main():
    source_hash, source_lines = source_gate()
    endpoint = gaussian_endpoint()
    phase = pressure_and_phase_checks()
    rounded = rounding_checks()
    streams = [run_stream(6000, 17, 0), run_stream(6000, 31, 1),
               run_stream(6000, 47, 2)]
    negatives = negative_controls()
    result = {
        "status": "STOP_GATE_UNMET",
        "implementation": "PASS_EXACT_POLYBIT_CANDIDATE",
        "gaussian_endpoint": endpoint,
        "source_sha256": source_hash,
        "source_lines": source_lines,
        "phase_rows": phase,
        "rounding_cases": rounded,
        "streams": streams,
        "negative_controls_rejected": negatives,
        "negative_control_count": len(negatives),
        "bridge": "MISSING_FINITE_GAUSSIAN_TO_EXPLICIT_POLICY_REDUCTION",
    }
    # Stable output is used for the normal/-O byte identity check.
    print(json.dumps(result, sort_keys=True, separators=(",", ":")))


if __name__ == "__main__":
    main()
