#!/usr/bin/env python3
"""
Standalone pure int/Fraction verifier for GF1 v59 (Sealed):
Uniform Analytic Infinite-Family Valley Theorems:
  - Theorem II.4': Self-contained parameterized Steps 5-6 for arbitrary M_0 >= 50
  - Lemma M: Master Closed-Form Single-Cosh-Cap Valley Lemma (all m >= 2)
  - Theorem A: All multiclass K >= 4 (literal V6, up to K = 10^6)
  - Theorem B0: Exact rational literal-(V6) obstruction bracket for r_*
  - Theorem B1: All binary outer norms r in [1, 24] (literal V6)
  - Theorem B2: All binary outer norms r in [1, infty) (Theorem II.4', up to r = 10^6, M_0 = 2000003)

Zero float literals/constructors, zero assert statements, zero ast.Div ('/').
Enforces live fail-closed SHA-256 and semantic integrity binding across
PROOFS.md, CERT.json, REPORT.md, RESULT.json, GF1_UNIFIED_THEORY.md, and SHA256SUMS.
Deterministic and byte-identical under `python3 -B` and `python3 -B -O`.
"""

import ast
import hashlib
import json
import math
import os
import sys
from fractions import Fraction

# NOTE: Only math.isqrt (pure integer square root) is used from math.
ISQRT = math.isqrt

F0 = Fraction(0, 1)
F1 = Fraction(1, 1)
F2 = Fraction(2, 1)
F3 = Fraction(3, 1)
F4 = Fraction(4, 1)
HALF = Fraction(1, 2)
GRID_BITS = 120
GRID_SCALE = 1 << GRID_BITS  # 2^120 > 10^36

REQUIRED_MANIFEST_FILES = (
    "CERT.json",
    "PROOFS.md",
    "REPORT.md",
    "RESULT.json",
    "verify_v59_infinite_k_r.py",
)

REQUIRED_INSTANCE_KEYS = frozenset((
    "K4", "K5", "K6", "K10", "K50", "K100", "K1000", "K10000", "K1000000",
    "R1", "R3/2", "R2", "R3", "R10", "R24", "R25", "R100", "R1000", "R10000", "R1000000",
))


def sha256_file(path):
    h = hashlib.sha256()
    with open(path, "rb") as f:
        while True:
            chunk = f.read(65536)
            if not chunk:
                break
            h.update(chunk)
    return h.hexdigest()


def to_frac(x):
    if isinstance(x, Fraction):
        return x
    if isinstance(x, int):
        return Fraction(x, 1)
    if isinstance(x, str):
        if "/" in x:
            parts = x.split("/")
            if len(parts) != 2:
                raise ValueError("Invalid rational string: " + x)
            return Fraction(int(parts[0]), int(parts[1]))
        return Fraction(int(x), 1)
    raise TypeError("Unsupported numeric type")


def fdiv(a, b):
    a = to_frac(a)
    b = to_frac(b)
    if b == F0:
        raise ZeroDivisionError("Division by zero in fdiv")
    return Fraction(a.numerator * b.denominator, a.denominator * b.numerator)


def fceil(x):
    x = to_frac(x)
    q, r = divmod(x.numerator, x.denominator)
    return q + (1 if r > 0 else 0)


def ffloor(x):
    x = to_frac(x)
    q, _ = divmod(x.numerator, x.denominator)
    return q


def round_down(x, scale=GRID_SCALE):
    x = to_frac(x)
    n = (x.numerator * scale) // x.denominator
    return Fraction(n, scale)


def round_up(x, scale=GRID_SCALE):
    x = to_frac(x)
    q, r = divmod(x.numerator * scale, x.denominator)
    if r > 0:
        q += 1
    return Fraction(q, scale)


def iv_add(a, b):
    return (a[0] + b[0], a[1] + b[1])


def iv_sub(a, b):
    return (a[0] - b[1], a[1] - b[0])


def iv_mul(a, b):
    p = (a[0] * b[0], a[0] * b[1], a[1] * b[0], a[1] * b[1])
    return (min(p), max(p))


def iv_inv_pos(a):
    if a[0] <= F0:
        raise ValueError("Non-positive interval in iv_inv_pos")
    return (fdiv(F1, a[1]), fdiv(F1, a[0]))


def iv_div_pos(a, b):
    return iv_mul(a, iv_inv_pos(b))


def iv_sqrt_scalar(x, scale=GRID_SCALE):
    x = to_frac(x)
    if x < F0:
        raise ValueError("Negative argument to iv_sqrt_scalar")
    if x == F0:
        return (F0, F0)
    scaled = (x.numerator * scale * scale) // x.denominator
    s = ISQRT(scaled)
    lo = Fraction(s, scale)
    if lo * lo > x:
        s -= 1
        lo = Fraction(s, scale)
    hi = lo if lo * lo == x else Fraction(s + 1, scale)
    while hi * hi < x:
        s += 1
        hi = Fraction(s + 1, scale)
    return (lo, hi)


def iv_sqrt(a, scale=GRID_SCALE):
    return (iv_sqrt_scalar(a[0], scale)[0], iv_sqrt_scalar(a[1], scale)[1])


def iv_atan_inv_int(k, terms=30):
    s = F0
    k2 = k * k
    p = k
    for j in range(terms):
        term = Fraction(1, (2 * j + 1) * p)
        if j % 2 == 0:
            s += term
        else:
            s -= term
        p *= k2
    next_term = Fraction(1, (2 * terms + 1) * p)
    if terms % 2 == 0:
        return (s, s + next_term)
    return (s - next_term, s)


def iv_pi():
    a5 = iv_atan_inv_int(5, 32)
    a239 = iv_atan_inv_int(239, 14)
    p = iv_sub((a5[0] * 16, a5[1] * 16), (a239[0] * 4, a239[1] * 4))
    return (round_down(p[0]), round_up(p[1]))


PI_IV = iv_pi()


def iv_exp_unit(x, deg=26):
    x = to_frac(x)
    if x < F0 or x > F1:
        raise ValueError("iv_exp_unit requires 0 <= x <= 1")
    S = GRID_SCALE
    x_lo = (x.numerator * S) // x.denominator
    x_hi = (x.numerator * S + x.denominator - 1) // x.denominator
    s_lo = S
    s_hi = S
    t_lo = S
    t_hi = S
    for k in range(1, deg + 1):
        t_lo = (t_lo * x_lo) // (S * k)
        t_hi = (t_hi * x_hi + S * k - 1) // (S * k)
        s_lo += t_lo
        s_hi += t_hi
    t_next_hi = (t_hi * x_hi + S * (deg + 1) - 1) // (S * (deg + 1))
    s_hi += t_next_hi * 2
    return (Fraction(s_lo, S), Fraction(s_hi, S))


def iv_exp_scalar(x):
    x = to_frac(x)
    if x == F0:
        return (F1, F1)
    if x < F0:
        pos = iv_exp_scalar(-x)
        return iv_inv_pos(pos)
    halves = 0
    y = x
    while y > F1:
        y = y * HALF
        halves += 1
    res = iv_exp_unit(y)
    for _ in range(halves):
        res = (round_down(res[0] * res[0]), round_up(res[1] * res[1]))
    return res


def _iv_ln_unit_1_to_2(m, terms=42):
    S = GRID_SCALE
    z = fdiv(m - F1, m + F1)
    z_lo = (z.numerator * S) // z.denominator
    z_hi = (z.numerator * S + z.denominator - 1) // z.denominator
    z2_lo = (z_lo * z_lo) // S
    z2_hi = (z_hi * z_hi + S - 1) // S
    s_lo = 0
    s_hi = 0
    zp_lo = z_lo
    zp_hi = z_hi
    for j in range(terms):
        d = 2 * j + 1
        s_lo += zp_lo // d
        s_hi += (zp_hi + d - 1) // d
        zp_lo = (zp_lo * z2_lo) // S
        zp_hi = (zp_hi * z2_hi + S - 1) // S
    denom_lo = (2 * terms + 1) * (S - z2_hi)
    rem_hi = (zp_hi * 2 * S + denom_lo - 1) // denom_lo
    return (Fraction(s_lo * 2, S), Fraction(s_hi * 2 + rem_hi, S))


LN2_IV = _iv_ln_unit_1_to_2(F2, 46)


def iv_ln_scalar(y):
    y = to_frac(y)
    if y <= F0:
        raise ValueError("iv_ln_scalar requires y > 0")
    if y == F1:
        return (F0, F0)
    k = 0
    m = y
    while m >= F2:
        m = m * HALF
        k += 1
    while m < F1:
        m = m * F2
        k -= 1
    ln_m = _iv_ln_unit_1_to_2(m, 42)
    if k == 0:
        return ln_m
    if k > 0:
        return iv_add(ln_m, (LN2_IV[0] * k, LN2_IV[1] * k))
    return iv_add(ln_m, (LN2_IV[1] * k, LN2_IV[0] * k))


def iv_cos_small(x, deg=26):
    x = abs(to_frac(x))
    S = GRID_SCALE
    x_lo = (x.numerator * S) // x.denominator
    x_hi = (x.numerator * S + x.denominator - 1) // x.denominator
    x2_lo = (x_lo * x_lo) // S
    x2_hi = (x_hi * x_hi + S - 1) // S
    s_lo = S
    s_hi = S
    t_lo = S
    t_hi = S
    steps = deg // 2
    for k in range(1, steps):
        fac = (2 * k - 1) * (2 * k)
        t_lo = (t_lo * x2_lo) // (S * fac)
        t_hi = (t_hi * x2_hi + S * fac - 1) // (S * fac)
        if k % 2 == 0:
            s_lo += t_lo
            s_hi += t_hi
        else:
            s_lo -= t_hi
            s_hi -= t_lo
    fac_next = (2 * steps - 1) * (2 * steps)
    rem_hi = (t_hi * x2_hi + S * fac_next - 1) // (S * fac_next)
    return (Fraction(s_lo - rem_hi, S), Fraction(s_hi + rem_hi, S))


def iv_cos_iv(a):
    if a[0] < F0 or a[1] > PI_IV[0]:
        raise ValueError("iv_cos_iv expects argument in [0, pi]")
    lo = iv_cos_small(a[1])[0]
    hi = iv_cos_small(a[0])[1]
    return (lo, hi)


def iv_tanh_scalar(x):
    e2 = iv_exp_scalar(to_frac(x) * 2)
    return iv_div_pos((e2[0] - F1, e2[1] - F1), (e2[0] + F1, e2[1] + F1))


def iv_QN_scalar(t):
    t = to_frac(t)
    neg = t < F0
    ta = -t if neg else t
    S = GRID_SCALE
    t_lo = (ta.numerator * S) // ta.denominator
    t_hi = (ta.numerator * S + ta.denominator - 1) // ta.denominator
    t2_lo = (t_lo * t_lo) // S
    t2_hi = (t_hi * t_hi + S - 1) // S
    s_lo = 0
    s_hi = 0
    p_lo = t_lo
    p_hi = t_hi
    order = 48
    for k in range(order):
        d = 2 * k + 1
        if k % 2 == 0:
            s_lo += p_lo // d
            s_hi += (p_hi + d - 1) // d
        else:
            s_lo -= (p_hi + d - 1) // d
            s_hi -= p_lo // d
        fac = 2 * (k + 1)
        p_lo = (p_lo * t2_lo) // (S * fac)
        p_hi = (p_hi * t2_hi + S * fac - 1) // (S * fac)
    err_hi = (p_hi + (2 * order + 1) - 1) // (2 * order + 1)
    int_pos = (Fraction(s_lo - err_hi, S), Fraction(s_hi + err_hi, S))
    int_iv = (-int_pos[1], -int_pos[0]) if neg else int_pos
    two_pi = (PI_IV[0] * 2, PI_IV[1] * 2)
    sqrt_2pi = iv_sqrt(two_pi)
    ratio = iv_div_pos(int_iv, sqrt_2pi)
    q_iv = iv_sub((HALF, HALF), ratio)
    return (round_down(q_iv[0]), round_up(q_iv[1]))


def iv_normal_anchor(t):
    t = to_frac(t)
    q_iv = iv_QN_scalar(t)
    e_iv = iv_exp_scalar(-t * t * HALF)
    sqrt_2pi = iv_sqrt((PI_IV[0] * 2, PI_IV[1] * 2))
    phi_iv = iv_div_pos(e_iv, sqrt_2pi)
    x_iv = iv_div_pos(phi_iv, q_iv)
    ln_q = (iv_ln_scalar(q_iv[0])[0], iv_ln_scalar(q_iv[1])[1])
    H_iv = (-ln_q[1], -ln_q[0])
    x2_half = (x_iv[0] * x_iv[0] * HALF, x_iv[1] * x_iv[1] * HALF)
    ks_iv = iv_sub(H_iv, x2_half)
    return (x_iv, ks_iv)


def static_ast_audit(filepath):
    with open(filepath, "r", encoding="utf-8") as f:
        src = f.read()
    tree = ast.parse(src, filename=filepath)
    float_nodes = []
    assert_nodes = []
    div_nodes = []
    audit_start, audit_end = 0, 0
    for node in ast.walk(tree):
        if isinstance(node, ast.FunctionDef) and node.name == "static_ast_audit":
            audit_start = node.lineno
            audit_end = getattr(node, "end_lineno", node.lineno + 30)
            break
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, (float, complex)):
            float_nodes.append(node.lineno)
        if isinstance(node, ast.Name) and node.id in ("float", "complex"):
            ln = getattr(node, "lineno", 0)
            if not (audit_start <= ln <= audit_end):
                float_nodes.append(ln)
        if isinstance(node, ast.Assert):
            assert_nodes.append(node.lineno)
        if isinstance(node, ast.Div):
            div_nodes.append(node.lineno)
    return {
        "float_violations": len(float_nodes),
        "assert_violations": len(assert_nodes),
        "ast_div_violations": len(div_nodes),
        "passed": (len(float_nodes) == 0 and len(assert_nodes) == 0 and len(div_nodes) == 0),
    }


def check_theorem_ii4_prime(cfg):
    # Verify Parameterized Theorem II.4' (Steps 5-6 for arbitrary M_0 >= 50):
    # For each cutoff M_0 >= min_M0 and H < 1/2:
    #   - Moment order k = ceil(M_0) + 1 >= M_0 + 1
    #   - Tail exponent -2k + (k+1)*H < -2k + (k+1)/2 = -(3/2)*k + 1/2 <= -(3/2)*M_0 - 1 = -M_0 - (M_0/2 + 1)
    #   - Excess decay M_0/2 + 1 >= 26 > 0 absorbs any polynomial (1 + log n)^(3*(k+1))
    #   - Truncated point-error exponent at ell_n >= 2*(M_0 + 3): 2 - ell_n/2 <= -(M_0 + 1) < -M_0
    reasons = []
    min_M0 = to_frac(cfg["min_M0"])
    H_upper = to_frac(cfg["H_strict_upper"])
    if not (min_M0 >= Fraction(50, 1)):
        reasons.append("THM_II4P_MIN_M0_FAIL")
    if not (H_upper <= HALF):
        reasons.append("THM_II4P_H_UPPER_FAIL")
    checked = []
    for raw_m0 in cfg["test_cutoffs"]:
        M0 = to_frac(raw_m0)
        if not (M0 >= min_M0):
            reasons.append("THM_II4P_CUTOFF_BELOW_MIN")
            continue
        k = fceil(M0) + 1
        # Upper bound on tail exponent using H < H_upper: -2*k + (k+1)*H_upper
        tail_exp_hi = Fraction(-2 * k, 1) + Fraction(k + 1, 1) * H_upper
        excess_decay = -tail_exp_hi - M0
        if not (excess_decay >= M0 * HALF + F1 and excess_decay >= Fraction(26, 1)):
            reasons.append("THM_II4P_TAIL_EXPONENT_FAIL")
        # Truncated point-error exponent at ell_n = 2*(M0 + 3):
        ell_thresh = (M0 + F3) * 2
        pt_exp = F2 - ell_thresh * HALF
        if not (pt_exp <= -(M0 + F1)):
            reasons.append("THM_II4P_POINT_ERROR_FAIL")
        checked.append({
            "M0": str(M0),
            "moment_order_k": k,
            "tail_exp_hi": str(tail_exp_hi),
            "excess_decay_lo": str(excess_decay),
            "ell_n_threshold": str(ell_thresh),
        })
    return {
        "passed": len(reasons) == 0 and len(checked) >= 1,
        "reasons": reasons,
        "checked_cutoffs": checked,
    }


def check_lemma_m_constants(cfg):
    reasons = []
    x_m1, ks_m1 = iv_normal_anchor(Fraction(-1, 1))
    x_0, ks_0 = iv_normal_anchor(F0)
    x_2, ks_2 = iv_normal_anchor(F2)

    r1 = iv_div_pos((ks_m1[0] * 2, ks_m1[1] * 2), (x_0[0] * x_0[0], x_0[1] * x_0[1]))
    anchor_floor = to_frac(cfg["anchor_ratio_floor"])
    if not (r1[0] > anchor_floor):
        reasons.append("LEMMA_M_ANCHOR1_FAIL")

    r2 = iv_div_pos((ks_0[0] * 2, ks_0[1] * 2), (x_2[0] * x_2[0], x_2[1] * x_2[1]))
    if not (r2[0] > anchor_floor):
        reasons.append("LEMMA_M_ANCHOR2_FAIL")

    k2_floor = to_frac(cfg["anchor2_twice_kstar_floor"])
    if not (ks_2[0] * 2 > k2_floor):
        reasons.append("LEMMA_M_ANCHOR3_FAIL")

    q_m1 = iv_QN_scalar(Fraction(-1, 1))
    if not (q_m1[0] >= Fraction(3, 4)):
        reasons.append("LEMMA_M_TAIL_Q_FAIL")
    e1 = iv_exp_scalar(F1)
    two_pi_e = iv_mul((PI_IV[0] * 2, PI_IV[1] * 2), e1)
    if not (two_pi_e[0] > Fraction(16, 1)):
        reasons.append("LEMMA_M_TAIL_2PIE_FAIL")

    th2 = iv_tanh_scalar(F2)
    cap_factor = (F1 - th2[1] * HALF, F1 - th2[0] * HALF)
    cap_floor = to_frac(cfg["cosh_cap_factor_floor"])
    if not (cap_factor[0] > cap_floor):
        reasons.append("LEMMA_M_TANH2_FAIL")

    e002 = iv_exp_scalar(Fraction(1, 50))
    em3 = iv_exp_scalar(Fraction(-3, 1))
    v5_fac = iv_div_pos((e002[0] * 4, e002[1] * 4), (F1 - em3[1], F1 - em3[0]))
    v5_ceil = to_frac(cfg["v5_factor_ceil"])
    if not (v5_fac[1] < v5_ceil):
        reasons.append("LEMMA_M_V5_FACTOR_FAIL")

    bell_ok = True
    S = [[0] * 13 for _ in range(13)]
    S[0][0] = 1
    for k in range(1, 13):
        for j in range(1, k + 1):
            S[k][j] = j * S[k - 1][j] + S[k - 1][j - 1]
        B_k = sum(S[k][1 : k + 1])
        if B_k > (k ** k):
            bell_ok = False
    if not bell_ok or to_frac(cfg["bell_exponent_slack"]) < F0:
        reasons.append("LEMMA_M_BELL_FAIL")

    return {
        "passed": len(reasons) == 0,
        "reasons": reasons,
        "r1_lo": str(round_down(r1[0], 1000000)),
        "r2_lo": str(round_down(r2[0], 1000000)),
        "twice_kstar2_lo": str(round_down(ks_2[0] * 2, 1000000)),
        "cap_factor_lo": str(round_down(cap_factor[0], 1000000)),
        "v5_factor_hi": str(round_up(v5_fac[1], 1000000)),
    }


def check_theorem_a_uniform(cfg):
    reasons = []
    C_K = to_frac(cfg["C_K"])
    D_K_coeff = to_frac(cfg["D_K_coeff"])
    d_coeff = to_frac(cfg["d_coeff"])
    delta_coeff = to_frac(cfg["delta_coeff"])

    lhs_d = fdiv(PI_IV[1] * 4, Fraction(1998, 1000))
    if not (lhs_d < d_coeff):
        reasons.append("THM_A_D_COEFF_FAIL")

    e22 = iv_exp_scalar(Fraction(22, 1))
    v5_lhs = Fraction(5 * 16 * 64, 1) * C_K
    if not (v5_lhs < e22[0]):
        reasons.append("THM_A_V5_BUDGET_FAIL")

    if not (D_K_coeff >= d_coeff * 2 + Fraction(26, 1)):
        reasons.append("THM_A_D_FLOOR_FAIL")

    pi2_hi = PI_IV[1] * PI_IV[1]
    lhs_del = pi2_hi * Fraction(5, 4) + Fraction(8, 3)
    if not (lhs_del < delta_coeff):
        reasons.append("THM_A_DELTA_COEFF_FAIL")

    lhs_v4 = fdiv(delta_coeff, C_K)
    rhs_v4 = fdiv(F1, Fraction(512, 1) * D_K_coeff)
    if not (lhs_v4 < rhs_v4):
        reasons.append("THM_A_V4_PLUS_FAIL")

    if not (fdiv(delta_coeff, C_K) < HALF):
        reasons.append("THM_A_F0_JUST_FAIL")

    dw2_hi = fdiv(d_coeff * d_coeff * delta_coeff, C_K) * Fraction(3, 2)
    if not (dw2_hi < F1):
        reasons.append("THM_A_DW2_FAIL")

    if not (D_K_coeff > Fraction(3, 4)):
        reasons.append("THM_A_V4_MINUS_FAIL")

    if not (fdiv(F1, C_K * 16) + F3 < Fraction(50, 1)):
        reasons.append("THM_A_V6_CUTOFF_FAIL")

    return {
        "passed": len(reasons) == 0,
        "reasons": reasons,
        "v4_margin_ratio_lo": str(round_down(fdiv(rhs_v4, lhs_v4), 1000000)),
        "dw2_hi": str(round_up(dw2_hi, 1000000)),
    }


def check_theorem_b_uniform(cfg):
    reasons = []
    C_R = to_frac(cfg["C_R"])
    D_R_coeff = to_frac(cfg["D_R_coeff"])
    s_floor = to_frac(cfg["s_floor"])

    s_test = s_floor + Fraction(1, 1000)
    cos_test = iv_cos_iv((PI_IV[0] * s_test, PI_IV[1] * s_test))
    rhs_test = fdiv(s_test, F2 + s_test)
    if not (cos_test[0] > rhs_test):
        reasons.append("THM_B_SFLOOR_FAIL")

    if not (fdiv(F4, s_floor) < Fraction(10, 1)):
        reasons.append("THM_B_D_BOUND_FAIL")
    cos_floor = iv_cos_iv((PI_IV[0] * s_floor, PI_IV[1] * s_floor))
    if not (cos_floor[1] < Fraction(1, 3)):
        reasons.append("THM_B_RHO_THIRD_FAIL")

    one_minus_p_coeff = fdiv(s_floor, F2 * (F1 + s_floor))
    if not (one_minus_p_coeff > Fraction(1, 8)):
        reasons.append("THM_B_1MP_FAIL")
    one_minus_invq_coeff = fdiv(s_floor, F2 + s_floor)
    if not (one_minus_invq_coeff > Fraction(1, 6)):
        reasons.append("THM_B_1MINVQ_FAIL")

    e24 = iv_exp_scalar(Fraction(24, 1))
    v5_lhs = Fraction(5 * 81 * 96, 1) * C_R
    if not (v5_lhs < e24[0]):
        reasons.append("THM_B_V5_BUDGET_FAIL")

    if not (D_R_coeff >= Fraction(136, 3)):
        reasons.append("THM_B_D_FLOOR_FAIL")

    if not (PI_IV[1] * Fraction(5, 4) + HALF < Fraction(9, 2)):
        reasons.append("THM_B_DELTA_COEFF_FAIL")

    lhs_v4 = fdiv(Fraction(9, 2), C_R)
    rhs_v4 = fdiv(F1, Fraction(2048, 1) * D_R_coeff)
    if not (lhs_v4 < rhs_v4):
        reasons.append("THM_B_V4_PLUS_FAIL")

    dw2_hi = fdiv(Fraction(100 * 9, 2), C_R) * F3
    if not (dw2_hi < F1):
        reasons.append("THM_B_DW2_FAIL")

    return {
        "passed": len(reasons) == 0,
        "reasons": reasons,
        "v4_margin_ratio_lo": str(round_down(fdiv(rhs_v4, lhs_v4), 1000000)),
        "dw2_hi": str(round_up(dw2_hi, 1000000)),
    }


def check_obstruction_b0(cfg):
    reasons = []
    r_lo = to_frac(cfg["r_lo"])
    s_lo = to_frac(cfg["s_at_r_lo_upper"])
    r_hi = to_frac(cfg["r_hi"])
    s_hi = to_frac(cfg["s_at_r_hi_lower"])
    cutoff = to_frac(cfg["literal_v6_cutoff"])

    cos_lo = iv_cos_iv((PI_IV[0] * s_lo, PI_IV[1] * s_lo))
    rhs_lo = fdiv(s_lo, r_lo * 2 + s_lo)
    if not (cos_lo[1] < rhs_lo):
        reasons.append("OBS_B0_SLO_UPPER_FAIL")
    g_at_lo_hi = iv_div_pos((F1 - s_lo, F1 - s_lo), cos_lo)[1]
    if not (g_at_lo_hi < cutoff):
        reasons.append("OBS_B0_RLO_BELOW_50_FAIL")

    cos_hi = iv_cos_iv((PI_IV[0] * s_hi, PI_IV[1] * s_hi))
    rhs_hi = fdiv(s_hi, r_hi * 2 + s_hi)
    if not (cos_hi[0] > rhs_hi):
        reasons.append("OBS_B0_SHI_LOWER_FAIL")
    g_at_hi_lo = iv_div_pos((F1 - s_hi, F1 - s_hi), cos_hi)[0]
    if not (g_at_hi_lo > cutoff):
        reasons.append("OBS_B0_RHI_ABOVE_50_FAIL")

    s_24_up = to_frac(cfg["s_at_r24_upper"])
    cos_24 = iv_cos_iv((PI_IV[0] * s_24_up, PI_IV[1] * s_24_up))
    rhs_24 = fdiv(s_24_up, Fraction(48, 1) + s_24_up)
    if not (cos_24[1] < rhs_24):
        reasons.append("OBS_B0_R24_UPPER_FAIL")
    g_at_24_hi = iv_div_pos((F1 - s_24_up, F1 - s_24_up), cos_24)[1]
    if not (g_at_24_hi < Fraction(492, 10)):
        reasons.append("OBS_B0_R24_MARGIN_FAIL")

    return {
        "passed": len(reasons) == 0,
        "reasons": reasons,
        "r_lo": str(r_lo),
        "r_hi": str(r_hi),
        "g_at_lo_hi": str(round_up(g_at_lo_hi, 1000000)),
        "g_at_hi_lo": str(round_down(g_at_hi_lo, 1000000)),
        "g_at_24_hi": str(round_up(g_at_24_hi, 1000000)),
    }


def verify_instance(row):
    reasons = []
    kind = row["kind"]
    H = to_frac(row["H"])
    delta = to_frac(row["delta"])
    s = H + delta
    q = to_frac(row["q"])
    p = fdiv(q, q * 2 - F1)
    d = fdiv(F4, H)
    D = to_frac(row["D"])
    u0 = fdiv(F1 - s, q - F1)
    pbar = p - fdiv(delta, Fraction(16, 1) * u0 * (q * 2 - F1) * (q * 2 - F1))
    eta = fdiv(delta, Fraction(16, 1) * (q * 2 - F1))
    ep2 = fdiv(delta, Fraction(8, 1) * (q * 2 - F1))
    Lambda = d + F4
    m = fceil(fdiv(F1, F1 - p))
    gamma = fdiv(F1 - p, D * 4)

    rho_iv = iv_cos_iv((PI_IV[0] * H, PI_IV[1] * H))
    one_minus_invq = F1 - fdiv(F1, q)
    kappa_iv = iv_sqrt_scalar(one_minus_invq)

    if not (rho_iv[1] < kappa_iv[0]):
        reasons.append("V2_RHO_GE_KAPPA")
    if not (p * (F1 + one_minus_invq) <= F1):
        reasons.append("V2_P_KAPPA_FAIL")

    one_minus_rk = iv_sub((F1, F1), iv_div_pos(rho_iv, kappa_iv))
    if not (one_minus_rk[0] > F0 and d >= F3):
        reasons.append("V1_PACKING_FAIL")

    if not (D >= F4 and gamma * 16 <= F1 - p):
        reasons.append("V3_SCALAR_FAIL")

    Delta_iv = (rho_iv[0] - one_minus_invq, rho_iv[1] - one_minus_invq)
    F0_lb_lo = one_minus_rk[0] * Fraction(1, 4)
    if not (Delta_iv[1] <= gamma * F0_lb_lo * Fraction(1, 4)):
        reasons.append("V4_PLUS_ZERO_MODE_FAIL")
    if not (Delta_iv[1] <= Fraction(1, 4) and Delta_iv[1] <= rho_iv[0] * HALF):
        reasons.append("V4_PLUS_RANGE_FAIL")
    dw2_hi = fdiv(d * d * Delta_iv[1], rho_iv[0] * 2)
    if not (dw2_hi <= F1):
        reasons.append("V4_PLUS_DW2_FAIL")
    if not (rho_iv[1] <= Fraction(1, 3) or D * kappa_iv[0] > Fraction(3, 4)):
        reasons.append("V4_MINUS_MODE_FAIL")

    ln_arg = fdiv(Fraction(5, 1) * m * m, eta)
    ln_iv = iv_ln_scalar(ln_arg)
    if not (p * D >= d + ln_iv[1]):
        reasons.append("V5_PAYMENT_FAIL")

    if not (Lambda >= d + Fraction(301, 100)):
        reasons.append("V6_LAMBDA_FAIL")
    if not (HALF < pbar and pbar < p and pbar <= p):
        reasons.append("V6_PBAR_FAIL")
    v6_lhs = (pbar * 2 - F1) * delta - pbar * 2 * eta - ep2 - u0 * (q - (q * 2 - F1) * pbar)
    if not (v6_lhs > F0):
        reasons.append("V6_BUDGET_FAIL")
    if not (F1 - u0 * (q - F1) <= s):
        reasons.append("V6_U0_FLOOR_FAIL")
    qu0_sum = delta + q * u0
    cutoff = to_frac(row["M0_cutoff"])
    if not (cutoff >= Fraction(50, 1) and qu0_sum < cutoff):
        reasons.append("V6_CUTOFF_FAIL")

    # Verify Parameterized Theorem II.4' tail exponent for this instance's H and M0_cutoff
    k_tail = fceil(cutoff) + 1
    if not (Fraction(-2 * k_tail, 1) + Fraction(k_tail + 1, 1) * H < -cutoff):
        reasons.append("THM_II4P_INSTANCE_TAIL_FAIL")

    if kind == "K":
        K = to_frac(row["K"])
        t = q * 2 - F1 - s
        A = K - F2 + s * 3 - q * 2
        if not (t > F0 and A > F0 and A > fdiv(s * t - F1, t + F1) and A <= F1 + s):
            reasons.append("LEMMA_II6_FAIL")
        twoq1 = K - F2 + s * 3
        if s <= fdiv(F1 + s, twoq1 - s):
            twoq_max_iv = (twoq1, twoq1)
        else:
            b = K - F2 + s
            disc = b * b + (F1 + s) * 4
            sq = iv_sqrt_scalar(disc)
            twoq_max_iv = (s + (b + sq[0]) * HALF, s + (b + sq[1]) * HALF)
        q_max_hi = twoq_max_iv[1] * HALF
        cos_s = iv_cos_iv((PI_IV[0] * s, PI_IV[1] * s))
        if not (cos_s[0] > F1 - fdiv(F1, q_max_hi)):
            reasons.append("BASELINE_K_NOT_BEATEN")
        g_val = F1 - fdiv(F1, K + s)
    elif kind == "R":
        r = to_frac(row["r"])
        if not (q == F1 + fdiv(s, r * 2)):
            reasons.append("LEMMA_II5_Q_MISMATCH")
        if r > F1:
            u = fdiv(r + s, r * (r + F1 + s))
            a0 = fdiv(F1, r + F1 + s)
            k0 = fdiv(r * u, r + F1)
            if not (k0 <= a0 and a0 <= k0 * 2 and a0 < HALF and (r - F1) * a0 <= r * 2 * k0):
                reasons.append("LEMMA_II5_SIDE_FAIL")
            g_val = u
        else:
            g_val = fdiv(F1 + s, F2 + s)
        cos_s = iv_cos_iv((PI_IV[0] * s, PI_IV[1] * s))
        if not (cos_s[0] > fdiv(s, r * 2 + s)):
            reasons.append("BASELINE_R_NOT_BEATEN")
    else:
        reasons.append("UNKNOWN_KIND")
        g_val = F0

    return {
        "key": row["key"],
        "kind": kind,
        "passed": len(reasons) == 0,
        "reasons": reasons,
        "m": m,
        "D": str(D),
        "qu0_plus_delta_hi": str(round_up(qu0_sum, 1000000)),
        "M0_cutoff": str(cutoff),
        "literal_v6_ok": (qu0_sum < Fraction(50, 1)),
        "exponent_hi": str(round_up(g_val, 1000000000000)),
    }


def check_integrity_and_proofs(base_dir, cert, verify_manifest=True):
    reasons = []
    integ = cert.get("integrity", {})

    # 1. PROOFS.md live read, SHA-256 check, and semantic token cross-check
    proofs_path = os.path.join(base_dir, "PROOFS.md")
    proofs_sha = ""
    if not os.path.isfile(proofs_path):
        reasons.append("INTEGRITY_PROOFS_MISSING")
    else:
        proofs_sha = sha256_file(proofs_path)
        if proofs_sha != integ.get("proofs_md_sha256", ""):
            reasons.append("INTEGRITY_PROOFS_SHA_MISMATCH")
        with open(proofs_path, "r", encoding="utf-8") as f:
            proofs_txt = f.read()
        for tok in integ.get("required_proofs_tokens", []):
            if tok not in proofs_txt:
                reasons.append("INTEGRITY_PROOFS_TOKEN_MISSING:" + tok)
        # Hardcoded critical semantic checks independent of CERT.json
        for req_tok in ("Theorem II.4'", "(V6')", "48866573/2000000", "122166433/5000000", "2000003", "Fekete"):
            if req_tok not in proofs_txt:
                reasons.append("INTEGRITY_PROOFS_HARDCODED_TOKEN_MISSING:" + req_tok)

    # 2. GF1_UNIFIED_THEORY.md live SHA-256 check
    rel_ut = os.path.abspath(os.path.join(base_dir, "..", "..", "v4_occam", "GF1_UNIFIED_THEORY.md"))
    abs_ut = integ.get("unified_theory_path", "")
    ut_path = rel_ut if os.path.isfile(rel_ut) else (abs_ut if os.path.isfile(abs_ut) else "")
    ut_sha = ""
    if not ut_path:
        reasons.append("INTEGRITY_UNIFIED_THEORY_MISSING")
    else:
        ut_sha = sha256_file(ut_path)
        if ut_sha != integ.get("unified_theory_sha256", ""):
            reasons.append("INTEGRITY_UNIFIED_THEORY_SHA_MISMATCH")

    # 3. Required instance keys completeness check
    present_keys = frozenset(r["key"] for r in cert.get("instances", []))
    missing_keys = sorted(REQUIRED_INSTANCE_KEYS - present_keys)
    if missing_keys:
        reasons.append("INTEGRITY_MISSING_INSTANCES:" + ",".join(missing_keys))

    # 4. SHA256SUMS manifest verification (covers CERT.json, PROOFS.md, REPORT.md, RESULT.json, verify_v59_infinite_k_r.py)
    manifest_ok = True
    if verify_manifest:
        sha_path = os.path.join(base_dir, "SHA256SUMS")
        if not os.path.isfile(sha_path):
            manifest_ok = False
            reasons.append("INTEGRITY_SHA256SUMS_MISSING")
        else:
            with open(sha_path, "r", encoding="utf-8") as f:
                lines = [ln.rstrip("\n") for ln in f.readlines() if ln.strip()]
            seen = {}
            for ln in lines:
                parts = ln.split("  ")
                if len(parts) != 2 or len(parts[0]) != 64:
                    manifest_ok = False
                    reasons.append("INTEGRITY_SHA256SUMS_FORMAT_BAD")
                    continue
                digest, fname = parts[0], parts[1]
                if fname in seen:
                    manifest_ok = False
                    reasons.append("INTEGRITY_SHA256SUMS_DUPLICATE:" + fname)
                seen[fname] = digest
            if set(seen.keys()) != set(REQUIRED_MANIFEST_FILES):
                manifest_ok = False
                reasons.append("INTEGRITY_SHA256SUMS_FILESET_MISMATCH")
            for fname in REQUIRED_MANIFEST_FILES:
                fpath = os.path.join(base_dir, fname)
                if not os.path.isfile(fpath):
                    manifest_ok = False
                    reasons.append("INTEGRITY_MANIFEST_FILE_MISSING:" + fname)
                elif fname in seen:
                    live_hex = sha256_file(fpath)
                    if live_hex != seen[fname]:
                        manifest_ok = False
                        reasons.append("INTEGRITY_SHA256_MISMATCH:" + fname)

    return {
        "passed": len(reasons) == 0,
        "reasons": reasons,
        "proofs_md_sha256": proofs_sha,
        "unified_theory_sha256": ut_sha,
        "manifest_ok": manifest_ok,
    }


def run_negative_controls(cert):
    controls = []

    def add_ctrl(name, fn, expected_reason):
        res = fn()
        rejected = (not res["passed"]) and (expected_reason in res["reasons"])
        controls.append({
            "name": name,
            "expected_reason": expected_reason,
            "observed_reasons": res["reasons"],
            "rejected_as_expected": rejected,
        })

    # Theorem II.4' mutations (2 controls)
    def mut_ii4p(field, val):
        c = dict(cert["theorem_ii4_prime"])
        c[field] = val
        return check_theorem_ii4_prime(c)

    add_ctrl("ii4p_min_M0_below_50", lambda: mut_ii4p("min_M0", "49"), "THM_II4P_MIN_M0_FAIL")
    add_ctrl("ii4p_H_exceeds_half", lambda: mut_ii4p("H_strict_upper", "3/5"), "THM_II4P_H_UPPER_FAIL")

    # Lemma M constant mutations (5 controls)
    def mut_lm(field, val):
        c = dict(cert["lemma_m"])
        c[field] = val
        return check_lemma_m_constants(c)

    add_ctrl("lm_anchor1_too_high", lambda: mut_lm("anchor_ratio_floor", "1/2"), "LEMMA_M_ANCHOR1_FAIL")
    add_ctrl("lm_anchor2_too_high", lambda: mut_lm("anchor_ratio_floor", "1/7"), "LEMMA_M_ANCHOR2_FAIL")
    add_ctrl("lm_anchor3_too_high", lambda: mut_lm("anchor2_twice_kstar_floor", "2"), "LEMMA_M_ANCHOR3_FAIL")
    add_ctrl("lm_tanh2_too_high", lambda: mut_lm("cosh_cap_factor_floor", "3/5"), "LEMMA_M_TANH2_FAIL")
    add_ctrl("lm_v5_factor_too_low", lambda: mut_lm("v5_factor_ceil", "4"), "LEMMA_M_V5_FACTOR_FAIL")

    # Theorem A uniform mutations (5 controls)
    def mut_ta(field, val):
        c = dict(cert["theorem_a_uniform"])
        c[field] = val
        return check_theorem_a_uniform(c)

    add_ctrl("ta_d_coeff_too_small", lambda: mut_ta("d_coeff", "6"), "THM_A_D_COEFF_FAIL")
    add_ctrl("ta_D_floor_too_small", lambda: mut_ta("D_K_coeff", "30"), "THM_A_D_FLOOR_FAIL")
    add_ctrl("ta_delta_coeff_too_small", lambda: mut_ta("delta_coeff", "14"), "THM_A_DELTA_COEFF_FAIL")
    add_ctrl("ta_C_K_too_small_v4_fail", lambda: mut_ta("C_K", "100000"), "THM_A_V4_PLUS_FAIL")
    add_ctrl("ta_C_K_too_large_v5_fail", lambda: mut_ta("C_K", "2000000"), "THM_A_V5_BUDGET_FAIL")

    # Theorem B uniform mutations (5 controls)
    def mut_tb(field, val):
        c = dict(cert["theorem_b_uniform"])
        c[field] = val
        return check_theorem_b_uniform(c)

    add_ctrl("tb_sfloor_too_high", lambda: mut_tb("s_floor", "9/20"), "THM_B_SFLOOR_FAIL")
    add_ctrl("tb_d_bound_fail", lambda: mut_tb("s_floor", "1/3"), "THM_B_D_BOUND_FAIL")
    add_ctrl("tb_D_floor_too_small", lambda: mut_tb("D_R_coeff", "40"), "THM_B_D_FLOOR_FAIL")
    add_ctrl("tb_C_R_too_small_v4_fail", lambda: mut_tb("C_R", "100000"), "THM_B_V4_PLUS_FAIL")
    add_ctrl("tb_C_R_too_large_v5_fail", lambda: mut_tb("C_R", "2000000"), "THM_B_V5_BUDGET_FAIL")

    # Obstruction B0 mutations (3 controls)
    def mut_b0(field, val):
        c = dict(cert["obstruction_b0"])
        c[field] = val
        return check_obstruction_b0(c)

    add_ctrl("b0_rlo_actually_above_50", lambda: mut_b0("literal_v6_cutoff", "49"), "OBS_B0_RLO_BELOW_50_FAIL")
    add_ctrl("b0_rhi_actually_below_50", lambda: mut_b0("literal_v6_cutoff", "51"), "OBS_B0_RHI_ABOVE_50_FAIL")
    add_ctrl("b0_s_hi_invalid_lower", lambda: mut_b0("s_at_r_hi_lower", "499/1000"), "OBS_B0_SHI_LOWER_FAIL")

    # Concrete instance mutations (6 controls)
    row_k4 = next(r for r in cert["instances"] if r["key"] == "K4")
    row_r25 = next(r for r in cert["instances"] if r["key"] == "R25")
    row_r1m = next(r for r in cert["instances"] if r["key"] == "R1000000")
    row_r2 = next(r for r in cert["instances"] if r["key"] == "R2")

    def mut_inst(base, field, val):
        c = dict(base)
        c[field] = val
        return verify_instance(c)

    add_ctrl("inst_k4_v2_rho_exceeds_kappa", lambda: mut_inst(row_k4, "H", "1/10"), "V2_RHO_GE_KAPPA")
    add_ctrl("inst_k4_v3_D_below_4", lambda: mut_inst(row_k4, "D", "3"), "V3_SCALAR_FAIL")
    add_ctrl("inst_k4_v5_D_too_small", lambda: mut_inst(row_k4, "D", "20"), "V5_PAYMENT_FAIL")
    add_ctrl("inst_k4_lemma_ii6_q_too_large", lambda: mut_inst(row_k4, "q", "2"), "LEMMA_II6_FAIL")
    add_ctrl("inst_r25_literal_v6_50_rejected", lambda: mut_inst(row_r25, "M0_cutoff", "50"), "V6_CUTOFF_FAIL")
    add_ctrl("inst_r1m_cutoff_too_small", lambda: mut_inst(row_r1m, "M0_cutoff", "2000000"), "V6_CUTOFF_FAIL")
    add_ctrl("inst_r2_baseline_not_beaten", lambda: mut_inst(row_r2, "H", "47/100"), "BASELINE_R_NOT_BEATEN")

    return controls


def main():
    base_dir = os.path.dirname(os.path.abspath(__file__))
    self_path = os.path.abspath(__file__)
    cert_path = os.path.join(base_dir, "CERT.json")
    result_path = os.path.join(base_dir, "RESULT.json")
    proofs_path = os.path.join(base_dir, "PROOFS.md")
    sha_path = os.path.join(base_dir, "SHA256SUMS")

    write_manifests = ("--write-manifests" in sys.argv)

    ast_res = static_ast_audit(self_path)
    if not os.path.isfile(cert_path):
        print("V59_VERIFIER_STATUS: FAIL (CERT.json missing)")
        sys.exit(1)
    with open(cert_path, "r", encoding="utf-8") as f:
        cert = json.load(f)

    if write_manifests:
        cert["integrity"]["proofs_md_sha256"] = sha256_file(proofs_path)
        rel_ut = os.path.abspath(os.path.join(base_dir, "..", "..", "v4_occam", "GF1_UNIFIED_THEORY.md"))
        ut_path = rel_ut if os.path.isfile(rel_ut) else cert["integrity"]["unified_theory_path"]
        cert["integrity"]["unified_theory_sha256"] = sha256_file(ut_path)
        with open(cert_path, "w", encoding="utf-8") as f:
            json.dump(cert, f, indent=2)
            f.write("\n")

    ii4p_res = check_theorem_ii4_prime(cert["theorem_ii4_prime"])
    lm_res = check_lemma_m_constants(cert["lemma_m"])
    ta_res = check_theorem_a_uniform(cert["theorem_a_uniform"])
    tb_res = check_theorem_b_uniform(cert["theorem_b_uniform"])
    b0_res = check_obstruction_b0(cert["obstruction_b0"])
    inst_results = [verify_instance(row) for row in cert["instances"]]
    controls = run_negative_controls(cert)
    integ_res = check_integrity_and_proofs(base_dir, cert, verify_manifest=(not write_manifests))

    all_inst_pass = all(r["passed"] for r in inst_results)
    all_ctrl_pass = all(c["rejected_as_expected"] for c in controls)
    overall_pass = (
        ast_res["passed"]
        and ii4p_res["passed"]
        and lm_res["passed"]
        and ta_res["passed"]
        and tb_res["passed"]
        and b0_res["passed"]
        and all_inst_pass
        and all_ctrl_pass
        and integ_res["passed"]
        and len(controls) >= 20
        and len(inst_results) >= len(REQUIRED_INSTANCE_KEYS)
    )

    computed = {
        "theorem": cert["theorem"],
        "status": "PASS_ALL_UNIFORM_AND_INSTANCES" if overall_pass else "FAIL",
        "ast_audit": ast_res,
        "theorem_ii4_prime": ii4p_res,
        "lemma_m": lm_res,
        "theorem_a_uniform": ta_res,
        "theorem_b_uniform": tb_res,
        "obstruction_b0": b0_res,
        "integrity": integ_res,
        "instance_count": len(inst_results),
        "instances_passed": sum(1 for r in inst_results if r["passed"]),
        "instances": inst_results,
        "negative_control_count": len(controls),
        "negative_controls_rejected": sum(1 for c in controls if c["rejected_as_expected"]),
        "negative_controls": controls,
    }

    if write_manifests:
        with open(result_path, "w", encoding="utf-8") as f:
            json.dump(computed, f, indent=2, sort_keys=True)
            f.write("\n")
        manifest_lines = []
        for fname in sorted(REQUIRED_MANIFEST_FILES):
            fpath = os.path.join(base_dir, fname)
            manifest_lines.append(sha256_file(fpath) + "  " + fname + "\n")
        with open(sha_path, "w", encoding="utf-8") as f:
            f.writelines(manifest_lines)
        # Re-verify manifest immediately after writing
        integ_res = check_integrity_and_proofs(base_dir, cert, verify_manifest=True)
        computed["integrity"] = integ_res

    if os.path.isfile(result_path):
        with open(result_path, "r", encoding="utf-8") as f:
            saved = json.load(f)
        result_match = (saved == computed)
    else:
        result_match = False

    print("V59_VERIFIER_STATUS:", computed["status"])
    print("AST_AUDIT:", json.dumps(ast_res, sort_keys=True))
    print("THEOREM_II4_PRIME:", ii4p_res["passed"], ii4p_res["reasons"])
    print("LEMMA_M:", lm_res["passed"], lm_res["reasons"])
    print("THEOREM_A_UNIFORM:", ta_res["passed"], "v4_ratio_lo=" + ta_res["v4_margin_ratio_lo"])
    print("THEOREM_B_UNIFORM:", tb_res["passed"], "v4_ratio_lo=" + tb_res["v4_margin_ratio_lo"])
    print("OBSTRUCTION_B0:", b0_res["passed"], "bracket=[" + b0_res["r_lo"] + ", " + b0_res["r_hi"] + "]")
    print("INTEGRITY:", integ_res["passed"], integ_res["reasons"])
    print("INSTANCES:", str(computed["instances_passed"]) + "/" + str(computed["instance_count"]))
    for r in inst_results:
        print(
            "  ",
            r["key"],
            "pass=" + str(r["passed"]),
            "m=" + str(r["m"]),
            "D=" + r["D"],
            "litV6=" + str(r["literal_v6_ok"]),
            "M0=" + r["M0_cutoff"],
            "exp_hi=" + r["exponent_hi"],
            r["reasons"],
        )
    print(
        "NEGATIVE_CONTROLS:",
        str(computed["negative_controls_rejected"]) + "/" + str(computed["negative_control_count"]),
    )
    print("RESULT_JSON_MATCH:", result_match)

    if not (overall_pass and result_match):
        sys.exit(1)
    sys.exit(0)


if __name__ == "__main__":
    main()
