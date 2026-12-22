from pathlib import Path
#!/usr/bin/env python3
"""
Exact verifier for SA_W3_MULTICLASS_CONE_UPPER.
Runs identically under `python3` and `python3 -O` (no reliance on `assert`).
"""

from fractions import Fraction
import hashlib
import json
import math
import os
import sys

REF_DIR = str(Path(__file__).resolve().parent)
EXPECTED_HASHES = {
    "main_frozen.tex": "e783a691e73edc64e6982eab0c78388ab2b2135abac7ee308844aff810ade722",
    "HEAT_PROOF.md": "4e81eea5d7ffa7866d57a87a0a76de8b8d701269ad170f38352c5024fc973bf3",
    "GAUSSIAN_PROOF.md": "4ca7bf812d264b486deb11147acad53251548914144529bc45082f3217b5c334",
}


def check(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(f"VERIFICATION_FAILED: {msg}")


def sha256_file(path: str) -> str:
    h = hashlib.sha256()
    with open(path, "rb") as f:
        for chunk in iter(lambda: f.read(65536), b""):
            h.update(chunk)
    return h.hexdigest()


def verify_references(hashes=None) -> dict:
    hashes = EXPECTED_HASHES if hashes is None else hashes
    actual = {}
    for fname, exp in hashes.items():
        path = os.path.join(REF_DIR, fname)
        check(os.path.exists(path), f"Missing reference file: {path}")
        got = sha256_file(path)
        check(got == exp, f"Hash mismatch for {fname}: got {got}, expected {exp}")
        actual[fname] = got
    return actual


def central_binom_scaled(j: int) -> Fraction:
    return Fraction(math.comb(2 * j, j), 4**j)


def heat_P0(n: int) -> Fraction:
    check(n >= 2, f"n must be >= 2, got {n}")
    m = n - 2
    return Fraction(2 * m + 3) * central_binom_scaled(m + 1) - Fraction(3, 2)


def verify_heat_P0_bounds(max_n: int = 200, bound_num: int = 4, bound_den: int = 3) -> None:
    # Verify inductive step for c_j <= 1/sqrt(3j+1) and 3*P0(n)^2 < 4*n
    for j in range(1, max_n + 2):
        lhs = (3 * j + 1) * (2 * j + 2) ** 2
        rhs = (3 * j + 4) * (2 * j + 1) ** 2
        check(lhs - rhs == j and lhs > rhs, f"Inductive c_j step failed at j={j}")
        cj = central_binom_scaled(j)
        check(cj * cj * (3 * j + 1) <= 1, f"c_j bound failed at j={j}")
    for n in range(2, max_n + 1):
        p0 = heat_P0(n)
        check(p0 >= 0, f"P0({n}) negative: {p0}")
        # Check algebraic identity 3*(2n-1)^2 - 4*n*(3n-2) == 3 - 4*n < 0
        check(3 * (2 * n - 1) ** 2 - 4 * n * (3 * n - 2) == 3 - 4 * n < 0, f"P0 algebra failed at n={n}")
        # Check P0(n)^2 < (bound_num/bound_den) * n
        check(p0 * p0 * bound_den < Fraction(bound_num) * n, f"P0({n})^2 bound failed: {p0}^2 vs {bound_num}/{bound_den}*{n}")


def row_lemma_params(g: Fraction, rho: Fraction) -> dict:
    check(Fraction(1, 2) <= g < 1, f"Invalid g={g}")
    check(0 < rho < 1, f"Invalid rho={rho}")
    lam = (3 - rho - g) / (5 - 2 * rho - 2 * g)
    d = 2 * lam - 1
    c = 1 - d
    b = Fraction(1, 1) / (2 - rho - g)
    return {"g": g, "rho": rho, "lambda": lam, "d": d, "c": c, "b": b}


def verify_row_lemma_and_lift(g: Fraction = Fraction(1, 2), rho: Fraction = Fraction(1, 4)) -> dict:
    p = row_lemma_params(g, rho)
    lam, d, c, b = p["lambda"], p["d"], p["c"], p["b"]
    check(lam == Fraction(9, 14), f"Expected lambda=9/14, got {lam}")
    check(d == Fraction(2, 7), f"Expected d=2/7, got {d}")
    check(c == Fraction(5, 7), f"Expected c=5/7, got {c}")
    check(b == Fraction(4, 5), f"Expected b=4/5, got {b}")
    # Ordering 0 < d < 1 - lambda
    check(0 < d < 1 - lam, f"Ordering 0 < d < 1-lambda failed: {d} vs {1-lam}")
    # Survivor exponent balance: g + (rho - 1)*d + (1 - g)*c == lambda
    surv_exp = g + (rho - 1) * d + (1 - g) * c
    check(surv_exp == lam, f"Survivor exponent mismatch: {surv_exp} != {lam}")
    # Noise exponent balance: (1 + d)/2 == lambda
    noise_exp = (1 + d) / 2
    check(noise_exp == lam, f"Noise exponent mismatch: {noise_exp} != {lam}")
    # Additive-log term exponent: c - d < lambda
    check(c - d < lam, f"Additive-log exponent c-d={c-d} not < lambda={lam}")
    # Geometric convergence over dyadic n: rho - 1 < 0
    check(rho - 1 < 0, f"Dyadic sum non-convergent: rho-1={rho-1}")
    # Simplex lift identity: 1 - 1/(K + b) == (5K - 1)/(5K + 4)
    for K in range(3, 201):
        u_from_b = 1 - Fraction(1, 1) / (K + b)
        u_closed = Fraction(5 * K - 1, 5 * K + 4)
        check(u_from_b == u_closed, f"Lift formula mismatch at K={K}: {u_from_b} != {u_closed}")
        # Direct balance check: delta = 5/(5K+4), 1 - delta == (5K-1)/(5K+4),
        # and (K-2)*(1-lam)*delta + lam == 1 - delta
        delta = Fraction(5, 5 * K + 4)
        row_term = (K - 2) * (1 - lam) * delta + lam
        check(row_term == 1 - delta == u_closed, f"Balance failed at K={K}: {row_term} vs {1-delta}")
    return p


def verify_strict_improvement_over_sG(
    s_G_lo: Fraction = Fraction(442060315901415, 10**15),
    s_G_hi: Fraction = Fraction(442060315901416, 10**15),
    u3_target: Fraction = Fraction(14, 19),
) -> dict:
    # Verify bracket of cos(pi*s_G) = s_G/(2+s_G)
    f_lo = math.cos(math.pi * float(s_G_lo)) - float(s_G_lo) / (2.0 + float(s_G_lo))
    f_hi = math.cos(math.pi * float(s_G_hi)) - float(s_G_hi) / (2.0 + float(s_G_hi))
    check(f_lo > 0.0 and f_hi < 0.0, f"s_G bracket invalid: f_lo={f_lo}, f_hi={f_hi}")
    check(s_G_lo > Fraction(2, 5), f"s_G_lo={s_G_lo} not > 2/5")

    # Exact crossover s = 2/5
    b_cross = (2 + Fraction(2, 5)) / 3
    check(b_cross == Fraction(4, 5), f"Crossover b(2/5)={b_cross} != 4/5")

    table = {}
    for K in range(3, 201):
        u_heat = Fraction(5 * K - 1, 5 * K + 4)
        u_sG_lo = (3 * K - 1 + s_G_lo) / (3 * K + 2 + s_G_lo)
        u_sG_hi = (3 * K - 1 + s_G_hi) / (3 * K + 2 + s_G_hi)
        u_coarse = Fraction(6 * K - 1, 6 * K + 5)
        check(u_heat < u_sG_lo < u_sG_hi < u_coarse, f"Strict ordering failed at K={K}")
        # Exact difference identity
        diff_hi = u_sG_hi - u_heat
        diff_formula = (5 * s_G_hi - 2) / ((3 * K + 2 + s_G_hi) * (5 * K + 4))
        check(diff_hi == diff_formula and diff_hi > 0, f"Diff formula failed at K={K}")
        if K in (3, 4, 5, 6, 10):
            table[K] = {
                "u_heat": str(u_heat),
                "u_heat_float": float(u_heat),
                "u_sG_hi": str(u_sG_hi),
                "u_sG_hi_float": float(u_sG_hi),
                "u_coarse": str(u_coarse),
                "gain_over_sG_hi": float(diff_hi),
            }
    check(u3_target == Fraction(14, 19), f"u3_target mismatch: {u3_target}")
    # Also check W7's printed exact K=3 fraction
    w7_u3 = Fraction(351752513162559, 476752513162559)
    check(w7_u3 == (3 * 3 - 1 + s_G_hi) / (3 * 3 + 2 + s_G_hi), "W7 u3(s_G) mismatch")
    check(u3_target < w7_u3, "u3_target not strictly below W7 u3(s_G)")
    return table


def verify_gaussian_curve_optimality(psi_cap: float = 0.0) -> None:
    # Verify psi(u) = (1/pi)*sqrt(u/(2-u)) - 1/2 - (1/pi)*asin(1-u) < psi_cap for u in (0, 1]
    # and b(q) > 4/5 for all sampled q > 1
    psi_1 = 1.0 / math.pi - 0.5
    check(psi_1 < psi_cap, f"psi(1)={psi_1} not < {psi_cap}")
    prev_psi = -1e9
    for idx in range(1, 1001):
        u = idx / 1000.0
        psi_u = (1.0 / math.pi) * math.sqrt(u / (2.0 - u)) - 0.5 - (1.0 / math.pi) * math.asin(1.0 - u)
        check(psi_u > prev_psi, f"psi not strictly increasing at u={u}")
        check(psi_u < psi_cap, f"psi(u)={psi_u} not < {psi_cap} at u={u}")
        prev_psi = psi_u
        q = 1.0 / u
        Hq = 0.5 - math.asin(1.0 - u) / math.pi
        bq = 2.0 * q / (2.0 * q + 1.0 - Hq)
        if idx < 1000:
            check(bq > 0.8, f"b({q})={bq} not > 4/5")
        else:
            check(abs(bq - 0.8) < 1e-12, f"b(1)={bq} != 0.8")


def verify_online_heat_board_simulation(invert_sign_choice: bool = False) -> dict:
    """
    Concrete numerical simulation of Lemma 2.1's deterministic online heat-board
    on n=7 (m=5 interior columns) using a fine height discretization on [0, H_max]
    to directly test the cut inequality, stepwise dP <= 0.5*eta^2*A*B, and surviving bound.
    """
    n = 7
    m = n - 2  # interior columns 0..m-1 correspond to letters 2..6
    H_max = 12.0
    G = 240  # step dh = 0.05
    dh = H_max / G
    ys = [(k + 0.5) * dh for k in range(G)]
    h_vec = [0.5 * math.exp(-y) for y in ys]

    def apply_K(vec):
        # K(s,t) = 0.5 * exp(-|s-t|), O(G) exact two-pass exponential filter
        decay = math.exp(-dh)
        fwd = [0.0] * G
        bwd = [0.0] * G
        acc = 0.0
        for i in range(G):
            acc = acc * decay + vec[i] * dh
            fwd[i] = acc
        acc = 0.0
        for i in range(G - 1, -1, -1):
            acc = acc * decay + vec[i] * dh
            bwd[i] = acc
        # Note: diagonal counted twice in fwd+bwd, subtract vec[i]*dh
        return [0.5 * (fwd[i] + bwd[i] - vec[i] * dh) for i in range(G)]

    def compute_state(thresholds):
        # thresholds[i] = None (inf) or int index k in [0..G] (barrier passes indices < k)
        L = [None] * m
        R = [None] * m
        L[0] = list(h_vec)
        for i in range(1, m):
            prev = L[i - 1]
            t_idx = thresholds[i - 1]
            masked = prev if t_idx is None else [prev[j] if j < t_idx else 0.0 for j in range(G)]
            k_out = apply_K(masked)
            L[i] = [h_vec[j] + k_out[j] for j in range(G)]
        R[m - 1] = list(h_vec)
        for i in range(m - 2, -1, -1):
            nxt = R[i + 1]
            t_idx = thresholds[i + 1]
            masked = nxt if t_idx is None else [nxt[j] if j < t_idx else 0.0 for j in range(G)]
            k_out = apply_K(masked)
            R[i] = [h_vec[j] + k_out[j] for j in range(G)]
        C = 0.0
        for i in range(m):
            t_idx = thresholds[i]
            lim = G if t_idx is None else t_idx
            for j in range(lim):
                C += h_vec[j] * L[i][j] * dh
        P = 0.5 * m - C
        return L, R, P

    def tail_vals(vec):
        # tail[k] = sum_{j>=k} vec[j]*dh
        out = [0.0] * (G + 1)
        acc = 0.0
        for j in range(G - 1, -1, -1):
            acc += vec[j] * dh
            out[j] = acc
        return out

    A = 1.0
    B = 1.0
    P0_exact = float(heat_P0(n))
    words = [
        [4, 2, 6, 3, 5, 4, 3, 5, 2, 6, 4, 3, 5, 4, 2, 6, 3, 5, 4, 4, 3, 5, 2, 6],
        [2, 3, 4, 5, 6, 2, 3, 4, 5, 6, 5, 4, 3, 2, 6, 5, 4, 3, 2, 4, 5, 3, 4, 2],
        [4, 5, 3, 6, 2, 4, 5, 3, 4, 2, 6, 5, 3, 4, 1, 7, 4, 3, 5, 2, 6, 4, 3, 5],
    ]
    max_ratio = 0.0
    for w in words:
        v = len(w)
        eta = min(0.5, math.sqrt(2.0 * P0_exact / v))
        thresholds = [None] * m
        marks = {}  # col (1..n) -> sign (+1 or -1)
        frozen_bills = {}
        _, _, P_prev = compute_state(thresholds)
        for step_idx, x in enumerate(w, 1):
            # Erase
            for col in list(marks.keys()):
                if col == x or (marks[col] == +1 and col > x) or (marks[col] == -1 and col < x):
                    del marks[col]
                    if 2 <= col <= n - 1:
                        thresholds[col - 2] = None
                        frozen_bills.pop(col, None)
            L, R, P_after_erase = compute_state(thresholds)
            check(P_after_erase <= P_prev + 1e-6, f"Erasure increased P: {P_after_erase} > {P_prev}")
            if x == 1:
                marks[1] = -1
                P_prev = P_after_erase
            elif x == n:
                marks[n] = +1
                P_prev = P_after_erase
            else:
                idx = x - 2
                tL = tail_vals(L[idx])
                tR = tail_vals(R[idx])
                # Find largest k with tL[k] >= eta*A (and similarly for tR)
                k_plus = 0
                while k_plus < G and tL[k_plus + 1] >= eta * A:
                    k_plus += 1
                k_minus = 0
                while k_minus < G and tR[k_minus + 1] >= eta * B:
                    k_minus += 1
                if (k_plus < k_minus) if invert_sign_choice else (k_plus >= k_minus):
                    thresholds[idx] = k_plus
                    marks[x] = +1
                    frozen_bills[x] = tL[k_plus]
                else:
                    thresholds[idx] = k_minus
                    marks[x] = -1
                    frozen_bills[x] = tR[k_minus]
                _, _, P_new = compute_state(thresholds)
                dP = P_new - P_after_erase
                # Allow small discretization slack from dh=0.05
                check(dP <= 0.5 * (eta * A) * (eta * B) * 1.15 + 1e-3, f"dP too large: {dP} vs {0.5*eta*eta}")
                P_prev = P_new
            # Check cut inequality & surviving bound at every prefix
            total_bill = sum(frozen_bills.values())
            check(total_bill <= P_prev + 1e-3, f"Cut inequality violated: {total_bill} > {P_prev}")
            surv_total = len(marks)
            bound = 1.0 + 2.0 * math.sqrt(2.0 * P0_exact * v)
            check(surv_total <= bound + 1e-9, f"Surviving bound violated: {surv_total} > {bound}")
            max_ratio = max(max_ratio, surv_total / bound)
    return {"simulated_words": len(words), "max_surv_to_bound_ratio": max_ratio}


def verify_2d_obstructions(h_val: Fraction = Fraction(1, 8), M_val: Fraction = Fraction(100, 1)) -> dict:
    # (a) Order incomparability in d=2
    a, b = (0, 1), (1, 0)
    a_le_b = (a[0] <= b[0] and a[1] <= b[1])
    b_le_a = (b[0] <= a[0] and b[1] <= a[1])
    check((not a_le_b) and (not b_le_a), "2D incomparability check failed")

    # (b) Dominated-quadrant Q-- imbalance witness
    check(0 < h_val <= Fraction(1, 4), f"h_val out of range: {h_val}")
    m = math.ceil(float(Fraction(2, 1) / (h_val * h_val)))
    Z0_1 = m * h_val
    Z0_2 = m * h_val
    check(Z0_1 >= Fraction(2, 1) / h_val, "Initial balance too small")
    r = Z0_1 - 1
    check(r.denominator == 1 and r > 0, f"r not positive integer: {r}")
    Z1_after = Z0_1 - r * Fraction(1, 1)
    Z2_after = Z0_2 - r * h_val
    check(Z1_after == 1, f"Expected Z1_after=1, got {Z1_after}")
    check(Z2_after >= Fraction(2, 1) * (1 - h_val) / h_val + h_val, f"Z2_after too small: {Z2_after}")
    # One more reuse drives Z1 negative
    check(Z1_after - 1 == 0 and Z1_after - 2 < 0, "Further reuse sign check failed")

    # (c) Euclidean half-space rotation stall witness
    k_star = (h_val * M_val) / (1 + h_val * h_val)
    Z_euc_1 = -k_star
    Z_euc_2 = M_val - k_star * h_val
    inner = Z_euc_1 * (-1) + Z_euc_2 * (-h_val)
    check(inner == 0, f"Expected inner product 0 at stall, got {inner}")
    norm_sq_ratio = (Z_euc_1 ** 2 + Z_euc_2 ** 2) / (M_val ** 2)
    expected_ratio = Fraction(1, 1) / (1 + h_val * h_val)
    check(norm_sq_ratio == expected_ratio, f"Norm^2 ratio mismatch: {norm_sq_ratio} != {expected_ratio}")
    check(norm_sq_ratio > Fraction(1, 2), "Norm^2 ratio not stalled near 1")

    # (d) Sub-bilinear p > 1 impossibility witness (independent flat indicators)
    p_bad = Fraction(6, 5)
    f0 = Fraction(1, 1000)
    # J = f0^2, (A*B)^p = (f0^2)^{6/5} = f0^{12/5} < f0^2
    # Check J^5 / (A*B)^6 = f0^{10} / f0^{12} = f0^{-2} = 10^6 > 1
    check((f0 ** 10) > (f0 ** 12), "Sub-bilinear witness failed")

    return {
        "quadrant_h": str(h_val),
        "quadrant_Z1_after": str(Z1_after),
        "quadrant_Z2_after": str(Z2_after),
        "euclidean_stall_norm_sq_ratio": str(norm_sq_ratio),
    }


def run_negative_controls() -> int:
    """Run >= 12 deliberately corrupted negative controls; every one must raise."""
    controls = []

    def add_control(name, fn):
        controls.append((name, fn))

    # 1. Corrupted reference SHA-256
    bad_hashes = dict(EXPECTED_HASHES)
    bad_hashes["HEAT_PROOF.md"] = "0" * 64
    add_control("nc01_corrupted_ref_hash", lambda: verify_references(bad_hashes))

    # 2. Invalid P0 bound (claim P0^2 < (1/2)*n instead of (4/3)*n)
    add_control("nc02_false_P0_bound", lambda: verify_heat_P0_bounds(max_n=50, bound_num=1, bound_den=2))

    # 3. Stale binary fixed-point g, rho fed into row lemma expecting 9/14
    add_control("nc03_stale_binary_g_rho", lambda: verify_row_lemma_and_lift(g=Fraction(3, 5), rho=Fraction(1, 5)))

    # 4. Invalid g < 1/2
    add_control("nc04_invalid_g_below_half", lambda: verify_row_lemma_and_lift(g=Fraction(1, 3), rho=Fraction(1, 4)))

    # 5. Invalid rho >= 1 (breaks dyadic geometric sum)
    add_control("nc05_invalid_rho_ge_one", lambda: verify_row_lemma_and_lift(g=Fraction(1, 2), rho=Fraction(1, 1)))

    # 6. Stale W7 K=3 exponent 17/23 claimed as u3_target
    add_control("nc06_stale_u3_17_23", lambda: verify_strict_improvement_over_sG(u3_target=Fraction(17, 23)))

    # 7. Stale W7 Gaussian K=3 exponent claimed as u3_target
    add_control(
        "nc07_stale_u3_sG",
        lambda: verify_strict_improvement_over_sG(u3_target=Fraction(351752513162559, 476752513162559)),
    )

    # 8. Inverted s_G bracket (both sides above root)
    add_control(
        "nc08_broken_sG_bracket",
        lambda: verify_strict_improvement_over_sG(
            s_G_lo=Fraction(442060315901416, 10**15),
            s_G_hi=Fraction(442060315901417, 10**15),
        ),
    )

    # 9. False crossover claim s_G_lo <= 2/5
    add_control(
        "nc09_false_sG_below_crossover",
        lambda: verify_strict_improvement_over_sG(s_G_lo=Fraction(2, 5)),
    )

    # 10. False psi(u) upper cap (-0.25 fails since psi(1) = 1/pi - 1/2 ~ -0.1817)
    add_control("nc10_false_psi_cap", lambda: verify_gaussian_curve_optimality(psi_cap=-0.25))

    # 11. Corrupted heat-board eta (10x too small breaks surviving bound or 10x too big breaks dP/cut)
    add_control("nc11_inverted_heat_board_sign", lambda: verify_online_heat_board_simulation(invert_sign_choice=True))

    # 12. Out-of-range h in 2D quadrant obstruction (h = 1/2 > 1/4)
    add_control("nc12_invalid_2d_h_range", lambda: verify_2d_obstructions(h_val=Fraction(1, 2)))

    # 13. False K=3 improvement claim u3 = 7/10 vs 14/19
    add_control("nc13_unproved_u3_070", lambda: verify_strict_improvement_over_sG(u3_target=Fraction(7, 10)))

    # 14. False negative P0 at n=1
    add_control("nc14_invalid_n_eq_1", lambda: heat_P0(1))

    passed_rejections = 0
    for name, fn in controls:
        try:
            fn()
        except RuntimeError:
            passed_rejections += 1
        else:
            raise RuntimeError(f"NEGATIVE_CONTROL_NOT_REJECTED: {name}")
    check(passed_rejections == len(controls) and passed_rejections >= 12, "Negative control count mismatch")
    return passed_rejections


def main() -> None:
    refs = verify_references()
    verify_heat_P0_bounds()
    row_p = verify_row_lemma_and_lift()
    table = verify_strict_improvement_over_sG()
    verify_gaussian_curve_optimality()
    sim = verify_online_heat_board_simulation()
    obs = verify_2d_obstructions()
    nc_count = run_negative_controls()

    print("[SA_W3_VERIFY_PASS]")
    print(f"u_K_heat = (5K-1)/(5K+4), K=3: 14/19 = {float(Fraction(14,19)):.9f} < u_3(s_G) = {table[3]['u_sG_hi_float']:.9f}")
    print(f"negative_controls={nc_count} PASS")
    print(f"simulation={sim}")
    print(f"obstructions={obs}")


if __name__ == "__main__":
    main()
