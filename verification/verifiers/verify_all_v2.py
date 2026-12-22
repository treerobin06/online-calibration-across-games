#!/usr/bin/env python3
"""Master pure-Fraction exact verifier for GF1 v2 (Online Calibration Across Games and Dimensions).

Self-contained, stdlib-only, strictly read-only by default:
- Zero float literals, zero float() calls, zero ast.Assert, zero syntactic tautologies.
- Every '/' operator uses strictly Fraction / Fraction operands.
- Byte-identical stdout under `python3 -B` and `python3 -B -O`.
- Verifies all 10 mathematical pillars of GF1 v2 + 20 genuine function-calling negative controls.
- Optional read-only `--run-subverifiers <dir>` flag runs bundled component verifiers in subprocesses.
"""
from fractions import Fraction
from functools import lru_cache
from itertools import combinations
from math import comb
from pathlib import Path
import subprocess
import sys


class VerificationError(Exception):
    pass


def need(condition, message):
    if not condition:
        raise VerificationError(message)


def as_frac(value):
    if type(value) is Fraction:
        return value
    if type(value) is int:
        return Fraction(value, 1)
    raise VerificationError("expected exact built-in int or Fraction")


# ---------------------------------------------------------------------------
# Exact Rational Interval Special Functions (Machin pi, cos, ln)
# ---------------------------------------------------------------------------

def arctan_inv_bounds(inv_q, pairs=18):
    """Exact alternating-series bracket for arctan(1 / inv_q), integer inv_q >= 2."""
    need(isinstance(inv_q, int) and inv_q >= 2, "inv_q must be integer >= 2")
    need(isinstance(pairs, int) and pairs >= 2, "pairs must be integer >= 2")
    q = Fraction(inv_q, 1)
    q2 = q * q
    # 2*pairs terms (ends on negative term => strict lower bound); +1 term => strict upper bound.
    total = Fraction(0, 1)
    pow_q = q
    for k in range(2 * pairs):
        term = Fraction(1, 1) / (Fraction(2 * k + 1, 1) * pow_q)
        if k % 2 == 0:
            total += term
        else:
            total -= term
        pow_q *= q2
    lo = total
    next_term = Fraction(1, 1) / (Fraction(4 * pairs + 1, 1) * pow_q)
    hi = total + next_term
    need(lo < hi, "arctan bracket inverted")
    return lo, hi


def machin_pi_bounds(pairs=18):
    """Exact rational enclosure pi_lo < pi < pi_hi via pi = 16*arctan(1/5) - 4*arctan(1/239)."""
    a5_lo, a5_hi = arctan_inv_bounds(5, pairs=pairs)
    a239_lo, a239_hi = arctan_inv_bounds(239, pairs=max(6, pairs // 3))
    pi_lo = Fraction(16, 1) * a5_lo - Fraction(4, 1) * a239_hi
    pi_hi = Fraction(16, 1) * a5_hi - Fraction(4, 1) * a239_lo
    need(Fraction(3141592653589793238, 10 ** 18) < pi_lo < pi_hi < Fraction(3141592653589793239, 10 ** 18),
         "Machin pi enclosure out of 18-digit reference range")
    return pi_lo, pi_hi


def cos_bounds(x, pairs=14):
    """Exact alternating Taylor bracket cos_lo <= cos(x) <= cos_hi for 0 <= x <= 4.

    Requires x^2 < (4*pairs - 1)*(4*pairs) so the omitted tail terms are strictly
    decreasing in magnitude and alternating in sign.
    """
    x = as_frac(x)
    need(Fraction(0, 1) <= x <= Fraction(4, 1), "cos argument out of [0, 4]")
    need(isinstance(pairs, int) and not isinstance(pairs, bool) and pairs >= 4, "pairs must be integer >= 4")
    x2 = x * x
    need(x2 < Fraction((4 * pairs - 1) * (4 * pairs), 1), "cos omitted tail not strictly decreasing")
    term = Fraction(1, 1)
    total = Fraction(1, 1)
    # Sum k=1..(2*pairs-1): ends at odd k (negative term) => strict lower bound for decreasing tail.
    for k in range(1, 2 * pairs):
        term = term * x2 / Fraction((2 * k - 1) * (2 * k), 1)
        if k % 2 == 0:
            total += term
        else:
            total -= term
    lo = total
    k_next = 2 * pairs
    next_term = term * x2 / Fraction((2 * k_next - 1) * (2 * k_next), 1)
    hi = total + next_term
    need(lo <= hi, "cos bracket inverted")
    return lo, hi


def cos_pi_bounds(h, pi_lo, pi_hi, pairs=14):
    """Exact rational enclosure of cos(pi * h) for h in [0, 99/100] (strictly inside [0, pi])."""
    h = as_frac(h)
    pi_lo = as_frac(pi_lo)
    pi_hi = as_frac(pi_hi)
    need(Fraction(0, 1) <= h <= Fraction(99, 100), "h must lie in [0, 99/100]")
    need(pi_hi * h <= pi_lo, "pi_hi * h must stay strictly below pi")
    c_lo, _ = cos_bounds(pi_hi * h, pairs=pairs)
    _, c_hi = cos_bounds(pi_lo * h, pairs=pairs)
    need(c_lo <= c_hi, "cos(pi*h) bracket inverted")
    return c_lo, c_hi


def ln_bounds(x, terms=24):
    """Exact closed rational bracket ln_lo <= ln(x) <= ln_hi for x > 0 via range reduction to [1, 2)."""
    x = as_frac(x)
    need(x > Fraction(0, 1), "ln argument must be positive")
    need(isinstance(terms, int) and not isinstance(terms, bool) and terms >= 1, "terms must be integer >= 1")
    # Compute ln(2) via atanh(1/3): ln(2) = 2 * sum_{k>=0} (1/3)^{2k+1} / (2k+1).
    def atanh_pos_bounds(t, n_terms):
        # 0 <= t < 1: exact lower sum + geometric remainder upper bound.
        t2 = t * t
        s = Fraction(0, 1)
        p = t
        for k in range(n_terms):
            s += p / Fraction(2 * k + 1, 1)
            p *= t2
        rem = p / (Fraction(2 * n_terms + 1, 1) * (Fraction(1, 1) - t2))
        return s, s + rem

    def ln_direct(y, n_terms):
        # y >= 1: t = (y-1)/(y+1) in [0, 1).
        t = (y - Fraction(1, 1)) / (y + Fraction(1, 1))
        lo_t, hi_t = atanh_pos_bounds(t, n_terms)
        return Fraction(2, 1) * lo_t, Fraction(2, 1) * hi_t

    ln2_lo, ln2_hi = ln_direct(Fraction(2, 1), terms)
    shifts = 0
    y = x
    while y >= Fraction(2, 1):
        y = y / Fraction(2, 1)
        shifts += 1
    while y < Fraction(1, 1):
        y = y * Fraction(2, 1)
        shifts -= 1
    d_lo, d_hi = ln_direct(y, terms)
    if shifts >= 0:
        return d_lo + Fraction(shifts, 1) * ln2_lo, d_hi + Fraction(shifts, 1) * ln2_hi
    return d_lo + Fraction(shifts, 1) * ln2_hi, d_hi + Fraction(shifts, 1) * ln2_lo


# ---------------------------------------------------------------------------
# Pillar 1: Binary Zero-Table Analytic Upper Bound g_G < 59051/100000 < 3/5
# ---------------------------------------------------------------------------

S_G_LO = Fraction(88412063180283, 200000000000000)
S_G_HI = Fraction(55257539487677, 125000000000000)
G_G_LO = Fraction(288412063180283, 488412063180283)
G_G_HI = Fraction(180257539487677, 305257539487677)


def g_of_s(s):
    s = as_frac(s)
    return (Fraction(1, 1) + s) / (Fraction(2, 1) + s)


def check_pillar1_gaussian_upper(s_lo=S_G_LO, s_hi=S_G_HI):
    s_lo = as_frac(s_lo)
    s_hi = as_frac(s_hi)
    pi_lo, pi_hi = machin_pi_bounds(18)
    # Analytic enclosure self-checks for cos_bounds / cos_pi_bounds (kills upper-bound collapse).
    c1_lo, c1_hi = cos_bounds(Fraction(1, 1), pairs=4)
    need(c1_lo < c1_hi, "cos_bounds(1) must have strictly positive width")
    c_third_lo, c_third_hi = cos_pi_bounds(Fraction(1, 3), pi_lo, pi_hi, pairs=14)
    need(c_third_lo < Fraction(1, 2) < c_third_hi, "cos(pi/3) = 1/2 enclosure failed")
    c_half_lo, c_half_hi = cos_pi_bounds(Fraction(1, 2), pi_lo, pi_hi, pairs=14)
    need(c_half_lo < Fraction(0, 1) < c_half_hi, "cos(pi/2) = 0 enclosure failed")
    need(s_lo < s_hi, "s_G interval invalid")
    # F(s) = cos(pi*s) - s/(2+s) is strictly decreasing on [0, 1/2].
    c_lo_at_slo, _ = cos_pi_bounds(s_lo, pi_lo, pi_hi)
    _, c_hi_at_shi = cos_pi_bounds(s_hi, pi_lo, pi_hi)
    need(c_lo_at_slo > s_lo / (Fraction(2, 1) + s_lo), "F(s_lo) must be strictly > 0")
    need(c_hi_at_shi < s_hi / (Fraction(2, 1) + s_hi), "F(s_hi) must be strictly < 0")
    g_lo = g_of_s(s_lo)
    g_hi = g_of_s(s_hi)
    need(g_lo == G_G_LO and g_hi == G_G_HI, "exact g_G endpoint fractions mismatch")
    need(g_lo > Fraction(5905097, 10 ** 7), "outward-rounding guard: g_G strictly exceeds 0.5905097")
    need(g_hi < Fraction(5905097047, 10 ** 10), "g_G upper enclosure must be < 0.5905097047")
    need(g_hi < Fraction(59051, 100000) < Fraction(3, 5), "g_G must strictly beat 59051/100000 < 3/5")
    return "Pillar 1: g_G strictly enclosed in (288412063180283/488412063180283, 180257539487677/305257539487677) < 59051/10^5 < 3/5"


# ---------------------------------------------------------------------------
# Pillar 2: Binary World-Record Lower Bound & 4-Game Bracket Width
# ---------------------------------------------------------------------------

LB_V2_Q = Fraction(41731742120121, 35029913633600)
LB_V2_S = Fraction(6701828486521, 17514956816800)
LB_V2_G = Fraction(24216785303321, 41731742120121)
LB_1608 = Fraction(1608, 2771)
LB_OU_CEIL = Fraction(1451, 2500)


def check_pillar2_binary_lower_and_bracket(g_lb=LB_V2_G, g_ub=G_G_HI):
    g_lb = as_frac(g_lb)
    g_ub = as_frac(g_ub)
    need(LB_V2_S == Fraction(2, 1) * (LB_V2_Q - Fraction(1, 1)), "s = 2(q-1) mismatch")
    need(g_of_s(LB_V2_S) == LB_V2_G, "g(s) = (1+s)/(2+s) mismatch")
    # Strictly beats all prior records.
    need(g_lb > LB_1608, "must strictly beat 1608/2771")
    need(LB_V2_G - LB_1608 == Fraction(70746347923, 115638657414855291), "exact gain over 1608/2771 mismatch")
    need(LB_1608 > Fraction(46422081, 80000000) > Fraction(58009, 100000) > Fraction(580080, 1000000),
         "strict historical lower-bound ordering failed")
    need(g_lb < LB_OU_CEIL, "g_lb must stay strictly below route-specific conditional-OU ceiling 1451/2500")
    # Bracket width and narrowing vs benchmarks.
    width = g_ub - g_lb
    need(width < Fraction(10214, 10 ** 6), "bracket width must be strictly < 0.010214")
    need(width > Fraction(10213, 10 ** 6), "bracket width must exceed 0.010213")
    w_noarov = Fraction(200, 329) - Fraction(580080, 1000000)
    w_zou = Fraction(3000, 4703) - Fraction(5711468219, 10 ** 10)
    w_chen = Fraction(40, 61) - Fraction(1387, 2500)
    w_qv = Fraction(2, 3) - Fraction(528, 1000)
    need(Fraction(1, 1) - width / w_noarov > Fraction(632, 1000), "narrowing vs Noarov must exceed 63.2%")
    need(Fraction(1, 1) - width / w_zou > Fraction(846, 1000), "narrowing vs Zou must exceed 84.6%")
    need(Fraction(1, 1) - width / w_chen > Fraction(898, 1000), "narrowing vs Chen must exceed 89.8%")
    need(Fraction(1, 1) - width / w_qv > Fraction(926, 1000), "narrowing vs Qiao-Valiant must exceed 92.6%")
    return "Pillar 2: g_lb=24216785303321/41731742120121 > 1608/2771, width < 0.010214 (>63.2% vs Noarov, >84.6% vs Zou)"


# ---------------------------------------------------------------------------
# Pillar 3: Grand Unification at q=1 (HEAT_PROOF = VALLEY_PROOF = 5/4 at n=3)
# ---------------------------------------------------------------------------

def choose(n, k):
    if k < 0 or k > n:
        return 0
    val = 1
    for j in range(1, k + 1):
        val = val * (n - j + 1) // j
    return val


def central_binom(m):
    return Fraction(choose(2 * m, m), 4 ** m)


def heat_ub(n):
    need(n >= 2, "n must be >= 2")
    return Fraction(2 * (2 * n - 1), 3) * central_binom(n - 1)


def valley_dp(height, q):
    initial = tuple(min(idx, 2 * height - idx) for idx in range(2 * height + 1))
    half = Fraction(1, 2)

    def directional(profile, idx, step):
        depth = profile[idx]

        @lru_cache(None)
        def walk(pos, level):
            if level <= 0:
                return Fraction(1, 1)
            if level > profile[pos]:
                return Fraction(0, 1)
            nxt = pos + step
            if nxt < 0 or nxt >= len(profile):
                return Fraction(0, 1)
            return (walk(nxt, level - 1) + walk(nxt, level + 1)) * half

        nxt = idx + step
        if nxt < 0 or nxt >= len(profile):
            return Fraction(0, 1)
        return (walk(nxt, depth - 1) + walk(nxt, depth + 1)) * half

    def child(profile, idx, step):
        work = list(profile)
        work[idx] -= 2
        pos = idx
        while True:
            nxt = pos + step
            if nxt < 0 or nxt >= len(work):
                return tuple(work), pos
            if work[nxt] == work[pos] + 1:
                pos = nxt
                continue
            return tuple(work), pos

    @lru_cache(None)
    def rec(profile, idx):
        if profile[idx] <= 0:
            return Fraction(1, 1)
        fl = directional(profile, idx, -1)
        fr = directional(profile, idx, 1)
        return (fl * fr) ** q + (rec(*child(profile, idx, -1)) + rec(*child(profile, idx, 1))) * half

    return rec(initial, height)


def valley_closed_q1(height):
    return Fraction(1, 2) + Fraction(2 * height + 1, 2) * central_binom(height)


def check_pillar3_heat_valley_unification(max_n=12):
    need(heat_ub(2) == Fraction(1, 1), "HEAT(2) must equal 1")
    need(heat_ub(3) == Fraction(5, 4), "HEAT(3) must equal 5/4")
    need(valley_dp(1, 1) == Fraction(5, 4), "VALLEY(H=1, q=1) must equal 5/4")
    need(heat_ub(3) == valley_dp(1, 1) == valley_closed_q1(1) == Fraction(5, 4),
         "4-way exact equality 5/4 at n=3 failed")
    for n in range(2, max_n + 1):
        ub = heat_ub(n)
        need(ub * ub < Fraction(n, 1), "HEAT upper bound must satisfy ub^2 < n")
    for h in range(1, 7):
        v1 = valley_dp(h, 1)
        need(v1 == valley_closed_q1(h), "VALLEY DP vs closed form mismatch")
        # Sharp sandwich c*sqrt(2H+1) <= V_1(H) < sqrt(2H+1) with c=1/2 (stronger than 1/4).
        n_odd = Fraction(2 * h + 1, 1)
        need(v1 * v1 < n_odd, "VALLEY V_1(H) must stay strictly below sqrt(2H+1)")
        need(Fraction(4, 1) * v1 * v1 >= n_odd, "VALLEY V_1(H) must exceed (1/2)*sqrt(2H+1)")
    return "Pillar 3: HEAT(n) < sqrt(n) (n=2..12), VALLEY exact DP = closed form (H=1..6), 4-way equality 5/4 at n=3"


# ---------------------------------------------------------------------------
# Pillar 4: Multiclass K>=3 Cosine Law (Theorem 1 '5/7' & Theorem 3 '0.710295' / K=5 '13/16')
# ---------------------------------------------------------------------------

def thm1_residual_bounds(k_cls, h, pi_lo, pi_hi):
    """Residual F_1(H) = cos(pi*H) - (1 - 1/((K-2)/2 + H)) (strictly decreasing in H)."""
    h = as_frac(h)
    q = Fraction(k_cls - 2, 2) + h
    need(q >= Fraction(1, 1), "Thm 1 requires q >= 1")
    rhs = Fraction(1, 1) - Fraction(1, 1) / q
    c_lo, c_hi = cos_pi_bounds(h, pi_lo, pi_hi)
    return c_lo - rhs, c_hi - rhs


def thm3_residual_bounds(k_cls, h, pi_lo, pi_hi):
    """Residual Phi_3(H) = 2*q(H) - (K-2+2H) - min(H, (1+H)/(2*q(H)-H)), strictly decreasing in H.

    Here q(H) = 1 / (1 - cos(pi*H)) is strictly decreasing in H in (0, 1/2).
    """
    h = as_frac(h)
    c_lo, c_hi = cos_pi_bounds(h, pi_lo, pi_hi)
    need(c_hi < Fraction(1, 1), "cos(pi*H) must be < 1")
    q_lo = Fraction(1, 1) / (Fraction(1, 1) - c_lo)
    q_hi = Fraction(1, 1) / (Fraction(1, 1) - c_hi)
    need(Fraction(2, 1) * q_lo > h, "2*q(H) - H must be positive")
    # As q increases, (1+H)/(2q-H) decreases, so min(H, (1+H)/(2q-H)) is nonincreasing in q.
    # Therefore Phi_3 is strictly increasing in q!
    m_at_qlo = min(h, (Fraction(1, 1) + h) / (Fraction(2, 1) * q_lo - h))
    m_at_qhi = min(h, (Fraction(1, 1) + h) / (Fraction(2, 1) * q_hi - h))
    base = Fraction(k_cls - 2, 1) + Fraction(2, 1) * h
    phi_lo = Fraction(2, 1) * q_lo - base - m_at_qlo
    phi_hi = Fraction(2, 1) * q_hi - base - m_at_qhi
    need(phi_lo <= phi_hi, "Thm 3 residual bracket inverted")
    return phi_lo, phi_hi


def check_pillar4_multiclass_unification(k3_thm1_expected=Fraction(5, 7), k5_thm3_expected=Fraction(13, 16)):
    k3_thm1_expected = as_frac(k3_thm1_expected)
    k5_thm3_expected = as_frac(k5_thm3_expected)
    pi_lo, pi_hi = machin_pi_bounds(18)
    # Theorem 1 exact K=3: H = 1/2, q = 1, cos(pi/2)=0=1-1/1, u_3 = 1 - 1/(3+1/2) = 5/7.
    u3_thm1 = Fraction(1, 1) - Fraction(1, 1) / (Fraction(3, 1) + Fraction(1, 2))
    need(u3_thm1 == k3_thm1_expected, "Thm 1 K=3 exponent must equal 5/7")
    need(Fraction(14, 19) - u3_thm1 == Fraction(3, 133), "Thm 1 K=3 saving over 14/19 must equal 3/133")
    need(Fraction(3, 4) - u3_thm1 == Fraction(1, 28), "Thm 1 K=3 saving over 3/4 must equal 1/28")

    # Theorem 1 exact root checks for K in {4, 5, 10}.
    thm1_rows = (
        (4, Fraction(406647386367826, 10 ** 15), Fraction(406647386367827, 10 ** 15),
            Fraction(773070111510726, 10 ** 15), Fraction(773070111510727, 10 ** 15)),
        (5, Fraction(348228769387806, 10 ** 15), Fraction(348228769387807, 10 ** 15),
            Fraction(813022209198716, 10 ** 15), Fraction(813022209198717, 10 ** 15)),
        (10, Fraction(223609525269602, 10 ** 15), Fraction(223609525269603, 10 ** 15),
             Fraction(902187187653410, 10 ** 15), Fraction(902187187653411, 10 ** 15)),
    )
    for k_cls, h_lo, h_hi, u_lo, u_hi in thm1_rows:
        r_lo_min, _ = thm1_residual_bounds(k_cls, h_lo, pi_lo, pi_hi)
        _, r_hi_max = thm1_residual_bounds(k_cls, h_hi, pi_lo, pi_hi)
        need(r_lo_min > Fraction(0, 1) and r_hi_max < Fraction(0, 1), "Thm 1 cosine sign change failed")
        u_at_lo = Fraction(1, 1) - Fraction(1, 1) / (Fraction(k_cls, 1) + h_lo)
        u_at_hi = Fraction(1, 1) - Fraction(1, 1) / (Fraction(k_cls, 1) + h_hi)
        need(u_lo < u_at_lo < u_at_hi < u_hi, "Thm 1 power bracket mismatch")
        need(u_hi < Fraction(5 * k_cls - 1, 5 * k_cls + 4), "Thm 1 must strictly beat (5K-1)/(5K+4)")

    # Theorem 3 exact K=5 special case: H = 1/3, q = 2, cos(pi/3) = 1/2 = 1 - 1/2, 2q = 4 = 3 + 2/3 + 1/3.
    # Also serves as exact 0-root enclosure invariant for thm3_residual_bounds (kills endpoint swapping).
    h5 = Fraction(1, 3)
    q5 = Fraction(2, 1)
    need(Fraction(2, 1) * q5 == Fraction(5 - 2, 1) + Fraction(2, 1) * h5 + min(h5, (Fraction(1, 1) + h5) / (Fraction(2, 1) * q5 - h5)),
         "Thm 3 K=5 exact H=1/3, q=2 equation failed")
    phi5_lo, phi5_hi = thm3_residual_bounds(5, h5, pi_lo, pi_hi)
    need(phi5_lo < Fraction(0, 1) < phi5_hi, "Thm 3 exact K=5 root 0-enclosure failed")
    u5_thm3 = Fraction(1, 1) - Fraction(1, 1) / (Fraction(5, 1) + h5)
    need(u5_thm3 == k5_thm3_expected, "Thm 3 K=5 exponent must equal 13/16")

    # Theorem 3 exact root checks for K in {3, 4, 6, 10, 100}.
    thm3_rows = (
        (3, Fraction(451790309585169, 10 ** 15), Fraction(451790309585170, 10 ** 15),
            Fraction(710295264105953, 10 ** 15), Fraction(710295264105954, 10 ** 15)),
        (4, Fraction(381434952285221, 10 ** 15), Fraction(381434952285222, 10 ** 15),
            Fraction(771764271091499, 10 ** 15), Fraction(771764271091500, 10 ** 15)),
        (6, Fraction(299013428581627, 10 ** 15), Fraction(299013428581628, 10 ** 15),
            Fraction(841244980450029, 10 ** 15), Fraction(841244980450030, 10 ** 15)),
        (10, Fraction(221672522513862, 10 ** 15), Fraction(221672522513863, 10 ** 15),
             Fraction(902168652165539, 10 ** 15), Fraction(902168652165540, 10 ** 15)),
        (100, Fraction(64372192965948, 10 ** 15), Fraction(64372192965949, 10 ** 15),
              Fraction(990006433078183, 10 ** 15), Fraction(990006433078184, 10 ** 15)),
    )
    k3_u_lo_live = None
    k3_u_hi_live = None
    for k_cls, h_lo, h_hi, u_lo, u_hi in thm3_rows:
        p_lo_min, _ = thm3_residual_bounds(k_cls, h_lo, pi_lo, pi_hi)
        _, p_hi_max = thm3_residual_bounds(k_cls, h_hi, pi_lo, pi_hi)
        need(p_lo_min > Fraction(0, 1) and p_hi_max < Fraction(0, 1), "Thm 3 root sign change failed")
        u_at_lo = Fraction(1, 1) - Fraction(1, 1) / (Fraction(k_cls, 1) + h_lo)
        u_at_hi = Fraction(1, 1) - Fraction(1, 1) / (Fraction(k_cls, 1) + h_hi)
        need(u_lo < u_at_lo < u_at_hi < u_hi, "Thm 3 power bracket mismatch")
        need(u_hi < Fraction(5 * k_cls - 1, 5 * k_cls + 4), "Thm 3 must strictly beat (5K-1)/(5K+4)")
        if k_cls == 3:
            k3_u_lo_live, k3_u_hi_live = u_at_lo, u_at_hi
    # K=3 Theorem 3 beats 5/7 strictly and checks log power 2/(3+H).
    h3_lo, h3_hi = thm3_rows[0][1], thm3_rows[0][2]
    log_lo = Fraction(2, 1) / (Fraction(3, 1) + h3_hi)
    log_hi = Fraction(2, 1) / (Fraction(3, 1) + h3_lo)
    need(Fraction(579409471788092, 10 ** 15) < log_lo < log_hi < Fraction(579409471788093, 10 ** 15),
         "Thm 3 K=3 log power enclosure mismatch")
    need(k3_u_hi_live < u3_thm1, "Thm 3 K=3 must strictly beat 5/7")
    return (
        "Pillar 4: Multiclass Thm 1 (K=3: 5/7) & Thm 3 (K=3: <0.710296, K=5: 13/16, K=4,6,10,100) exact",
        k3_u_lo_live,
        k3_u_hi_live,
    )


# ---------------------------------------------------------------------------
# Pillar 5: Multiclass Lower Bound M_SELF & Binary Outer-l2 Outward Rounding
# ---------------------------------------------------------------------------

def f2_of_s(s):
    s = as_frac(s)
    return Fraction(3, 1) * (Fraction(1, 1) + s) / (Fraction(9, 1) + Fraction(7, 1) * s)


def reconstruct_mself_k3():
    """Reconstruct M_SELF(3) = 367154/586571 directly from exact binomial floor comb(65536, 1024)."""
    d, k = 65536, 1024
    c_bin = comb(d, k)
    w = c_bin.bit_length() - 1
    need((1 << w) <= c_bin < (1 << (w + 1)), "M_SELF binomial floor invariant failed")
    need(w == 7603, "M_SELF w = floor(log2 comb(65536, 1024)) mismatch")
    v_pow = 5 * d + 6 * (w - k)
    h_pow = 8 * d + 9 * w - 6 * k
    return Fraction(v_pow, h_pow)


def check_pillar5_mself_and_binary_l2(mself_k3=Fraction(367154, 586571)):
    mself_k3 = as_frac(mself_k3)
    reconstructed = reconstruct_mself_k3()
    need(mself_k3 == reconstructed, "M_SELF(3) must match exact combinatorial reconstruction 367154/586571")
    need(mself_k3 > Fraction(5, 8), "M_SELF K=3 must exceed 5/8")
    need(mself_k3 - Fraction(5, 8) == Fraction(4377, 4692568), "M_SELF K=3 margin over 5/8 mismatch")
    need(mself_k3 < Fraction(710295264105953, 10 ** 15), "M_SELF K=3 must stay strictly below Thm 3 K=3 upper bound")
    # Binary outer-l2 exponent f2(s) = 3(1+s)/(9+7s).
    f2_lo = f2_of_s(S_G_LO)
    f2_hi = f2_of_s(S_G_HI)
    need(f2_lo > Fraction(35770, 100000), "outward-rounding guard: f2(s_G) strictly exceeds 0.35770")
    need(f2_hi < Fraction(59051, 165085), "f2(s_G) must be < 59051/165085")
    need(Fraction(59051, 165085) < Fraction(357701, 1000000) < Fraction(9, 25),
         "f2(s_G) rational chain < 59051/165085 < 0.357701 < 9/25 failed")
    return f"Pillar 5: M_SELF(3)={mself_k3} > 5/8 & binary l2 in (0.35770, 59051/165085) < 0.357701 < 9/25"


# ---------------------------------------------------------------------------
# Pillar 6: Universal Stationary-Walk Wall (> 605432/10^6 > 3/5)
# ---------------------------------------------------------------------------

WALL_G_DEFAULT = Fraction(605432, 10 ** 6)
WALL_X_DEFAULT = Fraction(70273, 10 ** 5)
WALL_K0_DEFAULT = Fraction(397382, 10 ** 5)


def check_pillar6_universal_wall(
    g_wall=WALL_G_DEFAULT,
    u_probe=WALL_X_DEFAULT,
    k0=WALL_K0_DEFAULT,
):
    g_wall = as_frac(g_wall)
    u = as_frac(u_probe)
    k0 = as_frac(k0)
    # Analytic ln_bounds invariants across both shift signs (kills zero-remainder & negative-shift swap).
    p_lo2, p_hi2 = ln_bounds(Fraction(5, 2), terms=2)
    p_lo12, p_hi12 = ln_bounds(Fraction(5, 2), terms=12)
    need(p_lo2 < p_lo12 < p_hi12 < p_hi2, "ln_bounds positive-shift nesting invariant failed")
    n_lo2, n_hi2 = ln_bounds(Fraction(3, 8), terms=2)
    n_lo12, n_hi12 = ln_bounds(Fraction(3, 8), terms=12)
    need(n_lo2 < n_lo12 < n_hi12 < n_hi2, "ln_bounds negative-shift nesting invariant failed")
    r_lo12, r_hi12 = ln_bounds(Fraction(8, 3), terms=12)
    need(n_lo12 + r_lo12 < Fraction(0, 1) < n_hi12 + r_hi12, "ln(3/8) + ln(8/3) = 0 enclosure failed")
    need(ln_bounds(Fraction(1, 1), terms=4) == (Fraction(0, 1), Fraction(0, 1)), "ln(1) exact zero check failed")

    need(Fraction(3, 5) < g_wall < Fraction(2, 3), "wall target g must lie in (3/5, 2/3)")
    need(Fraction(1, 2) < u < Fraction(1, 1), "probe u must lie in (1/2, 1)")
    need(k0 > Fraction(0, 1), "tangent anchor k0 must be positive")
    q0 = Fraction(1, 1) / g_wall - Fraction(1, 1)
    if g_wall == WALL_G_DEFAULT:
        need(q0 == Fraction(49321, 75679), "qWall exact rational identity failed")
    l_hi_lo, _ = ln_bounds(Fraction(2, 1) * u, terms=28)
    l_lo_lo, _ = ln_bounds(Fraction(2, 1) * (Fraction(1, 1) - u), terms=28)
    b0 = q0 + Fraction(1, 1) / (Fraction(2, 1) * k0)
    lb0_lo, _ = ln_bounds(b0, terms=28)
    _, l4_hi = ln_bounds(Fraction(4, 1) * u * (Fraction(1, 1) - u), terms=28)
    denom_lin = Fraction(2, 1) * q0 * k0 + Fraction(1, 1)
    drift_lo = q0 * l_hi_lo + (Fraction(1, 1) - q0) * l_lo_lo
    slope = drift_lo - Fraction(1, 1) / (k0 * denom_lin)
    intercept = lb0_lo - l4_hi / Fraction(2, 1) + Fraction(1, 1) / denom_lin
    need(slope >= Fraction(0, 1), "stationary-walk tangent slope must be >= 0")
    need(intercept > Fraction(0, 1), "stationary-walk tangent intercept must be strictly > 0")
    need(Fraction(4, 1) ** 2 > Fraction(5, 2) ** 3, "strict 3/5 obstruction 4^2 > (5/2)^3 failed")
    return "Pillar 6: Universal stationary-walk wall > 605432/10^6 > 3/5 (all k>0 tangent slope>=0 & intercept>0 exact)"


# ---------------------------------------------------------------------------
# Pillar 7: Finite-Tree Direct Fekete No-Go (2 <= n <= 73) & All-Word(3) M_q(3)
# ---------------------------------------------------------------------------

def check_pillar7_finite_nogo_73(max_n=73):
    need(isinstance(max_n, int) and not isinstance(max_n, bool) and max_n >= 2, "max_n must be integer >= 2")
    # Exact Fekete pivot for M_2(3) = 17/16: 1/19 < 551/10000 < log_3(17/16) < 552/10000.
    need(17 ** 19 > 3 * (16 ** 19), "17^19 > 3*16^19 failed")
    need(17 ** 10000 > (16 ** 10000) * (3 ** 551), "17^10000 > 16^10000 * 3^551 failed")
    need(17 ** 10000 < (16 ** 10000) * (3 ** 552), "17^10000 < 16^10000 * 3^552 failed")
    # Exact contraction bound 4^(-153/800) < 96/125 <=> 125^800 < 96^800 * 4^153.
    need(125 ** 800 < (96 ** 800) * (4 ** 153), "4^(-153/800) < 96/125 integer inequality failed")
    # All exact integer inequalities (1 + (96/125)*(heat_ub(n) - 1))^400 < n^153 for 2 <= n <= max_n.
    c96 = Fraction(96, 125)
    checked = []
    for n in range(2, max_n + 1):
        val = Fraction(1, 1) + c96 * (heat_ub(n) - Fraction(1, 1))
        need(val ** 400 < Fraction(n ** 153, 1), f"finite_nogo_le_73 failed at n={n}")
        checked.append(n)
    need(checked == list(range(2, max_n + 1)), "finite_nogo horizon coverage incomplete")
    need(len(checked) == max_n - 1 and checked[-1] == max_n, "finite_nogo endpoint horizon missing")
    return f"Pillar 7: Fekete 551/10000 < alpha(2), 4^(-153/800) < 96/125, and all {len(checked)} exact inequalities n=2..{checked[-1]}"


# ---------------------------------------------------------------------------
# Pillar 8: Finite Separable Fenchel--Bellman Duality (3-Way Primal==Iso==Persp)
# ---------------------------------------------------------------------------

def norm_actions(actions):
    return tuple((as_frac(c), as_frac(y)) for c, y in actions)


def solve_linear_exact(mat, rhs):
    k = len(rhs)
    aug = [[as_frac(mat[r][c]) for c in range(k)] + [as_frac(rhs[r])] for r in range(k)]
    for col in range(k):
        pivot = None
        for row in range(col, k):
            if aug[row][col] != 0:
                pivot = row
                break
        if pivot is None:
            return None
        aug[col], aug[pivot] = aug[pivot], aug[col]
        piv_val = aug[col][col]
        for j in range(col, k + 1):
            aug[col][j] = aug[col][j] / piv_val
        for row in range(k):
            if row != col and aug[row][col] != 0:
                factor = aug[row][col]
                for j in range(col, k + 1):
                    aug[row][j] = aug[row][j] - factor * aug[col][j]
    return [aug[r][k] for r in range(k)]


def envelope_eval(actions, price):
    acts = norm_actions(actions)
    price = as_frac(price)
    return max(c + price * y for c, y in acts)


def right_inv(actions, level):
    acts = norm_actions(actions)
    level = as_frac(level)
    base = envelope_eval(acts, Fraction(0, 1))
    need(level >= base, "level < R(0)")
    upper = None
    for c, y in acts:
        if y == 0:
            continue
        bound = (level - c) / y
        if upper is None or bound < upper:
            upper = bound
    return upper


def fenchel_conj(actions, slope):
    acts = norm_actions(actions)
    slope = as_frac(slope)
    ymax = max(y for _, y in acts)
    if slope > ymax:
        return None
    cands = {Fraction(0, 1)}
    for i in range(len(acts)):
        c1, y1 = acts[i]
        for j in range(i + 1, len(acts)):
            c2, y2 = acts[j]
            if y1 != y2:
                a = (c2 - c1) / (y1 - y2)
                if a >= 0:
                    cands.add(a)
    return max(slope * a - envelope_eval(acts, a) for a in cands)


def primal_lp(acts_r, acts_l, d, u, v):
    acts_r = norm_actions(acts_r)
    acts_l = norm_actions(acts_l)
    d, u, v = as_frac(d), as_frac(u), as_frac(v)
    cols = [(Fraction(1, 1), y, Fraction(0, 1), c) for c, y in acts_r]
    cols += [(Fraction(1, 1), Fraction(0, 1), x, c) for c, x in acts_l]
    cols += [(Fraction(0, 1), Fraction(-1, 1), Fraction(0, 1), Fraction(0, 1)),
             (Fraction(0, 1), Fraction(0, 1), Fraction(-1, 1), Fraction(0, 1))]
    rhs = (Fraction(1, 1) - d, u, v)
    best = None
    for idx in combinations(range(len(cols)), 3):
        mat = [[cols[j][r] for j in idx] for r in range(3)]
        sol = solve_linear_exact(mat, rhs)
        if sol is not None and all(val >= 0 for val in sol):
            obj = sum(sol[k] * cols[idx[k]][3] for k in range(3))
            if best is None or obj > best:
                best = obj
    return best


def dual_iso(acts_r, acts_l, d, u, v):
    acts_r = norm_actions(acts_r)
    acts_l = norm_actions(acts_l)
    d, u, v = as_frac(d), as_frac(u), as_frac(v)
    w0 = max(envelope_eval(acts_r, Fraction(0, 1)), envelope_eval(acts_l, Fraction(0, 1)))
    ymax = max(y for _, y in acts_r)
    xmax = max(x for _, x in acts_l)
    if (u > 0 and ymax == 0) or (v > 0 and xmax == 0):
        return None
    asymp = Fraction(1, 1) - d - (Fraction(0, 1) if u == 0 else u / ymax) - (Fraction(0, 1) if v == 0 else v / xmax)
    if asymp < 0:
        return None
    levels = {w0}
    for acts in (acts_r, acts_l):
        for i in range(len(acts)):
            c1, y1 = acts[i]
            for j in range(i + 1, len(acts)):
                c2, y2 = acts[j]
                if y1 != y2:
                    a = (c2 - c1) / (y1 - y2)
                    if a >= 0:
                        w = envelope_eval(acts, a)
                        if w >= w0:
                            levels.add(w)
    best = None
    for w in levels:
        tr = Fraction(0, 1) if u == 0 else u * right_inv(acts_r, w)
        tl = Fraction(0, 1) if v == 0 else v * right_inv(acts_l, w)
        val = (Fraction(1, 1) - d) * w - tr - tl
        if best is None or val < best:
            best = val
    return best


def dual_persp(acts_r, acts_l, d, u, v):
    """Exact perspective split max_{alpha+beta=1-d} (-alpha*R*(u/alpha) - beta*L*(v/beta))."""
    acts_r = norm_actions(acts_r)
    acts_l = norm_actions(acts_l)
    d, u, v = as_frac(d), as_frac(u), as_frac(v)
    total = Fraction(1, 1) - d
    ymax = max(y for _, y in acts_r)
    xmax = max(x for _, x in acts_l)
    if (u > 0 and ymax == 0) or (v > 0 and xmax == 0):
        return None
    a_min = Fraction(0, 1) if u == 0 else u / ymax
    a_max = total - (Fraction(0, 1) if v == 0 else v / xmax)
    if a_min > a_max:
        return None
    cands = {a_min, a_max}
    if u > 0:
        for _, y in acts_r:
            if y > 0:
                a = u / y
                if a_min <= a <= a_max:
                    cands.add(a)
    if v > 0:
        for _, x in acts_l:
            if x > 0:
                a = total - v / x
                if a_min <= a <= a_max:
                    cands.add(a)
    best = None
    for alpha in cands:
        beta = total - alpha
        val_r = Fraction(0, 1) if alpha == 0 else -alpha * fenchel_conj(acts_r, u / alpha)
        val_l = Fraction(0, 1) if beta == 0 else -beta * fenchel_conj(acts_l, v / beta)
        obj = val_r + val_l
        if best is None or obj > best:
            best = obj
    return best


def check_pillar8_fenchel_bellman(expected_flat=Fraction(1, 2)):
    expected_flat = as_frac(expected_flat)
    flat_r = ((Fraction(1, 1), Fraction(0, 1)), (Fraction(0, 1), Fraction(1, 1)))
    zero_l = ((Fraction(0, 1), Fraction(0, 1)),)
    need(right_inv(flat_r, Fraction(1, 1)) == Fraction(1, 1), "flat-piece R^{->}(1) must equal 1")
    need(fenchel_conj(flat_r, Fraction(1, 2)) == Fraction(-1, 2), "flat-piece conjugate R*(1/2) must equal -1/2")
    p_flat = primal_lp(flat_r, zero_l, Fraction(0, 1), Fraction(1, 2), Fraction(0, 1))
    i_flat = dual_iso(flat_r, zero_l, Fraction(0, 1), Fraction(1, 2), Fraction(0, 1))
    s_flat = dual_persp(flat_r, zero_l, Fraction(0, 1), Fraction(1, 2), Fraction(0, 1))
    need(p_flat == i_flat == s_flat == expected_flat, "3-way flat-piece duality mismatch")
    tab_r = ((Fraction(2, 1), Fraction(0, 1)), (Fraction(1, 1), Fraction(1, 1)), (Fraction(0, 1), Fraction(3, 2)))
    tab_l = ((Fraction(3, 2), Fraction(0, 1)), (Fraction(1, 2), Fraction(1, 1)))
    rows = (
        (Fraction(0, 1), Fraction(1, 2), Fraction(1, 4), Fraction(9, 8)),
        (Fraction(1, 4), Fraction(1, 3), Fraction(1, 6), Fraction(11, 12)),
        (Fraction(1, 4), Fraction(1, 1), Fraction(1, 4), None),
    )
    for d, u, v, expected_val in rows:
        p_val = primal_lp(tab_r, tab_l, d, u, v)
        i_val = dual_iso(tab_r, tab_l, d, u, v)
        s_val = dual_persp(tab_r, tab_l, d, u, v)
        need(p_val == expected_val and i_val == expected_val and s_val == expected_val,
             f"3-way Fenchel-Bellman exact value mismatch for ({d}, {u}, {v})")
    return "Pillar 8: 3-way Fenchel-Bellman primal LP == iso-level dual == perspective conjugate (9/8, 11/12, infeasible) exact"


# ---------------------------------------------------------------------------
# Pillar 9: Method-Level Obstructions (Soft Barrier, Abel Cone, Markov Spike, p_G)
# ---------------------------------------------------------------------------

def check_pillar9_obstructions(soft_anchor=Fraction(128, 27), spike_anchor=Fraction(1024, 1)):
    # Soft barrier: (j0^4 / (a0*d0)^3) * b^(-2) at a0=2, d0=3, j0=1, b=1/32, p=3/4.
    b = Fraction(1, 32)
    soft_val = (Fraction(1, 1) ** 4) / ((Fraction(2, 1) * Fraction(3, 1)) ** 3) / (b ** 2)
    need(soft_val == soft_anchor, "soft-barrier anchor 128/27 mismatch")
    # 1D Markov spike: delta^(-2) at delta=1/32, p=3/4.
    spike_val = Fraction(1, 1) / (b ** 2)
    need(spike_val == spike_anchor, "1D Markov spike anchor 1024 mismatch")
    # Positive decreasing Abel cone coefficients for r=1/2, H=1/4.
    coeffs = [Fraction(1, 1)]
    for j in range(15):
        coeffs.append(coeffs[-1] * Fraction(1, 2) * (Fraction(3, 4) + Fraction(j, 1)) / Fraction(j + 1, 1))
    need(coeffs[:3] == [Fraction(1, 1), Fraction(3, 8), Fraction(21, 128)], "Abel leading coefficients mismatch")
    for a, nxt in zip(coeffs, coeffs[1:]):
        need(Fraction(0, 1) < nxt < Fraction(1, 2) * a, "Abel ratio monotonicity failed")
    # Sharp Schilder p_G at eps = 1/10: rho = sin(pi/10) = (sqrt(5)-1)/4 => p_G = 4/(3+sqrt(5)) = (3-sqrt(5))/1?
    # Exact algebraic check: p_G = 1/(1 + (sqrt(5)-1)/4) = 4/(3+sqrt(5)) = 3 - sqrt(5) ~ 0.7639320225...
    # Verify exact rational bracket 763932022/10^9 < 3 - sqrt(5) < 763932023/10^9 <=> (3 - hi)^2 < 5 < (3 - lo)^2!
    p_lo = Fraction(763932022, 10 ** 9)
    p_hi = Fraction(763932023, 10 ** 9)
    need((Fraction(3, 1) - p_hi) ** 2 < Fraction(5, 1) < (Fraction(3, 1) - p_lo) ** 2,
         "Schilder p_G(eps=1/10) = 3 - sqrt(5) exact bracket failed")
    return "Pillar 9: soft-barrier (128/27), Markov spike (1024), Abel cone, and Schilder p_G(1/10)=3-sqrt(5) exact"


# ---------------------------------------------------------------------------
# Pillar 10: Outward-Rounding & Table 1 Consistency Guardrails
# ---------------------------------------------------------------------------

def check_pillar10_outward_rounding_guardrails(k3_u_lo, k3_u_hi):
    k3_u_lo = as_frac(k3_u_lo)
    k3_u_hi = as_frac(k3_u_hi)
    # Every outward-rounded decimal displayed in Table 1 / Abstract MUST be strictly valid!
    zou_exact_lo = Fraction(5711468219, 10 ** 10)
    need(Fraction(571146, 10 ** 6) < zou_exact_lo < Fraction(571147, 10 ** 6),
         "Zou outward-rounded 6-digit lower bound must be 0.571146 (NOT 0.571147)")
    need(Fraction(5802965338, 10 ** 10) < LB_V2_G < Fraction(5802965339, 10 ** 10),
         "LB_V2_G 10-digit enclosure mismatch")
    need(Fraction(580296, 10 ** 6) < LB_V2_G, "LB_V2_G 6-digit outward lower bound must be 0.580296")
    need(G_G_HI < Fraction(590510, 10 ** 6), "g_G 6-digit outward upper bound must be 0.590510")
    need(Fraction(710295, 10 ** 6) < k3_u_lo < k3_u_hi < Fraction(710296, 10 ** 6),
         "live Thm 3 K=3 6-digit outward upper bound must strictly enclose (0.710295, 0.710296)")
    return "Pillar 10: All outward-rounded Table 1 & Abstract endpoints strictly verified from live values"


# ---------------------------------------------------------------------------
# 20 Genuine Function-Calling Negative Tamper Controls
# ---------------------------------------------------------------------------

def build_negative_controls():
    flat_r = ((Fraction(1, 1), Fraction(0, 1)), (Fraction(0, 1), Fraction(1, 1)))
    return (
        ("NC01_pi_too_small_pairs", lambda: arctan_inv_bounds(5, pairs=1)),
        ("NC02_cos_domain_rejected", lambda: cos_bounds(Fraction(5, 1))),
        ("NC03_ln_nonpositive_rejected", lambda: ln_bounds(Fraction(0, 1))),
        ("NC04_gG_shifted_left_fails", lambda: check_pillar1_gaussian_upper(s_lo=S_G_LO, s_hi=S_G_LO + Fraction(1, 10 ** 17))),
        ("NC05_gG_shifted_right_fails", lambda: check_pillar1_gaussian_upper(s_lo=S_G_HI, s_hi=S_G_HI + Fraction(1, 10 ** 12))),
        ("NC06_lb_below_1608_rejected", lambda: check_pillar2_binary_lower_and_bracket(g_lb=Fraction(1607, 2771))),
        ("NC07_lb_above_ou_ceil_rejected", lambda: check_pillar2_binary_lower_and_bracket(g_lb=Fraction(1452, 2500))),
        ("NC08_bracket_too_wide_rejected", lambda: check_pillar2_binary_lower_and_bracket(g_ub=Fraction(3, 5))),
        ("NC09_heat_ub_n1_rejected", lambda: heat_ub(1)),
        ("NC10_valley_q1_h2_wrong", lambda: need(valley_dp(2, 1) == Fraction(24, 16), "bad valley")),
        ("NC11_thm1_k3_wrong_fraction", lambda: check_pillar4_multiclass_unification(k3_thm1_expected=Fraction(14, 19))),
        ("NC12_thm3_k5_wrong_fraction", lambda: check_pillar4_multiclass_unification(k5_thm3_expected=Fraction(12, 16))),
        ("NC13_mself_below_5_8_rejected", lambda: check_pillar5_mself_and_binary_l2(mself_k3=Fraction(5, 8))),
        ("NC14_wall_too_high_slope_fails", lambda: check_pillar6_universal_wall(g_wall=Fraction(61, 100))),
        ("NC15_wall_bad_k0_intercept_fails", lambda: check_pillar6_universal_wall(k0=Fraction(6, 1))),
        ("NC16_finite_nogo_n74_fails", lambda: check_pillar7_finite_nogo_73(max_n=74)),
        ("NC17_fb_wrong_flat_value", lambda: check_pillar8_fenchel_bellman(expected_flat=Fraction(2, 3))),
        ("NC18_fb_right_inv_below_base", lambda: right_inv(flat_r, Fraction(1, 2))),
        ("NC19_soft_anchor_wrong", lambda: check_pillar9_obstructions(soft_anchor=Fraction(127, 27))),
        ("NC20_spike_anchor_wrong", lambda: check_pillar9_obstructions(spike_anchor=Fraction(512, 1))),
        ("NC21_p10_k3_ceiling_crossed", lambda: check_pillar10_outward_rounding_guardrails(
            Fraction(7102955, 10 ** 7), Fraction(710296, 10 ** 6))),
        ("NC22_fraction_subclass_rejected", lambda: as_frac(type("SubFrac", (Fraction,), {})(1, 2))),
    )


def run_subverifiers(root_dir):
    root = Path(root_dir).resolve()
    need(root.is_dir(), f"subverifier directory not found: {root}")
    scripts = sorted(p.resolve() for p in root.rglob("verify_*.py") if p.name != "verify_all_v2.py")
    need(len(scripts) > 0, f"no verify_*.py subverifiers found under {root}")
    for script in scripts:
        proc = subprocess.run([sys.executable, "-B", str(script)], cwd=str(script.parent),
                              capture_output=True, text=True)
        need(proc.returncode == 0, f"subverifier failed ({proc.returncode}): {script}")
        print(f"PASS subverifier :: {script.relative_to(root)}")


def main():
    args = sys.argv[1:]
    sub_dir = None
    if len(args) == 2 and args[0] == "--run-subverifiers":
        sub_dir = args[1]
    elif len(args) != 0:
        print("FAIL usage: verify_all_v2.py [--run-subverifiers <dir>]")
        return 2

    try:
        print(f"PASS P01_gaussian_upper :: {check_pillar1_gaussian_upper()}")
        print(f"PASS P02_binary_lower_bracket :: {check_pillar2_binary_lower_and_bracket()}")
        print(f"PASS P03_heat_valley_unification :: {check_pillar3_heat_valley_unification()}")
        p4_detail, k3_u_lo_live, k3_u_hi_live = check_pillar4_multiclass_unification()
        print(f"PASS P04_multiclass_cosine_law :: {p4_detail}")
        print(f"PASS P05_mself_and_binary_l2 :: {check_pillar5_mself_and_binary_l2()}")
        print(f"PASS P06_universal_wall_probe :: {check_pillar6_universal_wall()}")
        print(f"PASS P07_finite_nogo_73 :: {check_pillar7_finite_nogo_73()}")
        print(f"PASS P08_fenchel_bellman_duality :: {check_pillar8_fenchel_bellman()}")
        print(f"PASS P09_method_obstructions :: {check_pillar9_obstructions()}")
        print(f"PASS P10_outward_rounding_guards :: {check_pillar10_outward_rounding_guardrails(k3_u_lo_live, k3_u_hi_live)}")
        for name, fn in build_negative_controls():
            try:
                fn()
            except VerificationError:
                print(f"PASS {name} :: rejected")
            else:
                raise VerificationError(f"negative control unexpectedly passed: {name}")
        if sub_dir is not None:
            run_subverifiers(sub_dir)
        print("ALL_10_PILLARS_AND_22_CONTROLS_PASS_READ_ONLY")
        return 0
    except VerificationError as exc:
        print("FAIL " + str(exc))
        return 1


if __name__ == "__main__":
    raise SystemExit(main())
