#!/usr/bin/env python3
"""Exact rational/integer verifier for PROOFS_DUALITY_AND_OBSTRUCTIONS_CLEAN.md.

Zero float constants/calls, zero ast.Assert, zero syntactic tautologies,
strictly Fraction/Fraction on every / operator, stdlib-only, strictly
read-only by default (opt-in --write-json only).
"""
from fractions import Fraction
from functools import lru_cache
from itertools import combinations
from pathlib import Path
import json
import sys


class VerificationError(Exception):
    pass


def need(condition, message):
    if not condition:
        raise VerificationError(message)


def as_frac(value):
    if isinstance(value, Fraction):
        return value
    if isinstance(value, int) and not isinstance(value, bool):
        return Fraction(value, 1)
    raise VerificationError("expected exact int or Fraction")


def coerce_actions(actions):
    need(len(actions) > 0, "action table must be nonempty")
    return tuple((as_frac(c), as_frac(y)) for c, y in actions)


# ---------------------------------------------------------------------------
# 1. Exact Combinatorics & i.i.d. Unit-Laplace / Heat Interface Helpers
# ---------------------------------------------------------------------------

def choose(n, k):
    if k < 0 or k > n:
        return 0
    val = 1
    for j in range(1, k + 1):
        val = val * (n - j + 1) // j
    return val


def central_binom_norm(m):
    return Fraction(choose(2 * m, m), 4 ** m)


def heat_upper_bound(n):
    need(n >= 2, "n must be at least 2")
    return Fraction(2 * (2 * n - 1), 3) * central_binom_norm(n - 1)


def heat_p0(n):
    need(n >= 2, "n must be at least 2")
    return Fraction(2 * n - 1, 1) * central_binom_norm(n - 1) - Fraction(3, 2)


def path_span(increments):
    """Exact max_j S_j - min_j S_j for partial sums S_1 = 0, S_{j+1} = S_j + X_j."""
    s = Fraction(0)
    lo = Fraction(0)
    hi = Fraction(0)
    for x in increments:
        s += as_frac(x)
        if s < lo:
            lo = s
        if s > hi:
            hi = s
    return hi - lo


def laplace_piecewise_tail_check(rate_num, rate_den):
    """For f(y) = exp(-lam * y) on y >= 0, exact A(0)=1/lam, J(0)=1/(2*lam)."""
    lam = Fraction(rate_num, rate_den)
    need(lam > 0, "rate must be positive")
    a0 = Fraction(1, 1) / lam
    b0 = a0
    j0 = Fraction(1, 2) / lam
    hazard_ok = Fraction(1, 1) <= a0
    return a0, b0, j0, hazard_ok


def check_heat_laplace_interface(max_n=12):
    # Central-binomial recursion: c_{m+1} = ((2m+1)/(2m+2)) * c_m.
    prev = central_binom_norm(0)
    need(prev == Fraction(1, 1), "c_0 must equal 1")
    for m in range(max_n):
        cur = central_binom_norm(m + 1)
        need(
            cur == prev * Fraction(2 * m + 1, 2 * m + 2),
            "central-binomial recursion mismatch",
        )
        prev = cur
    # Pin exact P_0 and heat upper-bound anchor values & exact identity ub(n) = (2/3)(P_0(n) + 3/2).
    need(heat_p0(2) == Fraction(0, 1), "P_0(2) must equal 0")
    need(heat_p0(3) == Fraction(3, 8), "P_0(3) must equal 3/8")
    need(heat_p0(4) == Fraction(11, 16), "P_0(4) must equal 11/16")
    need(heat_upper_bound(2) == Fraction(1, 1), "heat upper bound at n=2 must equal 1")
    need(heat_upper_bound(3) == Fraction(5, 4), "heat upper bound at n=3 must equal 5/4")
    need(heat_upper_bound(4) == Fraction(35, 24), "heat upper bound at n=4 must equal 35/24")
    # Exact P_0 >= 0 and M_1(n) <= (2/3)(2n-1)c_{n-1} < sqrt(n) for n=2..max_n.
    for n in range(2, max_n + 1):
        p0 = heat_p0(n)
        ub = heat_upper_bound(n)
        need(p0 >= 0, "P_0 must be nonnegative")
        need(ub == Fraction(2, 3) * (p0 + Fraction(3, 2)), "heat ub(n) == (2/3)(P_0(n)+3/2) mismatch")
        need(ub * ub < Fraction(n, 1), "heat upper bound must satisfy ub^2 < n")
        need(
            central_binom_norm(n - 1) ** 2 * Fraction(3 * (n - 1) + 1, 1) <= Fraction(1, 1),
            "central-binomial square bound failed",
        )
    # Unit Laplace hazard bound (lam = 1) implies J(0) = (1/2) A(0) B(0) = 1/2.
    a0, b0, j0, haz = laplace_piecewise_tail_check(1, 1)
    need(haz and j0 == Fraction(1, 2) * a0 * b0, "unit Laplace hazard/J identity failed")
    # Span orientation on a centered sample trajectory.
    span = path_span((Fraction(2), Fraction(-5), Fraction(3)))
    need(span == Fraction(5), "exact path span mismatch")
    return "central recursion, P_0(2)=0, ub^2 < n (n=2..12), Laplace tail hazard, and path span exact"


# ---------------------------------------------------------------------------
# 2. Finite Separable Fenchel--Bellman Duality, Primal LP & Vertex Purification
# ---------------------------------------------------------------------------

def envelope_eval(actions, price):
    """Evaluate R(A) = max_{(c, y) in actions} (c + A * y) for scalar A >= 0."""
    acts = coerce_actions(actions)
    p = as_frac(price)
    need(p >= 0, "dual price must be nonnegative")
    return max(c + p * y for c, y in acts)


def right_generalized_inverse(actions, level):
    """Exact R^{->}(W) = sup { A >= 0 : R(A) <= W } (None denotes +infinity)."""
    acts = coerce_actions(actions)
    w = as_frac(level)
    base = envelope_eval(acts, Fraction(0))
    need(w >= base, "level W must be >= R(0)")
    upper = None
    for c, y in acts:
        if y == 0:
            need(c <= w, "infeasible level below constant action")
            continue
        bound = (w - c) / y
        if upper is None or bound < upper:
            upper = bound
    return upper


def fenchel_conjugate(actions, slope):
    """Exact R^*(s) = sup_{A >= 0} { s*A - R(A) } (None denotes +infinity)."""
    acts = coerce_actions(actions)
    s = as_frac(slope)
    need(s >= 0, "slope must be nonnegative")
    ymax = max(y for _, y in acts)
    if s > ymax:
        return None
    candidates = {Fraction(0)}
    for i in range(len(acts)):
        c1, y1 = acts[i]
        for j in range(i + 1, len(acts)):
            c2, y2 = acts[j]
            if y1 != y2:
                a_int = (c2 - c1) / (y1 - y2)
                if a_int >= 0:
                    candidates.add(a_int)
    return max(s * a - envelope_eval(acts, a) for a in candidates)


def solve_linear_exact(mat, rhs):
    """Exact Fraction Gaussian elimination for small k x k linear systems (k <= 3)."""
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


def primal_lp_exact_value(actions_r, actions_l, d, u, v):
    """Independent exact BFS vertex solver for the primal LP V(d, u, v) in Eq. (9).

    Variables: mu_R(b) >= 0, mu_L(a) >= 0, s_R >= 0, s_L >= 0 subject to:
      sum mu_R + sum mu_L = 1 - d
      sum y(b) mu_R - s_R = u
      sum x(a) mu_L - s_L = v
    Enumerates all 3-variable basic feasible solutions (exact Fraction).
    """
    acts_r = coerce_actions(actions_r)
    acts_l = coerce_actions(actions_l)
    d = as_frac(d)
    u = as_frac(u)
    v = as_frac(v)
    need(Fraction(0) <= d <= Fraction(1), "d must lie in [0, 1]")
    need(u >= 0 and v >= 0, "u, v must be nonnegative")
    # Build columns (a0, a1, a2, cost) for the 3 equality constraints.
    cols = []
    for c, y in acts_r:
        cols.append((Fraction(1), y, Fraction(0), c))
    for c, x in acts_l:
        cols.append((Fraction(1), Fraction(0), x, c))
    # Surplus variables s_R, s_L with zero cost.
    cols.append((Fraction(0), Fraction(-1), Fraction(0), Fraction(0)))
    cols.append((Fraction(0), Fraction(0), Fraction(-1), Fraction(0)))
    rhs = (Fraction(1) - d, u, v)
    best = None
    for idx_triple in combinations(range(len(cols)), 3):
        mat = [
            [cols[j][0] for j in idx_triple],
            [cols[j][1] for j in idx_triple],
            [cols[j][2] for j in idx_triple],
        ]
        sol = solve_linear_exact(mat, rhs)
        if sol is None:
            continue
        if all(val >= 0 for val in sol):
            obj = sum(sol[k] * cols[idx_triple[k]][3] for k in range(3))
            if best is None or obj > best:
                best = obj
    return best


def dual_iso_level_value(actions_r, actions_l, d, u, v):
    """Exact inf_{W >= W_0} { (1-d)W - u R^{->}(W) - v L^{->}(W) }."""
    acts_r = coerce_actions(actions_r)
    acts_l = coerce_actions(actions_l)
    d = as_frac(d)
    u = as_frac(u)
    v = as_frac(v)
    need(Fraction(0) <= d <= Fraction(1), "d must lie in [0, 1]")
    need(u >= 0 and v >= 0, "u, v must be nonnegative")
    w0 = max(envelope_eval(acts_r, Fraction(0)), envelope_eval(acts_l, Fraction(0)))
    ymax = max(y for _, y in acts_r)
    xmax = max(x for _, x in acts_l)
    if u > 0 and ymax == 0:
        return None
    if v > 0 and xmax == 0:
        return None
    levels = {w0}
    for acts in (acts_r, acts_l):
        for i in range(len(acts)):
            c1, y1 = acts[i]
            for j in range(i + 1, len(acts)):
                c2, y2 = acts[j]
                if y1 != y2:
                    a_int = (c2 - c1) / (y1 - y2)
                    if a_int >= 0:
                        w_val = envelope_eval(acts, a_int)
                        if w_val >= w0:
                            levels.add(w_val)
    asymp = Fraction(1) - d
    if u > 0:
        asymp -= u / ymax
    if v > 0:
        asymp -= v / xmax
    if asymp < 0:
        return None
    best = None
    for w in levels:
        r_inv = right_generalized_inverse(acts_r, w)
        l_inv = right_generalized_inverse(acts_l, w)
        term_r = Fraction(0) if u == 0 else u * r_inv
        term_l = Fraction(0) if v == 0 else v * l_inv
        val = (Fraction(1) - d) * w - term_r - term_l
        if best is None or val < best:
            best = val
    return best


def dual_perspective_value(actions_r, actions_l, d, u, v):
    """Exact sup_{p_+ + p_- = 1-d} { -p_+ R^*(u/p_+) - p_- L^*(v/p_-) } on finite action tables."""
    acts_r = coerce_actions(actions_r)
    acts_l = coerce_actions(actions_l)
    d = as_frac(d)
    u = as_frac(u)
    v = as_frac(v)
    ymax = max(y for _, y in acts_r)
    xmax = max(x for _, x in acts_l)
    p_plus_min = Fraction(0) if u == 0 else (None if ymax == 0 else u / ymax)
    p_minus_min = Fraction(0) if v == 0 else (None if xmax == 0 else v / xmax)
    if p_plus_min is None or p_minus_min is None:
        return None
    if p_plus_min + p_minus_min > Fraction(1) - d:
        return None
    p_plus_max = (Fraction(1) - d) - p_minus_min
    cands = {p_plus_min, p_plus_max}
    for acts, charge, is_right in ((acts_r, u, True), (acts_l, v, False)):
        if charge == 0:
            continue
        for _, slope in acts:
            if slope > 0:
                p_kink = charge / slope
                p_plus = p_kink if is_right else (Fraction(1) - d) - p_kink
                if p_plus_min <= p_plus <= p_plus_max:
                    cands.add(p_plus)
    best = None
    for p_plus in cands:
        p_minus = (Fraction(1) - d) - p_plus
        if p_plus == 0:
            if u > 0:
                continue
            val_r = Fraction(0)
        else:
            rs = fenchel_conjugate(acts_r, u / p_plus)
            if rs is None:
                continue
            val_r = -p_plus * rs
        if p_minus == 0:
            if v > 0:
                continue
            val_l = Fraction(0)
        else:
            ls = fenchel_conjugate(acts_l, v / p_minus)
            if ls is None:
                continue
            val_l = -p_minus * ls
        total = val_r + val_l
        if best is None or total > best:
            best = total
    return best


def check_fenchel_bellman_duality(expected_flat_value=Fraction(1, 2)):
    # Case A: Flat-piece envelope R(A) = max(1, A) vs L(B) = 0, d=0, u=1/2, v=0.
    actions_r = ((Fraction(1), Fraction(0)), (Fraction(0), Fraction(1)))
    actions_l = ((Fraction(0), Fraction(0)),)
    need(right_generalized_inverse(actions_r, Fraction(1)) == Fraction(1),
         "flat-piece right-continuous inverse must equal 1")
    v_prim = primal_lp_exact_value(actions_r, actions_l, Fraction(0), Fraction(1, 2), Fraction(0))
    v_iso = dual_iso_level_value(actions_r, actions_l, Fraction(0), Fraction(1, 2), Fraction(0))
    v_persp = dual_perspective_value(actions_r, actions_l, Fraction(0), Fraction(1, 2), Fraction(0))
    need(v_prim == expected_flat_value and v_iso == expected_flat_value and v_persp == expected_flat_value,
         "flat-piece primal-dual zero-gap mismatch")

    # Case B: Degenerate constant envelope R(A) = 1 (y_max = 0): u > 0 must be infeasible (None).
    deg_r = ((Fraction(1), Fraction(0)),)
    need(right_generalized_inverse(deg_r, Fraction(1)) is None,
         "constant envelope inverse must be +infinity (None)")
    need(primal_lp_exact_value(deg_r, actions_l, Fraction(0), Fraction(1, 2), Fraction(0)) is None,
         "primal LP infeasible u > 0 must yield None")
    need(dual_iso_level_value(deg_r, actions_l, Fraction(0), Fraction(1, 2), Fraction(0)) is None,
         "infeasible u > 0 on constant envelope must yield None (-infinity)")
    need(primal_lp_exact_value(deg_r, actions_l, Fraction(0), Fraction(0), Fraction(0)) == Fraction(1),
         "primal u=0 on constant envelope must equal 1")
    need(dual_iso_level_value(deg_r, actions_l, Fraction(0), Fraction(0), Fraction(0)) == Fraction(1),
         "dual u=0 on constant envelope must equal 1")

    # Case C: Non-trivial two-sided asymmetric tables with exact 3-way primal == iso == persp match.
    tab_r = ((Fraction(2), Fraction(0)), (Fraction(1), Fraction(1)), (Fraction(0), Fraction(3, 2)))
    tab_l = ((Fraction(3, 2), Fraction(0)), (Fraction(1, 2), Fraction(1)))
    for d, u, v in (
        (Fraction(0), Fraction(1, 2), Fraction(1, 4)),
        (Fraction(1, 4), Fraction(1, 3), Fraction(1, 6)),
        (Fraction(1, 2), Fraction(1, 4), Fraction(1, 4)),
        (Fraction(1, 4), Fraction(1, 1), Fraction(1, 4)),  # infeasible case
        (Fraction(1), Fraction(0), Fraction(0)),            # d = 1 corner case
    ):
        v_pr = primal_lp_exact_value(tab_r, tab_l, d, u, v)
        vi = dual_iso_level_value(tab_r, tab_l, d, u, v)
        vp = dual_perspective_value(tab_r, tab_l, d, u, v)
        need(v_pr == vi == vp, "exact 3-way primal == iso == perspective duality mismatch")

    # Case D: Separate-convexity vertex purification for q in {1, 2}.
    for q in (1, 2):
        d, p_plus, p_minus = Fraction(1, 5), Fraction(2, 5), Fraction(2, 5)
        w_r = (Fraction(1, 3), Fraction(1, 2), Fraction(1, 6))
        w_l = (Fraction(1, 4), Fraction(3, 4))
        ey = sum(w * y for w, (_, y) in zip(w_r, tab_r))
        ex = sum(w * x for w, (_, x) in zip(w_l, tab_l))
        ec_r = sum(w * c for w, (c, _) in zip(w_r, tab_r))
        ec_l = sum(w * c for w, (c, _) in zip(w_l, tab_l))
        mixed_val = ((d + p_plus * ey) * (d + p_minus * ex)) ** q + p_plus * ec_r + p_minus * ec_l
        best_vertex = max(
            ((d + p_plus * y) * (d + p_minus * x)) ** q + p_plus * c_r + p_minus * c_l
            for c_r, y in tab_r
            for c_l, x in tab_l
        )
        need(mixed_val <= best_vertex, "mixed strategy beat deterministic vertex")

    return "3-way primal LP == iso-level == perspective dual, flat-piece R^{->}, infeasibility, and vertex purification"


# ---------------------------------------------------------------------------
# 3. Structural Word(3) Lyapunov Proof of M_q(3) = 1 + 4^{-q} & Fekete Pivots
# ---------------------------------------------------------------------------

def surv_word3(node, allowed):
    tag = node[0]
    if tag == "stop":
        return Fraction(1)
    if tag == "mix":
        _, p, left, right = node
        p = as_frac(p)
        return (Fraction(1) - p) * surv_word3(left, allowed) + p * surv_word3(right, allowed)
    if tag == "emit":
        _, letter, tail = node
        if letter in allowed:
            return surv_word3(tail, allowed)
        return Fraction(0)
    raise VerificationError("unknown Word(3) constructor")


def word3_eval(node, q):
    """Exact recursive evaluator of (Z_q(w), d(w), u(w), v(w), r(w)) on Word(3) for integer q >= 1."""
    need(isinstance(q, int) and not isinstance(q, bool) and q >= 1, "integer q >= 1 required")
    tag = node[0]
    if tag == "stop":
        return Fraction(0), Fraction(1), Fraction(0), Fraction(0), Fraction(0)
    if tag == "mix":
        _, p, left, right = node
        p = as_frac(p)
        need(Fraction(0) <= p <= Fraction(1), "mix weight out of [0, 1]")
        zl, dl, ul, vl, rl = word3_eval(left, q)
        zr, dr, ur, vr, rr = word3_eval(right, q)
        om = Fraction(1) - p
        return (
            om * zl + p * zr,
            om * dl + p * dr,
            om * ul + p * ur,
            om * vl + p * vr,
            om * rl + p * rr,
        )
    if tag == "emit":
        _, letter, tail = node
        need(letter in (0, 1, 2), "Word(3) letter must be in {0, 1, 2}")
        zt, dt, ut, vt, rt = word3_eval(tail, q)
        if letter == 0:
            up_prob = surv_word3(tail, {1, 2})
            down_prob = dt
            z = (up_prob * down_prob) ** q + zt
            return z, Fraction(0), Fraction(0), dt + vt, ut + rt
        if letter == 2:
            up_prob = dt
            down_prob = surv_word3(tail, {0, 1})
            z = (up_prob * down_prob) ** q + zt
            return z, Fraction(0), dt + ut, Fraction(0), vt + rt
        up_prob = dt + ut
        down_prob = dt + vt
        z = (up_prob * down_prob) ** q + zt
        return z, Fraction(0), Fraction(0), Fraction(0), Fraction(1)
    raise VerificationError("unknown Word(3) constructor: " + str(tag))


def check_word3_lyapunov(q_list=(1, 2, 3), expected_m1=Fraction(5, 4), expected_m2=Fraction(17, 16)):
    stop = ("stop",)
    w_opt = ("emit", 1, ("mix", Fraction(1, 2), ("emit", 0, stop), ("emit", 2, stop)))
    w_repeat1 = ("emit", 1, ("mix", Fraction(1, 3), ("emit", 1, w_opt), ("emit", 0, stop)))
    w_return1 = ("emit", 1, ("mix", Fraction(1, 2), ("emit", 0, ("emit", 1, stop)), ("emit", 2, ("emit", 1, stop))))
    w_boundary0 = ("emit", 0, ("mix", Fraction(1, 2), w_opt, ("emit", 2, stop)))
    w_boundary2 = ("emit", 2, ("mix", Fraction(2, 5), ("emit", 0, w_opt), stop))
    w_2letter = ("emit", 0, ("mix", Fraction(1, 2), ("emit", 2, stop), stop))
    trees = (stop, w_opt, w_repeat1, w_return1, w_boundary0, w_boundary2, w_2letter)

    for q in q_list:
        cap = Fraction(1) + Fraction(1, 4 ** q)
        for tree in trees:
            z, d, u, v, r = word3_eval(tree, q)
            need(d + u + v + r == Fraction(1), "Word(3) probabilities must sum to 1")
            need(d >= 0 and u >= 0 and v >= 0 and r >= 0, "Word(3) probabilities must be >= 0")
            phi = u + v + cap * r
            need(z <= phi, "structural Lyapunov inequality Z_q(w) <= Phi_q(w) violated")
            need(phi <= cap, "Phi_q(w) exceeded 1 + 4^{-q}")
        z_opt, _, _, _, _ = word3_eval(w_opt, q)
        need(z_opt == cap, "optimal Word(3) witness must equal 1 + 4^{-q}")

    need(word3_eval(w_opt, 1)[0] == expected_m1, "M_1(3) mismatch")
    need(word3_eval(w_opt, 2)[0] == expected_m2, "M_2(3) mismatch")
    # Exact boundary survival-set oracles (middle-letter suffix tests {1,2} and {0,1}):
    w_b0_mid = ("emit", 0, ("mix", Fraction(1, 2), stop, ("emit", 1, stop)))
    w_b2_mid = ("emit", 2, ("mix", Fraction(1, 2), stop, ("emit", 1, stop)))
    need(word3_eval(w_b0_mid, 2)[0] == Fraction(3, 4), "boundary-0 middle-suffix oracle must equal 3/4")
    need(word3_eval(w_b2_mid, 2)[0] == Fraction(3, 4), "boundary-2 middle-suffix oracle must equal 3/4")
    # Root survival product of w_opt is exact 1/4, whence (M_q(3)-1) = (1/4)^q for all real q >= 1.
    opt_tail = w_opt[2]
    opt_root_prod = surv_word3(opt_tail, {2}) * surv_word3(opt_tail, {0})
    need(opt_root_prod == Fraction(1, 4), "w_opt root survival product must equal 1/4")
    for q in (1, 2, 3):
        for di in range(0, 9):
            for ri in range(0, 9 - di):
                d = Fraction(di, 8)
                r = Fraction(ri, 8)
                x = (Fraction(1) + d - r) / Fraction(2, 1)
                rhs = d + Fraction(1, 4 ** q) * (Fraction(1) - d - r)
                need(x ** (2 * q) <= rhs, "3-weight Jensen inequality violated")
    return "Word(3) structural Lyapunov Z_q <= Phi_q <= 1+4^{-q} (repeats, returns, boundary starts)"


def check_fekete_pivots(exp_low=551, exp_high=552):
    need(exp_high == exp_low + 1, "tight Fekete bracket requires exp_high == exp_low + 1")
    need(17 ** 19 > 3 * (16 ** 19), "17^19 > 3*16^19 failed")
    need(17 ** 10000 > (16 ** 10000) * (3 ** exp_low), "17^10000 lower pivot failed")
    need(17 ** 10000 < (16 ** 10000) * (3 ** exp_high), "17^10000 upper pivot failed")
    need(Fraction(exp_low, 10000) > Fraction(1, 19), "lower pivot must strictly exceed 1/19")
    return f"exact Fekete pivots: 1/19 < {exp_low}/10000 < log_3(17/16) < {exp_high}/10000"


# ---------------------------------------------------------------------------
# 4. Exact Finite VALLEY Table (H = 1..6; q = 1 and q = 2)
# ---------------------------------------------------------------------------

def valley_value(height, q):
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
        cl = child(profile, idx, -1)
        cr = child(profile, idx, 1)
        return (fl * fr) ** q + (rec(*cl) + rec(*cr)) * half

    return rec(initial, height)


def valley_q1_closed_form(height):
    return Fraction(1, 2) + Fraction(2 * height + 1, 2) * central_binom_norm(height)


def check_valley_tables(expected_q1=None, expected_q2=None):
    if expected_q1 is None:
        expected_q1 = {
            1: Fraction(5, 4),
            2: Fraction(23, 16),
            3: Fraction(51, 32),
            4: Fraction(443, 256),
            5: Fraction(949, 512),
            6: Fraction(4027, 2048),
        }
    if expected_q2 is None:
        expected_q2 = {
            1: Fraction(17, 16),
            2: Fraction(281, 256),
            3: Fraction(2299, 2048),
            4: Fraction(74841, 65536),
            5: Fraction(9713735, 8388608),
            6: Fraction(314493261, 268435456),
        }
    for h, val in expected_q1.items():
        got = valley_value(h, 1)
        need(got == val, "VALLEY q=1 table mismatch")
        need(got == valley_q1_closed_form(h), "VALLEY q=1 closed-form mismatch")
    for h, val in expected_q2.items():
        need(valley_value(h, 2) == val, "VALLEY q=2 table mismatch")
    return "VALLEY q=1 matches closed form & q=2 exact finite table H=1..6 (no all-H collapse claimed)"


# ---------------------------------------------------------------------------
# 5. Three Exact Method-Level Obstructions (Pinned Exact Rational Anchors)
# ---------------------------------------------------------------------------

def soft_barrier_ratio_pow(b, a0, d0, j0, p_num, p_den):
    """Exact (J(b)/(A(b)B(b))^p)^p_den = j0^p_den / (a0*d0)^p_num * b^(p_den - 2*p_num)."""
    b = as_frac(b)
    a0 = as_frac(a0)
    d0 = as_frac(d0)
    j0 = as_frac(j0)
    need(b > 0 and a0 > 0 and d0 > 0 and j0 > 0, "positive parameters required")
    need(p_den > 0, "denominator must be positive")
    exp_num = p_den - 2 * p_num
    base = (j0 ** p_den) / ((a0 * d0) ** p_num)
    if exp_num >= 0:
        return base * (b ** exp_num)
    return base / (b ** (-exp_num))


def check_soft_barrier_obstruction(p_num=3, p_den=4):
    a0, d0, j0 = Fraction(2), Fraction(3), Fraction(1)
    r_coarse = soft_barrier_ratio_pow(Fraction(1, 2), a0, d0, j0, p_num, p_den)
    r_fine = soft_barrier_ratio_pow(Fraction(1, 32), a0, d0, j0, p_num, p_den)
    need(r_fine > r_coarse, "soft-barrier dilution failed to diverge for p > 1/2")
    # Pin exact anchor at p = 3/4, b = 1/32, a0=2, d0=3, j0=1: 1^4 / 6^3 * 32^2 = 1024/216 = 128/27.
    if p_num == 3 and p_den == 4:
        need(r_fine == Fraction(128, 27), "soft-barrier exact fourth-power anchor 128/27 mismatch")
    r_half_1 = soft_barrier_ratio_pow(Fraction(1, 2), a0, d0, j0, 1, 2)
    r_half_2 = soft_barrier_ratio_pow(Fraction(1, 32), a0, d0, j0, 1, 2)
    need(r_half_1 == r_half_2 == Fraction(1, 6), "p=1/2 soft-barrier ratio must equal 1/6")
    return "soft-barrier amplitude dilution: anchor 128/27 at p=3/4, scale-invariant 1/6 at p=1/2"


def abel_coefficients(radius, hurst, count):
    radius = as_frac(radius)
    hurst = as_frac(hurst)
    need(Fraction(0) < radius < Fraction(1), "radius must lie in (0, 1)")
    need(Fraction(0) < hurst < Fraction(1, 2), "Hurst exponent must lie in (0, 1/2)")
    shape = Fraction(1) - hurst
    coeffs = [Fraction(1)]
    for j in range(count - 1):
        coeffs.append(coeffs[-1] * radius * (shape + Fraction(j, 1)) / Fraction(j + 1, 1))
    return coeffs


def check_abel_cone(radius=Fraction(1, 2), hurst=Fraction(1, 4), count=24):
    coeffs = abel_coefficients(radius, hurst, count)
    if radius == Fraction(1, 2) and hurst == Fraction(1, 4):
        need(coeffs[:3] == [Fraction(1), Fraction(3, 8), Fraction(21, 128)],
             "Abel prefix-cone exact leading anchors mismatch")
    for prev, cur in zip(coeffs, coeffs[1:]):
        need(cur > 0, "Abel coefficient must be strictly positive")
        need(cur < prev, "Abel coefficients must be strictly decreasing")
        need(cur < radius * prev, "Abel ratio must be strictly less than r")
    return "Abel prefix-cone coefficients strictly positive, decreasing, leading (1, 3/8, 21/128)"


def markov_spike_ratio_pow(delta, p_num, p_den):
    """For f_L=f_R=1_{[t, t+delta]}, A=B=J=delta, so (J/(AB)^p)^p_den = delta^(p_den - 2*p_num)."""
    delta = as_frac(delta)
    need(Fraction(0) < delta <= Fraction(1), "spike width must lie in (0, 1]")
    exp_num = p_den - 2 * p_num
    if exp_num >= 0:
        return delta ** exp_num
    return Fraction(1, 1) / (delta ** (-exp_num))


def check_markov_parseval_obstruction(p_num=3, p_den=4):
    s_wide = markov_spike_ratio_pow(Fraction(1, 2), p_num, p_den)
    s_narrow = markov_spike_ratio_pow(Fraction(1, 32), p_num, p_den)
    need(s_narrow > s_wide, "1D Markov spike ratio failed to diverge for p > 1/2")
    if p_num == 3 and p_den == 4:
        need(s_narrow == Fraction(1024, 1), "1D Markov spike fourth-power anchor 1024 mismatch")
    need(markov_spike_ratio_pow(Fraction(1, 32), 1, 2) == Fraction(1, 1),
         "spike ratio at p=1/2 must equal 1")
    a0, b0, j0, haz = laplace_piecewise_tail_check(4, 1)
    need(not haz, "lam=4 exponential must violate Laplace hazard bound f(0) <= A(0)")
    need(j0 == Fraction(1, 8) and j0 > Fraction(1, 2) * a0 * b0,
         "lam=4 exponential must yield J=1/8 > (1/2)AB=1/32")
    return "1D Markov/Parseval spike anchor 1024 at p=3/4 & high-rate exponential obstruction"


# ---------------------------------------------------------------------------
# 6. 19 Substantive Function-Calling Negative Tamper Controls (Zero Theater)
# ---------------------------------------------------------------------------

def build_negative_controls():
    bad_q1 = {
        1: Fraction(5, 4), 2: Fraction(24, 16), 3: Fraction(51, 32),
        4: Fraction(443, 256), 5: Fraction(949, 512), 6: Fraction(4027, 2048),
    }
    bad_q2 = {
        1: Fraction(17, 16), 2: Fraction(282, 256), 3: Fraction(2299, 2048),
        4: Fraction(74841, 65536), 5: Fraction(9713735, 8388608), 6: Fraction(314493261, 268435456),
    }
    actions_flat = ((Fraction(1), Fraction(0)), (Fraction(0), Fraction(1)))
    deg_r = ((Fraction(1), Fraction(0)),)
    zero_l = ((Fraction(0), Fraction(0)),)
    w_opt = ("emit", 1, ("mix", Fraction(1, 2), ("emit", 0, ("stop",)), ("emit", 2, ("stop",))))

    return (
        ("T01_heat_c_recursion_mutated", lambda: need(central_binom_norm(3) == central_binom_norm(2) * Fraction(5, 7), "bad c_3")),
        ("T02_heat_ub_n1_rejected", lambda: heat_upper_bound(1)),
        ("T03_path_span_sign_mutated", lambda: need(path_span((Fraction(2), Fraction(-5), Fraction(3))) == Fraction(-5), "bad span")),
        ("T04_laplace_hazard_lam4_fails", lambda: need(laplace_piecewise_tail_check(4, 1)[3], "lam=4 hazard must fail")),
        ("T05_flat_piece_wrong_value", lambda: check_fenchel_bellman_duality(expected_flat_value=Fraction(2, 3))),
        ("T06_right_inv_flat_left_endpoint", lambda: need(right_generalized_inverse(actions_flat, Fraction(1)) == Fraction(0), "wrong left endpoint")),
        ("T07_right_inv_below_base_rejected", lambda: right_generalized_inverse(actions_flat, Fraction(1, 2))),
        ("T08_constant_env_infeasible_rejected", lambda: need(dual_iso_level_value(deg_r, zero_l, Fraction(0), Fraction(1, 2), Fraction(0)) == Fraction(1), "infeasible accepted")),
        ("T09_fenchel_slope_above_ymax", lambda: need(fenchel_conjugate(actions_flat, Fraction(2)) is not None, "slope>ymax must be +inf")),
        ("T10_word3_wrong_m1", lambda: check_word3_lyapunov(expected_m1=Fraction(4, 3))),
        ("T11_word3_wrong_m2", lambda: check_word3_lyapunov(expected_m2=Fraction(16, 15))),
        ("T12_word3_bad_letter_rejected", lambda: word3_eval(("emit", 3, ("stop",)), 1)),
        ("T13_word3_opt_not_exceeded", lambda: need(word3_eval(w_opt, 2)[0] > Fraction(17, 16), "exceeded M_2(3)")),
        ("T14_fekete_exp_low_552_rejected", lambda: check_fekete_pivots(exp_low=552, exp_high=553)),
        ("T15_valley_q1_mutated", lambda: check_valley_tables(expected_q1=bad_q1)),
        ("T16_valley_q2_mutated", lambda: check_valley_tables(expected_q2=bad_q2)),
        ("T17_soft_barrier_p_half_rejected_as_divergent", lambda: check_soft_barrier_obstruction(p_num=1, p_den=2)),
        ("T18_abel_radius_ge1_rejected", lambda: check_abel_cone(radius=Fraction(1, 1))),
        ("T19_markov_spike_p_half_not_divergent", lambda: check_markov_parseval_obstruction(p_num=1, p_den=2)),
    )


def run(write_json=False):
    checks = (
        ("heat_laplace_interface", check_heat_laplace_interface),
        ("fenchel_bellman_duality", check_fenchel_bellman_duality),
        ("word3_lyapunov_exact", check_word3_lyapunov),
        ("fekete_pivots", check_fekete_pivots),
        ("valley_tables_h1_to_6", check_valley_tables),
        ("soft_barrier_obstruction", check_soft_barrier_obstruction),
        ("abel_prefix_cone", check_abel_cone),
        ("markov_parseval_obstruction", check_markov_parseval_obstruction),
    )
    details = []
    for name, fn in checks:
        msg = fn()
        details.append({"name": name, "status": "PASS", "detail": msg})
        print("PASS " + name + " :: " + msg)

    controls = build_negative_controls()
    for name, fn in controls:
        try:
            fn()
        except VerificationError:
            details.append({"name": name, "status": "PASS_REJECTED"})
            print("PASS " + name + " :: rejected")
        else:
            raise VerificationError("negative control unexpectedly succeeded: " + name)

    result = {
        "job": "W19_DUALITY_CLEAN_V2",
        "verifier": "pure stdlib Fraction/integer; 0 float; 0 assert; 0 tautologies; read-only default",
        "positive_checks": len(checks),
        "negative_controls": len(controls),
        "tamper_gate": "PASS",
        "valley_q1": {str(h): str(valley_value(h, 1)) for h in range(1, 7)},
        "valley_q2": {str(h): str(valley_value(h, 2)) for h in range(1, 7)},
        "details": details,
    }
    if write_json:
        target = Path(__file__).with_name("RESULT.json")
        target.write_text(json.dumps(result, sort_keys=True, indent=2) + "\n", encoding="utf-8")
        print("RESULT_JSON_WRITTEN")
    else:
        print("READ_ONLY_DEFAULT_PASS")
    return 0


def main():
    args = sys.argv[1:]
    if len(args) > 1 or (args and args[0] != "--write-json"):
        print("FAIL unknown arguments")
        return 2
    try:
        return run(write_json=bool(args))
    except VerificationError as exc:
        print("FAIL " + str(exc))
        return 1


if __name__ == "__main__":
    raise SystemExit(main())
