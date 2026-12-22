#!/usr/bin/env python3
"""Exact finite companions for v58 Theorem A (F_3 >= 0.649127) and Theorem B (g_slice >= 16/25, width 1/350).
Built directly on frozen v52's real verifier with independent review §§5-7 upgrades (predictable isometry, dynamic claims,
tilt-free 16/25 exact algebra, Occam pruning of non-theorem excursion/lattice counts, real semantic mutations).
Zero float, zero assert, zero ast.Div (/)."""
import ast, copy, hashlib, itertools, json, sys
from fractions import Fraction as Q
from pathlib import Path

HERE = Path(__file__).resolve().parent
F_PATH = HERE.parent.joinpath("upstream_proofs", "v4_f5_PROOFS.md")
U_PATH = HERE.parent.joinpath("upstream_proofs", "u23_k3_lb_PROOFS.md")
EXPECTED_SHAS = [
    "60a6305c089e8f7be24f830beb6b746119ff82d062f57d37e74b9d195e77b5bf",
    "0503c6c880440a28c80a5d4d54523ce71935c2da0515259bf640083be42c6c0d",
]

def need(b, msg):
    if not b:
        raise ValueError(msg)

def qdiv(a, b):
    a = Q(a)
    b = Q(b)
    need(b != 0, "zero denominator")
    return Q(a.numerator * b.denominator, a.denominator * b.numerator)

def rat(x):
    return str(Q(x))

def sha_file(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()

def endpoint(drop_factor_2=False, shift_k=Q(0)):
    rows = [
        (218162683573, 1078979219346, 33636807474),
        (222998487403, 1080131644240, 34582260713),
    ]
    xy = [(Q(w, R + S), Q(S, R + S)) for w, R, S in rows]
    results = []
    for K_base in (Q(16, 41), Q(50000, 124747)):
        K = K_base + shift_k
        a = Q(3, 2) - Q(9, 16) * K
        r = Q(1, 2) - Q(1, 4) * K
        e = Q(1) + r
        v = qdiv(a - Q(1), e)
        x, y = xy[0]
        X, Y = xy[1]
        need(x <= v <= X, "chord extrapolation")
        s = y + qdiv((Y - y) * (v - x), X - x)
        t = qdiv(a, e) - (s if drop_factor_2 else Q(2) * s)
        g = qdiv(Q(1) + t, Q(2) + t)
        lift = qdiv(Q(2) * a + r, Q(3) * a + Q(2) * r)
        floor10 = (g.numerator * (10 ** 10)) // g.denominator
        results.append([rat(i) for i in (K, a, r, v, s, g, lift)] + [floor10])
    need(Q(results[0][6]) == Q(81, 127) < Q(results[1][6]), "theta=3/4 baseline recovery")
    need([row[7] for row in results] == [6492479112, 6491272228], "power floors")
    lo = Q(min(row[7] for row in results), 10 ** 10)
    need(lo == Q(1622818057, 2500000000) > Q(649127, 1000000), "power")
    return results

def F_quad(theta, u):
    return (Q(2) + Q(2) * theta) * u - Q(2) * u * u - theta + Q(1, 2)

def tilt_theorem_b(const_F=False, bad_det_shift=Q(0), bad_denom_shift=Q(0)):
    sample_thetas = [Q(3, 4), Q(4, 5), Q(5, 6), Q(9, 10), Q(19, 20), Q(99, 100)]
    prev_rho = None
    rows = []
    for th in sample_thetas:
        need(Q(3, 4) <= th < Q(1), "theta range")
        u_star = qdiv(Q(1) + th, Q(2))
        need(Q(1, 2) <= u_star <= Q(1), "vertex in [1/2, 1]")
        F_val = (lambda u: Q(1)) if const_F else (lambda u: F_quad(th, u))
        f_half = F_val(Q(1, 2))
        f_one = F_val(Q(1))
        f_vert = F_val(u_star)
        cap = Q(1) + Q(1, 2) * th * th
        need(f_half == Q(1), "F(1/2) == 1")
        need(f_one == th + Q(1, 2) >= Q(1), "F(1) == theta + 1/2 >= 1")
        need(f_vert == cap, "F(u*) == 1 + theta^2/2")
        for u in (Q(1, 2), Q(5, 8), Q(3, 4), u_star, Q(7, 8), Q(1)):
            val = F_val(u)
            need(cap - val == Q(2) * (u - u_star) * (u - u_star), "exact quadratic vertex identity")
            need(Q(1) <= val <= cap, "F(u) range")
        K_lo = qdiv(Q(1), Q(2) + th * th)
        K_hi = Q(1, 2)
        need(Q(0) < K_lo < K_hi, "K interval")
        a_min = Q(3, 2) - th * th * K_hi
        need(a_min > Q(1), "strict expansion a > 1")
        det = Q(-1, 2) * th * th + Q(3, 2) * th - Q(3, 4) + bad_det_shift
        need(det >= Q(3, 32) > Q(0), "a'r - ar' > 0")
        a_lo = Q(3, 2) - th * th * K_lo
        r_lo = Q(1, 2) - (th - Q(1, 2)) * K_lo
        need(a_lo > Q(1) and r_lo > Q(0), "endpoint positivity")
        rho_direct = qdiv(a_lo, a_lo + r_lo)
        rho_closed = qdiv(Q(6) + th * th, Q(9) - Q(2) * th + Q(2) * th * th + bad_denom_shift)
        need(rho_direct == rho_closed, "rho closed form")
        if prev_rho is not None:
            need(rho_closed > prev_rho, "rho strictly increasing in theta")
        prev_rho = rho_closed
        g_th = qdiv(Q(1) + rho_closed, Q(2) + rho_closed)
        rows.append({
            "theta": rat(th), "u_star": rat(u_star), "K_lo": rat(K_lo),
            "det": rat(det), "rho_lb": rat(rho_closed), "g_lb": rat(g_th),
        })
    # Verify exact theta=3/4 recovery and theta=1 limit
    need(Q(rows[0]["rho_lb"]) == Q(35, 46) and Q(rows[0]["g_lb"]) == Q(81, 127), "theta=3/4 check")
    K1 = Q(1, 3)
    a1 = Q(3, 2) - K1
    r1 = Q(1, 2) - Q(1, 2) * K1
    rho_lim = qdiv(a1, a1 + r1)
    g_lim = qdiv(Q(1) + rho_lim, Q(2) + rho_lim)
    need(rho_lim == Q(7, 9) and g_lim == Q(16, 25), "theta->1 limit 7/9 and 16/25")
    # Pointwise rational sequence theta_n = 1 - 1/n converging to 7/9 and 16/25
    seq_tail = []
    for n in (4, 10, 50, 100, 1000):
        th = Q(n - 1, n)
        rho_n = qdiv(Q(6) + th * th, Q(9) - Q(2) * th + Q(2) * th * th + bad_denom_shift)
        g_n = qdiv(Q(1) + rho_n, Q(2) + rho_n)
        need(rho_n < rho_lim and (rho_lim - rho_n) * n <= Q(2), "rational approach rate rho")
        need(g_n < g_lim and (g_lim - g_n) * n <= Q(1), "rational approach rate g")
        seq_tail.append({"n": n, "theta": rat(th), "rho_lb": rat(rho_n), "g_lb": rat(g_n)})
    # Exact bracket & separation gaps
    rho_up = Q(4, 5)
    g_up = qdiv(Q(1) + rho_up, Q(2) + rho_up)
    need(g_up == Q(9, 14), "slice upper 9/14 from [S] Thm 10 Eq (56)")
    need(g_up - g_lim == Q(1, 350), "slice bracket width 1/350")
    need(Q(649127, 1000000) - g_up == Q(43889, 7000000) > Q(626, 100000), "full F3 vs slice gap")
    return {
        "samples": rows,
        "sequence": seq_tail,
        "rho_limit": rat(rho_lim),
        "g_slice_lower": rat(g_lim),
        "g_slice_upper": rat(g_up),
        "slice_width": rat(g_up - g_lim),
        "f3_slice_gap": rat(Q(649127, 1000000) - g_up),
    }

def wrapping_path_check(path=None):
    steps = tuple(itertools.permutations((1, 0, -1)))
    if path is None:
        path = [[1, -1, 0], [0, -1, 1], [-1, 0, 1], [-1, 1, 0], [0, 1, -1]]
    need(len(path) == 5, "path length")
    need(all(len(pt) == 3 and sum(pt) == 0 for pt in path), "tangent plane")
    need(all(not (x >= y >= z) for x, y, z in path), "wedge exclusion")
    need(all(tuple(b - a for a, b in zip(u, v)) in steps for u, v in zip(path, path[1:])), "step permutations")
    v = path[::2]
    need(all(sum(coords) == 0 for coords in zip(*v)), "3D zero sum")
    need(v[0][0] * v[1][1] != v[0][1] * v[1][0], "non-collinearity")
    return {"wrapping_path": path}

def rank_test(drop_visit=False):
    words = [[1, 1, 2], [2, 1, 2], [1, 2, 1], [], [3, 3, 3]]
    pairs = 0
    tested = 0
    lifts = []
    for w in words:
        ct = {}
        u = []
        for x in w:
            c = ct.get(x, 0)
            u.append(3 * (x - 1) + (0 if drop_visit else c) + 1)
            ct[x] = c + 1
        need(len(set(u)) == len(w) and all(1 <= x <= 9 for x in u), "visit symbols")
        for i in range(len(w)):
            for d in (-1, 1):
                tested += 1
                if all(d * (x - w[i]) > 0 for x in w[i + 1:]):
                    need(all(d * (x - u[i]) > 0 for x in u[i + 1:]), "strict guard")
                    pairs += 1
        lifts.append(u)
    return {"lifts": lifts, "entry_sign_pairs": tested, "true_coarse_guards": pairs}

def ledgers(mode, anticipative=False, include_far_in_mask=False, halve_miss=False):
    means = [(48, 64, 80), (80, 48, 64), (64, 80, 48)]
    Ps = []
    for x, y, z in means:
        Ps.extend([(x + 1, y - 1, z), (x - 1, y + 1, z)])
    Ps.append((64, 64, 64))
    for i, s in enumerate(means):
        near = [j for j, p in enumerate(Ps) if max(abs(u - v) for u, v in zip(p, s)) < 4]
        need(near == [2 * i, 2 * i + 1], "near sets")
    metrics = [0] * 10
    weight = 0
    den = 96 * 192
    K = 12 ** 6
    for ys in itertools.product(range(3), repeat=6):
        w = 1
        ledger = [[0] * 3 for _ in Ps]
        S = [0] * 3
        Z = [0] * 3
        full = [0] * 3
        misses = 0
        dy = 0
        iso = 0
        for t, label in enumerate(ys):
            i = t // 2
            p = means[i]
            w *= p[label] // 16
            prev = label if anticipative else (ys[t - 1] if t else 0)
            off = 2 + prev if mode == "low" else 54 + 3 * prev
            first = 19 + prev * 4
            stakes = [0] * len(Ps)
            stakes[2 * i] = first
            stakes[2 * i + 1] = 96 - off - first
            stakes[2 * ((i + 1) % 3)] = 1 + (prev % 2)
            stakes[-1] = off - 1 - (prev % 2)
            need(min(stakes) >= 0 and sum(stakes) == 96, "mass")
            a = stakes[2 * i] + stakes[2 * i + 1] + (stakes[-1] if include_far_in_mask else 0)
            inc = 192 * int(label == 1) - p[1]
            misses += (96 - a) // 2 if halve_miss else (96 - a)
            full[i] += 96 * inc
            Z[i] += a * inc
            iso += ((96 - a) ** 2) * p[1] * (192 - p[1])
            for j, h in enumerate(stakes):
                if not h:
                    continue
                if j < 6:
                    S[j // 2] += h * inc
                dy += h * abs(p[1] - Ps[j][1])
                for c in range(3):
                    ledger[j][c] += h * (192 * int(c == label) - Ps[j][c])
        ct = sum(abs(b) for g in ledger for b in g)
        need(all(sum(g) == 0 for g in ledger), "conservation")
        end = sum(map(abs, S))
        zz = sum(map(abs, Z))
        fu = sum(map(abs, full))
        diff2 = sum((m - z) ** 2 for m, z in zip(full, Z))
        vals = [ct, dy, end, zz, fu, misses, diff2, sum(abs(m - z) for m, z in zip(full, Z)), 1, iso]
        for idx, val in enumerate(vals):
            metrics[idx] += w * val
        weight += w
    need(weight == K, "law mass")
    need(metrics[6] == metrics[9], "predictable isometry")
    C, D, E, Zv, U0 = [Q(v, K * den) for v in metrics[:5]]
    miss = Q(metrics[5], K * 96)
    diff2 = Q(metrics[6], K * den * den)
    l1diff = Q(metrics[7], K * den)
    iso_q = Q(metrics[9], K * den * den)
    need(diff2 == iso_q, "normalized predictable isometry")
    need(diff2 <= Q(1, 4) * miss and l1diff * l1diff <= Q(3) * diff2, "miss isometry/CS")
    need(Zv <= Q(2) * E and E <= C + D, "endpoint masks or ledger")
    need(U0 * U0 >= Q(9 * 2, 16), "categorical gain")
    if mode == "low":
        need(miss <= Q(6, 16) and Zv * Zv >= Q(9 * 2, 64), "low miss branch")
    else:
        need(miss > Q(6, 16), "high miss branch")
    return {
        "paths": 3 ** 6,
        "weight_sum": weight,
        "C": rat(C),
        "D_y": rat(D),
        "sum_abs_mask_terminal": rat(E),
        "sum_abs_mask_block": rat(Zv),
        "sum_abs_full_block": rat(U0),
        "miss_mass": rat(miss),
        "sum_error_second_moments": rat(diff2),
        "predictable_isometry_rhs": rat(iso_q),
        "sum_error_first_moments": rat(l1diff),
    }

def build():
    sources = [sha_file(F_PATH), sha_file(U_PATH)]
    need(sources == EXPECTED_SHAS, "source binding")
    ep = endpoint()
    tb = tilt_theorem_b()
    lo = Q(min(row[7] for row in ep), 10 ** 10)
    all_t = Q((lo.numerator * (10 ** 6)) // lo.denominator, 10 ** 6)
    need(all_t == Q(649127, 1000000), "all_T_F3")
    return {
        "schema": "v58-fractional-slice-16-25-v1",
        "source_sha256": sources,
        "endpoints": ep,
        "theorem_b_tilt_free": tb,
        "lift": rank_test(),
        "lattice": wrapping_path_check(),
        "ledger_low": ledgers("low"),
        "ledger_high": ledgers("high"),
        "claims": {
            "all_T_F3": rat(all_t),
            "liminf_F3": rat(lo),
            "rho_slice_liminf": tb["rho_limit"],
            "slice_liminf": tb["g_slice_lower"],
            "slice_upper": tb["g_slice_upper"],
            "slice_width": tb["slice_width"],
            "f3_slice_gap": tb["f3_slice_gap"],
            "slice_upper_citation": "[S] Theorem 10 Eq. (56)",
            "O3_above_6500": False,
            "wedge_game_transfer": False,
            "all_T_constant_at_16_25_claimed": False,
        },
    }

def check_cert(d, ref):
    need(
        json.dumps(d, sort_keys=True, allow_nan=False) == json.dumps(ref, sort_keys=True, allow_nan=False),
        "certificate disagrees with independently recalculated entries",
    )

def run_semantic_mutations(ref):
    # 1. Direct mathematical invariant mutations (fail BEFORE JSON diff!)
    math_mutants = [
        ("anticipative_mask_low", lambda: ledgers("low", anticipative=True)),
        ("anticipative_mask_high", lambda: ledgers("high", anticipative=True)),
        ("far_price_in_mask", lambda: ledgers("high", include_far_in_mask=True)),
        ("halve_miss_mass_high", lambda: ledgers("high", halve_miss=True)),
        ("endpoint_drop_factor_2", lambda: endpoint(drop_factor_2=True)),
        ("endpoint_shift_K", lambda: endpoint(shift_k=Q(1, 50))),
        ("tilt_constant_F", lambda: tilt_theorem_b(const_F=True)),
        ("tilt_bad_determinant", lambda: tilt_theorem_b(bad_det_shift=Q(-1, 2))),
        ("tilt_bad_rho_denom", lambda: tilt_theorem_b(bad_denom_shift=Q(1))),
        ("rank_drop_visit_index", lambda: rank_test(drop_visit=True)),
        ("wedge_point_inside_chamber", lambda: wrapping_path_check([[1, 0, -1], [0, -1, 1], [-1, 0, 1], [-1, 1, 0], [0, 1, -1]])),
        ("wedge_bad_step", lambda: wrapping_path_check([[2, -2, 0], [0, -1, 1], [-1, 0, 1], [-1, 1, 0], [0, 1, -1]])),
        ("wedge_nonzero_3d_sum", lambda: wrapping_path_check([[1, -1, 0], [0, -1, 1], [0, -1, 1], [-1, 1, 0], [0, 1, -1]])),
    ]
    for name, fn in math_mutants:
        failed = False
        try:
            fn()
        except ValueError:
            failed = True
        need(failed, "math mutant unexpectedly passed: " + name)

    # 2. Certificate tampering mutations (checked against live recomputed ref)
    cert_paths = [
        ("source_sha256", 0),
        ("source_sha256", 1),
        ("claims", "all_T_F3"),
        ("claims", "liminf_F3"),
        ("claims", "slice_liminf"),
        ("claims", "slice_upper"),
        ("claims", "slice_width"),
        ("claims", "O3_above_6500"),
        ("ledger_low", "predictable_isometry_rhs"),
    ]
    for path in cert_paths:
        d = copy.deepcopy(ref)
        cur = d
        for k in path[:-1]:
            cur = cur[k]
        k = path[-1]
        x = cur[k]
        if type(x) is bool:
            cur[k] = not x
        elif type(x) is int:
            cur[k] = x + 1
        else:
            cur[k] = x + "0"
        failed = False
        try:
            check_cert(d, ref)
        except ValueError:
            failed = True
        need(failed, "cert mutant unexpectedly passed: " + str(path))
    return len(math_mutants), len(cert_paths)

def ast_hygiene():
    tree = ast.parse(Path(__file__).read_text())
    for node in ast.walk(tree):
        need(not isinstance(node, ast.Assert), "ast.Assert forbidden")
        need(not isinstance(node, ast.Div), "ast.Div forbidden")
        if isinstance(node, ast.Constant):
            need(type(node.value).__name__ != "float", "float constant forbidden")
        if isinstance(node, ast.Name):
            need(node.id != "float", "float call forbidden")

def main():
    ast_hygiene()
    ref = build()
    cert_path = HERE.joinpath("CERT.json")
    if "--generate-cert" in sys.argv:
        cert_path.write_text(json.dumps(ref, indent=2, sort_keys=True) + "\n")
    d = json.loads(cert_path.read_text())
    check_cert(d, ref)
    n_math, n_cert = run_semantic_mutations(ref)
    total = n_math + n_cert
    print(
        "PASS: 2 live upstream SHA-256 bindings; Theorem A endpoints [6492479112, 6491272228]; "
        "Theorem B tilt-free g_slice >= 16/25 (rho >= 7/9, width 9/14 - 16/25 = 1/350, gap 43889/7000000); "
        "2 x 729 categorical paths with exact predictable isometry metrics[6]==metrics[9]; "
        "5 visit-index words; 5-step 300-deg wrapping_path (4 geometric invariants); "
        "live CERT.json verified; %d/%d semantic mutations rejected (%d direct math invariants + %d cert tampers)."
        % (total, total, n_math, n_cert)
    )

if __name__ == "__main__":
    try:
        main()
    except (OSError, ValueError, KeyError, IndexError, TypeError) as exc:
        print("FAIL: " + str(exc), file=sys.stderr)
        sys.exit(2)
