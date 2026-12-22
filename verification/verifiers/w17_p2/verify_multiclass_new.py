#!/usr/bin/env python3
"""Read-only finite certificates for PROOFS.md. Exact arithmetic only."""
import ast
import hashlib
import json
from fractions import Fraction as Q
from itertools import product, permutations, combinations_with_replacement
from pathlib import Path

HERE = Path(__file__).resolve().parent
HALF = Q(1, 2)
MANIFEST = "4c457e2421eee5ddb768552b6cf711b5a375cbd62f5382c18168cda2db87322c"
PROOF = "16b9076016c724801ccdb438cb0fb2c9138fdd655174019213b9bfe670abe961"
DEN = 10**15


class Invalid(RuntimeError):
    pass


def need(condition, code):
    if not condition:
        raise Invalid(code)


def source_gate(source):
    # An integer divided by an integer always goes through Q, even in tests.
    allowed = {"ast", "hashlib", "json", "fractions", "itertools", "pathlib"}
    for node in ast.walk(ast.parse(source)):
        need(not isinstance(node, (ast.Assert, ast.Div)), "exact arithmetic syntax")
        if isinstance(node, ast.Constant):
            need(type(node.value) in (int, str, bool, type(None)), "literal type")
        if isinstance(node, ast.Import):
            need(all(item.name in allowed for item in node.names), "module whitelist")
        if isinstance(node, ast.ImportFrom):
            need(node.module in allowed, "module whitelist")
        if isinstance(node, ast.Name):
            need(node.id not in {"eval", "exec", "open", "compile", "__import__",
                                 "complex", "float", "breakpoint"}, "built-in whitelist")
        if isinstance(node, ast.Attribute):
            need(node.attr not in {"write", "write_text", "write_bytes", "unlink", "open",
                                   "replace", "rename", "mkdir", "touch", "chmod"}, "read only")
        if isinstance(node, ast.BinOp) and isinstance(node.op, ast.Pow):
            need(not isinstance(node.right, ast.UnaryOp), "power sign")


def digest(data):
    return hashlib.sha256(data).hexdigest()


def source_files(manifest=MANIFEST, proof=PROOF):
    data = HERE.joinpath("INPUTS.sha256").read_bytes()
    need(digest(data) == manifest, "input list digest")
    rows = [line.split("  ") for line in data.decode().splitlines()]
    need(len(rows) == len(set(name for _, name in rows)) == 6, "input count")
    for checksum, name in rows:
        need(digest(HERE.joinpath(name).read_bytes()) == checksum, "reference bytes")
    need(digest(HERE.joinpath("PROOFS.md").read_bytes()) == proof, "proof digest")
    return len(rows)


def fail_on_real(s):
    raise Invalid("nonrational JSON")


def outward(lo, hi, den):
    need(lo <= hi and den > 0, "interval order")
    return Q((lo*den).__floor__(), den), Q((hi*den).__ceil__(), den)


def atan_bounds(x, terms=24):
    need(0 < x < 1 and terms % 2 == 0 and terms >= 2, "atan domain")
    total = sum(Q((-1)**j * x**(2*j+1), 2*j+1) for j in range(terms))
    return total, total+Q(x**(2*terms+1), 2*terms+1)


def pi_bounds(machin=-4):
    x, y = Q(1, 5), Q(1, 239)
    z = Q(2*x, 1-x*x)
    z = Q(2*z, 1-z*z)
    need(z == Q(120, 119) and Q(z-y, 1+z*y) == 1, "Machin tangent")
    a, b = atan_bounds(x), atan_bounds(y)
    pi = outward(16*a[0]+machin*b[1], 16*a[1]+machin*b[0], 10**32)
    need(Q(314159265, 10**8) < pi[0] < pi[1] < Q(314159266, 10**8) and
         pi[1]-pi[0] <= Q(2, 10**32), "Machin enclosure")
    return pi


def cosine_bounds(x, stop=19):
    need(0 <= x and x*x < 3 and stop >= 1 and stop % 2 == 1, "cosine parity")
    term = value = Q(1)
    for k in range(1, stop+1):
        term = Q(-term*x*x, (2*k-1)*(2*k))
        value += term
    return value, value-Q(term*x*x, (2*stop+1)*(2*stop+2))


def cospi_bounds(x, pi):
    need(0 <= x <= HALF, "cospi interval")
    return cosine_bounds(pi[1]*x)[0], cosine_bounds(pi[0]*x)[1]


def residual(k, h, pi):
    q = Q(k-2, 2)+h
    need(k >= 3 and q > 0 and 0 <= h <= HALF, "root domain")
    low, high = cospi_bounds(h, pi)
    return low-1+Q(1, q), high-1+Q(1, q)


def root(k, lo, hi, pi):
    if k == 3:
        need(lo == hi == HALF, "ternary root")
    else:
        need(0 < lo < hi < HALF and hi-lo == Q(1, DEN), "root width")
        need(residual(k, lo, pi)[0] > 0 > residual(k, hi, pi)[1], "root signs")
    need(Q(k-2, 2)+lo >= 1, "Gaussian domain")
    return 1-Q(1, k+lo), 1-Q(1, k+hi)


# Exact polynomials in d,H. The exponents of n cancel identically.
def linear(a=0, b=0, c=0):
    return {p: Q(t) for p, t in [((0, 0), a), ((1, 0), b), ((0, 1), c)] if t}


def add(*terms):
    out = {}
    for f in terms:
        for p, v in f.items():
            out[p] = out.get(p, Q(0))+v
    return {p: v for p, v in out.items() if v}


def mul(*terms):
    out = linear(1)
    for f in terms:
        now = {}
        for (i, j), a in out.items():
            for (u, v), b in f.items():
                p = i+u, j+v
                now[p] = now.get(p, Q(0))+a*b
        out = now
    return {p: v for p, v in out.items() if v}


def symbolic(twice=-1, rank_power=2, board_power=2, log_cost=2, gap=4):
    twoq = linear(twice, 1, 2)
    # Rank count n^2/M, level board count M^2 n^(d-1) L, price 1/n.
    need(not add(linear(-1, 1, rank_power), mul(linear(-1), twoq)), "mesh exponent")
    exponent = add(twoq, linear(board_power, 0, -1))
    need(exponent == linear(1, 1, 1), "horizon exponent")
    need(log_cost == 1+1, "two logarithmic factors")
    diff = add(mul(linear(4, 5), exponent),
               mul(linear(-9, -5), add(exponent, linear(-1))))
    need(diff == linear(gap, 0, -5) and gap-5*HALF > 0, "universal improvement")
    # The correction coefficient after deducting d M/n, with r=M/n >= 1,
    # is 3 d (r-1) + d/2 + 2.
    need(add(linear(0, 3), linear(2, -Q(5, 2))) == linear(2, HALF),
         "correction coefficient")
    need(add(linear(0, 1, 1), linear(-HALF, -HALF)) == linear(-HALF, HALF, 1),
         "root opening exponent")


def lift(k, H, ternary=Q(5, 7), logternary=Q(4, 7)):
    d = k-1
    q, den = Q(d-1, 2)+H, k+H
    need(d >= 2 and 0 < H <= HALF and q >= 1, "lift parameter range")
    beta = Q(1, 2*q)
    need((d-1+2*H)*beta == 1 and 0 < beta <= HALF, "board exponent")
    need(Q(d+1, 2)+1 <= den and 2*q+2-H == den, "root cost")
    # Exponents for T/M versus (M^(2-H) L^2)^beta T^(1-beta).
    power, logpower = 1-Q(1, den), Q(2, den)
    need(power == 1-beta+Q(beta*(2-H), den) and
         logpower == beta*(2-logpower*(2-H)), "power and logs")
    old = Q(5*k-1, 5*k+4)
    need(old-power == Q(4-5*H, (5*k+4)*den) > 0, "strict comparison")
    if k == 3:
        need((power, logpower, old-power) == (ternary, logternary, Q(3, 133)),
             "ternary exponents")
        need(power < Q(29, 40) < Q(73, 100) < old, "ternary targets")


def scalar(q, h, offset=2):
    need(HALF < q < 1 and 0 <= h < 1, "conditional scalar domain")
    g, rho = 1-Q(1, 2*q), Q(h, 2*q)
    a = Q(1, 5-2*rho-2*g)
    c, lam = 1-a, Q(1+a, 2)
    b = Q(1, offset-rho-g)
    need(0 < a < 1-lam and 0 < g and g+rho < 1, "row domain")
    need(g+(rho-1)*a+c*(1-g) == lam and 2+b == Q(1, 1-lam), "old scalar formula")
    need((b < Q(4, 5)) == (h < 1-Q(q, 2)), "scalar threshold")
    for k in (3, 4, 100):
        step = Q(1, k+b)
        need(1-step == lam+(k-2)*(1-lam)*step, "row lift powers")


def tables(rows, pi):
    seen = set()
    for row in rows:
        k, l, r, u, v = row
        need(all(type(i) is int for i in row) and k not in seen, "table integers")
        seen.add(k)
        lo, hi = Q(l, DEN), Q(r, DEN)
        power = root(k, lo, hi, pi)
        need(outward(*power, DEN) == (Q(u, DEN), Q(v, DEN)), "table power interval")
        lift(k, lo)
        lift(k, hi)
        print("ROOT", k, "H_num", l, r, "u_num", u, v, "den", DEN)
    need(seen == {3, 4, 5, 6, 7, 8, 10, 20, 50, 100, 500}, "root table coverage")
    for k in range(3, 501):
        for h in ([HALF] if k == 3 else [HALF, Q(1, k), Q(1, k*k)]):
            lift(k, h)
    for num in range(11, 20):
        q = Q(num, 20)
        for h in [0, Q(1, 3), 1-Q(q, 2), Q(3, 4), Q(99, 100)]:
            scalar(q, h)


def toeplitz_coefficients(eps, size, sign=-1):
    need(0 < eps < HALF and size >= 1, "spectral parameters")
    c = [Q(1)]
    for j in range(1, size):
        c.append(Q(c[-1]*(j-1+eps), j+sign*eps))
        need((j-eps)*c[-1] == (j-1+eps)*c[-2] and
             0 < c[-1] < c[-2], "spectral recurrence")
    return c


def positive_definite(mat):
    # Eliminate the lower-right Schur complement of each positive pivot.
    a = [list(row) for row in mat]
    for k in range(len(a)):
        pivot = a[k][k]
        need(pivot > 0, "positive Schur pivot")
        for i in range(k+1, len(a)):
            factor = Q(a[i][k], pivot)
            for j in range(i, len(a)):
                a[j][i] = a[i][j] = a[i][j]-factor*a[k][j]


def phase_test(n, lo, hi, cap):
    # Outside-in order: reverse the left hand side. Diagonal blocks coincide.
    m = (n-1)//2
    cl = toeplitz_coefficients(lo, 2*m)
    cu = toeplitz_coefficients(hi, 2*m)
    cl, cu = zip(*(outward(a, b, 10**12) for a, b in zip(cl, cu)))
    need(all(a <= b for a, b in zip(cl, cu)), "entry bounds")
    for sign in (-1, 1):
        mat = []
        for i in range(m):
            row, reserve = [], Q(0)
            for j in range(m):
                x, y = abs(i-j), i+j+1
                row.append(cap*cl[x]+sign*cl[y])
                reserve += cap*(cu[x]-cl[x])+(cu[y]-cl[y])
            row[i] -= reserve
            mat.append(row)
        positive_definite(mat)
    need(cl[1] <= cap, "adjacent correlation cap")


def rate_witness(m, level=64, p=Q(4, 3), extra=2, loss=17):
    need(m in (15, 31, 63), "specified alphabet")
    cap = Q(2, 3)
    c = toeplitz_coefficients(Q(1, 12), m+1)
    need(sum(c[1:]) < cap and m+1 <= 2**6, "a upper bound")
    need(Q(Q(7, 6)*2-1, 2) == cap, "fGn mean value bound")
    rate = 1+Q((1+cap)**2, m-cap**2)
    need(rate == Q(m+2*cap+1, m-cap**2) == 1+Q(25, 9*m-4), "corner quadratic")
    need(extra >= 2 and loss >= 9+6*p and rate < p, "rectangle and log constants")
    margin = HALF*(p*level**2-rate*(level+extra)**2)-loss
    need(margin > 0, "strict integrated failure")
    return margin


def persistent(pi):
    eps = Q(80430623255166, DEN), Q(80430623255167, DEN)
    need(cospi_bounds(HALF-eps[0], pi)[1] < Q(1, 4) <
         cospi_bounds(HALF-eps[1], pi)[0], "arcsine bracket")
    need(HALF+eps[1] < Q(7, 12) < 1-Q(4, 5)*HALF, "conditional payoff")
    need(Q(1, 4) < Q(1, 2) and Q(3) < Q(7, 4)**2, "half-angle sine")
    need(Q(1, 11) < Q(1, 4) and (1+Q(1, 4))**6 > 2, "three-column rates")
    for n in (17, 33, 65):
        a, b = Q(8043, 10**5), Q(8044, 10**5)
        need(a < eps[0] < eps[1] < b, "phase bracket")
        phase_test(n, a, b, Q(1, 5))
        phase_test(n, Q(1, 8), Q(1, 8), Q(3, 10))
        print("PERSISTENT", n, "spectral_center_caps 1/5 3/10",
              "log_ratio_both_laws_gt", rate_witness(n-2))


def insertion(p=Q(4, 3), q=Q(4, 5), coefficient=32):
    need(2*p-1 > 0 and q == Q(p, 2*p-1) and HALF < q < 1, "insertion conjugacy")
    need(HALF+Q(1, 2*(2*p-1)) == q, "receipt exponent")
    lam = Q(1, 8)
    need(coefficient**3*lam**5 <= 1, "insertion coefficient")
    for t in [Q(1, 2), Q(1, 4), Q(1, 20)]:
        for b, c in product((HALF, Q(1), Q(2)), repeat=2):
            u, v = b*t**5, Q(t**5, b)
            A, B = lam*c*t**3, Q(lam*t**3, c)
            J = Q(coefficient, 256)*t**8
            need(u+v <= 1 and u*v == t**10 and A*B == lam**2*t**6,
                 "threshold powers")
            need(J**3 == coefficient**3*(A*B)**4 and
                 u*A+v*B-J >= lam*t**8, "conditional insertion")
        # A truncated increasing word: ab=d0=t^5, uv=0. The derivative step fails.
        need(t**4 > q*t**5 and (t**4)**5 == (t**5)**4, "stopping counterexample")


def rank_of(i, n, spacing, base=1):
    rank = base+i//spacing
    size = (n+spacing-1)//spacing
    need(0 <= i < n and 1 <= rank <= size, "one-based rank")
    return rank


def erase(marks, x, strict=True, flip=1):
    return tuple((r, s) for r, s in marks
                 if ((x-r)*s*flip > 0 or (not strict and x == r)))


def suffix_oracle(history):
    return tuple((x, s) for i, (x, s) in enumerate(history)
                 if all(s*(y-x) > 0 for y, _ in history[i+1:]))


def check_marks(history, strict=True, flip=1):
    marks, multi, repeats = (), 0, 0
    for i, (x, s) in enumerate(history):
        old = marks
        marks = erase(old, x, strict, flip)
        multi += len(old)-len(marks) > 1
        repeats += any(x == r for r, _ in old)
        marks += ((x, s),)
        need(marks == suffix_oracle(history[:i+1]), "strict suffix")
        need(all(r < t for r, p in marks for t, q in marks if p == 1 and q == -1),
             "ordered signs")
    return multi, repeats


def minimax_board(n, turns):
    # Separate finite perfect-information recursion allowing arbitrary repetitions.
    cache = {}

    def solve(left, marks):
        key = left, tuple(sorted(marks))
        if key not in cache:
            val = len(marks)
            if left:
                for x in range(1, n+1):
                    old = erase(marks, x)
                    val = max(val, min(solve(left-1, old+((x, s),)) for s in (-1, 1)))
            cache[key] = val
        return cache[key]

    cost = solve(turns, ())
    need(cost**4 <= 16*n*turns**2, "finite board price")
    return cost


def board_suite():
    words = prefixes = multi = repeats = 0
    for n in range(1, 5):
        for ranks in product(range(1, n+1), repeat=4):
            for signs in product((-1, 1), repeat=4):
                a, b = check_marks(tuple(zip(ranks, signs)))
                words += 1
                prefixes += len(ranks)
                multi += a
                repeats += b
    need(words == 5664 and prefixes == 22656 and multi and repeats, "word coverage")
    costs = [minimax_board(n, 9) for n in range(1, 10)]
    need(costs[0] == costs[1] == 1 and costs[-1] >= 2, "boundary-only boards")
    print("BOARDS words prefixes multi equal", words, prefixes, multi, repeats,
          "finite_game_n1..9", *costs)


def chart(x):
    need(len(x) >= 3 and min(x) >= 0 and sum(x) == 1, "closed simplex")
    pivot = x.index(max(x))
    return pivot, tuple(j for j in range(len(x)) if j != pivot)


def cells(x, ids, n):
    return tuple(min(n-1, (n*x[j]).__floor__()) for j in ids)


def price(k, n, indices, sigma, clipped=True, offset=2):
    grid = [Q(0)]*(len(indices)+1)
    ids = tuple(j for j in range(len(grid)) if j != k)
    for l, j in enumerate(ids):
        i = indices[l]
        if sigma[l] > 0:
            grid[j] = Q(max(0, i-1) if clipped else i-1, n)
        elif sigma[l] < 0:
            grid[j] = Q(i+offset, n)
        else:
            grid[j] = Q(i, n)
    grid[k] = 1-sum(grid)
    need(min(grid) >= 0 and sum(grid) == 1, "physical price")
    return tuple(grid)


def drift_cell(x, n, sigma, clipped=True, offset=2):
    k, ids = chart(x)
    i = cells(x, ids, n)
    p = price(k, n, i, sigma, clipped, offset)
    need(p[k] >= Q(1, 2*len(x)), "pivot slack")
    for z, j in enumerate(ids):
        change = sigma[z]*(x[j]-p[j])
        if sigma[z] == 0:
            need(0 <= x[j]-p[j] <= Q(1, n), "leaf rounding")
        elif sigma[z] == 1 and i[z] == 0:
            need(p[j] == 0 and change >= 0, "clipped drift")
        else:
            need(1 <= change*n <= 2, "signed drift")
    return p


def simplex_points(k, total, left=None, prefix=()):
    if left is None:
        left = total
    if k == 1:
        yield prefix+(Q(left, total),)
    else:
        for i in range(left+1):
            yield from simplex_points(k-1, total, left-i, prefix+(Q(i, total),))


def constants(d, M, n, L, color=8, displacement=4):
    need(M & (M-1) == 0 and n & (n-1) == 0 and n*n >= M and n < M and
         d >= 2 and n >= 4*d*(d+1), "level domain")
    C, D, B = M*n*L, displacement*d*(M//n), color*d*(M//n)
    need(B-2 >= D and D-HALF-Q(5, 2)*(d-1) >= Q(d*M, n), "spacing and absorption")
    alph = (n+B-1)//B
    need(alph <= Q(2*n*n, M), "effective ranks")
    need((d+1)*d*n**(d-1)*B*C <= 8*(d+1)*d*d*M*M*L*n**(d-1),
         "number of boards")
    return C, D, B


def levels(leaf):
    # leaf is a power of two
    start = 2**(leaf.bit_length()//2)
    while start <= leaf:
        yield start
        start *= 2


def geometry():
    count = ties = zeros = extremes = singleton = endpoint = 0
    for k in (3, 4, 5):
        d = k-1
        for x in simplex_points(k, 7):
            pivot, ids = chart(x)
            ties += x.count(x[pivot]) >= 2
            zeros += min(x) == 0
            for signs in product((-1, 1), repeat=d):
                p = drift_cell(x, 128, signs)
                count += 1
                extremes += min(p) == 0
            drift_cell(x, 128, (0,)*d)
            need(tuple(v//2 for v in cells(x, ids, 256)) == cells(x, ids, 128),
                 "dyadic containment")
        M = 2**14
        for n in list(levels(M))[:-1]:
            C, D, B = constants(d, M, n, 73)
            alph = (n+B-1)//B
            singleton += alph == 1
            for i in range(n):
                a = rank_of(i, n, B)
                # Closest adverse cell maximizes the adverse plus input,
                # or minimizes the adverse minus input, even at the right endpoint.
                if i >= B:
                    need(i-B+1 <= max(0, i-1)-D and rank_of(i-B, n, B) == a-1,
                         "plus displacement")
                    endpoint += 1
                if i+B < n:
                    need(i+B >= i+2+D and rank_of(i+B, n, B) == a+1,
                         "minus displacement")
                    endpoint += 1
            need(n*73*4**d <= Q(2*4**d*C, M), "parent cost")
    need(all((count, ties, zeros, extremes, singleton, endpoint)), "geometry coverage")
    print("GEOMETRY price_tests ties zero_inputs zero_prices singletons endpoints",
          count, ties, zeros, extremes, singleton, endpoint)


def pick(eligible, honor=True):
    chosen = min(eligible) if honor and eligible else None
    need(not eligible or chosen in eligible, "correction preemption")
    return chosen


def unit(k, j):
    return tuple(Q(i == j) for i in range(k))


def vadd(a, b):
    return tuple(x+y for x, y in zip(a, b))


def update_vector(old, sigma, ids, paid, skip_transverse=False, primary=None):
    result = tuple(z + (0 if skip_transverse and primary is not None and l != primary
                        else s*paid[ids[l]]) for l, (z, s) in enumerate(zip(old, sigma)))
    return result


class Replay:
    """Exact run-length encoding of actual point/one-hot transition paths for K=3.

    At fixed n, only the ordinal interval is compressed. All ordinal boards are
    distinct. For these alphabets any fixed sign rule satisfies the proven bound.
    """
    T = 2**54
    M = 4096
    L = 55
    axis = 512

    def __init__(self, signs=(1, 1), *, honor=True, skip=False, ordinal=1, shift=0):
        self.signs, self.honor, self.skip = signs, honor, skip
        self.ordinal, self.shift = ordinal, shift
        self.lv = list(levels(self.M))
        self.cells, self.raw, self.z, self.p = {}, {}, {}, {}
        self.pcount, self.rcount, self.receipts, self.words = {}, {}, {}, {}
        self.time = self.blocks = self.competing = self.corrections = 0
        self.crossover = self.negative = self.hits = self.maxcycle = 0
        need(self.L == (2*self.T-1).bit_length() and self.lv[0] == 64, "replay root")
        need(self.M**7*self.L**4 <= self.T**2 < (2*self.M)**7*self.L**4,
             "exact replay horizon")
        for n in self.lv[:-1]:
            _, _, B = constants(2, self.M, n, self.L)
            N = (n+B-1)//B
            # min(v,N) <= sqrt(v N) <= 7*N^(1/4)*sqrt(v).
            need(N <= 7**4, "small alphabet sign rule")

    def eligible(self, x):
        k, ids = chart(x)
        active = []
        for a, z in self.z.items():
            pivot, n, i, sigma = a
            if n == self.M or pivot != k:
                continue
            _, D, _ = constants(2, self.M, n, self.L)
            jx = cells(x, ids, n)
            for l, j in enumerate(ids):
                if (z[l] > 1 and i[1-l] == jx[1-l] and
                        n*sigma[l]*(x[j]-self.p[a][j]) <= -D):
                    active.append((a, l))
        return active

    def locate(self, x):
        k, ids = chart(x)
        for n in self.lv:
            i = cells(x, ids, n)
            key = k, n, i
            old = self.cells.get(key, 0)
            if n == self.M:
                return key, self.T-self.time
            C, _, _ = constants(2, self.M, n, self.L)
            need(old <= C, "cell count")
            if old < C:
                return key, C-old
        raise Invalid("leaf search")

    def record(self, a, outcome_counts, num, primary, tickets=()):
        k, n, i, sigma = a
        ids = tuple(j for j in range(3) if j != k)
        p = self.p[a]
        need(sum(outcome_counts) == num and min(outcome_counts) >= 0 and
             all(Q(y).denominator == 1 for y in outcome_counts), "one-hot block counts")
        delta = tuple(y-num*r for y, r in zip(outcome_counts, p))
        raw = self.raw[a] = vadd(self.raw.get(a, (Q(0),)*3), delta)
        need(sum(raw) == 0, "pivot accounting")
        old = self.z.get(a, (Q(0), Q(0)))
        z = update_vector(old, sigma, ids, delta, self.skip, primary)
        self.z[a] = z
        if primary is not None:
            need(num == 1 and old[primary] > 1 and z[primary] > 0,
                 "positive post-correction balance")
            self.rcount[a, primary] = self.rcount.get((a, primary), 0)+1
            self.corrections += 1
        else:
            self.pcount[a] = self.pcount.get(a, 0)+num
        for l, j in enumerate(ids):
            need(z[l] == sigma[l]*raw[j], "observed transverse update")
            if n == self.M:
                continue
            self.negative += z[l] < 0
            if old[l] <= 1 or z[l] <= 1:
                self.receipts[a, l] = []
            if z[l] > 1:
                if primary is None:
                    # Include all writes of a terminal block, even a crossing inside it.
                    self.receipts[a, l].append(tickets[l])
                elif old[l] <= 1:
                    need(primary != l and not self.receipts[a, l], "secondary start")
                    self.crossover += 1
        self.time += num
        self.blocks += 1
        need(self.time <= self.T, "horizon cap")

    def correct(self, x, y):
        active = self.eligible(x)
        self.competing += len(active) > 1
        chosen = pick(active, self.honor)
        need(chosen is not None, "available correction")
        a, l = chosen
        self.record(a, unit(3, y), 1, l)
        return a, l

    def batch(self, x, num, individual=None):
        need(not self.eligible(x), "block preemption")
        (k, n, i), free = self.locate(x)
        need(0 < num <= free, "block length")
        ids = chart(x)[1]
        sigma = self.signs if n != self.M else (0, 0)
        a = k, n, i, sigma
        p = drift_cell(x, n, sigma)
        need(a not in self.p or self.p[a] == p, "immutable price")
        self.p[a] = p
        tickets = []
        if n != self.M:
            _, _, B = constants(2, self.M, n, self.L)
            old = self.cells.get((k, n, i), 0)
            start, end = old+self.ordinal, old+num
            need(start == old+1 and end-start+1 == num, "ordinal interval")
            for l in range(2):
                board = k, n, l, i[1-l], i[l] % B
                rank = rank_of(i[l], n, B)
                need(i[l] % B + (rank-1)*B == i[l], "rank inversion")
                marks = self.words.setdefault(board, [])
                token = (board, start, end, rank, sigma[l], len(marks))
                marks.append(token)
                tickets.append(token)
            self.cells[k, n, i] = end
        if individual is None:
            # The block repeats a finite cycle with exact empirical proportions x.
            period = max(v.denominator for v in x)
            need(num % period == 0 and all((v*period).denominator == 1 for v in x),
                 "integral outcome cycle")
            self.maxcycle = max(self.maxcycle, period)
            counts = tuple(num*v for v in x)
        else:
            need(num == 1, "single outcome")
            counts = unit(3, individual)
            self.hits += 1
        self.record(a, counts, num, None, tickets)
        # The only changed ledger is local, hence never a correction for x.
        need(not self.eligible(x), "identical-candidate block stability")
        return a

    def descend(self, x, num, individual=None):
        while True:
            key, space = self.locate(x)
            need(key[1] <= self.axis, "target resolution")
            if key[1] == self.axis:
                return self.batch(x, num, individual)
            self.batch(x, space)

    def settle(self, x, y):
        while self.eligible(x):
            self.correct(x, y)
            need(self.corrections < 1000, "finite replay correction count")

    def complete(self):
        x = unit(3, 0)
        self.settle(x, 0)
        while self.time < self.T:
            _, free = self.locate(x)
            self.batch(x, min(free, self.T-self.time))
        return self.check()

    def check(self):
        need(self.time == self.T == sum(self.pcount.values())+sum(self.rcount.values()),
             "total placements and corrections")
        need(self.maxcycle+self.corrections+self.hits <= 2*self.lv[0], "all-suffix noise")
        # Every suffix has at most one partial cycle plus individual updates.
        # W=1 is enough for this test. The theorem's W is larger.
        used = sum(a[1]*self.L for a in self.p)
        need(used <= (3*4*8+2*16)*Q(self.T, self.M), "opened ledger sum")
        need(any(a[1] == self.M for a in self.p), "leaf visit")
        mask, survivors, writes = {}, 0, 0
        multi = 0
        for board, group in self.words.items():
            cuts = sorted({end for t in group for end in (t[1], t[2]+1)})
            for a, b in zip(cuts, cuts[1:]):
                live = [t for t in group if t[1] <= a <= t[2]]
                history = [(t[3], t[4]) for t in live]
                need(len(set(x for x, s in history)) == len(history), "ordinal uniqueness")
                hits, _ = check_marks(history)
                multi += hits*(b-a)
                writes += (b-a)*len(history)
                for z, t in enumerate(live):
                    # Compare testimony against final strict events on the real sequence.
                    rank, sign = t[3:5]
                    ok = all((later[3]-rank)*sign > self.shift for later in live[z+1:])
                    if ok:
                        mask[t] = mask.get(t, 0)+(b-a)
                        survivors += b-a
        need(writes == 2*sum(v for a, v in self.pcount.items() if a[1] < self.M),
             "d board writes per placement")
        need(len(self.pcount) == len(self.p), "no correction-only ledger")
        paid = 0
        merged = {}
        for a, p in self.p.items():
            k, n, _, _ = a
            merged[p] = vadd(merged.get(p, (Q(0),)*3), self.raw[a])
            if n == self.M:
                continue
            P = self.pcount[a]
            R = sum(self.rcount.get((a, j), 0) for j in range(2))
            need(Q(R, n) <= Q(5*P, 2*self.M)+Q(4*n*n, self.M),
                 "transverse budget")
            for j in range(2):
                total = 0
                for t in self.receipts[a, j]:
                    copies = t[2]-t[1]+1
                    need(mask.get(t, 0) == copies, "charged strict survivor")
                    total += copies
                paid += total
                z = self.z[a][j]
                primary = self.rcount.get((a, j), 0)
                _, D, _ = constants(2, self.M, n, self.L)
                need(-2*n <= z <= Q(5*(P+R-primary)-(2*D-1)*primary, 2*n)+2*n,
                     "signed ledger inequality")
                need(abs(z) <= 1+2*n+Q(5*(total+R), 2*n), "terminal stretch")
        need(paid <= survivors, "charged injection")
        score = sum(abs(z) for row in merged.values() for z in row)
        split = sum(abs(z) for row in self.raw.values() for z in row)
        need(score <= split <= 2*self.T, "physical ledger merge")
        return (self.blocks, self.corrections, self.competing, self.crossover,
                self.negative, multi, writes, paid, survivors, len(self.p), len(merged))


def xyz(i, j, den=512):
    return Q(den-i-j, den), Q(i, den), Q(j, den)


def competing_run(**options):
    r = Replay(**options)
    a = r.descend(xyz(128, 0), 1024)
    b = r.descend(xyz(256, 0), 1024)
    need(r.z[a] == r.z[b] == (2, 0), "competing initialization")
    x = xyz(0, 0)
    need(len(r.eligible(x)) == 2, "two competing prices")
    r.settle(x, 0)
    need(r.z[a][0] == Q(389, 512) and r.z[b][0] == Q(259, 512),
         "priority correction endpoints")
    r.descend(x, 1024)
    answer = r.complete()
    need(answer[5] >= 1024, "multi-erasure coverage")
    return answer


def secondary_run(**options):
    r = Replay(**options)
    a = r.descend(xyz(128, 128), 1024)
    r.settle(xyz(0, 128), 0)
    need(r.z[a] == (Q(389, 512), Q(389, 512)), "first correction ledger")
    r.descend(xyz(0, 128), 1024)
    # One fresh placement on the same ledger. The y increment crosses 1.
    r.descend(xyz(128, 128), 1, individual=2)
    need(r.z[a] == (Q(262, 512), Q(774, 512)), "single outcome")
    r.correct(xyz(128, 0), 1)
    need(r.z[a] == (Q(647, 512), Q(647, 512)) and r.crossover == 1
         and not r.receipts[a, 0], "empty terminal placement set")
    return r.complete()


def negative_run(**options):
    r = Replay(signs=(-1, 1), **options)
    a = r.descend(xyz(64, 64), 1, individual=1)
    need(r.z[a][0] < 0 and r.z[a][1] < 0, "negative signed start")
    r.descend(xyz(64, 64), 1024)
    r.settle(xyz(192, 64), 1)
    need(0 < r.z[a][0] <= 1 and r.corrections > 0, "minus correction")
    r.descend(xyz(192, 64), 2048)
    return r.complete()


def replays():
    stats = [competing_run(), secondary_run(), negative_run()]
    need(all(x > 0 for x in map(sum, zip(*stats))), "trace coverage")
    for name, row in zip(("competing", "secondary", "negative"), stats):
        print("REPLAY", name, "T", Replay.T, "blocks corrections competing secondary_starts",
              "negative multi writes receipts survivors labels prices", *row)


def ascending_run(**options):
    r = Replay(**options)
    r.descend(xyz(64, 64), 1024)
    r.descend(xyz(192, 64), 1024)
    return r.complete()


def private_preview(leak=False, signed_rate=1, lattice=8):
    # A discontinuous two-ledger local weight state. The mixed preview is
    # tested against all three fixed outcomes and against draw-dependent ones.
    K, n, T = 3, 64, Replay.T
    F = lattice*K*T*T
    eta = Q(signed_rate, 2*n)
    need(0 < eta <= Q(1, 2*n) and F % 4 == 0, "rate and lattice")
    x = [xyz(F//4+j, F//4, F) for j in (-1, 1)]
    prices = [drift_cell(point, n, (1, 1)) for point in x]
    need(prices[0] != prices[1], "distinct masks")
    # At x[0] the active pair of weights (+,-) is (2,1), at x[1] it is (1,2).
    U = 6
    mat = []
    for i, (p, pos, neg) in enumerate(zip(x, (2, 1), (1, 2))):
        row = []
        for j in range(K):
            h = unit(K, j)[1]-p[1]
            up, down = 1+eta*h, 1-eta*h
            delta = pos*up+neg*down-pos-neg
            need(min(up, down) > 0 and delta == (-1)**i*eta*h, "linear monitor")
            row.append(delta)
        mat.append(row)
    pure = [HALF*(a+b) for a, b in zip(*mat)]
    seen = HALF*sum(max(row) for row in mat)
    bound = Q(K*U, F)
    need(all(v == Q(eta, F) for v in pure) and seen == eta*(HALF+Q(1, F)) and
         max(pure) <= bound < seen, "conditional pure-outcome drift")
    need((seen if leak else max(pure)) <= bound, "private simultaneity")
    return max(pure), seen, bound


def payload(data):
    need(data["verdict"] == "STRICT_IMPROVEMENT" and data["route"] == "B",
         "result verdict")
    need(data["model"] == "simultaneous_private_point_exact_bucket_vector_l1" and
         data["K_min"] == 3, "game contract")
    basic = data["basic"]
    need(basic["power"] == "1-1/(K+H)" and basic["log_power"] == "2/(K+H)" and
         basic["q"] == "(K-2)/2+H" and data["H_equation"] == "cos(pi*H)=1-1/q",
         "result formula")
    need(basic["K3"] == {"power":"5/7", "log_power":"4/7",
                        "prior_power":"14/19", "power_saving":"3/133"},
         "result ternary")
    need(data["K3"] == {"power_lower":"710295264105953/1000000000000000",
                        "power_upper":"710295264105954/1000000000000000",
                        "log_power":"2/(3+H)", "prior_power":"14/19",
                        "log_power_lower":"579409471788092/1000000000000000",
                        "log_power_upper":"579409471788093/1000000000000000"}, "best ternary")
    need(data["K5_power"] == "13/16" and data["primary_theorem"] == "Theorem 3"
         and data["H_interval"] == "(0,1/2)" and data["gaussian_sizes"] == [17, 33, 65],
         "primary theorem metadata")
    need(data["route_A_uniform_p_gt_1"] == "DISPROVED_FOR_BOTH_LAWS" and
         data["binary_l2"] == "NO_NEW_BOUND" and data["denominator"] == DEN,
         "result scope")
    return basic["root_rows"]


def controls(pi, data):
    tests = [
        ("input digest", "input list digest", lambda: source_files("0"*64)),
        ("proof digest", "proof digest", lambda: source_files(proof="0"*64)),
        ("result metadata", "best ternary", lambda: payload(dict(data, K3={}))),
        ("division", "exact arithmetic syntax", lambda: source_gate("r=1/3")),
        ("write access", "read only", lambda: source_gate("p.write_bytes(b)")),
        ("nonpermitted module", "module whitelist", lambda: source_gate("import decimal")),
        ("Machin scale", "Machin enclosure", lambda: pi_bounds(-5)),
        ("cosine parity", "cosine parity", lambda: cosine_bounds(HALF, 18)),
        ("root shifted", "root signs", lambda: root(4, Q(2, 5), Q(2, 5)+Q(1, DEN), pi)),
        ("q offset", "mesh exponent", lambda: symbolic(twice=-2)),
        ("rank growth", "mesh exponent", lambda: symbolic(rank_power=1)),
        ("count power", "horizon exponent", lambda: symbolic(board_power=1)),
        ("missing log", "two logarithmic factors", lambda: symbolic(log_cost=1)),
        ("gap coefficient", "universal improvement", lambda: symbolic(gap=3)),
        ("stale ternary", "ternary exponents", lambda: lift(3, HALF, Q(14, 19))),
        ("old log", "ternary exponents", lambda: lift(3, HALF, logternary=Q(7, 19))),
        ("subcritical support", "old scalar formula", lambda: scalar(Q(4, 5), HALF, 3)),
        ("half endpoint", "conditional scalar domain", lambda: scalar(HALF, HALF)),
        ("phase too small", "positive Schur pivot",
         lambda: phase_test(17, Q(1, 8), Q(1, 8), Q(1, 8))),
        ("lag denominator", "spectral recurrence", lambda: toeplitz_coefficients(Q(1, 8), 4, 1)),
        ("rectangle width", "rectangle and log constants", lambda: rate_witness(15, extra=1)),
        ("small threshold", "strict integrated failure", lambda: rate_witness(15, level=5)),
        ("payment exponent", "insertion conjugacy", lambda: insertion(q=Q(3, 4))),
        ("payment constant", "insertion coefficient", lambda: insertion(coefficient=33)),
        ("equality skipped", "strict suffix", lambda: check_marks(((1, 1), (1, -1)), False)),
        ("orientation", "strict suffix", lambda: check_marks(((2, 1), (3, 1)), flip=-1)),
        ("rank offset", "one-based rank", lambda: rank_of(1, 32, 8, 0)),
        ("illegal simplex", "closed simplex", lambda: chart(xyz(300, 300))),
        ("missing clip", "physical price", lambda: drift_cell(xyz(0, 0), 64, (1, 1), False)),
        ("minus offset", "signed drift", lambda: drift_cell(xyz(64, 0), 64, (-1, 1), offset=0)),
        ("short color gap", "spacing and absorption", lambda: constants(2, 4096, 512, 55, color=4)),
        ("small correction", "spacing and absorption",
         lambda: constants(2, 4096, 512, 55, displacement=1)),
        ("nonpriority", "correction preemption", lambda: competing_run(honor=False)),
        ("lost transverse outcome", "observed transverse update", lambda: secondary_run(skip=True)),
        ("ordinal overlap", "ordinal interval", lambda: competing_run(ordinal=0)),
        ("strict mark omitted", "charged strict survivor", lambda: ascending_run(shift=1)),
        ("revealed choice", "private simultaneity", lambda: private_preview(leak=True)),
        ("overlarge rate", "rate and lattice", lambda: private_preview(signed_rate=2)),
        ("wrong pressure branch", "new root signs",
         lambda: new_root(3, Q(451790309585169, DEN), Q(451790309585170, DEN), pi, "other")),
        ("aspect term", "aspect exponent", lambda: identity_28(0)),
        ("underpriced distance", "base coupons",
         lambda: shape_algebra(2, Q(9, 20), Q(9, 10), (17, 17), shape_shift=-1)),
        ("overpriced distance", "conditional envelope",
         lambda: shape_algebra(2, Q(9, 20), Q(9, 10), (17, 17), shape_shift=1)),
        ("conditional power", "conditional coupon powers",
         lambda: shape_algebra(2, Q(9, 20), Q(9, 10), (17, 17), cost_shift=1)),
        ("cube first zero", "cube boundary colors", lambda: bad_cube(True)),
        ("missing simplex", "odd full simplices", lambda: bad_cube(False)),
        ("coincident tags", "strict paired success",
         lambda: tag_chains((1, 2, 1), (1, 1, 1), 1, True)),
        ("unbalanced censor", "fair conditional direction", lambda: censoring(True)),
        ("adjacent tolerance", "coupon weak implication",
         lambda: coupon_groups([0, 512], [1, 1], 2**24, 2**24, break_separation=True)),
        ("two coupons", "one coupon per label",
         lambda: coupon_groups([0, 0], [1, 1], 2**24, 2**24, double=True)),
        ("debt maximized", "debt minimizer", lambda: rounding(True)),
        ("unfunded opening", "opening mass", lambda: rounding(skip=True)),
        ("wrong kink", "quadratic tangent", lambda: potential_suite(kink=2)),
        ("discarded negative correction", "both realized signs", lambda: potential_suite(False)),
        ("fixed small guard", "small-balance distance", lambda: potential_suite(cap=False)),
        ("continued below cutoff", "last guarded correction", lambda: rectangular_trace(False)),
        ("premature tag loss", "skip injection", lambda: short_tags(back=3)),
        ("half pressure in count", "geometric ratios", lambda: bin_factors(HALF)),
        ("reversed Taylor step", "scale gain sign", lambda: scale_suite(polarity=1)),
        ("wrong scale derivative", "slope radical identity",
         lambda: slope_algebra(coefficient=1)),
    ]
    for name, expected, fn in tests:
        try:
            fn()
        except Invalid as exc:
            need(str(exc) == expected, "wrong rejection site for "+name+" got "+str(exc))
            print("REJECT", name, "|", exc)
        else:
            raise Invalid("accepted mutation "+name)
    return len(tests)


def main():
    source_gate(Path(__file__).read_text(encoding="utf-8"))
    data = json.loads(HERE.joinpath("RESULT.json").read_text(encoding="utf-8"),
                      parse_float=fail_on_real, parse_constant=fail_on_real)
    rows = payload(data)
    print("INPUTS", source_files(), "proof pinned")
    pi = pi_bounds()
    symbolic()
    tables(rows, pi)
    print("EXPONENT identities symbolic and finite K=3..500; old transfer 45 points")
    insertion()
    persistent(pi)
    board_suite()
    geometry()
    replays()
    print("REPLAY ascending", *ascending_run())
    print("PRIVATE_PREVIEW fixed leaked budget", *private_preview())
    rectangular_tests(pi, data)
    count = controls(pi, data)
    need(count == data["negative_controls"] and count >= 15, "mutation count")
    print("NEGATIVE_CONTROLS", count, "expected rejection locations verified")
    print("PASS exact finite checks; analytic claims require PROOFS.md")


# Stronger rectangular transfer, Sections 8--12.
def new_residual(k, h, pi, branch="min"):
    need(0 < h <= HALF and k >= 3, "rectangular root domain")
    low, high = cospi_bounds(h, pi)
    need(high < 1, "positive cosine denominator")

    def f(c):
        twice = Q(2, 1-c)
        change = Q(1+h, twice-h)
        term = min(h, change) if branch == "min" else change
        return twice-(k-2+2*h+term)

    return f(low), f(high)


def new_root(k, lo, hi, pi, branch="min"):
    need(0 < lo < hi < HALF and hi-lo == Q(1, DEN), "new root width")
    need(new_residual(k, lo, pi, branch)[0] > 0 > new_residual(k, hi, pi, branch)[1],
         "new root signs")
    # Bound H(2q-1-H) independently on the bracket.
    left, right = cospi_bounds(hi, pi)[0], cospi_bounds(lo, pi)[1]
    tlo, thi = Q(2, 1-left)-1-hi, Q(2, 1-right)-1-lo
    if k <= 5:
        need(hi*thi < 1, "first branch")
    else:
        need(lo*tlo > 1, "second branch")
    return 1-Q(1, k+lo), 1-Q(1, k+hi)


def new_table(data, pi):
    rows = data["root_rows"]
    need(len(rows) == len(data["basic"]["root_rows"]), "root list size")
    need(data["log_power"] == "2/(K+H)" and
         data["power"] == "1-1/(K+H)" and
         data["twice_q"] == "K-2+2H+min(H,(1+H)/(2q-H))",
         "rectangular formula")
    for row, basic in zip(rows, data["basic"]["root_rows"]):
        k, l, r, u, v = row
        need(k == basic[0] and all(type(z) is int for z in row), "matching K")
        lo, hi = Q(l, DEN), Q(r, DEN)
        power = new_root(k, lo, hi, pi)
        need(outward(*power, DEN) == (Q(u, DEN), Q(v, DEN)) and r < basic[1] and v < basic[3],
             "new powers beat basic powers")
        need(1-Q(1, k+hi) < Q(5*k-1, 5*k+4), "new power beats benchmark")
        if k == 3:
            need((u, v) == (710295264105953, 710295264105954) and
                 power[1] < Q(5, 7) and Q(2, k+hi) == 2*(1-power[1]) and
                 Q(579409471788092, DEN) < Q(2, k+hi) < Q(2, k+lo) <
                 Q(579409471788093, DEN), "record interval")
        if k == 5:
            need(lo < Q(1, 3) < hi and power[0] < Q(13, 16) < power[1] and
                 Q(2, 1-HALF) == k-2+3*Q(1, 3), "K five special case")
        print("SHARPER", k, "H_num", l, r, "u_num", u, v, "den", DEN)
    h = Q(2, 7)
    need(pi[1]**2 < 10 and h*(3+2*h) > 1 and
         10*h*(1+h+h*h) == Q(1340, 343) < 4, "no flat branch")


def identity_28(change=-1):
    # Polynomial variables X=H, Y=t. Clear the factor 1+t in the branch equality.
    H, t = linear(0, 1), linear(0, 0, 1)
    numerator = add(mul(H, t), linear(-1))
    direct = add(mul(H, add(t, linear(1))), linear(-1, -1))
    need(numerator == direct, "threshold identity")
    # Second branch logarithm after extracting v/W. Compare u powers.
    left = add(mul(linear(-1, 1), add(t, linear(1))), t)
    right = add(numerator, H)
    need(left == right, "branch powers")
    # At v^(t+1)=u the two branches differ by 0. At fixed u, exponent of v on
    # the first branch is Ht-1 after dividing W by the maximum w_j.
    first = add(mul(linear(-1), t, linear(1, -1)), t, linear(change))
    need(first == numerator, "aspect exponent")


def shape_algebra(d, h, t, exps, Mexp=20, shape_shift=0, cost_shift=0):
    # Logarithms to base two of a shape, never computed by a real logarithm.
    need(len(exps) == d and 0 < min(exps) <= max(exps) <= Mexp, "shape domain")
    q2 = 1+h+t
    A = d-1+3*h-q2
    need(q2 >= 2 and 0 < h < HALF and t > 0 and h*t != 1 and
         A == max(0, Q(h*t-1, t+1)), "shape assumptions")
    m = max(exps)
    u, v = Mexp-m, m-min(exps)
    W = d*m-sum(exps)
    D = max(u+v, 2*u-t*v)+shape_shift
    need(D >= max(Mexp-x for x in exps), "cross-coordinate drift")
    pivot = Q(u, 1+t)
    if v <= pivot:
        remainder = -A*u+(h*t-1)*v
    else:
        remainder = (-A+Q(h*t-1, 1+t))*u-h*(v-pivot)
    B = v-W+remainder
    need(B <= 0, "shape weight")
    base = q2*Mexp+sum(exps)-m+(h-q2)*m+(1-h)*D-(d+h)*Mexp
    fee = base+Mexp-D
    need(fee == -A*u-W+(2*u-D)*h and fee <= B, "base coupons")
    common = -A*u-W+(1-h)*(D-2*u)
    direct_better = alternative_better = 0
    for x in exps:
        w = m-x
        first = (q2-1)*Mexp+sum(exps)-x+(2-q2+h)*x+(1-h)*D-(d+h)*Mexp
        other = base+x+cost_shift
        need(first == common+w*t and other == common+u-w, "conditional coupon powers")
        need(min(t*w, u-w) <= min(t*v, t*pivot) and min(first, other) <= B,
             "conditional envelope")
        direct_better += first < other
        alternative_better += other < first
    # M=(T/L^(3+H))^(1/(d+1+H)).
    z = Q(1, d+1+h)
    need((d+h)*z == 1-z and 2*(1-(d+h)*z) == 2*z,
         "stronger log balance")
    return int(v <= pivot), int(v > pivot), direct_better, alternative_better


def shape_suite():
    identity_28()
    # These are points on the algebraic shape identities, not replacements for
    # the analytic H_q. The actual H_q is treated by the root intervals.
    parameters = [(2, Q(9, 20), Q(9, 10)), (3, Q(3, 8), Q(7, 4)),
                  (4, Q(1, 3), Q(8, 3))]
    for d in (5, 6, 7, 8):
        t = d-2+(Q(3, 5) if d == 5 else HALF)
        h = Q((t+2-d)*(t+1)-1, t+2)
        parameters.append((d, h, t))
    count, total = 0, (0, 0, 0, 0)
    for d, h, t in parameters:
        for exps in combinations_with_replacement((10, 12, 15, 17, 19, 20), d):
            total = vadd(total, shape_algebra(d, h, t, exps))
            count += 1
    need(min(total) > 0, "both shape and coupon branches")
    print("SHAPES cases small_aspect large_aspect direct_better alternative_better",
          count, *total)


def triangulation(d, end):
    vertices = list(product(range(end+1), repeat=d))
    simplices = []
    for corner in product(range(end), repeat=d):
        for order in permutations(range(d)):
            v = list(corner)
            path = [tuple(v)]
            for j in order:
                v[j] += 1
                path.append(tuple(v))
            simplices.append(tuple(path))
    return vertices, simplices


def allowed_labels(vertex, end):
    if 0 in vertex:
        return (vertex.index(0)+1,)
    return (0,)+tuple(i+1 for i, val in enumerate(vertex) if val < end)


def parity(d, end, simplices, colors):
    for vertex, color in colors.items():
        need(color in allowed_labels(vertex, end), "cube boundary colors")
    count = 0
    for simplex in simplices:
        need(len(simplex) == d+1 and all(max(ax)-min(ax) <= 1 for ax in zip(*simplex)),
             "neighbor shapes")
        if len({colors[v] for v in simplex}) == d+1:
            count += 1
    need(count % 2 == 1, "odd full simplices")
    return count


def color_suite():
    labelings = full = 0
    for d, end in [(2, 2), (2, 3), (3, 2), (4, 2)]:
        vertices, cells_ = triangulation(d, end)
        choices = [allowed_labels(v, end) for v in vertices]
        if d < 4:
            sequence = product(*choices)
        else:
            sequence = (tuple(opts[(i+seed*(i+1)) % len(opts)]
                              for i, opts in enumerate(choices)) for seed in range(12))
        for colors in sequence:
            full += parity(d, end, cells_, dict(zip(vertices, colors)))
            labelings += 1
    print("CUBES colorings full_simplices", labelings, full)


def bad_cube(boundary):
    d, end = 2, 1
    vertices, parts = triangulation(d, end)
    labels = {v: allowed_labels(v, end)[0] for v in vertices}
    if boundary:
        labels[(0, 0)] = 2
    else:
        parts = [cell for cell in parts if len({labels[v] for v in cell}) < 3]
    return parity(d, end, parts, labels)


def no_repeats(length):
    for m in range(1, length+1):
        for w in product((1, 2, 3), repeat=m):
            if all(x != y for x, y in zip(w, w[1:])):
                yield w


def departure(w, i, end):
    if i+1 == len(w):
        return end
    return 1 if w[i+1] > w[i] else -1


def weak(w, i, sign):
    return all((y-w[i])*sign >= 0 for y in w[i+1:])


def tag_chains(w, flags, last, erase_tags=False):
    state = {}
    paired = []
    for i, (x, used) in enumerate(zip(w, flags)):
        if not used:
            continue
        value = state.get(x, 0)
        if abs(value) <= 3:
            paired.append((i, (x, 0 if erase_tags else value)))
        s = departure(w, i, last)
        state[x] = s+value if s*value > 0 else s
    for j, (i, pair) in enumerate(paired):
        for s in (-1, 1):
            if weak(w, i, s):
                need(all((p > pair if s > 0 else p < pair) for _, p in paired[j+1:]),
                     "strict paired success")
    return len(paired)


def chain_suite():
    count = marks = 0
    for w in no_repeats(6):
        for mask in product((0, 1), repeat=len(w)):
            count += 1
            marks += tag_chains(w, mask, 1)
    need(count == 8190, "chain coverage")
    print("CHAINS inputs marked_entries", count, marks)


def censoring(ignore_coin=False):
    # A finite, unequal-mass input law with optional termination after each prefix.
    masses = {w: 1+sum((i+1)*x for i, x in enumerate(w)) for w in no_repeats(4)}
    original = {}
    for w, mass in masses.items():
        for i in range(len(w)):
            f = original.setdefault(w[:i+1], [0, 0, 0, 0, 0])
            f[0] += mass
            for j, s in enumerate((-1, 1)):
                f[1+j] += mass*weak(w, i, s)
                f[3+j] += mass*(HALF if i+1 == len(w) else int(departure(w, i, s) == s))
    atoms = {}
    for w, mass in masses.items():
        for terminal in (-1, 1):
            for flags in product((0, 1), repeat=len(w)):
                weight = Q(mass, 2)
                for i, marked in enumerate(flags):
                    f = original[w[:i+1]]
                    s = departure(w, i, terminal)
                    chance = Q(min(f[3:]), f[3+int(s > 0)])
                    if ignore_coin:
                        chance = Q(1)
                    weight *= chance if marked else 1-chance
                if not weight:
                    continue
                tag_chains(w, flags, terminal)
                for i, marked in enumerate(flags):
                    if marked:
                        hist = (w[:i+1], flags[:i+1])
                        row = atoms.setdefault(hist, [Q(0)]*5)
                        row[0] += weight
                        for j, s in enumerate((-1, 1)):
                            row[1+j] += weight*weak(w, i, s)
                            row[3+j] += weight*(departure(w, i, terminal) == s)
    for (prefix, mask), row in atoms.items():
        count, a, b, r, s = original[prefix]
        need(2*row[3] == 2*row[4] == row[0], "fair conditional direction")
        need(Q(row[1], row[0]) >= Q(a, 4*r) and Q(row[2], row[0]) >= Q(b, 4*s),
             "conditional weak success")
        # Test the price comparison for q=2, an actual Theorem 3 parameter.
        q = 2
        need(Q(2*min(r, s), count)*Q(row[1]*row[2], row[0]**2)**q >=
             Q(a*b, 16*count**2)**q, "censor pressure charge")
    return len(atoms)


def coupon_groups(ranks, mask, j, b, *, break_separation=False, double=False):
    # All candidates have a common transverse cell. This finite word checks
    # the implication for BOTH sizes, including the coarser primary size.
    D = 512
    factor = 1 if break_separation else 32*16
    S = factor*D*(j//b)
    need(j % b == 0 and min(ranks) >= 0 and max(ranks) < j, "coupon ranks")
    groups = {}
    for i, x in enumerate(ranks):
        if mask[i]:
            groups.setdefault(x % S, []).append((i, x//S))
    runs = 0
    for entries in groups.values():
        visible = []
        flags = {}
        for i, rank_ in entries:
            if not visible or rank_ != visible[-1]:
                visible.append(rank_)
                runs += 1
            x = ranks[i]
            for s in (-1, 1):
                qualifies = all(s*(y-x) >= -4*D*(j//b) for y in ranks[i+1:])
                high = all(s*(y//2-x//2) >= -8*D for y in ranks[i+1:])
                if high or qualifies:
                    need(all((r-rank_)*s >= 0 for k, r in entries if k > i),
                         "coupon weak implication")
                if qualifies and (x not in flags or double):
                    need(x not in flags, "one coupon per label")
                    flags[x] = i
    return runs


def coupons():
    total = 0
    j = 2**24
    for b in (j, j//2, j//4):
        gap = 32*512*(j//b)
        seq = (0, 0, gap, 2*gap, 2*gap+1, gap, 3*gap, 0)
        for bits in product((0, 1), repeat=len(seq)):
            total += coupon_groups(seq, bits, j, b)
    # For q=2 the bound (34) is exactly (p++p-) delta^3 <= 2(p+p-)^2.
    for i, a, b in product(range(1, 9), repeat=3):
        if i <= min(a, b):
            need((a+b)*i**3 <= 2*(a*b)**2, "conditional coupon exponent")
    print("COUPONS selected_runs", total)


def rounding(reverse=False, skip=False):
    # Partial debts give a purely rational way to minimize the exponential sum.
    # The incremental cost exp(max(0,z+1))-exp(max(0,z)) increases with z.
    count = clipped = nonzero = 0
    for size in (8, 17, 32):
        tau = Q(1, 2*size)
        debt = [Q(0)]*size
        interval_min = [Q(0)]*size
        cumulative = [Q(0)]*size
        for i in range(192):
            raw = [(5*i+i*j+3*j*j+4) % 19 for j in range(size)]
            lam = [Q(x, sum(raw)) for x in raw]
            good = [j for j in range(size) if lam[j] >= tau]
            clipped += len(good) < size
            need(sum(lam[j] for j in good) >= HALF, "discarded mass")
            forward = [debt[j]-4*lam[j] for j in range(size)]
            choice = (max if reverse else min)(good, key=lambda j: (forward[j], j))
            need(max(0, forward[choice]+1) <= max(0, min(forward[j] for j in good)+1),
                 "debt minimizer")
            if skip:
                choice = next((j for j in range(size) if j not in good), choice)
            need(lam[choice] >= tau, "opening mass")
            for j in range(size):
                change = int(j == choice)-4*lam[j]
                cumulative[j] += change
                interval_min[j] = min(cumulative[j], interval_min[j])
                debt[j] = max(0, debt[j]+change)
                need(debt[j] == cumulative[j]-interval_min[j], "all-interval debt")
                # exp(debt) <= size*(i+2), so debt <= ceil(log2(size*(i+2))).
                need(debt[j] <= (size*(i+2)-1).bit_length(), "debt size")
                nonzero += debt[j] > 0
                count += 1
    need(nonzero > 0 and clipped > 0, "debt coverage")
    return count, clipped, nonzero


def phi(n, z, kink=1):
    return z*z if abs(z) <= n else 2*n*abs(z)-kink*n*n


def rectangular_guard(n, D, signed, sigma, mean_minus_price, *, use_sign=True, cap=True):
    if abs(signed) <= 1:
        return False
    orientation = -1 if use_sign and signed < 0 else 1
    size = min(n, abs(signed)) if cap else n
    return orientation*sigma*mean_minus_price*size <= -D


def local_phi(n, D, z, s, mean, p, targeted, *, kink=1):
    derivative = 2*max(-n, min(z, n))
    change = Q(0)
    need(0 <= mean <= 1 and 0 <= p <= 1, "admissible Bernoulli")
    for y, mass in [(0, 1-mean), (1, mean)]:
        step = s*(y-p)
        val = phi(n, z+step, kink)-phi(n, z, kink)
        need(val <= derivative*step+step**2, "quadratic tangent")
        change += mass*val
    if targeted:
        need(rectangular_guard(n, D, z, s, mean-p), "target condition")
        need(change <= 1-2*D, "expected primary potential")
    else:
        need(0 <= s*(mean-p) <= Q(2, n) and change <= 5,
             "expected secondary potential")
    return change


def potential_suite(use_sign=True, cap=True, kink=1):
    tested = crosses = 0
    for n in (2**13, 2**14):
        M, D = 2**14, 512*(2**14//n)
        # Shapes (n,M), pivot 0. The other cell is 1/8 in both shapes.
        x = Q(3, 8)
        for s in (-1, 1):
            p = x+Q(2 if s < 0 else -1, n)
            for value in [Q(0), Q(1), n-Q(1, 4), Q(n), n+Q(1, 4), 2*n]:
                for z in (-value, value):
                    local_phi(n, D, z, s, x, p, False, kink=kink)
                    tested += 1
            # Candidates with first coordinate 0 and 1/8 have the same chart.
            for signed in (s*2*n, s*(n-HALF)):
                ok = rectangular_guard(n, D, signed, s, -p, use_sign=use_sign, cap=cap)
                need(ok, "both realized signs")
                local_phi(n, D, signed, s, 0, p, True)
                tested += 1
        small = rectangular_guard(n, D, Q(100), 1, -x, use_sign=use_sign, cap=cap)
        need(not small, "small-balance distance")
        b = n//2
        z = b-Q(1, 4)
        p = x-Q(1, n)
        if rectangular_guard(n, D, z, 1, Q(1, 8)-p):
            local_phi(n, D, z, 1, Q(1, 8), p, True)
            need(1 < z < b < z+1-p and Q(1, 8)-p <= -Q(D, n), "primary crossing")
            crosses += 1
    need(crosses, "primary crossing coverage")
    return tested, crosses


def rectangular_trace(keep_threshold=True):
    # Actual aggregate updates for the balance-dependent guard. M=n on both axes.
    # The outcome in each correction block is always zero on the primary axis.
    n, D = 2**14, 512
    x = (HALF, Q(3, 8), Q(1, 8))
    p = drift_cell(x, n, (1, 1))
    placements = 3*n*n
    z = [placements*(x[j]-p[j]) for j in (1, 2)]
    need(z == [3*n, 3*n], "rectangular initialization")
    counts = []
    for j in (0, 1):
        l, price_j = 1-j, p[j+1]
        candidate = xyz(0, n//8, n) if j == 0 else xyz(3*n//8, 0, n)
        need(chart(candidate)[0] == chart(x)[0] == 0 and candidate[l+1] == x[l+1],
             "rectangular targeting row")
        # At fixed mean zero on target j the eligibility threshold is D/price_j.
        stop = Q(D, price_j)
        need(1 < stop < n < z[j], "interior variable guard")
        steps = Q(z[j]-stop, price_j).__ceil__()
        old = z[j]
        z[j] -= steps*price_j
        counts.append(steps)
        active = lambda bal: rectangular_guard(n, D, bal, 1, -price_j, cap=keep_threshold)
        need(active(old) and active(z[j]+price_j) and not active(z[j]),
             "last guarded correction")
        count_other = (steps*candidate[l+1]).__floor__()
        need(0 <= count_other <= steps, "integer outcome block")
        z[l] += count_other-steps*p[l+1]
        need(abs(count_other-steps*candidate[l+1]) < 1, "cycle residual")
    for j, balance in enumerate(z):
        need(2 < balance < n, "small terminal case")
        b = 2**((balance*HALF).__floor__().bit_length()-1)
        need(b <= balance*HALF and balance < 4*b, "dyadic terminal scale")
        # A putative further placement of the first correction candidate kills
        # the full-width directional witness but preserves the smaller coupon.
        if j == 0:
            gap = n*x[j+1]
            need(gap > 4*D and gap <= Q(4*D*n, b), "coupon tolerance change")
    return placements, counts, tuple(str(v) for v in z)


def rectangular_tests(pi, data):
    new_table(data, pi)
    shape_suite()
    color_suite()
    chain_suite()
    print("SHORT_TAGS paths skips", *short_tags())
    print("SCALE Taylor_and_shell_cases", scale_suite())
    print("CENSOR marked_histories", censoring())
    coupons()
    print("ROUND interval_debts discard_steps positive_debts", *rounding())
    print("QUADRATIC expectation_checks targeted_crossings", *potential_suite())
    print("RECTANGULAR placements corrections balances", *rectangular_trace())


def bin_factors(p):
    # B=2^-l, largest weak probability in [2^a delta, 2^(a+1) delta).
    # Work directly on the exponents of two, before summing the two series.
    p = Q(p)
    need(p-1 > 0 and p > 0, "geometric ratios")
    for a in (0, 1, 3, 12):
        for l in (1, 2, 10):
            reach_exp = -l
            probability_exp = a+l
            first = -reach_exp-p*probability_exp
            need(first == -(p-1)*l-p*a and first+a == -(p-1)*(l+a),
                 "bin factor exponents")


def short_tags(back=4):
    total = 0
    for signs in product((-1, 1), repeat=10):
        tag, skipped = 0, set()
        for i, s in enumerate(signs):
            if abs(tag) > 3:
                first = i-back
                need(first >= 0 and first not in skipped and len(signs[first:i]) == 4
                     and len(set(signs[first:i])) == 1, "skip injection")
                skipped.add(first)
            tag = s+tag if s*tag > 0 else s
        total += len(skipped)
        # Realize those marked departures by alternating returns to rank 2.
        w = tuple(z for s in signs for z in (2, 2+s))
        mask = (1, 0)*len(signs)
        need(tag_chains(w, mask, 1) == len(signs)-len(skipped), "short paired tags")
    need(0 < total and 8*total <= 10*2**10, "four equal signs")
    for exponent in [Q(1001, 1000), Q(7, 6), 2, 5]:
        bin_factors(exponent)
    return 2**10, total


def slope_algebra(coefficient=2):
    # q^2 -(q-1)^2 = 2q-1 determines -H'(q)=1/(pi*q*sqrt(2q-1)).
    x = linear(0, 1)
    y = add(x, linear(-1))
    need(add(mul(x, x), mul(linear(-1), y, y)) == linear(-1, coefficient),
         "slope radical identity")


def scale_suite(polarity=-1):
    slope_algebra()
    # Exact identities in the log coordinates used in (28a) and (29).
    # The rational choices of eta, h, t exercise the uniform algebra only.
    tested = 0
    for h, t in ((Q(9, 20), Q(9, 10)), (Q(1, 3), Q(8, 3)),
                 (Q(11, 35), Q(18, 5)), (Q(1, 6), Q(33, 2))):
        alpha = Q(0) if h*t < 1 else Q(1, 1+t)
        need(1+alpha >= 1 and 2-t*alpha >= 1, "continuous slopes")
        N = 32
        for eta, z in product((Q(1, 4), Q(1, 100)), (-2, 0, 1, 4)):
            smooth_prev = {}
            for X in range(N+1):
                Y = (alpha*X).__floor__()+z
                if not 0 <= Y <= N-X:
                    continue
                ybar = alpha*X+z
                Z = max(X+Y, 2*X-t*Y)
                Zbar = max(X+ybar, 2*X-t*ybar)
                need(abs(Z-Zbar) <= max(1, t), "rounded logarithmic displacement")
                for mode in (0, 1):
                    a, abar = X+mode*Y, X+mode*ybar
                    slope = 2*a-eta*(N-a-Z)
                    smooth = (2+eta)*abar+eta*Zbar-eta*N
                    need(abs(smooth-slope) <= 2+eta+eta*max(1, t),
                         "slope approximation")
                    if mode in smooth_prev:
                        prev = smooth_prev[mode]
                        need(smooth-prev[1] >= 2*(X-prev[0]), "shell separation")
                    smooth_prev[mode] = X, smooth
                    need(0 <= a <= N and 0 <= Z <= 2*N and abs(slope) <= (2+2*eta)*N,
                         "scale derivative support")
                    C = Q(4)
                    kappa = Q(1, 128)
                    shift = polarity*kappa*Q(slope, N)
                    c = HALF*kappa
                    need(slope*shift+C*N*shift**2 <= -Q(c*slope**2, N) and
                         c*(2+2*eta)**2 <= 1, "scale gain sign")
                    tested += 1
    return tested


if __name__ == "__main__":
    main()
