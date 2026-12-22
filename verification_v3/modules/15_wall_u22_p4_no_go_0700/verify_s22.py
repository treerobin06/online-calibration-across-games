"""Read-only exact checker for the rational certificate and finite examples."""
from collections import defaultdict
from copy import deepcopy
from fractions import Fraction as Q
from itertools import product
from math import ceil, factorial
from pathlib import Path
import json
import re
import sys


class Invalid(Exception):
    pass


def require(test, msg):
    if not test:
        raise Invalid(msg)


def unique(pairs):
    d = {}
    for k, v in pairs:
        require(k not in d, "duplicate key " + k)
        d[k] = v
    return d


def read(path):
    data = Path(path).read_text(encoding="utf-8")
    skeleton = re.sub(r'"(?:[^"\\]|\\.)*"', "", data)
    require(re.fullmatch(r"[\s,\[\]{}:]*", skeleton) is not None,
            "only objects, arrays and quoted values accepted")
    return json.loads(data, object_pairs_hook=unique)


def rational(value):
    require(type(value) is str and re.fullmatch(r"-?\d+(?:/[1-9]\d*)?", value),
            "invalid rational")
    q = Q(value)
    require(str(q) == value, "noncanonical rational " + value)
    return q


def keys(section, required):
    require(type(section) is dict and set(section) == set(required.split()),
            "unexpected keys, expected " + required)


def atan_sum(x, n):
    return sum((-1)**i*x**(2*i+1)/(2*i+1) for i in range(n))


def trigonometry(h, moments):
    x, y = Q(1, 5), Q(1, 239)
    d = 2*x/(1-x*x)
    require(d < 1, "quadrant before doubling")
    z = 2*d/(1-d*d)
    require(z > y and (z-y)/(1+z*y) == 1, "Machin tangent")
    lo = 16*atan_sum(x, 12) - 4*atan_sum(y, 5)
    hi = 16*atan_sum(x, 13) - 4*atan_sum(y, 4)
    bound = Q(314159, 100000)
    require(3 < bound < lo < hi < Q(22, 7), "pi bracket")
    w = h*bound
    require(0 < w < h*hi < Q(3, 2), "cosine argument")
    upper = sum((-1)**j*w**(2*j)/factorial(2*j) for j in range(7))
    require(upper > 0, "positive cosine upper bound")
    gaps = []
    for alpha, gamma in moments:
        require(min(alpha, gamma) > 1 and abs(alpha-gamma) < 1, "moment domains")
        p_left, p_right = alpha/(alpha+gamma-1), gamma/(alpha+gamma-1)
        s = p_left+p_right
        require(Q(1, 2) < min(p_left, p_right) <= max(p_left, p_right) < 1,
                "excursion powers")
        require(1/s+1/(alpha+gamma) == 1 and p_left/(s-1) == alpha
                and p_right/(s-1) == gamma, "weighted insertion identity")
        factor = (1/p_left-1)*(1/p_right-1)
        require(factor == (1-1/alpha)*(1-1/gamma) > upper**2, "angle condition")
        gaps.append((factor-upper**2)*10**12//1)
    return gaps


def endpoint_rows(h, moments, knots, priorities):
    """Compute the powers directly from the two rank counts and the prices."""
    (q, q2), (a, gamma), (a_alt, gamma_alt) = moments
    require(q == q2 and gamma == 2, "symmetric and strong moments")
    c = 1-h
    rows = {}
    for i, p in enumerate(priorities):
        require(1 <= p <= Q(8, 5) and c*p < 1, "activation summability")
        for aspect, d, e, g in knots[i:i+2]:
            require(d >= 1+aspect and e > 0, "fine transverse bound")
            require(g-1 <= d <= g and g-1-aspect <= e <= g, "strong range")
            require(g <= d+e, "exceptional transverse bound")
            # log_u M is independent of log_u v. Check two evaluations
            # to certify this affine coefficient, as well as the intercept.
            key = str(aspect)+"@"+str(p)
            for w in [5+aspect, 6+aspect]:
                m = w-1
                n = (m, m-aspect)
                widths = (d, e)
                expt = (Q(1), p)
                delta = (n[0]-w, n[1]-w)

                def runs(j, spacing, power):
                    return n[1-j]+h*n[j]+c*spacing-power*delta[j]

                def exceptional(spacing):
                    return runs(0, spacing, a)-gamma*(delta[0]+e)

                prices = [n[j]+delta[j]+runs(j, widths[j], 2*q) for j in [0, 1]]
                prices += [n[1]+exceptional(d), w-g+runs(0, d, 2*q)]
                for j in [0, 1]:
                    k = 1-j
                    require(n[j]-widths[j] <= w-g, "targeted remainder")
                    ratio = expt[k]/expt[j]
                    alpha, beta = (a, gamma) if ratio >= 1 else (a_alt, gamma_alt)
                    # Corrected endpoint B = (b A G / D_j)^{1/r_j} in (26a).
                    # Compare both branches separately including the factors 1/b.
                    for spacing, scale in [(widths[k]+(g-widths[j])*ratio, ratio),
                                           (g+n[k]-n[j], Q(1))]:
                        require(2-beta+c*(scale-1) >= 0, "posterior bands")
                        require(c*scale-expt[j] < 0, "source scales")
                        prices.append(w-widths[j]+runs(k, spacing, alpha))
                prices.append(w-d+exceptional(g))
                slack = [(2+h)*w-cost for cost in prices]
                require(min(slack) > 0, "shape budget exceeded")
                if key in rows:
                    require(rows[key] == slack, "mesh coefficient mismatch")
                rows[key] = slack
    # Large aspect regime. At its left edge check both factors and then
    # use exact negative slopes for their ratios to the budget.
    edge = knots[-1][0]
    budget = 3+h-2*q+edge
    rows["large"] = [budget-c*(1+edge), budget-(1-edge)-c*(1+edge)]
    require(min(rows["large"]) > 0 and max(c-1, c-2) < 0, "large aspect bound")
    require(0 < h < Q(1, 2), "scalar range")
    return rows



def db(z, w, b):
    """Directed convex remainder in (7)."""
    def fd(v):
        r = max(Q(0), v-b/4)
        u = min(r, 7*b/4)
        return u*(2*r-u), 2*u
    val, deriv = fd(z)
    return fd(w)[0]-val-deriv*(w-z)


def martingale_checks():
    domain = [Q(i, 16) for i in range(-16, 17)]
    tested = 0
    for x, y in product(domain, repeat=2):
        if x == y:
            continue
        b = Q(1)
        while b > max(abs(x), abs(y)):
            b /= 2
        rem = db(x, y, b)+db(-x, -y, b)
        require(64*rem >= (x-y)**2, "martingale remainder")
        tested += 1
    # A pre-action tree with an early adverse stop and two success leaves.
    # At the first child the process is stopped, and the other child branches.
    root, stop, live, leaf1, leaf2 = map(Q, ["3/16", "0", "1/4", "-1/2", "1"])
    r = Q(3, 4)
    require(root == (1-r)*stop+r*live and live == (leaf1+leaf2)/2, "posterior law")
    for b in [Q(1), Q(1, 2), Q(1, 4), Q(1, 8)]:
        e = (1-r)*db(root, stop, b)+r*(db(root, live, b)
             +(db(live, leaf1, b)+db(live, leaf2, b))/2)
        left = e+db(Q(0), root, b)
        right = r*(db(Q(0), leaf1, b)+db(Q(0), leaf2, b))/2
        require(left == right and 0 <= e <= 4*b*r, "stopped identity")
    return tested


def integer_power_ceil(value):
    require(type(value) is int and value >= 1, "positive integer needed")
    return 1 << (value-1).bit_length()


def correction_example(k0, knots):
    """Two exact geometric probes at the breakpoint with r_f=r_l=1."""
    aspect, d, e, g = knots[1]
    # The powers are integral at this scale, so no numerical roots are used.
    power = 400
    def lift(a):
        value = power*a
        require(value.denominator == 1, "nonintegral exponent in example")
        return value.numerator
    u, v, M = 1 << power, 1 << lift(aspect), 1 << 1600
    n = (M//u, M//(u*v))
    D = (k0 << lift(d), k0 << lift(e))
    G = k0 << lift(g)
    i = (n[0]//4, n[1]//4)
    origin = tuple(Q(i[j], n[j]) for j in [0, 1])
    p = tuple(Q(i[j]-1, n[j]) for j in [0, 1])
    delta = (Q(n[0], M), Q(n[1], M))
    # First a weak correction in f. Its old price is outside the later l-row.
    R = 4*D[0]
    require(R % integer_power_ceil(D[0]) == 0 and R < G, "small row test")
    B = R//D[0]
    b = Q(1, 2)
    W = max(B*D[1], Q(B*D[0]*n[1], n[0]))
    P = integer_power_ceil(ceil(2**12*W/b))
    w = (origin[0]+Q(R, n[0]), origin[1])
    nxt = (w[0], w[1]-Q(P, n[1]))
    drift = -(w[0]-p[0])*delta[0]+(w[1]-p[1])*b
    require(1024*b <= R*delta[1], "full row gate")
    require(R <= -16*M*drift and -M*drift < G, "row discount")
    require(abs(nxt[0]-p[0]) > Q(5, n[0]), "genuine transverse offset")
    threshold = (Q(8*B*G, M)+abs(nxt[0]-p[0]))/(p[1]-nxt[1])
    require(0 < threshold < b/4, "transverse exit")
    for s, trans in product([-1, 1], repeat=2):
        displacement = -s*(p[1]-nxt[1])
        cost = s*b/4*displacement+trans*(nxt[0]-p[0])
        require(-M*cost > 8*B*G, "missing general test")
    # Now an exceptional l separation. Coordinate f blocks the row correction.
    r = D[1]
    exc = (origin[0], origin[1]+Q(r, n[1]))
    sep = 2**16*D[0]
    future = (exc[0]-Q(sep, n[0]), exc[1])
    angle = Q(r, 1024*u)
    require(0 < 2*angle < Q(1, 4), "example not exceptional")
    upper = (Q(4*G, M)+abs(future[1]-p[1]))/(p[0]-future[0])
    require(0 < upper <= angle/2, "exceptional suppression")
    for point in [origin, w, nxt, p, exc, future]:
        require(0 < min(point) and sum(point)+max(point) < 1, "interior chart")
    return list(map(str, [power, M.bit_length()-1, R.bit_length()-1,
                          B, P.bit_length()-1, threshold*2**40//1,
                          angle, upper*2**80//1]))



def labels_and_profiles():
    """Enumerate the full placement part of (8)-(15) on the zero nonpivot cell."""
    sizes = [32, 64, 128, 256]
    sides = list(product([-1, 1], repeat=2))
    shapes = list(product(sizes, repeat=2))
    catalogue = list(product(shapes, sides))
    profiles = []
    for n in shapes:
        neigh = [r for r in shapes if all(max(m, s) <= 2*min(m, s) for m, s in zip(n, r))]
        axes = []
        for j in [0, 1]:
            # Positive corner witnesses have price zero in component j,
            # independent of the other sign. Their multiplicity is retained.
            opts = []
            for r in neigh:
                if r[j] == 32:
                    opts.append((r, None))
                elif r[j] < 128:
                    for other_sign, plus_other_sign in product([-1, 1], repeat=2):
                        sig = (-1, other_sign) if j == 0 else (other_sign, -1)
                        opts.append((r, (r, sig)))
            axes.append(opts)
        for (r, p), (s, w) in product(*axes):
            if all(max(x, y) <= 2*min(x, y) for x, y in zip(r, s)):
                for sig in sides:
                    profiles.append(((n, sig), p, w))
    return catalogue, profiles


def exact_response():
    """Solve and substitute an exact two-round fixed point of the rule.
    Opponent always chooses the pivot, so both means are the third vertex.
    """
    M = 256
    catalogue, patterns = labels_and_profiles()
    prices = {p: tuple(Q(2 if sign < 0 else 0, n) for sign, n in zip(p[1], p[0]))
              for p in catalogue}

    def sign_law(probs):
        return {p: tuple(1-2*probs.get(p, Q(0)) if w else Q(1) for w in prices[p])
                for p in catalogue}

    def draw(Z):
        weight = defaultdict(Q)
        placement = {}
        negative = {}
        for p in catalogue:
            d = -sum(w*z for w, z in zip(prices[p], Z[p]))
            require(-M*d < 2**16, "unexpected general correction")
            m = M*(d+sum(abs(z)/n for z, n in zip(Z[p], p[0])))
            placement[p] = min(Q(1), max(Q(0), (48-m)/24))
            for j in [0, 1]:
                negative[p, j] = min(Q(1), max(Q(0), (-M*Z[p][j]/p[0][j]-2)/2))
        # All main cell differences are zero. Hence each priority is 1.
        for p, v, w in patterns:
            quality = min(placement[p],
                          negative[v, 0] if v else Q(1),
                          negative[w, 1] if w else Q(1))
            if quality > Q(1, 2):
                weight[p] += (quality-Q(1, 2))/2
        total = sum(weight.values())
        require(total > 0, "no positive pattern")
        return {p: val/total for p, val in weight.items()}

    first = draw(sign_law({}))
    seen = defaultdict(Q)
    ec = Q(0)
    histories = 0
    for old, pi in first.items():
        second = draw(sign_law({old: Q(1)}))
        used = dict(second)
        used[old] = Q(1)
        require(draw(sign_law(used)) == second, "incorrect last-stage fixed point")
        for p, val in used.items():
            seen[p] += pi*val
        for new, pj in second.items():
            histories += 1
            physical = defaultdict(lambda: [Q(0), Q(0), Q(0)])
            for p in [old, new]:
                price = prices[p]+(1-sum(prices[p]),)
                for j in range(3):
                    physical[price][j] += int(j == 2)-price[j]
            ec += pi*pj*sum(abs(v) for bal in physical.values() for v in bal)
    require(draw(sign_law(seen)) == first, "incorrect root fixed point")
    return list(map(str, [len(first), histories, ec]))



def check_geometry(k0):
    # Worst-case constants in (14)-(18), (24)-(26) and the endpoint clipping.
    require(k0 == 2**16, "K0 mismatch")
    require(Q(1, 3) > Q(4, 32), "pivot is not positive")
    require(24 < 48 and 8+4 <= Q(24, 2), "corner quality")
    require((1-Q(5, k0))/8-Q(5, 512) >= Q(1, 16), "row drift (16)")
    require(1-Q(5, k0)-Q(40, 512) >= Q(1, 2), "row drift (24)")
    require(Q(9, 1000) < Q(1, 4), "targeted variation drift")
    require(Q(1, 64) <= Q(1, 32), "transverse drift")
    require((12+Q(5, k0))/(2**12-Q(5, k0)) < Q(1, 4), "suppression (26)")
    require((4+(1+Q(5,k0))/k0)/(2**16-Q(5,k0)) <= Q(1,2048),
            "exceptional suppression constant")
    require(2**8 < 4**5 and 2**8 < 8**5, "dyadic row scaling")
    require(8**(5+8) < (2**12)**5, "rank divisibility")
    require(Q(1, 8)**2 == Q(1, 64), "directed remainder segment")
    require(Q(1, 2)**4*2 == Q(1, 8), "departures")



def integer_compare_pow(base, num, den):
    """Return base^(num/den) comparison helper through common integer powers."""
    require(type(base) is int and base > 0 and type(num) is int and type(den) is int and den > 0,
            "bad integer power")
    return pow(base, num), den


def poisson_valley_check(moments):
    """Exact counterexample to replacing the Gaussian valley by an exponential/Poisson valley.

    At a free middle column with independent two-sided Laplace increments, take
    A=B=2^(-(m+1)) and J=2^(-(2m+3)).  The tempting q-superbilinear
    replacement J <= C(AB)^q fails for q>1: the exact ratio grows by
    2^(2q-2) per m.  We check an integer-power witness and the positive
    growth exponent, without evaluating a root or a float.
    """
    q = moments[0][0]
    require(q > 1, "Poisson test requires q>1")
    num, den = q.numerator, q.denominator
    m0 = 2
    # J^den > (A B)^(num) at m=2.
    J = 1 << (2*m0+3)
    AB = 1 << (2*(m0+1))
    require(pow(AB, num) > pow(J, den), "Poisson valley did not fail at witness")
    # Written as an exponent gap, the ratio multiplies by 2^(2q-2)>1.
    require(2*num-2*den > 0, "Poisson ratio is not increasing")
    return [str(m0), str(num), str(den), "FAIL_UNIFORM_SUPERBILINEAR"]


def off_row_transfer_3_2(k0, knot):
    """Exact off-row transfer probe with a 3/2-priority transverse scale."""
    aspect, d, e, g = knot
    power = 400
    def lift(a):
        value = power*a
        require(value.denominator == 1, "nonintegral exponent in transfer")
        return value.numerator
    u, v, M = 1 << power, 1 << lift(aspect), 1 << 1600
    n = (M//u, M//(u*v))
    D = (k0 << lift(d), k0 << lift(e))
    G = k0 << lift(g)
    i = (n[0]//4, n[1]//4)
    origin = tuple(Q(i[j], n[j]) for j in [0, 1])
    p = tuple(Q(i[j]-1, n[j]) for j in [0, 1])
    b = Q(1, 2)
    R = 4*D[0]
    # B=4 is a square, so B^(3/2)=8 is an exact integer.
    B = 4
    Bpow = 8
    W = max(Bpow*D[1], Q(Bpow*D[0]*n[1], n[0]))
    P = integer_power_ceil(ceil(2**12*W/b))
    require(Q(3,2)*(1-Q(2039,5000)) < 1, "3/2 priority not summable")
    require(P >= 8*Bpow*D[1], "off-row rank spacing")
    require(P >= 8*Bpow*D[0]*Q(n[1], n[0]), "off-row transverse spacing")
    w = (origin[0]+Q(R, n[0]), origin[1])
    nxt = (w[0], w[1]-Q(P, n[1]))
    threshold = (Q(8*Bpow*G, M)+abs(nxt[0]-p[0]))/(p[1]-nxt[1])
    require(0 < threshold < b/4, "3/2 transverse exit")
    for s, trans in product([-1, 1], repeat=2):
        displacement = -s*(p[1]-nxt[1])
        cost = s*b/4*displacement+trans*(nxt[0]-p[0])
        require(-M*cost > 8*Bpow*G, "3/2 missing general test")
    return [str(power), str(M.bit_length()-1), str(R.bit_length()-1),
            str(Bpow), str(P.bit_length()-1), str(threshold*2**40//1)]



def integer_compare_pow(base, num, den):
    """Return base^(num/den) comparison helper through common integer powers."""
    require(type(base) is int and base > 0 and type(num) is int and type(den) is int and den > 0,
            "bad integer power")
    return pow(base, num), den


def scalar_wall_check():
    """Exact h<=2/5 obstruction for the retained first-row ledger."""
    h = Q(2, 5)
    # First-row slack is 2(1+h-q), so positivity would force q<7/5.
    q_ceiling = 1+h
    # pi<22/7 gives x=pi h < 44/35.  The alternating degree-10
    # polynomial is below cos(x) on this interval, and its square is exact.
    x = Q(44, 35)
    lower = sum((-1)**j*x**(2*j)/factorial(2*j) for j in range(6))
    require(lower > 0 and lower**2 > (Q(2, 7))**2, "scalar wall witness")
    # Therefore the symmetric angle condition fails for every q<7/5.
    return [str(h), str(q_ceiling), str(lower), "NO_GO_H_LE_2_5"]


def poisson_valley_check(moments):
    """Exact counterexample to replacing the Gaussian valley by an exponential/Poisson valley.

    At a free middle column with independent two-sided Laplace increments, take
    A=B=2^(-(m+1)) and J=2^(-(2m+3)).  The tempting q-superbilinear
    replacement J <= C(AB)^q fails for q>1: the exact ratio grows by
    2^(2q-2) per m.  We check an integer-power witness and the positive
    growth exponent, without evaluating a root or a float.
    """
    q = moments[0][0]
    require(q > 1, "Poisson test requires q>1")
    num, den = q.numerator, q.denominator
    m0 = 2
    # J^den > (A B)^(num) at m=2.
    J = 1 << (2*m0+3)
    AB = 1 << (2*(m0+1))
    require(pow(AB, num) > pow(J, den), "Poisson valley did not fail at witness")
    # Written as an exponent gap, the ratio multiplies by 2^(2q-2)>1.
    require(2*num-2*den > 0, "Poisson ratio is not increasing")
    return [str(m0), str(num), str(den), "FAIL_UNIFORM_SUPERBILINEAR"]


def off_row_transfer_3_2(k0, knot):
    """Exact off-row transfer probe with a 3/2-priority transverse scale."""
    aspect, d, e, g = knot
    power = 400
    def lift(a):
        value = power*a
        require(value.denominator == 1, "nonintegral exponent in transfer")
        return value.numerator
    u, v, M = 1 << power, 1 << lift(aspect), 1 << 1600
    n = (M//u, M//(u*v))
    D = (k0 << lift(d), k0 << lift(e))
    G = k0 << lift(g)
    i = (n[0]//4, n[1]//4)
    origin = tuple(Q(i[j], n[j]) for j in [0, 1])
    p = tuple(Q(i[j]-1, n[j]) for j in [0, 1])
    b = Q(1, 2)
    R = 4*D[0]
    # B=4 is a square, so B^(3/2)=8 is an exact integer.
    B = 4
    Bpow = 8
    W = max(Bpow*D[1], Q(Bpow*D[0]*n[1], n[0]))
    P = integer_power_ceil(ceil(2**12*W/b))
    require(Q(3,2)*(1-Q(2039,5000)) < 1, "3/2 priority not summable")
    require(P >= 8*Bpow*D[1], "off-row rank spacing")
    require(P >= 8*Bpow*D[0]*Q(n[1], n[0]), "off-row transverse spacing")
    w = (origin[0]+Q(R, n[0]), origin[1])
    nxt = (w[0], w[1]-Q(P, n[1]))
    threshold = (Q(8*Bpow*G, M)+abs(nxt[0]-p[0]))/(p[1]-nxt[1])
    require(0 < threshold < b/4, "3/2 transverse exit")
    for s, trans in product([-1, 1], repeat=2):
        displacement = -s*(p[1]-nxt[1])
        cost = s*b/4*displacement+trans*(nxt[0]-p[0])
        require(-M*cost > 8*Bpow*G, "3/2 missing general test")
    return [str(power), str(M.bit_length()-1), str(R.bit_length()-1),
            str(Bpow), str(P.bit_length()-1), str(threshold*2**40//1)]


def validate(doc, slow):
    keys(doc, "model status parameters bound checks proof verifier")
    require(doc["model"] == "simultaneous_ternary_exact_price_vector_l1", "model")
    require(doc["proof"] == "PROOFS.md" and doc["verifier"] == "verify_s22.py", "artifact names")
    p, b, c = doc["parameters"], doc["bound"], doc["checks"]
    keys(p, "h h0 moments K0 knots priorities")
    keys(b, "power inner_power log_power inner_log_power power_floor_1e15 strict_tier_1_margin tier_thresholds tiers_proved")
    keys(c, "certificates martingale_pairs off_row_example off_row_transfer_3_2 poisson_valley scalar_wall fixed_point_example")
    h, h0, k0 = [rational(p[key]) for key in ("h", "h0", "K0")]
    moments = [tuple(map(rational, row)) for row in p["moments"]]
    require(len(moments) == 3 and all(len(row) == 2 for row in moments), "moment list")
    knots = [tuple(map(rational, row)) for row in p["knots"]]
    priorities = list(map(rational, p["priorities"]))
    require(len(knots) == 6 and all(len(r) == 4 for r in knots), "six-knot interpolation data")
    require(all(knots[i][0] < knots[i+1][0] for i in range(len(knots)-1)), "aspect ordering")
    require(len(priorities) == 5, "priority count")
    require(0 < h0 < h < Q(1, 2), "parameter domains")
    check_geometry(k0)
    certificates = {}
    for arg in [h, h0]:
        gaps = trigonometry(arg, moments)
        expected = endpoint_rows(arg, moments, knots, priorities)
        certificates[str(arg)] = {
            "squared_angle_margin_floor_1e12": list(map(str, gaps)),
            "shape_slacks": {key:list(map(str, val)) for key, val in expected.items()}
        }
    require(certificates == c["certificates"], "angle and shape certificates")
    require(h == Q(2039,5000) and h0 == Q(40779,100000), "wrong overhead parameters")
    require(moments == [(Q(7,5), Q(7,5)), (Q(299,250), Q(2)),
                        (Q(123,100), Q(1777,1000))], "wrong moments")
    expected_knots = [
      (Q(0),Q(1),Q(1),Q(2)),
      (Q(7,40),Q(47,40),Q(363,400),Q(383,200)),
      (Q(49,160),Q(209,160),Q(6559,8000),Q(931,500)),
      (Q(7,16),Q(23,16),Q(2929,4000),Q(1809,1000)),
      (Q(91,160),Q(251,160),Q(5157,8000),Q(439,250)),
      (Q(7,10),Q(17,10),Q(557,1000),Q(1703,1000))]
    require(knots == expected_knots and priorities == [Q(1),Q(8,5),Q(8,5),Q(8,5),Q(8,5)], "wrong P4 shape parameters")
    g = 1-1/(3+h)
    require((2+h)*(1-g) == g == rational(b["power"]), "balance")
    require(10**15*g // 1 == rational(b["power_floor_1e15"]) and (10**15*g).denominator > 1, "strict decimal bracket")
    require((2+h0)/(3+h0) == rational(b["inner_power"]) < g, "log absorption")
    require(rational(b["inner_log_power"]) == 8 and rational(b["log_power"]) == 0, "logarithmic exponents")
    thresholds = [Q(708,1000), Q(7,10), Q(69,100)]
    require(b["tier_thresholds"] == list(map(str, thresholds)), "target thresholds")
    require(thresholds[0]-g == rational(b["strict_tier_1_margin"]) > 0, "tier 1")
    require(g < Q(70656,100000) < Q(710295,1000000), "Sperner wall")
    tiers = ["yes" if g < val else "no" for val in thresholds]
    require(tiers == b["tiers_proved"] and doc["status"] == "audited_tier_1_no_improvement", "claim status")
    require(c["off_row_example"] == correction_example(k0.numerator, knots), "off-row example")
    require(c["off_row_transfer_3_2"] == off_row_transfer_3_2(k0.numerator, knots[1]), "3/2 transfer")
    require(c["poisson_valley"] == poisson_valley_check(moments), "Poisson valley outcome")
    require(c["scalar_wall"] == scalar_wall_check(), "scalar wall")
    if slow:
        require(c["martingale_pairs"] == str(martingale_checks()), "variation examples")
        require(c["fixed_point_example"] == exact_response(), "fixed-point example")
    return g


def negatives(doc):
    cases = [
        (("parameters", "h"), "1/3"),
        (("parameters", "moments", 0, 1), "13/10"),
        (("parameters", "moments", 1, 0), "119/100"),
        (("parameters", "moments", 2, 1), "89/50"),
        (("parameters", "h0"), "2039/5000"),
        (("bound", "inner_power"), "7/10"),
        (("parameters", "knots", 0, 1), "4/3"),
        (("parameters", "knots", 3, 2), "1"),
        (("parameters", "priorities", 1), "1"),
        (("parameters", "K0"), "16"),
        (("bound", "power"), "699/1000"),
        (("bound", "strict_tier_1_margin"), "1/5000"),
        (("bound", "tiers_proved", 1), "yes"),
        (("checks", "certificates", "2039/5000", "shape_slacks", "0@1", 3), "1/9999"),
        (("checks", "certificates", "40779/100000", "shape_slacks", "7/10@8/5", 4), "0"),
        (("checks", "certificates", "2039/5000", "squared_angle_margin_floor_1e12", 0), "0"),
        (("checks", "off_row_example", 3), "5"),
        (("checks", "off_row_transfer_3_2", 3), "7"),
        (("checks", "poisson_valley", 3), "PASS"),
        (("checks", "scalar_wall", 3), "PASS"),
        (("checks", "fixed_point_example", 1), "320"),
        (("checks", "martingale_pairs"), "1055"),
    ]
    for path, wrong in cases:
        altered = deepcopy(doc); node = altered
        for key in path[:-1]: node = node[key]
        require(node[path[-1]] != wrong, "control does not modify input")
        node[path[-1]] = wrong
        try: validate(altered, path[1] in ("fixed_point_example", "martingale_pairs"))
        except Invalid: continue
        raise Invalid("tamper accepted at "+repr(path))
    return len(cases)


def main(args):
    require(len(args) <= 1, "usage: verify_s22.py [RESULT.json]")
    path = Path(args[0]) if args else Path(__file__).with_name("RESULT.json")
    doc = read(path); g = validate(doc, True); n = negatives(doc)
    print("PASS pure power", g, "< 70656/100000, > 7/10")
    print("PASS smaller power", doc["bound"]["inner_power"], "with logarithmic factor")
    slacks = [min(Q(v) for row in tbl["shape_slacks"].values() for v in row) for tbl in doc["checks"]["certificates"].values()]
    print("PASS six-knot P4 scalar/shape margins", *slacks)
    print("PASS martingale, Poisson-valley rejection, off-row r=3/2 transfer, fixed point")
    print("PASS rejected", n, "in-memory negative controls")
    print("Scope: exact finite certificate; PROOFS.md records the analytic wall and no-improvement verdict.")

if __name__ == "__main__":
    try: main(sys.argv[1:])
    except (Invalid, KeyError, ValueError, TypeError, OSError, ZeroDivisionError) as exc:
        print("REJECT", exc, file=sys.stderr); raise SystemExit(1)
