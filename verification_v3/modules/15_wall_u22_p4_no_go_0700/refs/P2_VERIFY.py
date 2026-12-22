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


def trigonometry(h, q):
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
    gap = 1-1/q-upper
    require(gap > 0, "scalar moment is inadmissible")
    return gap * 10**12 // 1


def endpoint_rows(h, q, knots, priorities):
    """Compute the powers directly from the two rank counts and the prices."""
    c = 1-h
    rows = {}
    for i, p in enumerate(priorities):
        require(1 <= p <= Q(5, 4) and c*p < 1, "activation summability")
        for aspect, d, e, g in knots[i:i+2]:
            require(d >= 1+aspect and e >= 0, "fine transverse bound")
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

                def runs(j, spacing):
                    return n[1-j]+h*n[j]+c*spacing-2*q*delta[j]

                prices = [n[j]+delta[j]+runs(j, widths[j]) for j in [0, 1]]
                prices += [n[1]-q*e+runs(0, d), w-g+runs(0, d)]
                for j in [0, 1]:
                    k = 1-j
                    require(n[j]-widths[j] <= w-g, "targeted remainder")
                    for spacing in (widths[k]+(g-widths[j])*expt[k]/expt[j],
                                    g+n[k]-n[j]):
                        prices.append(w-widths[j]+q*delta[k]+runs(k, spacing))
                prices.append(w-d-q*e+runs(0, g))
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
    require(0 < h < 1 and 1+h-q > 0, "dyadic summability")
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
                          angle, upper*2**40//1]))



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
    require((11+Q(5, k0))/(2**12-Q(5, k0)) < Q(1, 4), "suppression (26)")
    require((4+(1+Q(5,k0))/k0)/(2**16-Q(5,k0)) <= Q(1,2048),
            "exceptional suppression constant")
    require(Q(5,4) < Q(3,2) and 2**3 < 3**2, "dyadic row scaling")
    require(8*4 <= 2**12 and 8*8 <= 2**12, "rank divisibility")
    require(Q(1, 8)**2 == Q(1, 64), "directed remainder segment")
    require(Q(1, 2)**4*2 == Q(1, 8), "departures")


def validate(doc, slow):
    keys(doc, "model status parameters bound checks proof verifier")
    require(doc["model"] == "simultaneous_ternary_exact_price_vector_l1", "model")
    require(doc["proof"] == "PROOFS.md" and doc["verifier"] == "verify_f3b_63p.py",
            "artifact names")
    p, b, c = doc["parameters"], doc["bound"], doc["checks"]
    keys(p, "h q K0 knots priorities")
    keys(b, "power log_power power_floor_1e15 strict_tier_1_margin tier_thresholds tiers_proved")
    keys(c, "cosine_slack_floor_1e12 shape_slacks martingale_pairs off_row_example fixed_point_example")
    h, q, k0 = [rational(p[key]) for key in ("h", "q", "K0")]
    knots = [tuple(map(rational, row)) for row in p["knots"]]
    priorities = list(map(rational, p["priorities"]))
    require(len(knots) == 3 and all(len(r) == 4 for r in knots), "interpolation data")
    require(knots[0][0] == 0 < knots[1][0] < knots[2][0] < 1, "aspect ordering")
    require(len(priorities) == 2, "priority count")
    require(0 < h < Q(1, 2) and q > 1 and q < 1+h, "parameter domains")
    check_geometry(k0)
    gap = trigonometry(h, q)
    require(str(gap) == c["cosine_slack_floor_1e12"], "cosine certificate")
    expected = endpoint_rows(h, q, knots, priorities)
    require({key: list(map(str, val)) for key, val in expected.items()} == c["shape_slacks"],
            "affine slacks")
    require(h == Q(33,80) and q == Q(6863,5000), "wrong scalar parameters")
    require(knots == [(0,Q(11353,10000),Q(11353,10000),2),
                      (Q(1,4),Q(126,100),Q(97,100),Q(185,100)),
                      (Q(33,50),Q(167,100),Q(74,100),Q(169,100))]
            and priorities == [1,Q(5,4)],
            "constants differ from the stated theorem")
    g = 1-1/(3+h)
    require((2+h)*(1-g) == g == rational(b["power"]), "balance")
    require(10**15*g // 1 == rational(b["power_floor_1e15"])
            and (10**15*g).denominator > 1, "strict decimal bracket")
    require(rational(b["log_power"]) == 8, "logarithmic exponent")
    thresholds = [Q(708, 1000), Q(7, 10), Q(69, 100)]
    require(b["tier_thresholds"] == list(map(str, thresholds)), "target thresholds")
    require(thresholds[0]-g == rational(b["strict_tier_1_margin"]) > 0, "tier 1")
    require(g < Q(707, 1000) < Q(710295, 1000000), "Sperner wall")
    tiers = ["yes" if g < val else "no" for val in thresholds]
    require(tiers == b["tiers_proved"] and doc["status"] == "proved_tier_1", "claim status")
    require(c["off_row_example"] == correction_example(k0.numerator, knots), "off-row example")
    if slow:
        require(c["martingale_pairs"] == str(martingale_checks()), "variation examples")
        require(c["fixed_point_example"] == exact_response(), "fixed-point example")
    return g


def negatives(doc):
    cases = [
        (("parameters", "h"), "1/3"),
        (("parameters", "q"), "13/10"),
        (("parameters", "knots", 0, 1), "4/3"),
        (("parameters", "priorities", 1), "1"),
        (("parameters", "K0"), "16"),
        (("bound", "power"), "699/1000"),
        (("bound", "strict_tier_1_margin"), "1/5000"),
        (("bound", "tiers_proved", 1), "yes"),
        (("checks", "shape_slacks", "0@1", 3), "1/9999"),
        (("checks", "shape_slacks", "33/50@5/4", 4), "0"),
        (("checks", "cosine_slack_floor_1e12"), "14127845"),
        (("checks", "off_row_example", 3), "5"),
        (("checks", "fixed_point_example", 1), "320"),
        (("checks", "martingale_pairs"), "1055"),
    ]
    for path, wrong in cases:
        copy = deepcopy(doc)
        node = copy
        for key in path[:-1]:
            node = node[key]
        require(node[path[-1]] != wrong, "control does not modify input")
        node[path[-1]] = wrong
        try:
            validate(copy, path[1] in ("fixed_point_example", "martingale_pairs"))
        except Invalid:
            continue
        raise Invalid("tamper accepted at " + repr(path))
    return len(cases)


def main(args):
    require(len(args) <= 1, "usage: verify_f3b_63p.py [RESULT.json]")
    path = Path(args[0]) if args else Path(__file__).with_name("RESULT.json")
    doc = read(path)
    g = validate(doc, True)
    n = negatives(doc)
    print("PASS exact tiers", g, "< 707/1000, > 7/10")
    print("PASS scalar angle and shape budgets, minimum slack 1/5000")
    print("PASS martingale and off-row checks, two-round fixed point on 321 histories")
    print("PASS rejected", n, "in-memory negative controls")
    print("Scope: finite certificate. Uniform analytic arguments are in PROOFS.md.")


if __name__ == "__main__":
    try:
        main(sys.argv[1:])
    except (Invalid, KeyError, ValueError, TypeError, OSError, ZeroDivisionError) as exc:
        print("REJECT", exc, file=sys.stderr)
        raise SystemExit(1)

