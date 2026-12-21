"""Check manuscript arithmetic against supplied certificates and separate replay receipts.

This program compares data and statements. It never substitutes for a continuum
replay, a Bernstein subdivision or a proof of the analytic transfer lemmas.
"""
from fractions import Fraction as Q
from hashlib import sha256
from pathlib import Path
from decimal import Decimal, localcontext
from itertools import product
import csv
import gzip
import json
import re

ROOT = Path(__file__).resolve().parents[1]
CERT = ROOT / "certificates"
RUN = ROOT / "verification" / "r1"
MAC = dict(re.findall(r"\\newcommand\{\\GF([A-Za-z]+)\}\{(.*)\}",
                      (ROOT / "macros_v2.tex").read_text()))


def require(condition, message):
    if not condition:
        raise ValueError(message)


def read(path):
    return json.loads(path.read_text(encoding="utf-8"))


def digest(path):
    h = sha256()
    with path.open("rb") as src:
        for chunk in iter(lambda: src.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()


def q(name):
    return Q(MAC[name].replace("{,}", ""))


def near(x, shown):
    return abs(x - Q(shown)) < Q(1, 2 * 10**len(shown.partition(".")[2]))


def check_retuning():
    g = q("gHiFrac")
    price = q("SharpRho")
    rho0 = 2 * g - 1
    board = CERT / "board"
    inp = board / "inputs" / "best.json"
    compiler = read(board / "compiler_certificate.json")
    receipt = read(RUN / "board-recorded.json")
    baseline = read(RUN / "upper-recorded.json")
    require(compiler["source_sha256"] == receipt["sha256"] == digest(inp), "potential digest")
    require(price == Q(compiler["sharp_rate"]) == Q(receipt["paid_tree"]["rho"]) < rho0,
            "insertion price")
    require(rho0 == Q(read(inp)["price_r"]) == Q(baseline["price_r"]), "uniform insertion")
    full = receipt["full_local_proof"]
    require(baseline["status"] == "PASS" and full["original"]["status"] == "PASS", "native covers status not PASS")
    for key in ("status", "upper_g", "upper_s", "leaves", "covers"):
        require(baseline[key] == full["original"][key], f"native covers disagree on {key}")
    require(sum(r["leaves"] for r in baseline["covers"].values()) == q("UpperLeaves") == 238207,
            "uniform leaves")
    sharp = [n for cone in full["sharp_covers"] for n, _ in cone]
    require(sharp == [3774, 1528, 1317, 2289], "sharp leaves")
    tight = g / (1 + (rho0 - price)/2)
    require(tight == q("PolyBinRetunedFrac") < g, "adaptive upper power")
    require(near(tight, MAC["RetunedDec"]) and near(tight, MAC["gHiDec"]) and
            near(g, MAC["gHiDec"]), "upper rounding")
    require(near((g-tight)*10**7, "1.7") and near(q("ZouPolyFrac")-g, "0.0365"),
            "gain rounding")
    require(1/(2-g-price) == q("PolyKGenOffset") < 1, "fixed-class mesh improvement")
    print(f"PASS uniform {g}, sharper {tight}, gain {g-tight} = {float(g-tight):.11g}")
    print(f"PASS recorded covers {baseline['leaves']} + {sum(sharp)} sharp leaves")


def check_small_games():
    bdir = CERT / "binary"
    statement = read(bdir / "RESULT.json")
    data = read(bdir / "certlib/certificates/A5.json")
    v = statement["V5"]
    require(len(data["policy"]) == v["policy_records"] == 479, "V5 policies")
    require(len(data["dual"]) == v["dual_nodes"] == 145, "V5 duals")
    require(v["ordinary_root_boxes"] == 74 and v["outer_state_count"] == 1011525 and
            v["inner_state_count"] == 8515, "continuum scope")
    require(data["upper"] == data["lower"] == ";".join(v["value_a_plus_b_sqrt"]),
            "continuum endpoints disagree")
    lower, upper = map(Q, statement["F3"]["isolator_open"])
    require(lower < upper < Q(17,18) and all(near(x,"0.927334760") for x in (lower, upper)),
            "fractional three-round interval")
    a, b = map(Q, v["value_a_plus_b_sqrt"])
    b5 = Q(18807172994,13985825923)
    require(a > b5 and b < 0 and (a-b5)**2 > b*b*v["radicand"], "V5 not above B5")
    with localcontext() as ctx:
        ctx.prec = 40
        root = Decimal(v["radicand"]).sqrt()
        v5 = Decimal(a.numerator)/a.denominator + Decimal(b.numerator)*root/b.denominator
    require(near(Q(v5),"1.4756") and near(b5,"1.3447"), "five-round display")
    log = (RUN/"binary.log").read_text()
    require("PASS BOTH EXACT" in log and "rc=0" in log, "binary receipt")
    require(all(s in log for s in ("479 policy records", "145 dual nodes", "74 outer root boxes",
                                   "1011525 outer and 8515 inner", "REJECTED 17")), "binary counts")
    names = statement["tamper_rejections"]
    require(len(set(names)) == len(names) == 17 and all(n in log for n in names), "binary mutations")
    print("PASS F3 and V5 endpoints, 479 policies, 145 dual nodes, 74 boxes, 17 rejections")


def check_cone():
    d = CERT / "cone"
    index = read(d/"PROOF_INDEX.json")
    verdict = read(d/"M32.improved.json")
    cold = read(RUN/"cone.json")
    require(verdict["status"] == "PASS" and cold["independent"] is True, "cone receipts")
    for k in ("duals", "tamper_rejections", "uniform_upper_sha256"):
        require(cold[k] == verdict[k], f"cone {k}")
    dual, = cold["duals"]
    require(dual["cap"] == 32 and dual["events"] == 8029, "dual cap and layout")
    require(digest(d/index["lower"]["32"]) == dual["archive_sha256"], "compressed weights")
    require(digest(d/index["uniform_upper"]) == cold["uniform_upper_sha256"], "cone reference")
    template = d/index["finite_templates"]["32"]
    require(digest(template) == verdict["finite_primals"][0]["sha256"], "primal digest")
    with gzip.open(template, "rt") as f:
        obj = json.load(f)
    require(obj["M"] == 32 and obj["terms"] == [0,12,16] and obj["lam"][1:] == [0,0],
            "primal dependencies")
    orthants = dual["orthants"]
    require(len(orthants) == 4 and {tuple(o["signs"]) for o in orthants} ==
            set(product((-1,1), repeat=2)), "missing sign orthant")
    require(all(o["positive"] == 8029 and Q(o["gap_per_mass_floor"]) > 0 for o in orthants),
            "cone events and margins")
    require(Q(dual["strict_lower_g"]) == q("WallTwoLevelOSixteen"), "four-child wall")
    require(len(set(cold["tamper_rejections"])) == len(cold["tamper_rejections"]) == 20,
            "cone mutations")
    require("rc=0" in (RUN/"cone.time").read_text(), "cone timing receipt")
    print("PASS mass 32 dual, 4 x 8029 positive weights, 20 rejections, companion template digest")


def coord(k):
    a = Q(3999,4000)
    theta = Q(14531,64531)
    s = a*(1-theta**(k-2))
    return (1+s)/(2+s)


def vertex(k):
    j = (k-1).bit_length()-1
    d = j + Q(k-1, 1<<j) - 1
    return (d+12)/(d+26)


def check_dimensions():
    table = read(CERT/"multiclass/RESULT.json")
    elementary = read(CERT/"ternary/sweep.json")
    require(Q(elementary["exponent"]) == q("DimSepCleanExp") == Q(5,8), "square power")
    require(Q(elementary["all_T_constant"]) == Q(1,2**19), "square constant")
    require(174+512 == 686 and 174+512-257 == 174+255 == 429 and 16+429 == 445
            and Q(429,686) == q("DimSepElemExp"), "independent path construction")
    sparse = Q(table["g_3_lower"])
    require(sparse == q("DimSepFullExp") and coord(3)<sparse<coord(4), "sparse ordering")
    for k, name in ((4,"Four"), (5,"Five"), (6,"Six")):
        require(coord(k) == q("K"+name+"Exp") == Q(table["instances"][str(k)]["g_K"]),
                f"coordinate power at K={k}")
    ell = 157151 * 2**24 * 2**128 * (2**20+2)
    require(int(table["parameters"]["log2_P"]) == ell and
            int(table["c_3_exact_dyadic"]["denominator_exponent"]) == 18702+7*ell,
            "optional prefactor")
    # Each formula increases. Bound both ranges below the proposed first crossing
    # with small rational comparisons, without rounding tiny powers of theta.
    cap = Q(7999,11999)
    k = int(q("VertexCross"))
    m = int(q("VertexTwoThirds"))
    require(vertex(15)<coord(3) and vertex(k-1)<coord(16)<cap<vertex(k),
            "first coordinate/vertex crossover")
    require(vertex(m-1)<Q(2,3)==vertex(m) and k<m, "first two-thirds point")
    print(f"PASS bounds at K=3..6, powers 5/8 and 429/686, optional exponent {sparse}")
    print(f"PASS vertex({k-1})={vertex(k-1)} < coord(16) < {cap} < vertex({k})={vertex(k)}")
    print(f"PASS first crossover {k:,}, first two-thirds {m:,}")


def check_other_receipts():
    for name in ("returns", "envelope", "cyclic"):
        log = (RUN/(name+".log")).read_text()
        require("rc=0" in log, name+" replay status")
        result = json.JSONDecoder().raw_decode(log[log.index("{"):])[0]
        if name == "returns":
            require(result["states"] == 192 and Q(result["s"]) == q("sLoFrac"), name)
        elif name == "envelope":
            require((result["low"],result["high"],result["boxes"]) == (2,527,155713536), name)
            require(Q(result["endpoint_upper"])**2 < 527, "endpoint envelope")
        else:
            require(result["status"] == "PASS" and
                    Q(result["scale16"][1]["strict_lower_g"]) == q("SixProfile"), name)
    with (RUN/"short-times.tsv").open() as source:
        runs = list(csv.reader(source,delimiter="\t"))
    require(len(runs) == 12 and all(r[2]=="0" for r in runs), "short receipts")
    print("PASS 192-state witness, finite alphabet envelope, fixed six-child profile, short receipts")


if __name__ == "__main__":
    check_retuning()
    check_small_games()
    check_cone()
    check_dimensions()
    check_other_receipts()
