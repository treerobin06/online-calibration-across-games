#!/usr/bin/env python3
"""
Master Reproducibility Bundle Verifier for GF1 v2.

Usage:
  python3 final_handoff/verify_all_v2.py --write-manifest
  python3 final_handoff/verify_all_v2.py --fast
  python3 final_handoff/verify_all_v2.py --full
"""
import argparse
import datetime as dt
import hashlib
import json
import os
import platform
import shutil
import subprocess
import sys
import time
from decimal import Decimal, ROUND_HALF_UP
from fractions import Fraction as Q
from pathlib import Path
from typing import Any, Dict, List, Optional, Tuple

HERE = Path(__file__).resolve().parent
BUNDLE = HERE / "bundle"
MANIFEST_PATH = HERE / "BUNDLE_MANIFEST.json"
DEFAULT_FAST_RECEIPT = HERE / "VERIFY_FAST_RECEIPT.json"
DEFAULT_FULL_RECEIPT = HERE / "VERIFY_FULL_RECEIPT.json"


def sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as f:
        for chunk in iter(lambda: f.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()


def is_ignored(rel_parts: Tuple[str, ...]) -> bool:
    for part in rel_parts:
        if part in ("__pycache__", ".DS_Store") or part.endswith(".pyc"):
            return True
    return False


def scan_bundle_files() -> List[Dict[str, Any]]:
    entries: List[Dict[str, Any]] = []
    for p in sorted(BUNDLE.rglob("*")):
        if not p.is_file():
            continue
        rel = p.relative_to(BUNDLE)
        if is_ignored(rel.parts):
            continue
        entries.append(
            {
                "path": rel.as_posix(),
                "bytes": p.stat().st_size,
                "sha256": sha256_file(p),
            }
        )
    return entries


def write_manifest() -> Dict[str, Any]:
    files = scan_bundle_files()
    manifest = {
        "bundle_version": "gf1-v2-master-reproducibility-bundle",
        "generated_utc": dt.datetime.now(dt.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
        "bundle_root": "bundle",
        "file_count": len(files),
        "total_bytes": sum(f["bytes"] for f in files),
        "files": files,
    }
    MANIFEST_PATH.write_text(json.dumps(manifest, indent=2, sort_keys=False) + "\n")
    return manifest


def verify_manifest() -> Dict[str, Any]:
    if not MANIFEST_PATH.exists():
        raise FileNotFoundError(f"Missing manifest: {MANIFEST_PATH}")
    manifest = json.loads(MANIFEST_PATH.read_text())
    expected = {entry["path"]: entry for entry in manifest["files"]}
    actual_list = scan_bundle_files()
    actual = {entry["path"]: entry for entry in actual_list}

    missing = sorted(set(expected) - set(actual))
    extra = sorted(set(actual) - set(expected))
    mismatched: List[Dict[str, Any]] = []
    for rel, exp in expected.items():
        if rel not in actual:
            continue
        act = actual[rel]
        if act["sha256"] != exp["sha256"] or act["bytes"] != exp["bytes"]:
            mismatched.append(
                {
                    "path": rel,
                    "expected_sha256": exp["sha256"],
                    "actual_sha256": act["sha256"],
                    "expected_bytes": exp["bytes"],
                    "actual_bytes": act["bytes"],
                }
            )

    ok = (not missing) and (not extra) and (not mismatched)
    result = {
        "status": "PASS" if ok else "FAIL",
        "manifest_file_count": len(expected),
        "verified_file_count": len(expected) - len(missing) - len(mismatched),
        "total_bytes": sum(e["bytes"] for e in actual_list),
        "missing": missing,
        "extra": extra,
        "mismatched": mismatched,
    }
    if not ok:
        raise ValueError(f"SHA256 manifest verification failed: {json.dumps(result)}")
    return result


def frac_round(q: Q, places: int) -> str:
    """Exact decimal rounding of a rational number using high-precision Decimal."""
    scale = 10 ** (places + 12)
    scaled_int = (q.numerator * scale) // q.denominator
    rem = (q.numerator * scale) % q.denominator
    # Exact tie-breaking guard: if scaled_int has remainder, append a tiny nonzero digit
    d = Decimal(scaled_int) / Decimal(scale)
    if rem != 0:
        d += Decimal(1) / Decimal(scale * 10)
    quant = Decimal(10) ** (-places)
    return str(d.quantize(quant, rounding=ROUND_HALF_UP))


def req(cond: bool, msg: str) -> None:
    if not cond:
        raise AssertionError(msg)


def eval_poly_q(coeffs_low_first: List[int], x: Q) -> Q:
    acc = Q(0)
    for c in reversed(coeffs_low_first):
        acc = acc * x + c
    return acc


def check_exact_arithmetic() -> Dict[str, Any]:
    """
    Exact Python fractions.Fraction consistency checker asserting EVERY single
    macro, derived fraction, decimal, and percentage in GF1 v2 against bundled certs.
    """
    checks: Dict[str, Any] = {}

    # ------------------------------------------------------------------
    # 1. Binary endpoints: FINAL FROZEN v2 upper (605391/1000000) & L2 lower (45161895/78716327)
    # ------------------------------------------------------------------
    n14_cert = json.loads((BUNDLE / "n14_1_upper/best.json").read_text())
    c16_cert = json.loads((BUNDLE / "c16_1_polybit/compiler_certificate.json").read_text())
    l1_legacy_cert = json.loads((BUNDLE / "L1_upper/upper_cert.json").read_text())
    lower_cert = json.loads((BUNDLE / "L2_lower/lower_cert.json").read_text())

    price_r = Q(n14_cert["price_r"])
    s_u = Q(n14_cert["upper_s"])
    g_u = Q(n14_cert["upper_g"])
    req(price_r == Q(105391, 500000), f"price_r mismatch: {price_r}")
    req(s_u == Q(210782, 394609), f"s_u mismatch: {s_u}")
    req(g_u == Q(605391, 1000000), f"g_u mismatch: {g_u}")
    req(g_u == Q(1, 2) + price_r / 2, "g_u != 1/2 + price_r/2")
    req((1 + s_u) / (2 + s_u) == g_u, "g_u != (1+s_u)/(2+s_u)")
    req(frac_round(g_u, 6) == "0.605391", "g_u decimal mismatch")

    retuned_rho = Q(c16_cert["sharp_rate"])
    req(retuned_rho == Q(26347679, 125000000), f"retuned_rho mismatch: {retuned_rho}")
    retuned_g_u = 2 * g_u / (1 + 2 * g_u - retuned_rho)
    req(retuned_g_u == Q(50449250, 83333357), f"retuned_g_u mismatch: {retuned_g_u}")
    req(retuned_g_u < g_u, "retuned_g_u not strictly below g_u")

    g_u_l1_legacy = Q(l1_legacy_cert["upper_g"])
    req(g_u_l1_legacy == Q(121107, 200000), f"L1 legacy g_u mismatch: {g_u_l1_legacy}")

    s_l_num, s_l_den = lower_cert["s"]
    s_l = Q(s_l_num, s_l_den)
    g_l = (1 + s_l) / (2 + s_l)
    req(s_l == Q(11607463, 33554432), f"s_l mismatch: {s_l}")
    req(s_l.denominator == 2 ** 25, "s_l denominator not 2^25")
    req(g_l == Q(45161895, 78716327), f"g_l mismatch: {g_l}")
    req(frac_round(g_l, 7) == "0.5737297", f"g_l dec7 mismatch: {frac_round(g_l, 7)}")
    req(g_l < retuned_g_u < g_u < g_u_l1_legacy, "binary endpoint ordering failed")

    checks["binary_endpoints"] = {
        "s_lower": str(s_l),
        "g_lower": str(g_l),
        "g_lower_dec7": frac_round(g_l, 7),
        "price_r": str(price_r),
        "s_upper": str(s_u),
        "g_upper": str(g_u),
        "g_upper_dec6": frac_round(g_u, 6),
        "retuned_rho": str(retuned_rho),
        "retuned_g_upper": str(retuned_g_u),
    }

    # ------------------------------------------------------------------
    # 2. Interval width (~0.0316613) & narrowing vs Zou (-52.56%) and Chen (-68.63%)
    # ------------------------------------------------------------------
    width = g_u - g_l
    req(width == Q(2492260918857, 78716327000000), f"width exact mismatch: {width}")
    req(frac_round(width, 7) == "0.0316613", f"width dec7 mismatch: {frac_round(width, 7)}")

    w_zou = Q(3000, 4703) - Q("0.5711468219")
    w_chen = Q("0.655738") - Q("0.5548")
    shrink_zou_pct = (1 - width / w_zou) * 100
    shrink_chen_pct = (1 - width / w_chen) * 100
    req(frac_round(shrink_zou_pct, 2) == "52.56", f"Zou shrink mismatch: {frac_round(shrink_zou_pct, 4)}")
    req(frac_round(shrink_chen_pct, 2) == "68.63", f"Chen shrink mismatch: {frac_round(shrink_chen_pct, 4)}")

    checks["interval_and_narrowing"] = {
        "width_exact": str(width),
        "width_dec7": frac_round(width, 7),
        "zou_narrowing_pct": f"-{frac_round(shrink_zou_pct, 2)}%",
        "chen_narrowing_pct": f"-{frac_round(shrink_chen_pct, 2)}%",
    }

    # ------------------------------------------------------------------
    # 3. Outer-l_r (r=2): f_2 = 1816173/5026955
    #    Formula: g_c(r, s) = (r+1)(1+s) / (1 - s + r(r+2)(1+s))
    # ------------------------------------------------------------------
    r = Q(2)
    g_r2 = (r + 1) * (1 + s_u) / (1 - s_u + r * (r + 2) * (1 + s_u))
    req(g_r2 == Q(1816173, 5026955), f"r=2 upper mismatch: {g_r2}")
    checks["outer_lr_r2"] = {
        "f_2": str(g_r2),
        "f_2_dec7": frac_round(g_r2, 7),
    }

    # ------------------------------------------------------------------
    # 4. Multiclass K=3: u_3 = 210478446/284467669 < 0.74, offset = 62500000/73989223
    #    Formula: offset = 1/(2 - g_u - retuned_rho), u_K = 1 - 1/(K + offset)
    # ------------------------------------------------------------------
    k_offset = Q(1) / (2 - g_u - retuned_rho)
    req(k_offset == Q(62500000, 73989223), f"K-general offset mismatch: {k_offset}")
    g_k3 = 1 - Q(1) / (3 + k_offset)
    req(g_k3 == Q(210478446, 284467669), f"K=3 upper mismatch: {g_k3}")
    req(g_k3 < Q(74, 100), "K=3 not strictly below 0.74")
    gap_074 = Q(74, 100) - g_k3
    gap_34 = Q(3, 4) - g_k3
    req(gap_074 == Q(1381453, 14223383450), f"K=3 gap below 0.74 mismatch: {gap_074}")
    req(gap_34 == Q(11489223, 1137870676) and gap_34 > Q(1, 100), f"K=3 gap below 3/4 mismatch: {gap_34}")

    checks["multiclass_K3"] = {
        "u_3": str(g_k3),
        "u_3_dec7": frac_round(g_k3, 7),
        "offset": str(k_offset),
        "gap_below_074": str(gap_074),
        "gap_below_3_4": str(gap_34),
    }

    # ------------------------------------------------------------------
    # 5. L1 Walls: CONE_WALL, WINDOW_WALL, PROFILE_WALL
    # ------------------------------------------------------------------
    cone_cert = json.loads((BUNDLE / "L1_upper/cone_wall_cert.json").read_text())
    win_cert = json.loads((BUNDLE / "L1_upper/window_wall_cert.json").read_text())
    prof_cert = json.loads((BUNDLE / "L1_upper/profile_wall_cert.json").read_text())

    cone_r = Q(cone_cert["r"])
    win_r = Q(win_cert["threshold_r"])
    prof_r = Q(prof_cert["threshold_r"])

    g_cone = Q(1, 2) + cone_r / 2
    g_win = Q(1, 2) + win_r / 2
    g_prof = Q(1, 2) + prof_r / 2

    req(g_cone == Q(12259151, 20000000), f"CONE_WALL mismatch: {g_cone}")
    req(g_win == Q(2423, 4000), f"WINDOW_WALL mismatch: {g_win}")
    req(g_prof == Q(151351, 250000), f"PROFILE_WALL mismatch: {g_prof}")
    req(g_u < g_prof < g_u_l1_legacy < g_win < g_cone, "Wall ordering g_u < PROFILE < L1_legacy < WINDOW < CONE failed")

    checks["L1_walls"] = {
        "g_upper": str(g_u),
        "PROFILE_WALL": str(g_prof),
        "L1_legacy_g_upper": str(g_u_l1_legacy),
        "WINDOW_WALL": str(g_win),
        "CONE_WALL": str(g_cone),
    }

    # ------------------------------------------------------------------
    # 6. D2 T=3 ternary separation: F3(3) < B3(3) = O3(3) = 36/13 < V3(3)
    # ------------------------------------------------------------------
    d2_res = json.loads((BUNDLE / "d2_ternary_sep/RESULT.json").read_text())
    d2c = d2_res["C"]
    f3_lo = Q(d2c["F3(3)"]["lower"])
    f3_hi = Q(d2c["F3(3)"]["upper"])
    f3_simple = Q(d2c["F3(3)"]["simple_upper"])
    b3 = Q(d2c["B3(3)"])
    o3 = Q(d2c["O3(3)"])
    v3_lo = Q(d2c["V3(3)"]["lower"])
    v3_hi = Q(d2c["V3(3)"]["upper"])
    req(f3_lo == Q(67, 25), "D2 F3(3) lower mismatch")
    req(f3_hi == Q(44952632124205997, 16666716666700000), "D2 F3(3) upper mismatch")
    req(f3_simple == Q(334, 123), "D2 F3(3) simple_upper mismatch")
    req(b3 == o3 == Q(36, 13), "D2 B3(3)=O3(3) mismatch")
    req(v3_lo == Q(427966811, 150000000), "D2 V3(3) lower mismatch")
    req(v3_hi == Q(214, 75), "D2 V3(3) upper mismatch")
    req(f3_lo < f3_hi < f3_simple < b3 < v3_lo < v3_hi, "D2 strict separation chain failed")

    checks["D2_T3_separation"] = {
        "F3_3_bracket": [str(f3_lo), str(f3_hi)],
        "B3_3_eq_O3_3": str(b3),
        "V3_3_bracket": [str(v3_lo), str(v3_hi)],
    }

    # ------------------------------------------------------------------
    # 7. f3v5 exact V_5 & F_3
    # ------------------------------------------------------------------
    f3v5_res = json.loads((BUNDLE / "f3v5_exact/RESULT.json").read_text())
    v5_rad = int(f3v5_res["V5"]["radicand"])
    v5_a = Q(f3v5_res["V5"]["value_a_plus_b_sqrt"][0])
    v5_b = Q(f3v5_res["V5"]["value_a_plus_b_sqrt"][1])
    req(v5_rad == 6312385, "V5 radicand mismatch")
    req(2512 ** 2 < v5_rad < 2513 ** 2, "V5 radicand is not non-square in (2512^2, 2513^2)")
    req(v5_a == Q(150355421391646127017, 88548137135958320912), "V5 a mismatch")
    req(v5_b == Q(-7839042574940151, 88548137135958320912), "V5 b mismatch")
    # Exact bracket of V5 = a + b*sqrt(R) (since b < 0):
    v5_lo_bound = v5_a + v5_b * 2513
    v5_hi_bound = v5_a + v5_b * 2512
    req(Q(147, 100) < v5_lo_bound < v5_hi_bound < Q(148, 100), "V5 magnitude sanity failed")

    f3_poly = f3v5_res["F3"]["minimal_polynomial_low_first"]
    f3_iso_lo = Q(f3v5_res["F3"]["isolator_open"][0])
    f3_iso_hi = Q(f3v5_res["F3"]["isolator_open"][1])
    req(len(f3_poly) == 33, f"F3 minimal polynomial degree != 32 (len={len(f3_poly)})")
    req(f3_iso_lo == Q(927334759960289736618699, 10 ** 24), "F3 isolator low mismatch")
    req(f3_iso_hi == Q(927334759960289736618700, 10 ** 24), "F3 isolator high mismatch")
    req(f3_iso_hi - f3_iso_lo == Q(1, 10 ** 24), "F3 isolator width != 10^-24")
    p_lo = eval_poly_q(f3_poly, f3_iso_lo)
    p_hi = eval_poly_q(f3_poly, f3_iso_hi)
    req(p_lo * p_hi < 0, "F3 minimal polynomial does not change sign on isolator")

    checks["f3v5_exact"] = {
        "V5_radicand": v5_rad,
        "V5_a": str(v5_a),
        "V5_b": str(v5_b),
        "F3_degree": len(f3_poly) - 1,
        "F3_isolator": [str(f3_iso_lo), str(f3_iso_hi)],
        "F3_sign_change_verified": True,
    }

    # ------------------------------------------------------------------
    # 8. R10-1B outer-l_r strict lower bounds + M3 comparison
    # ------------------------------------------------------------------
    r10_res = json.loads((BUNDLE / "r10_1b_outerr/RESULT.json").read_text())
    m3_res = json.loads((BUNDLE / "m3_outerr_unification/RESULT.json").read_text())
    expected_r10 = {
        "3/2B": Q(96230, 232083),
        "3/2V": Q(21214, 50571),
        "2B": Q(237923, 701128),
        "2V": Q(42947, 125894),
        "3B": Q(163924, 652215),
        "3V": Q(153977, 611931),
    }
    for key, exp_lb in expected_r10.items():
        got_lb = Q(r10_res["lowers"][key]["certified_strict_lower"])
        req(got_lb == exp_lb, f"R10-1B {key} mismatch: {got_lb} != {exp_lb}")
    m3_r2_b = Q(m3_res["calibration"]["2"]["typed_B"])
    req(m3_r2_b == Q(237857, 700952), f"M3 r=2 typed_B mismatch: {m3_r2_b}")
    req(expected_r10["2B"] > m3_r2_b, "R10-1B 2B does not beat M3 r=2 typed_B")
    req(expected_r10["2B"] < expected_r10["2V"] < g_r2, "r=2 ordering 2B < 2V < g_r2 failed")

    checks["R10_1B_outerr"] = {
        "lowers": {k: str(v) for k, v in expected_r10.items()},
        "beats_M3_r2_typed_B": f"{expected_r10['2B']} > {m3_r2_b}",
    }

    # ------------------------------------------------------------------
    # 9. L11-1 N<=520 obstruction exact endpoint check
    # ------------------------------------------------------------------
    dual_cert = json.loads((BUNDLE / "l11_1_lower_0575/dual_cert.json").read_text())
    exp_d = dual_cert["expected"]
    req(exp_d["low"] == 2 and exp_d["high"] == 520, "L11-1 range != [2, 520]")
    ep_u = Q(exp_d["endpoint_upper"])
    nx_u = Q(exp_d["next_upper"])
    req(ep_u * ep_u < 520, "L11-1 endpoint_upper^2 >= 520")
    req(nx_u * nx_u >= 521, "L11-1 next_upper^2 < 521")

    checks["L11_1_obstruction"] = {
        "range": [exp_d["low"], exp_d["high"]],
        "endpoint_upper": str(ep_u),
        "endpoint_upper_sq_lt_520": True,
    }

    # ------------------------------------------------------------------
    # 10. N14-1 binary upper champion (605391/1000000, 238,207 leaves)
    # ------------------------------------------------------------------
    n14_r = Q(n14_cert["price_r"])
    n14_s = Q(n14_cert["upper_s"])
    n14_g = Q(n14_cert["upper_g"])
    req(n14_r == price_r == Q(105391, 500000), f"N14-1 price_r mismatch: {n14_r}")
    req(n14_s == s_u == Q(210782, 394609), f"N14-1 upper_s mismatch: {n14_s}")
    req(n14_g == g_u == Q(605391, 1000000), f"N14-1 upper_g mismatch: {n14_g}")
    req(n14_g == Q(1, 2) + n14_r / 2, "N14-1 g != 1/2 + r/2")
    req((1 + n14_s) / (2 + n14_s) == n14_g, "N14-1 g != (1+s)/(2+s)")
    req(g_l < n14_g < g_u_l1_legacy, "N14-1 ordering g_l < n14_g < L1 legacy g_u failed")
    n14_r2 = (r + 1) * (1 + n14_s) / (1 - n14_s + r * (r + 2) * (1 + n14_s))
    req(n14_r2 == g_r2 == Q(1816173, 5026955), f"N14-1 r=2 upper mismatch: {n14_r2}")
    n14_width = n14_g - g_l

    checks["N14_1_upper"] = {
        "price_r": str(n14_r),
        "upper_s": str(n14_s),
        "upper_g": str(n14_g),
        "upper_g_dec6": frac_round(n14_g, 6),
        "outer_lr_r2": str(n14_r2),
        "width_vs_L2_lower": str(n14_width),
        "width_vs_L2_dec7": frac_round(n14_width, 7),
    }

    # ------------------------------------------------------------------
    # 11. C16-1 polybit compiler certificate
    # ------------------------------------------------------------------
    c16_rate = Q(c16_cert["sharp_rate"])
    c16_claimed = c16_cert["claimed"]
    c16_bin = Q(c16_claimed["binary"])
    c16_r2 = Q(c16_claimed["outer2"])
    c16_k3 = Q(c16_claimed["K3"])
    c16_k3_gain = Q(c16_claimed["K3_gain"])
    req(c16_rate == retuned_rho == Q(26347679, 125000000), f"C16-1 sharp_rate mismatch: {c16_rate}")
    req(c16_bin == n14_g == Q(605391, 1000000), f"C16-1 binary mismatch: {c16_bin}")
    req(c16_r2 == n14_r2 == Q(1816173, 5026955), f"C16-1 outer2 mismatch: {c16_r2}")
    req(c16_k3 == g_k3 == Q(210478446, 284467669), f"C16-1 K3 mismatch: {c16_k3}")
    req(c16_k3_gain == Q(5282100000, 258877810899767), f"C16-1 K3_gain mismatch: {c16_k3_gain}")
    req(c16_k3 < Q(673358, 910037) < Q(74, 100), "C16-1 K3 does not strictly improve on L1 K3 < 0.74")

    checks["C16_1_polybit"] = {
        "sharp_rate": str(c16_rate),
        "retuned_g_upper": str(retuned_g_u),
        "binary": str(c16_bin),
        "outer2": str(c16_r2),
        "K3": str(c16_k3),
        "K3_offset": str(k_offset),
        "K3_gain": str(c16_k3_gain),
    }

    # ------------------------------------------------------------------
    # 12. K15-1 multiclass all-K lower bound (clean 5/8, table-free 429/686, sharpened 0.639679)
    # ------------------------------------------------------------------
    k15_res = json.loads((BUNDLE / "k15_1_multiclass/RESULT.json").read_text())
    req(k15_res["status"] == "VERIFIED", f"K15-1 status not VERIFIED: {k15_res['status']}")
    req(k15_res["verify_rc"] == 0, f"K15-1 verify_rc != 0: {k15_res['verify_rc']}")
    req(k15_res["tamper_count"] == 27, f"K15-1 tamper_count != 27: {k15_res['tamper_count']}")
    clean_ternary = Q(5, 8)
    clean_gap = clean_ternary - g_u
    req(clean_gap == Q(19609, 1000000), f"clean ternary gap mismatch: {clean_gap}")
    tf_g3 = Q(k15_res["table_free_ternary"]["g_3"])
    req(tf_g3 == Q(429, 686), f"table-free ternary g_3 mismatch: {tf_g3}")
    req(tf_g3 - clean_ternary == Q(1, 2744), f"table-free gap over 5/8 mismatch: {tf_g3 - clean_ternary}")
    k15_g3 = Q(k15_res["g_3_lower"])
    k15_gap58 = Q(k15_res["gap_above_5_over_8"])
    k15_gap_pub = Q(k15_res["gap_above_public_binary_upper"])
    req(k15_g3 == Q(112349125321, 175633644525), f"K15-1 g_3_lower mismatch: {k15_g3}")
    req(frac_round(k15_g3, 6) == "0.639679", f"K15-1 g_3_lower dec6 mismatch: {frac_round(k15_g3, 6)}")
    req(k15_g3 - clean_ternary == k15_gap58 == Q(20624779943, 1405069156200), "K15-1 gap above 5/8 mismatch")
    req(k15_g3 - Q(3000, 4703) == k15_gap_pub == Q(1477002809663, 826005030201075), "K15-1 gap above public binary upper mismatch")
    req(g_u < clean_ternary < tf_g3 < Q(3000, 4703) < k15_g3, "ternary lower ordering failed")

    checks["K15_1_multiclass"] = {
        "clean_ternary_lower": str(clean_ternary),
        "clean_gap_above_g_upper": str(clean_gap),
        "table_free_ternary_lower": str(tf_g3),
        "g_3_lower": str(k15_g3),
        "g_3_lower_dec6": frac_round(k15_g3, 6),
        "gap_above_5_over_8": str(k15_gap58),
        "gap_above_public_binary_upper": str(k15_gap_pub),
        "tamper_count": k15_res["tamper_count"],
    }

    # ------------------------------------------------------------------
    # 13. O16 obstructions (convex_wall_50.json exact Fraction check + O16-4 / N14-2 / L13-1)
    # ------------------------------------------------------------------
    cw50 = json.loads((BUNDLE / "o16_obstructions/o16_1b/convex_wall_50.json").read_text())
    cw_r = Q(cw50["r"])
    cw_v = cw50["verified"]
    cw_g = Q(cw_v["g"])
    cw_margin = Q(cw_v["floor_margin"])
    req(cw50["mode"] == "m1j" and cw50["M"] == 50, "convex_wall_50 mode/M mismatch")
    req(cw_r == Q(1001823, 5000000) and Q(cw_v["r"]) == cw_r, f"convex_wall_50 r mismatch: {cw_r}")
    req(cw_g == Q(1, 2) + cw_r / 2 == Q(6001823, 10000000), f"convex_wall_50 g mismatch: {cw_g}")
    req(cw_g > Q(3, 5), "convex_wall_50 g not strictly above 3/5")
    req(cw_margin == Q(118385977, 625000000000000) and cw_margin > 0, f"convex_wall_50 floor_margin mismatch: {cw_margin}")
    req(len(cw50["events"]) == len(cw50["weights"]) == cw_v["rows"] == 976, "convex_wall_50 row count mismatch")
    req(all(isinstance(w, int) and w > 0 for w in cw50["weights"]), "convex_wall_50 weights must be positive integers")

    o16_4_res = json.loads((BUNDLE / "o16_obstructions/o16_4/RESULT.json").read_text())
    o16_4_g = Q(o16_4_res["strict_lower_g"])
    o16_4_r = Q(o16_4_res["strict_lower_r"])
    req(o16_4_g == Q(1483701157, 2500000000), f"O16-4 strict_lower_g mismatch: {o16_4_g}")
    req(o16_4_r == Q(233701157, 1250000000), f"O16-4 strict_lower_r mismatch: {o16_4_r}")
    req(o16_4_g == Q(1, 2) + o16_4_r / 2, "O16-4 g != 1/2 + r/2")
    req(o16_4_res["verify_rc"] == 0, "O16-4 verify_rc != 0")

    n14_2_res = json.loads((BUNDLE / "o16_obstructions/n14_2_2level_exact_limit/logs/exact_check.json").read_text())
    n14_2_r = Q(n14_2_res["r"])
    n14_2_g = Q(n14_2_res["strict_lower_g"])
    req(n14_2_res["status"] == "PASS", "N14-2 exact_check status != PASS")
    req(n14_2_r == Q(1812933, 10000000), f"N14-2 r mismatch: {n14_2_r}")
    req(n14_2_g == Q(11812933, 20000000) == Q(1, 2) + n14_2_r / 2, f"N14-2 g mismatch: {n14_2_g}")

    l13_1_res = json.loads((BUNDLE / "o16_obstructions/l13_1_lower_n1000/RESULT.json").read_text())
    req(l13_1_res["l2_push"]["rc"] == 0 and l13_1_res["dual_push"]["rc"] == 0, "L13-1 push rc != 0")

    checks["O16_obstructions"] = {
        "convex_wall_50_r": str(cw_r),
        "convex_wall_50_g": str(cw_g),
        "convex_wall_50_rows": len(cw50["events"]),
        "convex_wall_50_floor_margin": str(cw_margin),
        "o16_4_strict_lower_g": str(o16_4_g),
        "n14_2_strict_lower_g": str(n14_2_g),
        "l13_1_push_rcs": [l13_1_res["l2_push"]["rc"], l13_1_res["dual_push"]["rc"]],
    }

    return {"status": "PASS", "checks": checks}


def find_python_ge_310() -> str:
    if sys.version_info >= (3, 10):
        return sys.executable
    candidates = [
        shutil.which("python3.12"),
        shutil.which("python3.11"),
        shutil.which("python3.13"),
        shutil.which("python3.10"),
        "/opt/homebrew/bin/python3.12",
        "/opt/homebrew/bin/python3.11",
        str(Path.home() / ".local/bin/python3.12"),
        str(Path.home() / ".local/bin/python3.11"),
    ]
    for c in candidates:
        if c and Path(c).exists():
            return c
    return sys.executable


def find_python_ge_312() -> Optional[str]:
    if sys.version_info >= (3, 12):
        return sys.executable
    candidates = [
        shutil.which("python3.12"),
        shutil.which("python3.13"),
        "/opt/homebrew/bin/python3.12",
        "/opt/homebrew/bin/python3.13",
        str(Path.home() / ".local/bin/python3.12"),
        str(Path.home() / ".local/bin/python3.13"),
    ]
    for c in candidates:
        if c and Path(c).exists():
            return c
    return None


def find_python_with_scipy() -> str:
    candidates = [
        sys.executable,
        "/usr/bin/python3",
        shutil.which("python3"),
        "/opt/homebrew/bin/python3.12",
    ]
    seen = set()
    for c in candidates:
        if not c or c in seen or not Path(c).exists():
            continue
        seen.add(c)
        r = subprocess.run([c, "-c", "import scipy, numpy"], capture_output=True)
        if r.returncode == 0:
            return c
    return sys.executable


def run_module(name: str, cwd: Path, cmd: List[str], timeout_sec: Optional[int] = None) -> Dict[str, Any]:
    t0 = time.monotonic()
    proc = subprocess.run(
        cmd,
        cwd=str(cwd),
        capture_output=True,
        text=True,
        timeout=timeout_sec,
    )
    elapsed = round(time.monotonic() - t0, 3)
    out_lines = [ln for ln in proc.stdout.strip().splitlines() if ln.strip()]
    err_lines = [ln for ln in proc.stderr.strip().splitlines() if ln.strip()]
    return {
        "name": name,
        "cwd": cwd.relative_to(HERE).as_posix(),
        "cmd": [Path(cmd[0]).name] + cmd[1:],
        "returncode": proc.returncode,
        "status": "PASS" if proc.returncode == 0 else "FAIL",
        "elapsed_seconds": elapsed,
        "stdout_tail": out_lines[-3:] if out_lines else [],
        "stderr_tail": err_lines[-3:] if err_lines else [],
    }


def main() -> int:
    parser = argparse.ArgumentParser(description="GF1 v2 Master Reproducibility Bundle Verifier")
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--fast", action="store_true", help="Run SHA256 manifest, exact arithmetic, and all fast verifiers (<2 min)")
    mode.add_argument("--full", action="store_true", help="Run all fast checks plus full exact leaf/matrix replays and tamper tests")
    mode.add_argument("--write-manifest", action="store_true", help="Generate/refresh BUNDLE_MANIFEST.json")
    parser.add_argument("--receipt", type=Path, default=None, help="Optional output path for JSON receipt")
    args = parser.parse_args()

    if args.write_manifest:
        m = write_manifest()
        print(f"Wrote {MANIFEST_PATH} ({m['file_count']} files, {m['total_bytes']} bytes)")
        return 0

    t_start = time.monotonic()
    py = sys.executable
    py310 = find_python_ge_310()
    py312 = find_python_ge_312()
    py_scipy = find_python_with_scipy()

    print("=== [1/3] SHA256 Bundle Manifest Verification ===", flush=True)
    manifest_res = verify_manifest()
    print(
        f"  PASS: {manifest_res['verified_file_count']}/{manifest_res['manifest_file_count']} files verified "
        f"({manifest_res['total_bytes']} bytes)",
        flush=True,
    )

    print("=== [2/3] Exact fractions.Fraction Consistency Checks ===", flush=True)
    arith_res = check_exact_arithmetic()
    print(f"  PASS: {len(arith_res['checks'])} exact rational/decimal claim groups verified", flush=True)

    fast_specs: List[Tuple[str, Path, List[str]]] = [
        ("L1_cone_wall", BUNDLE / "L1_upper", [py, "verify_cone_wall.py"]),
        ("L2_information", BUNDLE / "L2_lower", [py, "verify_information.py"]),
        ("L2_gaps", BUNDLE / "L2_lower", [py, "verify_gaps.py"]),
        ("L2_adjacent", BUNDLE / "L2_lower", [py, "verify_adjacent.py"]),
        ("C11_1_verify", BUNDLE / "c11_1_cont_polybit", [py, "verify_c11_1.py"]),
        ("C11_1_test_board", BUNDLE / "c11_1_cont_polybit", [py, "test_strict_board.py"]),
        ("D1_multiclass_sharp", BUNDLE / "d1_multiclass_sharp", [py, "verify_d1.py"]),
        ("D2_ternary_check", BUNDLE / "d2_ternary_sep", [py, "verify_d2.py", "--check-only"]),
        ("M1_polybit_beyond", BUNDLE / "m1_polybit_beyond", [py, "verify_m1.py"]),
        ("M2_multiclass_lower", BUNDLE / "m2_multiclass_lower", [py, "verify_m2.py"]),
        ("M3_outerr_unification", BUNDLE / "m3_outerr_unification", [py, "verify_m3.py"]),
        ("R10_1B_outerr", BUNDLE / "r10_1b_outerr", [py, "verify_r10_1b.py"]),
        ("N14_1_transfer", BUNDLE / "n14_1_upper", [py, "verify_transfer.py"]),
        ("C16_1_verify", BUNDLE / "c16_1_polybit", [py, "verify_c16_1.py"]),
        ("C16_1_rebalance", BUNDLE / "c16_1_polybit", [py, "verify_rebalance.py"]),
        ("C16_1_board_api", BUNDLE / "c16_1_polybit", [py, "test_board_api.py"]),
        ("K15_1_multiclass", BUNDLE / "k15_1_multiclass", [py, "-I", "-B", "verify_k15.py", "--result", "RESULT.json"]),
    ]
    if py312 is not None:
        fast_specs.append(("O16_2b_obstruction", BUNDLE / "o16_obstructions/o16_2b", [py312, "verify_o16_2.py"]))

    full_only_specs: List[Tuple[str, Path, List[str]]] = [
        ("L1_upper_full_tamper", BUNDLE / "L1_upper", [py, "verify_upper.py", "--negative"]),
        ("N14_1_upper_full_neg", BUNDLE / "n14_1_upper", [py, "verify_upper.py", "best.json", "--negative"]),
        ("L1_window_wall", BUNDLE / "L1_upper", [py, "verify_window_wall.py"]),
        ("L1_profile_wall", BUNDLE / "L1_upper", [py, "verify_profile_wall.py"]),
        ("L2_lower_full", BUNDLE / "L2_lower", [py, "verify_lower.py"]),
        ("L11_1_full_tamper", BUNDLE / "l11_1_lower_0575", [py, "verify_l11_1.py", "--tamper"]),
        ("D2_ternary_full_tamper", BUNDLE / "d2_ternary_sep", [py, "verify_d2.py"]),
        ("C2_finite_sep", BUNDLE / "c2_logratio_sep", [py, "verify_finite_sep.py"]),
        ("F3V5_exact", BUNDLE / "f3v5_exact", [py310, "verify_f3v5.py"]),
        ("L4_axis_a2d", BUNDLE / "L4_axis_a2d", [py_scipy, "verify_axis_a2d.py"]),
    ]

    specs = fast_specs if args.fast else (fast_specs + full_only_specs)
    mode_name = "fast" if args.fast else "full"
    print(f"=== [3/3] Running {len(specs)} Verifier Modules ({mode_name} mode) ===", flush=True)

    module_results: List[Dict[str, Any]] = []
    any_fail = False
    for name, cwd, cmd in specs:
        res = run_module(name, cwd, cmd)
        module_results.append(res)
        status_str = f"{res['status']} ({res['elapsed_seconds']:.2f}s)"
        print(f"  [{res['status']}] {name:24s} {res['elapsed_seconds']:6.2f}s", flush=True)
        if res["returncode"] != 0:
            any_fail = True
            for ln in res["stderr_tail"]:
                print(f"      stderr: {ln}", flush=True)

    total_elapsed = round(time.monotonic() - t_start, 3)
    overall_status = "PASS" if not any_fail else "FAIL"

    receipt = {
        "bundle_version": "gf1-v2-master-reproducibility-bundle",
        "mode": mode_name,
        "status": overall_status,
        "timestamp_utc": dt.datetime.now(dt.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
        "platform": {
            "system": platform.system(),
            "release": platform.release(),
            "machine": platform.machine(),
            "python": platform.python_version(),
        },
        "total_elapsed_seconds": total_elapsed,
        "manifest_verification": manifest_res,
        "exact_arithmetic": arith_res,
        "modules_executed": module_results,
        "full_mode_deferred_modules": [s[0] for s in full_only_specs] if args.fast else [],
    }

    receipt_path = args.receipt or (DEFAULT_FAST_RECEIPT if args.fast else DEFAULT_FULL_RECEIPT)
    receipt_path.write_text(json.dumps(receipt, indent=2, ensure_ascii=False) + "\n")
    print(f"\nOVERALL {overall_status} ({mode_name} mode) in {total_elapsed:.2f}s -> {receipt_path}", flush=True)
    return 0 if not any_fail else 1


if __name__ == "__main__":
    sys.exit(main())
