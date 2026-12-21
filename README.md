# Online Calibration Across Games and Dimensions

**Preprint (v1, December 21, 2026)**  
**Authors:** Bowen Jiang<sup>1</sup>, Xue Wang<sup>2</sup>, Tao Yao<sup>1,*</sup>  
<sup>1</sup> Shanghai Jiao Tong University, Shanghai, China (`{bowenjiang, taoyao}@sjtu.edu.cn`)  
<sup>2</sup> Independent Researcher (`wxie91@gmail.com`)  

[![Preprint PDF](https://img.shields.io/badge/Preprint-PDF%20(62%20pp.)-blue)](Online_Calibration_Across_Games_and_Dimensions_Preprint_v1.pdf)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25493449.svg)](https://doi.org/10.5281/zenodo.25493449)
[![Lean 4.19.0](https://img.shields.io/badge/Lean%204.19.0-675%20theorems%20%7C%200%20sorry-brightgreen)](lean4/)
[![License: MIT](https://img.shields.io/badge/License-MIT-lightgrey.svg)](LICENSE)

---

## Abstract & Main Results

We study worst-case cumulative exact-price $\ell_1$ calibration error over a known horizon $T$ across all four simultaneous binary calibration games—deterministic fractional play ($F_T$), known-law play ($B_T$), oblivious play ($O_T$), and adaptive play ($V_T$)—and extend the framework to binary outer-$\ell_r$ norms ($r > 1$) and fixed-$K$ multiclass outer-$\ell_1$ play ($K \ge 3$):

1. **Four-Game Binary Unification ($F_T \le B_T = O_T \le V_T$)**: All four simultaneous binary games share one computable growth exponent $g = g(s_*)$ defined by a conditional suffix-product test on ordered words, with all-horizon quantitative ratio $V_T / F_T = O(L^{5-g})$ ($L = \log_2(2T)$). We also solve short horizons exactly ($F_3 < B_3 = 17/18$, $V_5 > B_5$, and ternary $B_3(3) = 36/13 < V_3(3) = 214/75$).
2. **Narrowed Self-Contained Certified Binary Enclosure**: The common binary exponent satisfies the exact rational enclosure
   $$\frac{45161895}{78716327} < g(s_*) \le \frac{605391}{1000000}$$
   (outward-rounded $(0.57372, 0.605391]$, exact width $0.031661$, strictly separating $g$ from both $4/7$ and $8/13$; retuned upper bound $50449250/83333357 \approx 0.60539083$).
3. **One Prior-Free Strict-Board Rule Across Tasks**: A single known-horizon, prior-free, strict-board online rule running in $\mathrm{poly}(T)$ bit time (for fixed $K, r$) attains the binary $\ell_1$ upper bound $0.605391$, improves binary outer-$\ell_r$ rates ($r = 2$: $0.36129$, with matching lower bounds $> 1/(r+1)$), and breaks the classical $K/(K+1)$ barrier for every fixed $K \ge 3$ ($K = 3$: $u_3 \approx 0.73990 < 3/4$).
4. **Unconditional Binary-vs-Ternary Dimension Separation ($V_T = o(F_3(T))$)**: Even deterministic fractional ternary play incurs worst-case expected error at least
   $$F_3(T) \ge 2^{-19} T^{5/8} \qquad (\forall T \ge 1),$$
   strictly exceeding the binary adaptive upper bound $0.605391$ (certified gap $19609/1000000 = 0.019609$; table-free refinement $429/686$; large-$K$ lower bounds approaching $1$). We also certify three families of local-potential obstructions around $3/5$, including $D_{1/2}(N) < \sqrt{N}$ for all $2 \le N \le 527$.

---

## Repository Structure

| Path | Description |
| :--- | :--- |
| [`Online_Calibration_Across_Games_and_Dimensions_Preprint_v1.pdf`](Online_Calibration_Across_Games_and_Dimensions_Preprint_v1.pdf) | Full 62-page preprint PDF (8-page main text, 1-page statements & references, 53-page Appendices A–J; 40/40 embedded Type-1 fonts). |
| [`paper/`](paper/) | Self-contained LaTeX source (`main.tex`, `appendix.tex`, `proofs/`, `refs.bib`, Type-1 vector figure `figures/fig2_exponent_bracket.pdf`, and plotting script). |
| [`lean4/`](lean4/) | Complete **Lean 4.19.0** formal verification library (`OneExponent/`, `VerifyAxioms.lean`, `verify.sh`, `AXIOM_AUDIT_RECEIPT.txt`, negative controls). |
| [`verification/`](verification/) | Exact-rational verification entry points (`verify_all_v2.py`, `check_manuscript.py`, `check_round1.py`), `116`-file SHA-256 manifest (`BUNDLE_MANIFEST.json`), and recorded fast replay receipt (`VERIFY_FAST_RECEIPT.json`). |

---

## Formal Verification & Trust Boundary

- **Lean 4.19.0 Kernel Proofs (`lean4/`)**: **675 public kernel-checked theorems** (`674` entries audited in `VerifyAxioms.lean` with `BAD=0`: `673` public theorems + `1` inductive predicate `OneExponent.Multiclass.TraceSpec`, plus `2` trace lemmas `TraceSpec.stopped_only_last` and `TraceSpec.prefix`; `0 sorry`, `0` custom axioms, `0 native_decide`/`ofReduceBool`, standard axioms `propext`, `Classical.choice`, `Quot.sound` only).
  - Unconditionally formalized end to end in Lean: four-game ordering ($F_T \le B_T = O_T \le V_T$), pressure fixed point, direct finite bounds, rational certificate arithmetic, and **`ternary_five_eighths_lower`** ($F_3(T) \ge 2^{-19}T^{5/8}$ for every $T \ge 1$).
  - Formally derived in Lean given the paper's binary upper-bound premise (`UpperBound sStar`, $g(s_*) \le 605391/1000000$): **`binary_vs_ternary_separation`** ($V_T = o(F_3(T))$).
  - Replay:
    ```bash
    cd lean4 && ./verify.sh
    ```
- **Exact-Rational Certificate Verifiers (`verification/`)**: All large numerical certificates (the `192`-state lower witness, `238,207`-leaf entropy inequality, short-horizon exact games, outer-$\ell_r$, multiclass $K \ge 3$, and local-potential obstructions through $N = 527$) are verified with zero floating-point error using Python `fractions.Fraction` and arbitrary-precision integer arithmetic (`116/116` SHA-256 manifest verification + `13` exact-rational groups + `18/18` fast modules pass in ~70s under `verify_all_v2.py --fast`; full certificate bundle archived in GitHub Releases / Zenodo).

---

## Rebuilding the Preprint PDF

```bash
cd paper
pdflatex -interaction=nonstopmode main.tex
bibtex main
pdflatex -interaction=nonstopmode main.tex
pdflatex -interaction=nonstopmode main.tex
```

---

## Citation

If you use this preprint, Lean 4 formalization, or verification artifacts, please cite:

```bibtex
@misc{jiang2026onlinecalibration,
  title         = {Online Calibration Across Games and Dimensions},
  author        = {Bowen Jiang and Xue Wang and Tao Yao},
  year          = {2026},
  month         = {December},
  note          = {Preprint v1 (with Lean 4.19.0 formalization and exact-rational certificate verifiers)},
  doi           = {10.5281/zenodo.25493449},
  url           = {https://github.com/treerobin06/online-calibration-across-games}
}
```
