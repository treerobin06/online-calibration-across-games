# Online Calibration Below the Square-Root Barrier Across Games and Dimensions

[![Zenodo Concept DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25493448.svg)](https://doi.org/10.5281/zenodo.25493448)

**Authors:** Bowen Jiang (Shanghai Jiao Tong University), Xue Wang (Independent Researcher), Tao Yao\* (Shanghai Jiao Tong University)

This repository archives the **Preprint v2.1 (December 22, 2026)** manuscript, self-contained LaTeX source, **80-module / 5,029-theorem Lean 4.19.0 formal verification library**, and **19 read-only pure-`Fraction` verification suites** for:

> **Online Calibration Below the Square-Root Barrier Across Games and Dimensions**

## Headline Results

1. **Binary Four-Game Unification, Breaking $3/5$, and Beating Gaussianity ($g_{\mathrm{NG}} < g_G$):**
   - Unifies all four simultaneous binary calibration games ($F_T \le B_T = O_T \le V_T$) to one computable word-tree fixed-point exponent $g_*$ with zero-iterated-log ratio $V_T/F_T = O(L^{5-4g_*}) = o(L^{2.678814})$, and separates all four games through horizon eight ($F_7 \le 3225647/2000000$, $F_8 \le 28116687/16000000$) alongside exact $V_2^{(3)} = 32/15$.
   - Alphabet-space excursion accounting with fractionally differenced Gaussian noise proves $M_q(n) \le n^{H_q}$ ($H_q = \arccos(1 - 1/q)/\pi$) with zero lookup tables, giving the unconditional **Tier I Lean 4** upper bound
     $$g_* \le g_G < \frac{180257539487677}{305257539487677} < 0.5905097047 < \frac{59051}{100000} < \frac{3}{5},$$
     strictly breaking the natural square-root barrier $3/5$ and ruling out the matching lower bound whose attainability Qiao and Valiant (§4) left open.
   - Immediately upgrades the anytime $\mathrm{poly}(T)$-bit forecaster of Noarov (2026, Theorem 1.1 & Corollary 2.11) to $O(T^{59051/100000})$.
   - **Nonlinear tent-harmonic transport strictly improves on $g_G$ itself** (Tier III): proves $g_* < g_G$ qualitatively and quantitatively certifies
     $$g_* \le g_{\mathrm{NG}} = \frac{31975523574641397}{54149023574641397} < 0.590509698307 < 0.5905097 < g_G,$$
     proving Gaussianity is not sharp, together with unrestricted enclosures for $M_{1.22103}(4)$ and $M_{1.22103}(8)$ (36,049-state Fenchel dual).
   - A five-coordinate conditional-OU Rayleigh witness proves $g_* > 24216785303321/41731742120121 > 0.5802965$, locking the four-game binary bracket $(0.5802965, g_{\mathrm{NG}}]$ to width **$< 0.010214$** (narrowing Noarov 2026 by $63.3\%$, Zou 2026 by $84.7\%$, Chen 2026 by $89.9\%$, and Qiao–Valiant 2021 by $92.6\%$).

2. **Multiclass Rates Below Half Roughness & Complete $(K,r)$ Phase Diagram:**
   - Reading outer-$\ell_1$ upper rates as $1 - 1/(K + H)$, the single pressure relation $\cos(\pi H) = 1 - 1/q$ yields simultaneous-offset rates $O(T^{5/7}\log^{4/7}(2T))$ at $K=3$ (and $H < 1/2$ for all $K \ge 4$) and rectangular-cell Sperner rates **$O(T^{0.710296})$** at $K=3$, $< 0.771765$ at $K=4$, upper exponent **$13/16$** at $K=5$, and $< 0.902169$ at $K=10$.
   - Lean 4 unconditionally checks ternary dimension separation $F_T^{(3)} \ge 2^{-19}T^{5/8}$, $V_T = o(F_T^{(3)})$, and self-contained amplification `M_SELF` ($g_{\mathrm{self}}(3) = 367154/586571$).
   - First-split repair with predictable tilting proves $V_T^{(3)} = \Omega(T^{0.6482})$ and $g_3 \ge 64821/100000 = 0.648210 > 842870/1300547 > 9/14$, locking the ternary bracket to **`[0.648210, 0.710296)`** (exact width $< 0.062086$), reaching $g_K \ge 2/3$ already at $K \ge 4$, and yielding uniform outer-$\ell_1$ constant $2^{-20}$ for $K \ge 87$.
   - **Complete 25-cell $(K,r)$ phase diagram ($K \ge 2, r \ge 1$):**
     - **Universal fractional collapse:** $F_{T,r}^{(K)} = 0$ (unattained) for all $K \ge 2, r > 1$, while $B_{T,r}^{(K)} = O_{T,r}^{(K)} \le V_{T,r}^{(K)}$.
     - **Exact zero-log-gap phase:** $\frac{1}{108\sqrt{6}} T^{1/r} \le B_{T,r}^{(K)} = O_{T,r}^{(K)} \le V_{T,r}^{(K)} \le 2 T^{1/r}$ for **all $K \ge 3, r \ge 2$** with universal constants independent of $K, r, T$.
     - **Dimensional cliff at $r=2$:** Binary ($K=2, r=2$) lies inside **`(0.339534, 0.355770)`** (exact width $< 0.016236$, strictly separating fixed-$J$ opponents with at most $J$ piecewise-constant conditional Bernoulli mean segments $\widetilde{O}(T^{1/3}J^{1/6})$) vs. multiclass exact $1/2$.
     - **Intermediate multiclass strip ($K \ge 3, 1 < r < 2$):** Powered Sperner upper bounds joining $1/2$ continuously at $r=2$, paired with purely oblivious lowers strictly past $1/2$ (`[1178/2355, 0.570099)` at $K=3$, `[17/33, 0.590608)` at $K=4$, `[25/48, 0.604202)` at $K=5$, `[65/123, 0.634059)` at $K=10$) and exact limits $\lim_{K\to\infty}\underline{g}(K,r) = \lim_{K\to\infty}\overline{g}(K,r) = 1/r$.

3. **Eleven Method-Level Obstructions:**
   - Certifies eleven sharp walls: volume potentials ($g > 0.605432$, Lean 4), direct Fekete no-go ($n \le 73$, Lean 4), arbitrary finite non-stationary unequal-variance PSD Gaussian Gram lock at $H_G(q)$ (114 exact LMIs), fractional Gaussian noise $p_{\sup} = (1+\cos\pi H)^{-1}$, bounded-innovation causal $(1-B)^d$, stationary Hermitian convolution DPP $p_{\sup} = 1/2$ & lookahead divergence at $n=7$, Schilder sharpness, 2D island-cut & Gaussian linear-split walls, per-row Sperner ceiling ($\approx 0.710295$), ternary predictable-tilt ceiling ($< 811/1250$), finite Fenchel–Bellman duality, and the conditional-OU ceiling ($0.5804$).

## Repository Structure

| Path | Description |
| :--- | :--- |
| `Online_Calibration_Below_the_Square_Root_Barrier_Preprint_v2.1.pdf` | Preprint v2.1 PDF (228 pages, 55/55 embedded Type-1 fonts, strict 8.00-page main body + Appendices A–R) |
| `paper/` | Self-contained arXiv-ready LaTeX source (`main.tex`, `main.bbl`, `refs.bib`, `table*.tex`, `proofs/`, `proofs_v2/`, `figures/`) |
| `lean4/` | Lean 4.19.0 formalization (`80` modules, `5,029` theorems, `0` warnings, `0` `sorry`, standard axioms only) + `./verify.sh` |
| `verification/` | 19 read-only pure-`Fraction` verification suites (`0 float`, `0 assert`, `-B == -B -O`) + `./run_all.sh` |
| `SHA256SUMS.txt` | Complete SHA-256 manifest of all release artifacts |

## One-Command Verification

### 1. Lean 4.19.0 Kernel Replay (`Tier I`)
Requires Lean `v4.19.0` (managed automatically by `elan` via `lean4/lean-toolchain`):
```bash
cd lean4
./verify.sh
```
This runs `lake build`, `lake env lean AuditAllDecls.lean`, and `lake env lean VerifyAxioms.lean`, checking all `5,029` theorems across `80` modules with `0` warnings and confirming only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

### 2. Exact-Rational Certificate Replay (`Tier III`)
Requires Python 3.10+ (standard library only — zero external dependencies):
```bash
cd verification
./run_all.sh
```
This executes all **19 exact-rational verification suites** (`verify_all_v2.py` plus all 18 supplementary verifiers covering non-Gaussian transport $g_{\mathrm{NG}} < g_G$, the 25-cell $(K,r)$ phase diagram, binary polylog ratio & $T \le 8$, $g_3 \ge 64821/100000$, and all 11 walls) identically under both `python3 -B` and `python3 -B -O`.

## Version History & Zenodo Archive

- **Concept DOI (always resolves to latest version):** [https://doi.org/10.5281/zenodo.25493448](https://doi.org/10.5281/zenodo.25493448)
- **v2.1 (`v2.1-preprint-20261222`, Dec 22, 2026):** Adds nonlinear tent-harmonic transport strictly below $g_G$ ($g_* \le g_{\mathrm{NG}} < 0.590509698307 < 0.5905097 < g_G$), the complete 25-cell $(K,r)$ phase diagram with exact $\Theta(T^{1/r})$ for $K \ge 3, r \ge 2$ and binary $r=2$ cliff $(0.339534, 0.355770)$, upgraded $g_3 \ge 64821/100000 = 0.648210$, binary polylog ratio $O(L^{5-4g_*})$ & $T \le 8$, exact $V_2^{(3)} = 32/15$, 11 method-level obstructions, Appendices A–R (228 pp.), and 19 pure-`Fraction` suites (Lean 4 library byte-identical at 80 modules / 5,029 theorems).
- **v2.0 (`v2.0-preprint-20261222`, Dec 22, 2026):** Breaks $3/5$ barrier ($g_G < 0.5905097047$), tightens binary lower bound ($> 0.5802965$), adds multiclass rates, direct outer-$\ell_r$ law, 8 walls, and 80-module / 5,029-theorem Lean 4.19.0 library ([https://doi.org/10.5281/zenodo.25510422](https://doi.org/10.5281/zenodo.25510422)).
- **v1.0 (`v1.0-preprint-20261221`, Dec 21, 2026):** Initial timestamped preprint release ([https://doi.org/10.5281/zenodo.25493449](https://doi.org/10.5281/zenodo.25493449)).

## License

MIT License (see `LICENSE`).
