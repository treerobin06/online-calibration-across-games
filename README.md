# Online Calibration Below the Square-Root Barrier Across Games and Dimensions

[![Zenodo Concept DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25493448.svg)](https://doi.org/10.5281/zenodo.25493448)

**Authors:** Bowen Jiang (Shanghai Jiao Tong University), Xue Wang (Independent Researcher), Tao Yao\* (Shanghai Jiao Tong University)

This repository archives the **Preprint v2 (December 22, 2026)** manuscript, self-contained LaTeX source, **80-module / 5,029-theorem Lean 4.19.0 formal verification library**, and **read-only pure-`Fraction` verification suite** for:

> **Online Calibration Below the Square-Root Barrier Across Games and Dimensions**

## Headline Results

1. **Binary Four-Game Unification & Breaking the $3/5$ Square-Root Barrier (Tier I Lean 4 + Tier III):**
   - Unifies all four simultaneous binary calibration games ($F_T \le B_T = O_T \le V_T$) to one computable word-tree fixed-point exponent $g_*$.
   - Alphabet-space excursion accounting with anti-persistent fractional Gaussian noise proves $M_q(n) \le n^{H_q}$ ($H_q = \arccos(1 - 1/q)/\pi$) with zero lookup tables, giving the unconditional Lean 4 upper bound
     $$g_* \le g_G < \frac{180257539487677}{305257539487677} < 0.5905097047 < \frac{59051}{100000} < \frac{3}{5},$$
     strictly breaking the natural square-root barrier $3/5$ and ruling out the matching lower bound whose attainability Qiao and Valiant (§4) left open.
   - Immediately upgrades the anytime $\mathrm{poly}(T)$-bit forecaster of Noarov (2026, Theorem 1.1 & Corollary 2.11) to $O(T^{59051/100000})$.
   - A five-coordinate conditional-OU Rayleigh witness proves $g_* > 24216785303321/41731742120121 > 0.5802965$, closing the four-game binary bracket width below **$0.010214$** (narrowing Noarov 2026 by $63.3\%$, Zou 2026 by $84.7\%$, Chen 2026 by $89.9\%$, and Qiao–Valiant 2021 by $92.6\%$).

2. **Multiclass Calibration Below Half Roughness ($H = 1/2$) & Sharp Lower Powers:**
   - Reading outer-$\ell_1$ upper rates as $1 - 1/(K + H)$, the single pressure relation $\cos(\pi H) = 1 - 1/q$ yields simultaneous-offset rates $\widetilde{O}(T^{5/7})$ at $K=3$ (and $H < 1/2$ for all $K \ge 4$) and rectangular-cell Sperner rates **$O(T^{0.710296})$** at $K=3$, $< 0.771765$ at $K=4$, exact **$13/16$** at $K=5$, and $< 0.902169$ at $K=10$.
   - Lean 4 unconditionally checks ternary dimension separation $F_T^{(3)} \ge 2^{-19}T^{5/8}$, $V_T = o(F_T^{(3)})$, and self-contained amplification `M_SELF` ($g_{\mathrm{self}}(3) = 367154/586571$).
   - A first-split repair construction proves $V_T^{(3)} = \Omega(T^{0.648})$ and $\liminf \log V_T^{(3)}/\log T \ge 842870/1300547 > 0.648 > 9/14$ (halving the classical ternary gap to width $< 0.062208$), crosses $2/3$ already at $K \ge 4$, and yields uniform all-horizon constant $2^{-20}$ for $K \ge 87$.

3. **Binary Outer-$\ell_r$ Universal Law ($r > 1$) & Method-Level Obstructions:**
   - For $r > 1$, deterministic fractional play collapses to $F_{T,r} = 0$, while point games satisfy $c_r T^{1/(r+1)} \le B_{T,r} = O_{T,r} \le V_{T,r} \le \widetilde{O}_r(T^{u(r)})$ with $\cos(\pi s_r) = s_r/(2r + s_r)$, certifying **$u(2) < 1233341/3466682 < 0.355770$**.
   - Certifies eight method-level obstructions: universal volume-potential wall ($g > 0.605432$, Lean 4), direct Fekete no-go ($n \le 73$, Lean 4), arbitrary finite non-stationary unequal-variance PSD Gaussian Gram lock at $H_G(q)$ (114 exact LMIs), Schilder first-crossing sharpness, 2D triangular-grid line-cut obstruction, per-row Sperner ceiling ($\approx 0.710295$ at $K=3$), finite Fenchel–Bellman duality, and the conditional-OU lower-bound ceiling ($0.5804$).

## Repository Structure

| Path | Description |
| :--- | :--- |
| `Online_Calibration_Below_the_Square_Root_Barrier_Preprint_v2.pdf` | Preprint v2 PDF (122 pages, 100% embedded Type-1 fonts, strict 8-page main body + Appendices A–K) |
| `paper/` | Self-contained arXiv-ready LaTeX source (`main.tex`, `main.bbl`, `refs.bib`, `proofs/`, `proofs_v2/`, `figures/`) |
| `lean4/` | Lean 4.19.0 formalization (`80` modules, `5,029` theorems, `0` warnings, `0` `sorry`, standard axioms only) + `./verify.sh` |
| `verification/` | Read-only pure-`Fraction` verification suite (`0 float`, `0 assert`, `-B == -B -O`) + `./run_all.sh` |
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
This executes the master verifier (`verify_all_v2.py` — 10 pillars, 22 negative controls, 11 subverifiers) plus all 5 supplementary verifiers identically under both `python3 -B` and `python3 -B -O`.

## Version History & Zenodo Archive

- **Concept DOI (always resolves to latest version):** [https://doi.org/10.5281/zenodo.25493448](https://doi.org/10.5281/zenodo.25493448)
- **v2.0 (`v2.0-preprint-20261222`, Dec 22, 2026):** Breaks $3/5$ barrier ($g_G < 0.5905097047$), tightens binary lower bound ($> 0.5802965$), adds multiclass rates ($O(T^{0.710296})$, $g_3 > 0.648 > 9/14$, $g_{K\ge 4} \ge 2/3$), direct outer-$\ell_r$ law ($u(2) < 0.355770$), 8 method-level obstructions, and 80-module / 5,029-theorem Lean 4.19.0 library.
- **v1.0 (`v1.0-preprint-20261221`, Dec 21, 2026):** Initial timestamped preprint release ([https://doi.org/10.5281/zenodo.25493449](https://doi.org/10.5281/zenodo.25493449)).

## License

MIT License (see `LICENSE`).
