# Online Calibration Below the Square-Root Barrier Across Games and Dimensions

[![Zenodo Concept DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25493448.svg)](https://doi.org/10.5281/zenodo.25493448)

**Authors:** Bowen Jiang (Shanghai Jiao Tong University), Xue Wang (Independent Researcher), Tao Yao\* (Shanghai Jiao Tong University)

This repository archives the complete arXiv preprint, standalone **Companion Technical Report**, self-contained LaTeX sources, **Lean 4.19.0** formal verification libraries, and **exact-rational Python verification suites** (no verification decision relies on floating-point arithmetic, standard library only) for:

> **Online Calibration Below the Square-Root Barrier Across Games and Dimensions**

---

## Headline Results

### 1. Strict Three-Exponent Separation Across Dimensions
$$g_* \;\le\; \frac{1436009}{2436009} \;<\; \frac{73746442445}{114886987912} \;\le\; g_{\mathrm{slice}} \;\le\; \frac{9}{14} \;<\; \frac{649127}{1000000} \;\le\; \underline{g}(3) \;\le\; \overline{g}(3) \;\le\; \frac{2401}{3401}.$$

- **Binary four-game unification & sub-1% window:** All four standard binary games ($F_T \le B_T = O_T \le V_T$) share one minimax exponent $g_*$ with $V_T/F_T = O(L^{5-4g_*}) = o(L^{2.678814})$, pinned to
  $$\frac{24216785303321}{41731742120121} \;=\; 0.5802965\ldots \;<\; g_* \;\le\; \frac{1436009}{2436009} \;<\; 0.589493 \;<\; \frac{59}{100} \;<\; g_G \;<\; \frac{3}{5},$$
  an interval of width **$< 0.009196$** (narrowing Noarov 2026 by $66.95\%$, Zou 2026 by $86.2\%$, Chen 2026 by $90.9\%$, and Qiao–Valiant 2021 by $93.4\%$).
- **Breaking $3/5$ and the Gaussian floor $g_G$:** Alphabet-space excursion accounting yields the exact **Fractional Gaussian Law** $M_{\alpha,\beta}(n) \le n^H$ with $\cos^2(\pi H) = (1 - 1/\alpha)(1 - 1/\beta)$ (Tier I Lean 4 certifies $g_* < 59051/100000 < 3/5$, ruling out the matching lower bound whose attainability Qiao and Valiant 2021, §4 left open). Drilling random Poisson valleys strictly beats the Gaussian floor $g_G < 0.5905097047$ by more than $0.001$, and immediately upgrades the anytime $O(\log(2t))$-time algorithm of Noarov (2026, Thm. 1.1 & Cor. 2.11) to $O(T^{1179/2000}) = o(T^{59/100})$.
- **Universal 1D slices ($K \ge 3$):** Whenever conditional means stay on any nondegenerate closed line segment in $\Delta_{K-1}$ with at least three active outcomes, all four games share one universal exponent $g_{\mathrm{slice}} \in [73746442445/114886987912,\, 9/14]$ (width $< 0.000953 < 10^{-3}$, strictly separated from binary by $> 0.0524$ and from the full ternary simplex by $> 0.00626$).
- **Full ternary bracket & multiclass lower bounds:** $F_T^{(3)} \ge c\,T^{649127/1000000}$ and $V_T^{(3)} = O(T^{2401/3401})$ ($< 0.705969$, width $< 0.056842$; inner log-bearing exponent $48019/68019$). Tier I Lean 4 proves $F_T^{(3)} \ge 2^{-19}T^{5/8}$ and $V_T = o(F_T^{(3)})$; for $K \ge 4$, $\underline{g}(K) \ge 2/3$ (with uniform constant $2^{-20}$ for $K \ge 87$).

### 2. Spectral-Valley Master Theorem & Uniform Infinite Families
One parameterized **Spectral-Valley Master Theorem** (valid for arbitrary tail cutoff $M_0 \ge 50$) turns six finite inequalities (V1)–(V6) into a pressure bound, certifying:
- **Nine single valley data** (`K = 2` at `r = 1, 3/2, 2, 3`; `K = 3, 4, 5, 10` at `r = 1`), including `K = 5` strictly below `13/16`;
- **Uniform family for all $K \ge 4$ ($r = 1$, $M_0 = 50$):** strictly below the rectangular-Sperner Gaussian bound $1 - 1/(K + H_G)$ by $> 1/[360000\,K(K + \tfrac12)^2]$;
- **Uniform family for all real $r \ge 1$ ($K = 2$, $M_0 = \max\{50, \lceil 2r\rceil + 3\}$):** strictly below the binary Gaussian curve $u_G(r) = (r + s_r)/[r(r + 1 + s_r)]$ by $> 1/[500000\,r^2(1 + \ln r)(r + \tfrac32)^2]$, with the exact literal-(V6) $M_0 = 50$ cutoff pinned to $r_* \in [48866573/2000000,\, 122166433/5000000] = [24.4332865,\, 24.4332866]$.

### 3. Outer-$\ell_r$ Dimensional Cliff ($K \ge 2, r \ge 1$)
- **Universal fractional collapse:** $F_{T,r}^{(K)} = 0$ (unattained) for every $K \ge 2, r > 1$.
- **Exact zero-log-gap phase:** $\frac{1}{3\sqrt{3}}\,T^{1/r} \le B_{T,r}^{(K)} = O_{T,r}^{(K)} \le V_{T,r}^{(K)} \le 2\,T^{1/r}$ for **all $K \ge 3$ and $r \ge 2$**.
- **Binary $r = 2$ cliff:** $g(2,2) \in (0.339534,\, 0.355627]$ (direct non-Gaussian upper bound $177813094821/500000000000 < 1233341/3466682 < 0.355770$), separated from $1/2$ by $> 0.144$.
- **Intermediate strip ($K \ge 3, 1 < r < 2$):** Powered Sperner upper bounds meeting $1/2$ at $r = 2$, purely oblivious lower bounds strictly above $1/2$ (`[970891/1901817, 11462/20193]` at $K = 3, r = 3/2$), and $\lim_{K\to\infty} \underline{g}(K,r) = \lim_{K\to\infty} \overline{g}(K,r) = 1/r$.

### 4. Fourteen Method-Level Obstructions (Companion Technical Report, Parts II--III)
Proves sharp limits for volume potentials ($> 0.605432$, Lean 4), short words ($n \le 73$, Lean 4), arbitrary non-stationary Gaussian covariance arrays, causal filters & determinantal paths, single-profile valley architectures ($0.5890$), conditional-OU & public-terrain binary lower bounds ($0.5804$), single-tilt slice walks ($113/176$), 2D island cuts & row-by-row $x+2y$ Sperner cells ($0.710295$), ternary ledger barriers, and ternary lower-bound templates ($0.6497$ and $0.6488$).

---

## Trust Contract (Honest Verification Boundaries)

| Tier | Scope | What is checked |
| :--- | :--- | :--- |
| **Tier I (Lean 4.19.0)** | `lean4/` (`80` modules, `5,029` compiled theorems, `0` warnings, `0` `sorry`, standard axioms `propext`/`Classical.choice`/`Quot.sound` only) | $F_T \le B_T = O_T \le V_T$, $V_T \le C T^{g_*} L^{2-g_*}$, $M_1(n) \le \sqrt{n}$, Heat–Valley Saddle, **$g_* < 59051/100000 < 3/5$**, **$F_T^{(3)} \ge 2^{-19}T^{5/8}$ & $V_T = o(F_T^{(3)})$**, volume-potential closing inequality ($0.605432$), and $n \le 73$ short-word no-go |
| **Tier I-core (Lean 4.19.0)** | `lean4_unified/` (`12` modules, `71` audited theorems, `0` `sorry`, standard axioms only) | Exact rational arithmetic over $\mathbb{Q}$: tilt algebra, two-round multiclass identities, and comparisons between source-certified records (no limits, stochastic processes, or games) |
| **Tier III (Written Proof + Exact-Rational Replay)** | `verification/` (`19` suites), `verification_occam/` (`15` suites), `verification_v3/modules/` (`13` modules) | Headline window $(0.5802965, 1436009/2436009]$, Master Theorem & all 9 data, uniform $K \ge 4$ & $r \ge 1$ families, $2401/3401$ ternary ledger, $649127/10^6$ ternary lower bound, sub-$10^{-3}$ slice bounds, outer-$\ell_r$ cliff, and obstructions (all finite inequalities rechecked in pure `Fraction` arithmetic; zero simulation) |

---

## Repository Structure

| Path | Description |
| :--- | :--- |
| `Online_Calibration_Below_the_Square_Root_Barrier_Preprint.pdf` | Main arXiv preprint PDF (90 pages: 18p main text, 2p references, core Appendices A–N proving every main theorem) |
| `companion_supplement.pdf` | Standalone Companion Technical Report PDF (126 pages: Sections 1–14 covering side-tracks, short games, general predictable requests, all 14 obstructions, extended data tables, superseded precursors, and the $1<r<2$ outer-$\ell_r$ strip) |
| `paper/` | Self-contained arXiv LaTeX source (`main.tex`, `main.bbl`, `refs.bib`, `table*.tex`, `appendices/`, `figures/`) |
| `companion/` | Self-contained LaTeX source for `companion_supplement.pdf` (`companion_supplement.tex`, `companion_refs.bib`, `sections/`) |
| `lean4/` | Tier I Lean 4.19.0 formalization (`80` modules, `5,029` theorems) + `./verify.sh` |
| `lean4_unified/` | Tier I-core Lean 4.19.0 exact-rational arithmetic suite (`12` modules, `71` audited theorems) + `./check.sh` |
| `verification/` | `19` foundational exact-rational verification suites + `./run_all.sh` |
| `verification_occam/` | Unified exact-rational kernel + `14` standalone exact-rational verifiers + `./run_all_occam.sh` |
| `verification_v3/modules/` | `13` standalone exact-rational certificate modules with written proof notes |
| `SHA256SUMS.txt` | Complete SHA-256 manifest covering all release artifacts |

---

## Full End-to-End Replay (4 Commands)

### 1. Lean 4.19.0 Formal Verification (`Tier I` & `Tier I-core`)
Requires Lean `v4.19.0` (managed automatically by `elan` via `lean-toolchain`):
```bash
(cd lean4 && ./verify.sh)
(cd lean4_unified && ./check.sh)
```

### 2. Exact-Rational Certificate Suites (`Tier III`)
Requires Python 3.11+ (standard library only — zero third-party packages, no verification decision relies on floating-point arithmetic, `-B == -B -O`):
```bash
(cd verification && ./run_all.sh)
(cd verification_occam && ./run_all_occam.sh)
```

---

## Version History & Zenodo Archive

- **Concept DOI (always resolves to latest version):** [https://doi.org/10.5281/zenodo.25493448](https://doi.org/10.5281/zenodo.25493448)
- **v3.0 (`v3.0-arxiv-20261223`, Dec 23, 2026):** Full arXiv submission release. Introduces the Spectral-Valley Master Theorem (arbitrary $M_0 \ge 50$), breaking the Gaussian floor by $>0.001$ to $g_* \le 1436009/2436009 < 0.589493$ (width $< 0.009196 < 1\%$), uniform non-Gaussian families for all $K \ge 4$ ($r=1$) and all real $r \ge 1$ ($K=2$, literal cutoff $r_* \in [24.4332865, 24.4332866]$), sharpened ternary bracket $[649127/1000000, 2401/3401)$ via 2-pair $r=1$ joint-martingale ledger, strict three-exponent separation with sub-$10^{-3}$ universal 1D slice bracket $[73746442445/114886987912, 9/14]$ and single-tilt ceiling $113/176$, tightened exact outer-$\ell_r$ constant $1/(3\sqrt{3})$, fourteen method-level obstructions, streamlined 90-page arXiv monograph + 126-page Companion Technical Report, `lean4_unified/`, `verification_v3/`, and `verification_occam/`.
- **v2.1 (`v2.1-preprint-20261222`, Dec 22, 2026):** Nonlinear tent-harmonic transport $g_{\mathrm{NG}} < g_G$, 25-cell $(K,r)$ phase diagram, and 19 foundational `Fraction` suites.
- **v2.0 (`v2.0-preprint-20261222`, Dec 22, 2026):** Breaks $3/5$ via Fractional Gaussian Law ($g_G < 0.5905097047$), tightens binary lower bound ($>0.5802965$), and introduces the 80-module / 5,029-theorem Lean 4.19.0 library ([https://doi.org/10.5281/zenodo.25510422](https://doi.org/10.5281/zenodo.25510422)).
- **v1.0 (`v1.0-preprint-20261221`, Dec 21, 2026):** Initial timestamped preprint release ([https://doi.org/10.5281/zenodo.25493449](https://doi.org/10.5281/zenodo.25493449)).

## License

MIT License (see `LICENSE`).
