# Lean 4 Formalization (`lean4/OneExponent/`)

Compiled with **Lean 4.19.0** and Mathlib (**80 modules**, **5,029** audited kernel theorems / ~2,101 source-level `theorem`/`lemma` declarations, **0 warnings**, **0 `sorry`**, **0 `native_decide`**, **0 `Lean.ofReduceBool`**, **0 custom axioms** — strictly `{propext, Classical.choice, Quot.sound}`).

## Trust Scope (Matching Table 2 of the Paper)

### Tier I — Unconditional End-to-End Lean 4 Theorems
- **Four-game ordering & upper transfer** (`FourGames.lean`, `UpperTransferComplete.lean`): $F_T \le B_T = O_T \le V_T$ and $V_T \le C T^{g_*} L^{2-g_*}$ (equivalent up to constants under $\lceil \log_2 T \rceil$).
- **Heat--Valley Saddle** (`HeatThreeFifths.lean`, `ValleyLowerHalf.lean`, `FiniteNoGo73.lean`): $M_1(n) \le \sqrt{n}$ for all $n \ge 1$, the strict Catalan heat bound $M_1(n) < \sqrt{n}$ for all $n \ge 2$, and the peak-collapse lower bound for odd $n$.
- **Fractional Gaussian Law & Sub-$3/5$ Breakthrough** (`GaussianSec3Complete.lean`): proves `Pass(442061/1000000)` and `gaussian_g_lt_three_fifths` ($g_* < 59051/100000 < 3/5$). *(Refined digits of $g_G < 180257539487677/305257539487677 < 0.5905097047$ and the sub-$0.59$ Poisson-valley bound $g_* \le 1436009/2436009$ are Tier III written proofs + exact rational verifiers.)*
- **Multiclass Dimensional Separation** (`MulticlassSeparation.lean` + `GaussianSec3Complete.lean`): unconditional $F_T^{(3)} \ge 2^{-19} T^{5/8}$ for all $T \ge 1$, hence $V_T = o(F_T^{(3)})$. *(Note: `MulticlassSelfContained.lean` checks exponent arithmetic only.)*
- **Method-level Barriers** (`FiniteNoGo73.lean`, `UniversalWall0605.lean`): no single word on $n \le 73$ letters certifies $s = 153/400$; closing inequality of the volume-potential wall at $0.605432$ for admissible walks.

### Tier II — Conditional Lean 4 Modules (Not Used as Unconditional Claims)
- `MainEquivalence.lean`: proves the common four-game exponent given the lower bound on $F_T$ (which is proved in Appendix B of the paper).
- `V2LowerWitness.lean`, `V2LowerOU0580276.lean`, `TSRWContinuumBridge.lean`: conditional lower-bound check ($g_* > 0.580276$) assuming a continuum bridge and integral bounds (unused in headline claims; the paper's $g_* > 0.5802965$ is Tier III in Appendix G + `verification/verify_all_v2.py`).

## Verification

From the repository root:
```bash
./lean4/verify.sh
```
