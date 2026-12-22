# Lean 4.19.0 Formalization — Online Calibration Below the Square-Root Barrier

This directory contains the self-contained Lean 4.19.0 formalization accompanying:

> **Online Calibration Below the Square-Root Barrier Across Games and Dimensions**

## Scope (Tier I Unconditional Kernel Theorems)

- **Toolchain:** `leanprover/lean4:v4.19.0` (exact dependency lock in `lake-manifest.json`)
- **Scale:** **80** modules (`OneExponent.lean` + `OneExponent/*.lean`), **5,029** formalized theorems, **0** compiler warnings, **0** `sorry`, standard axioms only (`propext`, `Classical.choice`, `Quot.sound`).
- **Core results kernel-checked unconditionally:**
  - Four-game binary equivalence ($F_T \le B_T = O_T \le V_T$) via the non-anticipative word-tree fixed point (`OneExponent/` frozen core).
  - Exact $q=1$ Catalan heat upper bound ($M_1(n) < \sqrt{n}$) and peak-flip valley lower bound ($M_1(3) = 5/4$, $\alpha(1) = 1/2$).
  - Anti-persistent fractional Gaussian noise upper bound $g_* \le g_G < 180257539487677/305257539487677 < 0.5905097047 < 59051/100000 < 3/5$ (`lt_three_fifths`).
  - Ternary separation $F_T^{(3)} \ge 2^{-19} T^{5/8}$, $V_T = o(F_T^{(3)})$, and self-contained amplification `M_SELF` ($g_{\mathrm{self}}(3) = 367154/586571$).
  - Unconditional binary word floor (`L_C1`), volume-potential universal wall ($g > 0.605432$), and direct Fekete no-go ($n \le 73$).
- **Tier II (conditional interface, superseded by Tier III):** degree-six hidden-OU arithmetic module isolates its continuum bridge as an explicit hypothesis.
- **Tier III:** analytic proofs with read-only pure-`Fraction` verifiers live in `../verification/`.

## One-Command Replay

```bash
chmod +x verify.sh
./verify.sh
```

Verified receipts from a clean cold build are included in `BUILD.log`, `AUDIT_ALL_DECLS.log`, `AXIOMS.log`, and `SHA256SUMS`. Negative-control tamper tests reside under `negative_controls/`.
