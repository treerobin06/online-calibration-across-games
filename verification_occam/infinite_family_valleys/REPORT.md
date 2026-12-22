# Audit Report: Uniform Analytic Infinite-Family Valley Theorems (GF1 v59 Sealed)

Status: **PASS_ALL_UNIFORM_AND_INSTANCES** (`0 float`, `0 assert`, `0 ast.Div`, `-B == -B -O`, 20/20 concrete instances including `K1000000` and `R1000000`, 27/27 semantic negative controls rejected, live `PROOFS.md` + `CERT.json` + `RESULT.json` + `GF1_UNIFIED_THEORY.md` + `SHA256SUMS` integrity binding, 10/10 external `/tmp` tamper mutations caught).

## P1 Remediation Summary (Closing `AUDIT_V58_INFINITE_K_R_OPENAI.md`)

1. **P1-1 Closed (Self-Contained Parameterized Theorem II.4' for Arbitrary $M_0 \ge 50$):**
   - `PROOFS.md` §0 now states and proves **Parameterized Theorem II.4'** directly for arbitrary cutoff $M_0 \ge 50$, tracing every $M_0$-dependent constant in Steps 5–6:
     - Pointwise error integral on $[t, n^2]$: $n^2 e^{-\ell_n^2/2} \le \frac12 n^{-M_0}$ for all $n \ge N_3(M_0) = \lceil e^{2(M_0+3)}\rceil$.
     - Tail integral beyond $n^2$: moment order $k = \lceil M_0 \rceil + 1$ gives explicit finite constants $C_G(k)$, $C_P(k, \eta, \Lambda)$, $C_{\mathrm{tail}}(k, H, \eta, \Lambda)$ and net exponent $-2k + (k+1)H < -M_0 - (M_0/2 + 1)$, yielding $\int_{n^2}^\infty f_{LR}(y)\,dy \le \frac12 n^{-M_0}$ for all $n \ge N_4(M_0, \text{datum})$.
     - Ledger payment under `(V6')` ($\delta + q u_0 < M_0$): with $\Delta_{M_0} = M_0 - (\delta + q u_0) > 0$, $n^{-M_0} \le \frac12 b_n x^q$ for all $n \ge N_6(M_0, \text{datum}) = \lceil 2^{1/\Delta_{M_0}} \rceil$.
     - Fekete self-substitution `(F1)` absorbs any finite $N_0^*(M_0)$ into $M_q(n) \le n^{H+\delta}$ for **every** $n \ge 1$.
   - Verified symbolically and numerically at `K1000000` ($K = 10^6, m = 3, D = 39000, M_0 = 50$) and `R1000000` ($r = 10^6, m = 4000003, D = 682, M_0 = 2000003$).

2. **P1-2 Closed (Fail-Closed Manifest & Proof Integrity Binding):**
   - `verify_v59_infinite_k_r.py` enforces live SHA-256 verification of `PROOFS.md`, `GF1_UNIFIED_THEORY.md`, and every file in `SHA256SUMS` (`CERT.json`, `PROOFS.md`, `REPORT.md`, `RESULT.json`, `verify_v59_infinite_k_r.py`), plus semantic proof-token cross-checks on `PROOFS.md` and required-instance completeness checks.
   - Any missing or tampered `CERT.json`, `PROOFS.md`, `REPORT.md`, `RESULT.json`, `verify_v59_infinite_k_r.py`, or `SHA256SUMS` exits with `RC != 0`.

## Headline Theorems

- **Theorem A ($K \ge 4, r = 1$, Literal Theorem II.4):** Unconditional pass for every integer $K \ge 4$ with $\Delta_s(K) = 1/(360000 K)$, $D(K) = 39\sqrt{K}$, $M_0 = 50$, beating bare-Gaussian $g_{\mathrm{Gauss}}(K)$ strictly.
- **Theorem B0 (Literal-`(V6)` Obstruction):** Exact rational bracket $r_* \in [48866573/2000000,\ 122166433/5000000] = [24.4332865,\ 24.4332866]$.
- **Theorem B1 ($r \in [1, 24]$, Literal Theorem II.4):** $\Delta_s(r) = \frac{1}{500000\,r(1+\ln r)}$, $D(r) = 46(1+\ln r)$ with $M_0 = 50$.
- **Theorem B2 ($r \in [1, \infty)$, Parameterized Theorem II.4'):** Same closed-form family with $M_0(r) = \max(50, \lceil \delta + q u_0 \rceil + 1)$ for every real $r \in [1, \infty)$.

## Reproduction

```bash
python3 -B verify_v59_infinite_k_r.py > VERIFY_B.txt
python3 -B -O verify_v59_infinite_k_r.py > VERIFY_BO.txt
cmp VERIFY_B.txt VERIFY_BO.txt
shasum -a 256 -c SHA256SUMS
```
