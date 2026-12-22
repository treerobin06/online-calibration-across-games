# Uniform Analytic Infinite-Family Valley Theorems for GF1 (v59 Sealed — Parameterized Theorem II.4')

**Scope and sources.** All results below build on the valley field and Steps 1–4 of Theorem II.4 (Definition 2 `(V1)–(V5)`) and transfer lemmas (Lemmas II.5–II.6) in the read-only reference `v4_occam/GF1_UNIFIED_THEORY.md` (lines 212–271) and `V3/01_f2_p2_poisson_05895/PROOFS.md` (§§2–9), together with the three-anchor centered-entropy argument of `runs/v57_k4_k5_k10_u34_sweep/PROOFS.md` (§3). To close the large-$r$ proof-transfer gap identified in `AUDIT_V58_INFINITE_K_R_audit.md` (P1-1), **Section 0 proves a complete, self-contained Parameterized Theorem II.4' (Steps 5–6 with arbitrary cutoff $M_0 \ge 50$ and error $n^{-M_0}$)** directly in this file, tracing every constant depending on $M_0$ through truncation, tail moments, ledger payment, and Fekete self-substitution `(F1)`. No hardcoded Hölder-order cap (`m <= 32`) is used: `(V5)` holds for every integer $m \ge 2$ via $B_k \le k^k$.

## Summary of Main Theorems

0. **Theorem II.4' (Parameterized Master Spectral-Valley Theorem for Arbitrary Cutoff $M_0 \ge 50$).** For any real cutoff $M_0 \ge 50$, let `(V6')` denote `(V6)` with $\delta + q u_0 < 50$ replaced by $\delta + q u_0 < M_0$. If a valley datum satisfies `(V1)–(V5)` and `(V6')` for some $M_0 \ge 50$, then $M_q(n) \le n^{H+\delta}$ for **every** integer $n \ge 1$.
1. **Lemma M (Master Closed-Form Single-Cosh-Cap Valley Lemma).** Reduces `(V1)–(V5)` and `(V6)`/`(V6')` for a matched pure cosh-cap datum ($Z = W$, $d = d' = 4/H$, $p = q/(2q-1)$, $\kappa = \sqrt{1 - 1/q}$, $\gamma = (1-p)/(4D)$, $C = 4\gamma$, $c = 1/(1+\rho)$) to four elementary scalar inequalities `(H1)–(H4)`, valid for every integer $m = \lceil 1/(1-p) \rceil \ge 2$.
2. **Theorem A (All Multiclass Dimensions $K \ge 4$, $r = 1$, Literal Theorem II.4).** For **every** integer $K \ge 4$, with $\Delta_s(K) = 1/(360000\,K)$ and $D(K) = 39\sqrt{K}$, Lemma M satisfies **literal, unmodified** Theorem II.4 `(V1)–(V6)` ($M_0 = 50$) and Lemma II.6, yielding
   $$V_K(T) \le C_K\,T^{g_{\mathrm{valley}}(K)}(\log 2T)^{2/(K + s_{\mathrm{valley}}(K))}, \qquad g_{\mathrm{Gauss}}(K) - g_{\mathrm{valley}}(K) = \frac{\Delta_s(K)}{(K + s_G(K))(K + s_{\mathrm{valley}}(K))} > \frac{1}{360000\,K(K + \tfrac12)^2} > 0.$$
   Verified concretely up to $K = 10^6$ (`K1000000`, $m = 3$, $D = 39000$, $M_0 = 50$).
3. **Theorem B0 (Exact Literal-`(V6)` Structural Obstruction for Binary Outer Norms).** For $K = 2$ and outer $\ell_r$ norm ($r \ge 1$) with $q = 1 + s/(2r)$ (Lemma II.5), literal `(V6)` ($\delta + q u_0 < 50$) forces $\delta + q u_0 > (2r + s)\frac{1 - s}{s}$. At $s = s_G(r)$, this equals $(1 - s_G(r))/\cos(\pi s_G(r))$, which is strictly increasing in $r \ge 1$ and crosses $50$ at the unique critical norm
   $$r_* \in \left[\frac{48866573}{2000000},\ \frac{122166433}{5000000}\right] = [24.4332865,\ 24.4332866].$$
   For **every** real $r \ge r_*$, **no** valley datum with $s \le s_G(r)$ can satisfy literal `(V6)`.
4. **Theorem B1 (All Binary Outer Norms $r \in [1, 24]$, Literal Theorem II.4).** For **every** real $r \in [1, 24]$, $\Delta_s(r) = \frac{1}{500000\,r(1 + \ln r)}$ and $D(r) = 46(1 + \ln r)$ satisfy **literal, unmodified** Theorem II.4 `(V1)–(V6)` ($M_0 = 50$) and Lemma II.5 (Theorem I.1 at $r = 1$).
5. **Theorem B2 (All Binary Outer Norms $r \in [1, \infty)$, Self-Contained Parameterized Theorem II.4').** Under **Theorem II.4'** (§0 below) with $M_0(r) := \max(50, \lceil \delta + q u_0 \rceil + 1)$, the **exact same** closed-form family $\Delta_s(r) = \frac{1}{500000\,r(1 + \ln r)}$, $D(r) = 46(1 + \ln r)$ satisfies `(V1)–(V5)`, `(V6')`, and Lemma II.5 for **every** real $r \in [1, \infty)$, with
   $$u_{\mathrm{Gauss}}(r) - u_{\mathrm{valley}}(r) = \frac{\Delta_s(r)}{(r + 1 + s_G(r))(r + 1 + s_{\mathrm{valley}}(r))} > \frac{1}{500000\,r(1 + \ln r)(r + \tfrac32)^2} > 0.$$
   Verified concretely up to $r = 10^6$ (`R1000000`, $m = 4000003$, $D = 682$, $M_0 = 2000003$).

---

## 0. Proof of Parameterized Theorem II.4' (Steps 5–6 with Arbitrary Cutoff $M_0 \ge 50$)

**Theorem II.4'.** *Let $M_0 \ge 50$ be any fixed real number. Suppose a valley datum $(H, \delta, \eta, q, p, \kappa, \gamma, C, c, D, \Lambda, u_0, \varepsilon, \varepsilon', \bar p, Z, W)$ satisfies `(V1)–(V5)` of Definition 2 (`GF1_UNIFIED_THEORY.md` lines 221–229) together with the parameterized insertion condition `(V6')`:*
$$\frac12 < \bar p < p, \quad \bar p \le p_* := \frac{q}{2q-1}, \quad \gamma_{\mathrm{ins}} := (2\bar p - 1)\delta - 2\bar p \eta - \varepsilon' - u_0[q - (2q-1)\bar p] > 0, \quad 1 - u_0(q - 1) \le H + \delta, \quad \delta + q u_0 < M_0.$$
*Then $M_q(n) \le n^{H + \delta}$ for every integer $n \ge 1$.*

**Proof.** Fix the valley datum and $M_0 \ge 50$. Steps 1–4 of Theorem II.4 (Appendix D of the main paper) depend only on `(V1)–(V4)` and make no reference to $50$ or $M_0$. We carry out Steps 5–6 with full, explicit tracking of every constant depending on $M_0$. Write $\ell_n := \log n$ for $n \ge 2$.

### Step 5 (Pointwise Comparison Bound — Independent of $M_0$)
As in `V3/01` §§6–7 (lines 503–658), put $N_H := \lceil 3/H \rceil$ and cover the one-arm success events on $[0, \ell_n]$ by $O(1 + \ell_n^{N_H + 1})$ bins of width $\ell_n^{-N_H}$ (so the within-bin increment variance is $O(\ell_n^{-2 N_H H}) \le O(\ell_n^{-6})$ for every $H > 0$, and every bin is covered once $\ell_n^{-N_H} < 0.01$). Outside a Gaussian oscillation exception of probability at most $e^{-\ell_n^3}$, and discarding bin-pair orthants with $\Pr(\mathcal{E}) < e^{-\ell_n^2}$, the Poisson size-biasing identity, Hölder's inequality with order $m = \lceil 1/(1-p) \rceil$, and the strict inequality `(V5)` yield a finite threshold $N_1(\text{datum}) < \infty$ (independent of $M_0$) such that for all $n \ge N_1(\text{datum})$ and all $y > 0$,
$$f_{LR}^0(y) \;\le\; e^{\varepsilon \ell_n}\big(f_L^0(y) f_R^0(y)\big)^p + e^{-\ell_n^2 / 2}. \tag{5'}$$
*(Remark on Gaussian truncation level: for any standard normal $Z$, truncating at $\tilde{\ell}_n = \sqrt{2 M_0 \log n}$ gives $\Pr(|Z| > \tilde{\ell}_n) \le 2 e^{-\tilde{\ell}_n^2/2} = 2 n^{-M_0}$. Because the valley field uses $\ell_n = \log n$, $\ell_n^2/2 = \frac12(\log n)^2$ dominates $M_0 \log n$ once $\log n \ge 2 M_0$.)*

### Step 6 (Parameterized Integration, $M_0$-Dependent Tail Moment, Ledger Payment, and Fekete Self-Substitution)
We integrate `(5')` over $y \ge t$ by splitting at $Y_n := n^2$:

1. **Main integral on $[t, n^2]$ (independent of $M_0$):**
   By the bounded Gaussian height-shift argument (`V3/01` §8, lines 662–688), for $\tau \in (0, 1)$ defined by $\bar p = \frac12 + (1-\tau)(p - \frac12)$, $f_L^0(y) \le C_\tau A_0(t)^{1-\tau}$ and $f_R^0(y) \le C_\tau B_0(t)^{1-\tau}$ for all $y \ge t$, where $C_\tau$ depends only on the datum. Writing $(f_L^0 f_R^0)^p = (f_L^0 f_R^0)^{p-1/2}\sqrt{f_L^0 f_R^0}$, applying Cauchy–Schwarz on $[t, n^2]$, and restoring the cut-crossing intervals via $f_L \ge e^{-\eta(\ell_n + \Lambda)} f_L^0$ and $f_R \ge e^{-\eta(\ell_n + \Lambda)} f_R^0$ gives
   $$\int_t^{n^2} e^{\varepsilon \ell_n}\big(f_L^0(y) f_R^0(y)\big)^p\,dy \;\le\; C_1(\text{datum})\, n^{2\bar p \eta + \varepsilon}\big(A(t) B(t)\big)^{\bar p} \;\le\; n^{2\bar p \eta + \varepsilon'}\big(A(t) B(t)\big)^{\bar p}$$
   for all $n \ge N_2(\text{datum}) := \lceil C_1(\text{datum})^{1/(\varepsilon' - \varepsilon)} \rceil$, since $\varepsilon < \varepsilon'$.

2. **Truncated pointwise-error integral on $[t, n^2]$ ($M_0$-dependent threshold $N_3(M_0)$):**
   $$\int_t^{n^2} e^{-\ell_n^2 / 2}\,dy \;\le\; n^2 e^{-\ell_n^2 / 2}.$$
   Set $N_3(M_0) := \lceil e^{2(M_0 + 3)} \rceil$. For all $n \ge N_3(M_0)$, $\ell_n = \log n \ge 2(M_0 + 3)$, so $\ell_n^2/2 \ge (M_0 + 3)\log n$, whence
   $$n^2 e^{-\ell_n^2 / 2} \;\le\; n^2 \cdot n^{-(M_0 + 3)} \;=\; n^{-(M_0 + 1)} \;\le\; \frac{1}{2}\, n^{-M_0}.$$

3. **Tail integral beyond $Y_n = n^2$ ($M_0$-dependent moment order $k = \lceil M_0 \rceil + 1$ and threshold $N_4(M_0, \text{datum})$):**
   Let $R_{\max} := \max_{1 \le j \le n} (S'_i - S'_j)$ be the maximum drop on one arm. For every $y > 0$, $f_{LR}(y) \le f_L(y) \le \Pr(R_{\max} \ge y)$. Set integer moment order
   $$k \;:=\; \lceil M_0 \rceil + 1 \;\ge\; M_0 + 1 \;\ge\; 51.$$
   By Markov's inequality, $\Pr(R_{\max} \ge y) \le \mathbb{E}[R_{\max}^{k+1}] / y^{k+1}$ for all $y \ge n^2$, so
   $$\int_{n^2}^{\infty} f_{LR}(y)\,dy \;\le\; \mathbb{E}[R_{\max}^{k+1}] \int_{n^2}^{\infty} y^{-(k+1)}\,dy \;=\; \frac{\mathbb{E}[R_{\max}^{k+1}]}{k\, n^{2k}}.$$
   By the path definition $S'_j = G_j - \ell_n^2 \sum_{[x, x+l] \ni j} l^H$ (`GF1_UNIFIED_THEORY.md` line 216),
   $$R_{\max} \;\le\; R_{\mathrm{Gauss}} + 2\ell_n^2 (e^\Lambda n)^H N_{\max},$$
   where $R_{\mathrm{Gauss}} := \max_{1 \le j, j' \le n} |G_j - G_{j'}|$ and $N_{\max} := \max_{1 \le j \le n} N_j$ is the maximum Poisson coverage count. By $(a+b)^{k+1} \le 2^k(a^{k+1} + b^{k+1})$:
   - *Gaussian range $(k+1)$-th moment:* Since $R_{\mathrm{Gauss}} \le 2 \max_{1 \le j \le n} |G_j - G_1|$ and each $G_j - G_1$ is centered Gaussian with variance $|j - 1|^{2H} \le n^{2H}$, the union bound gives $\Pr(\max_j |G_j - G_1| > u n^H) \le 2n e^{-u^2/2}$ (at truncation level $\tilde{\ell}_n = \sqrt{2(k+1)\log n}$, this tail is $\le 2n^{-k}$). Integrating $(k+1) u^k \min(1, 2n e^{-u^2/2})$ over $u \ge 0$ (splitting at $u_0 = \sqrt{2(k+1)(1+\ell_n)}$) yields
     $$\mathbb{E}[R_{\mathrm{Gauss}}^{k+1}] \;\le\; C_G(k)\, n^{(k+1)H} (1 + \ell_n)^{(k+1)/2}, \qquad C_G(k) := 2^{k+1}\!\left((2k+2)^{(k+1)/2} + 2(k+1)!\right).$$
   - *Poisson coverage count $(k+1)$-th moment:* Each $N_j \sim \mathrm{Poisson}(\mu_n)$ with $\mu_n = \eta(\ell_n + \Lambda)$, so $\mathbb{E}[e^{N_j}] = \exp((e-1)\mu_n)$ (`V3/01` §2, lines 80–83). By the union bound and Markov's inequality, $\Pr(N_{\max} \ge u) \le n \exp((e-1)\mu_n - u)$. Splitting at $u_n = \ell_n + (e-1)\mu_n \le (1 + 2\eta(1+\Lambda))(1 + \ell_n)$ and integrating $(k+1) u^k \Pr(N_{\max} \ge u)$ yields
     $$\mathbb{E}[N_{\max}^{k+1}] \;\le\; C_P(k, \eta, \Lambda)\, (1 + \ell_n)^{k+1}, \qquad C_P(k, \eta, \Lambda) := \big(1 + 2\eta(1+\Lambda)\big)^{k+1} + (k+1)!\, 2^{k+1}.$$
   Combining both bounds gives
   $$\mathbb{E}[R_{\max}^{k+1}] \;\le\; C_{\mathrm{tail}}(k, H, \eta, \Lambda)\, n^{(k+1)H} (1 + \ell_n)^{3(k+1)},$$
   where $C_{\mathrm{tail}}(k, H, \eta, \Lambda) := 2^k\big(C_G(k) + 2^{k+1} e^{(k+1)H\Lambda} C_P(k, \eta, \Lambda)\big) < \infty$ depends **only on $(M_0, H, \eta, \Lambda)$** and is completely independent of $n$. Since $H < \frac12$ and $k \ge M_0 + 1$, the net power of $n$ satisfies
   $$-2k + (k+1)H \;<\; -2k + \frac{k+1}{2} \;=\; -\frac{3}{2}k + \frac{1}{2} \;\le\; -\frac{3}{2}M_0 - 1 \;=\; -M_0 - \left(\frac{M_0}{2} + 1\right).$$
   Since $\frac{M_0}{2} + 1 \ge 26 > 0$, there exists a finite threshold $N_4(M_0, \text{datum}) < \infty$ such that for all $n \ge N_4(M_0, \text{datum})$,
   $$\frac{C_{\mathrm{tail}}(k, H, \eta, \Lambda)}{k} (1 + \ell_n)^{3(k+1)} \;\le\; \frac{1}{2}\, n^{M_0/2 + 1}, \qquad \text{hence} \qquad \int_{n^2}^{\infty} f_{LR}(y)\,dy \;\le\; \frac{1}{2}\, n^{-M_0}.$$

4. **Combined insertion inequality for all $n \ge N_0(M_0)$:**
   For $N_0(M_0) := \max\big(N_1(\text{datum}), N_2(\text{datum}), N_3(M_0), N_4(M_0, \text{datum})\big) < \infty$ and every $n \ge N_0(M_0)$, summing Parts 1–3 gives
   $$J(t) \;\le\; n^{2\bar p \eta + \varepsilon'}\big(A(t) B(t)\big)^{\bar p} + n^{-M_0}. \tag{18'}$$

5. **Excursion ledger payment under `(V6')` ($M_0$-dependent threshold $N_6(M_0, \text{datum})$):**
   Run the excursion ledger of Lemma II.1 (`V3/01` §9, lines 705–783) with $b_n := n^{-\delta}$. Skip entries with $x = u v < n^{-u_0}$; their expected $x^q$ sum is at most $n^{1 - u_0(q-1)} \le n^{H+\delta}$ by `(V6')`. For every remaining entry ($x \ge n^{-u_0}$), choose $t$ with $A(t) B(t) = b_n^2 x^{2q - 1}$. By `(V6')`:
   - *First term of `(18')`:* $n^{2\bar p \eta + \varepsilon'} (b_n^2 x^{2q-1})^{\bar p} = b_n x^q \cdot n^{-[(2\bar p - 1)\delta - 2\bar p \eta - \varepsilon']} x^{-[q - (2q-1)\bar p]} \le b_n x^q \cdot n^{-\gamma_{\mathrm{ins}}} \le \frac12 b_n x^q$ for all $n \ge N_5(\text{datum}) := \lceil 2^{1/\gamma_{\mathrm{ins}}} \rceil$.
   - *Second term of `(18')`:* Let $\Delta_{M_0} := M_0 - (\delta + q u_0) > 0$ (strictly positive by `(V6')`). Since $x \ge n^{-u_0}$, we have $b_n x^q \ge n^{-(\delta + q u_0)}$, so
     $$n^{-M_0} \;=\; n^{-(\delta + q u_0)} n^{-\Delta_{M_0}} \;\le\; b_n x^q \cdot n^{-\Delta_{M_0}} \;\le\; \frac{1}{2}\, b_n x^q$$
     for all $n \ge N_6(M_0, \text{datum}) := \lceil 2^{1/\Delta_{M_0}} \rceil$.
   Hence for all $n \ge N_0^*(M_0) := \max(N_0(M_0), N_5(\text{datum}), N_6(M_0, \text{datum})) < \infty$, each insertion raises the ledger potential by $J(t) \le b_n x^q$ against an expected surviving bill $u A + v B \ge 2\sqrt{x A B} = 2 b_n x^q$, leaving net surplus $b_n x^q$. Since the initial potential is bounded by the expected range $R_n \le C_0(\text{datum})\, n^H (1 + \ell_n)^3$, summing over all entries yields
   $$M_q(n) \;\le\; q + n^{1 - u_0(q-1)} + C_0(\text{datum})\, n^{H+\delta}(1 + \ell_n)^3 \qquad \big(\forall n \ge N_0^*(M_0)\big).$$

6. **Fekete self-substitution `(F1)` absorbs ANY finite $N_0^*(M_0)$:**
   Fix any integer $n \ge 2$ and any finite word on $[n]$ with score $Z$. By `(F1)` Substitution (`GF1_UNIFIED_THEORY.md` line 62; `V3/01` lines 785–797), iterating $k$ independent lexicographic copies on $[n^k]$ gives $Z^k \le M_q(n^k)$. For every integer $k \ge \lceil \log_n N_0^*(M_0) \rceil$, we have $n^k \ge N_0^*(M_0)$, hence
   $$Z^k \;\le\; q + n^{k(H+\delta)} + C_0(\text{datum})\, n^{k(H+\delta)} (1 + k \log n)^3.$$
   Taking $k$-th roots and letting $k \to \infty$ (with $M_0$ and all datum constants held fixed) eliminates $N_0^*(M_0)$, $q$, $C_0(\text{datum})$, and $(1 + k \log n)^3$, proving $Z \le n^{H+\delta}$ for **every** $n \ge 2$. At $n = 1$, only the terminal event pays, giving $M_q(1) = 1 = 1^{H+\delta}$. $\square$

---

## 1. Proof of Lemma M (Master Closed-Form Single-Cosh-Cap Valley Lemma)

Let $H \in (0, 1/2)$, $\delta > 0$, $q > 1$, $s := H + \delta \in (0, 1/2)$, and $\rho := \cos(\pi H) \in (0, 1)$. Define the closed-form datum:
- $p := p_* = \frac{q}{2q - 1} \in (\frac12, 1)$, $\quad \kappa := \sqrt{1 - \frac{1}{q}} \in (0, 1)$, $\quad \Delta := \rho - \left(1 - \frac{1}{q}\right)$,
- $d = d' := \frac{4}{H} > 8$, $\quad a = a' := H$, $\quad b = b' := H\left(1 - \frac{\rho}{\kappa}\right)$, $\quad \Lambda := d + 4$,
- $Z(x) = W(x) := P\left(1 - \frac{\cosh(Hx)}{\cosh(2)}\right)\mathbf{1}_{|x| \le d/2}$, where $B_d := d - \frac{2\tanh 2}{H} = \frac{4 - 2\tanh 2}{H}$ and $P := \sqrt{\frac{b}{H^2 B_d}}$,
- $u_0 := \frac{1 - s}{q - 1}$, $\quad \bar p := p - \frac{\delta}{16\,u_0(2q - 1)^2}$, $\quad \eta = \varepsilon := \frac{\delta}{16(2q - 1)}$, $\quad \varepsilon' := \frac{\delta}{8(2q - 1)}$,
- $m := \left\lceil \frac{1}{1 - p} \right\rceil = \left\lceil \frac{2q - 1}{q - 1} \right\rceil \ge 2$,
- $D \ge 4$ any real number, $\quad \gamma := \frac{1 - p}{4D}$, $\quad C := 4\gamma$, $\quad c := \frac{1}{1 + \rho}$, $\quad F_0^{\mathrm{lb}} := \frac{1 - \rho/\kappa}{4}$.

Assume the four scalar hypotheses:
- **(H1)** $\rho < \kappa$ and $0 < \Delta \le \min\left\{\frac14,\ \frac{\rho}{2},\ \frac{2\rho}{d^2},\ \frac{1}{4}\gamma F_0^{\mathrm{lb}}\right\}$.
- **(H2)** Either $\rho \le \frac13$ or $D\kappa > \frac34$.
- **(H3)** $D \ge 4$ and $p D \ge d + \ln\!\left(\frac{5 m^2}{\eta}\right)$.
- **(H4)** $\delta + q u_0 < M_0$ (with $M_0 = 50$ for literal `(V6)`, or any $M_0 \ge 50$ with $M_0 > \delta + q u_0$ for `(V6')`).

We verify `(V1)–(V5)` and `(V6)`/`(V6')` verbatim.

### (V1) Packing
In `GF1_UNIFIED_THEORY.md` line 218, $k(\omega) = \frac{H}{H^2 + \omega^2} + \sum_{j \ge 1} c_j \frac{j - H}{(j - H)^2 + \omega^2}$ with $c_j > 0$ and $\sum_{j \ge 1} c_j = 1$. Dropping the nonnegative tail gives $k(\omega) > \frac{H}{H^2 + \omega^2}$ for all $\omega \in \mathbb{R}$. Since $R(\omega) = \frac{\rho}{\cosh(\pi\omega)} \in (0, \rho]$ and $\rho < \kappa$ by (H1), $1 - R(\omega)/\kappa \ge 1 - \rho/\kappa > 0$. Hence for all $\omega \in \mathbb{R}$,
$$k(\omega)\left(1 - \frac{R(\omega)}{\kappa}\right) > \frac{H(1 - \rho/\kappa)}{H^2 + \omega^2} = \frac{b}{a^2 + \omega^2}, \qquad k(\omega) > \frac{H}{H^2 + \omega^2} > \frac{b}{a^2 + \omega^2}.$$
Because $Hd/2 = 2$, $Z$ is even, nonnegative, continuous, supported on $[-d/2, d/2]$ with $d > 8 \ge 3$, and vanishes at $\pm d/2$. Since $-Z'' + H^2 Z = P H^2$ on $(-d/2, d/2)$, integration by parts yields $\int_{-d/2}^{d/2} (Z'^2 + H^2 Z^2)\,dx = P H^2 \int_{-d/2}^{d/2} Z\,dx = P^2 H^2 B_d = b$. Thus `(V1)` holds.

### (V2) Angle
By (H1), $\rho < \kappa$. By direct algebra,
$$p(1 + \kappa^2) = \frac{q}{2q - 1}\left(1 + 1 - \frac{1}{q}\right) = \frac{q}{2q - 1}\cdot\frac{2q - 1}{q} = 1 \le 1.$$
Thus `(V2)` holds.

### (V3) Scalar entropy
Multiplying `(V3)` by $2$ (with $d = d'$ and $e := 1 - p$), we must prove for all $x \ge 0$ and $v \in \mathbb{R}$:
$$2e\,k_*(x) + C(x - cv)^2 + p(v^2 - 2D)_+ \ge \gamma x^2.$$
By the three-anchor payment argument (`v57` §3): replacing $v$ by $|v|$ does not increase the left-hand side, and weighted Cauchy–Schwarz with $J := \frac{Cp}{p + Cc^2}$ yields $C(x - c|v|)^2 + p(v^2 - 2D)_+ \ge J(x - c\sqrt{2D})_+^2$. Since $e < \frac12$, $D \ge 4$, and $c < 1$, we have $\gamma = \frac{e}{4D} \le \frac{e}{16} < \frac{1}{32}$, so $4\gamma c^2 < \frac18 < \frac12 < p$. Therefore $J = \frac{4\gamma p}{p + 4\gamma c^2} > 2\gamma$, whence $\frac{J}{J - \gamma} < 2$. Completing the square gives
$$\sup_{x \ge 0}\big\{\gamma x^2 - J(x - c\sqrt{2D})_+^2\big\} = \frac{2\gamma J c^2 D}{J - \gamma} < 4\gamma c^2 D = e\,c^2 < e.$$
Let $x(t) = \varphi(t)/Q_N(t)$ and $k_*(x) = -\ln Q_N(t) - x^2/2$, which are strictly increasing in $t \in (-\infty, \infty)$ (`v57` §3). We split by threshold $t$:
- $t \le -1$: Using $Q_N(-1) > \frac34$ and $2\pi e > 16$ (both certified in `CERT.json`), `v57` §3 gives $2e\,k_*(x) \ge e\,x^2 \ge \gamma x^2$ (since $\gamma \le e/16 < e$).
- $t \in [-1, 0]$: $2e\,k_*(x) \ge 2e\,k_*(x(-1))$ and $\gamma x^2 \le \gamma x(0)^2$. Since $\frac{2k_*(x(-1))}{x(0)^2} > 0.412 > \frac18 > \frac{1}{4D}$ (certified), $2e\,k_*(x) > \gamma x^2$.
- $t \in [0, 2]$: $2e\,k_*(x) \ge 2e\,k_*(x(0))$ and $\gamma x^2 \le \gamma x(2)^2$. Since $\frac{2k_*(x(0))}{x(2)^2} > 0.133 > \frac18 > \frac{1}{4D}$ (certified), $2e\,k_*(x) > \gamma x^2$.
- $t \ge 2$: $2e\,k_*(x) \ge 2e\,k_*(x(2)) > e > 4\gamma c^2 D \ge \sup_{x \ge 0}\{\gamma x^2 - J(x - c\sqrt{2D})_+^2\}$, using $2k_*(x(2)) > 1.934 > 1$ (certified).
Thus `(V3)` holds for all $x \ge 0$ and $v \in \mathbb{R}$.

### (V4) Spectrum
Since $Z = W$, dividing `(V4)` by $d\,k(\omega) > 0$ gives the equivalent inequality
$$B(1 - pB) + F(\omega)\big[\gamma - 4\gamma(1 - cB)^2\big] \ge 0, \qquad B = b_\pm(\omega) = 1 \pm R(\omega), \qquad F(\omega) := \frac{z(\omega)^2}{d\,k(\omega)}.$$
By Cauchy–Schwarz on $[-d/2, d/2]$ for $Z$ and $Z'$ separately, $(a^2 + \omega^2)z(\omega)^2 \le d\int (Z'^2 + a^2 Z^2) = d\,b$. Combining with `(V1)` yields
$$0 \le F(\omega) \le \frac{b}{(a^2 + \omega^2)k(\omega)} \le 1 - \frac{R(\omega)}{\kappa} \qquad \forall \omega \in \mathbb{R}.$$

**Minus mode ($B_-(\omega) = 1 - R(\omega) \in [1 - \rho, 1]$):**
- *Case 1 ($\rho \le \frac13$):* Then $0 \le 1 - c B_-(\omega) \le 1 - \frac{1 - \rho}{1 + \rho} = \frac{2\rho}{1 + \rho} \le \frac12$, so $\gamma - 4\gamma(1 - cB_-)^2 \ge 0$ while $B_-(1 - pB_-) > 0$.
- *Case 2 ($D\kappa > \frac34$):* Since $R(\omega) = 1 - B_-(\omega)$ and $\kappa \in (0, 1)$,
  $$F(\omega) \le 1 - \frac{1 - B_-(\omega)}{\kappa} = \frac{B_-(\omega) - (1 - \kappa)}{\kappa} < \frac{B_-(\omega)}{\kappa}.$$
  Because $1 - pB_- \ge 1 - p$ and $\gamma - 4\gamma(1 - cB_-)^2 \ge -3\gamma$,
  $$B_-(1 - pB_-) + F(\omega)\big[\gamma - 4\gamma(1 - cB_-)^2\big] \ge B_-\left(1 - p - \frac{3\gamma}{\kappa}\right) = B_-(1 - p)\left(1 - \frac{3}{4D\kappa}\right) > 0.$$

**Plus mode ($B_+(\omega) = 1 + R(\omega) \in [1, 1 + \rho]$):**
For every $\omega \in \mathbb{R}$, $0 \le 1 - cB_+(\omega) \le 1 - c = \frac{\rho}{1 + \rho} < \frac12$, so $\gamma - 4\gamma(1 - cB_+(\omega))^2 > 0$ everywhere.
- Whenever $B_+(\omega) \le 1/p$, both terms are nonnegative.
- Whenever $B_+(\omega) > 1/p = 2 - 1/q = 1 + \rho - \Delta$: we have $\rho(1 - 1/\cosh(\pi\omega)) < \Delta \le \rho/2$, so $\cosh(\pi\omega) < 2$. Since $\cosh x - 1 \ge x^2/2$, this gives $\frac{\pi^2\omega^2}{4} < \frac{\cosh(\pi\omega)-1}{\cosh(\pi\omega)} < \frac{\Delta}{\rho}$, hence $\omega^2 < \frac{4\Delta}{\pi^2\rho} < \frac{\Delta}{2\rho}$. By (H1), $(d\omega)^2 < \frac{d^2\Delta}{2\rho} \le 1$. Because $Z \ge 0$ on $[-d/2, d/2]$ and $\cos(\omega x) \ge 1 - \frac{\omega^2 x^2}{2} \ge 1 - \frac{(d\omega)^2}{8} > \frac78$, we have $z(\omega) > \frac78 z(0)$. Since $k(\omega)$ is decreasing in $|\omega|$, $k(\omega) \le k(0)$, so $F(\omega) > \frac{49}{64} F(0) > \frac34 F(0)$.
  Moreover, $z(0) = P B_d = \sqrt{b B_d / H^2}$, so $z(0)^2 = \frac{b d}{H^2}(1 - \frac{\tanh 2}{2}) > \frac{b d}{2 H^2}$ (since $1 - \frac{\tanh 2}{2} > 0.5179 > \frac12$, certified), and $k(0) = \frac{1}{H} + \sum_{j \ge 1} \frac{c_j}{j - H} \le \frac{1}{H} + \frac{1}{1 - H} < \frac{2}{H}$ (as $H < \frac12$). Thus $F(0) > \frac{b}{4H} = \frac{1 - \rho/\kappa}{4} = F_0^{\mathrm{lb}}$.
  Finally, $0 \le 1 - cB_+(\omega) = \frac{B_+(0) - B_+(\omega)}{1 + \rho} < \Delta \le \frac14$, so $\gamma - 4\gamma(1 - cB_+(\omega))^2 \ge \frac34\gamma$, while $B_+(pB_+ - 1) \le (1 + \rho)(p(1 + \rho) - 1) = (1 + \rho)p\Delta < 2\Delta$. By (H1),
  $$F(\omega)\big[\gamma - 4\gamma(1 - cB_+(\omega))^2\big] > \frac{9}{16}\gamma F_0^{\mathrm{lb}} > \frac12 \gamma F_0^{\mathrm{lb}} \ge 2\Delta > B_+(pB_+ - 1).$$
Thus `(V4)` holds for all $\omega \in \mathbb{R}$ and both signs.

### (V5) Payment (for EVERY integer $m \ge 2$)
Set $w := e^{-pD}$ and $\lambda_0 := \eta e^{-(d + 0.02)}(1 - e^{-3})$. Note $\lambda_0 < \eta < \frac{1}{32} < 1$. For any $N \sim \mathrm{Poisson}(\lambda_0)$ and any integer $k \ge 1$,
$$\mathbb{E}[N^k] = \sum_{j=1}^k S(k, j)\lambda_0^j \le \lambda_0 \sum_{j=1}^k S(k, j) = \lambda_0 B_k \le \lambda_0 k^k,$$
where $B_k \le k^k$ holds for every $k \ge 1$ because each set partition of $[k]$ maps injectively to a function $[k] \to [k]$ sending every element to the minimum of its block. Using $\binom{m}{k} \le m^k$ and $k \le m$,
$$\mathbb{E}\!\left[\left(1 + \frac{N}{\lambda_0}w\right)^m\right] - 1 = \sum_{k=1}^m \binom{m}{k}\frac{w^k}{\lambda_0^k}\mathbb{E}[N^k] \le \lambda_0 \sum_{k=1}^m \left(\frac{m^2 w}{\lambda_0}\right)^k.$$
By (H3), $w = e^{-pD} \le \frac{\eta}{5 m^2}e^{-d}$. Since $\frac{4 e^{0.02}}{1 - e^{-3}} < 4.295 < 5$ (certified), we have $\frac{m^2 w}{\lambda_0} \le \frac{e^{0.02}}{5(1 - e^{-3})} < \frac14 < \frac12$, so the geometric series is bounded by $2 m^2 w$. Multiplying by $\frac{2(1 - p)}{d}$ gives
$$\frac{2(1 - p)}{d}\cdot 2m^2 w \le \frac{4(1 - p)}{5d} e^{-d}\,\eta < \eta = \varepsilon$$
(since $4(1-p) < 2$, $5d > 40$, and $e^{-d} < e^{-8}$). Thus `(V5)` holds for every integer $m \ge 2$.

### (V6) / (V6') Insertion
We have $\Lambda = d + 4 > d + 3.01$, $\varepsilon = \eta < 2\eta = \varepsilon'$, and $1 - u_0(q - 1) = 1 - (1 - s) = s = H + \delta$. Since $u_0(2q - 1) = (1 - s)\frac{2q - 1}{q - 1} > \frac12 \cdot 2 = 1 > \delta$, we have $\frac{\delta}{16 u_0 (2q - 1)^2} < \frac{1}{16(2q - 1)} < \frac{1}{2(2q - 1)} = p - \frac12$, so $\frac12 < \bar p < p = p_*$. Furthermore, $q - (2q - 1)\bar p = (2q - 1)(p - \bar p) = \frac{\delta}{16 u_0(2q - 1)}$, so
$$(2\bar p - 1)\delta - 2\bar p\eta - \varepsilon' - u_0[q - (2q - 1)\bar p] > \left(1 - \frac{1}{8} - \frac{1}{8} - \frac{1}{8} - \frac{1}{16}\right)\frac{\delta}{2q - 1} = \frac{9}{16}\frac{\delta}{2q - 1} > 0.$$
Finally, $\delta + q u_0 < M_0$ by (H4). This completes the proof of Lemma M. $\square$

---

## 2. Proof of Theorem A (All Multiclass Dimensions $K \ge 4$, $r = 1$)

Fix any integer $K \ge 4$. Let $(s_G, q_G)$ be the unique bare-Gaussian baseline solving
$$\cos(\pi s_G) = 1 - \frac{1}{q_G}, \qquad 2q_G = K - 2 + 2s_G + \min\left\{s_G,\ \frac{1 + s_G}{2q_G - s_G}\right\}.$$
Then $\frac{K - 2}{2} < q_G < \frac{K}{2}$, $q_G \ge q_G(4) > 1.571 > \frac32$, and since $4s^2 \le 1 - \cos(\pi s) \le \frac{\pi^2}{2}s^2$ on $[0, \frac12]$,
$$\frac{2}{\pi\sqrt{K}} < \sqrt{\frac{2}{\pi^2 q_G}} \le s_G \le \frac{1}{2\sqrt{q_G}} < \frac{1}{\sqrt{K}}.$$
Set the explicit closed-form parameters:
$$\Delta_s := \frac{1}{360000\,K}, \qquad \delta := \frac{\Delta_s}{4}, \qquad H := s_G - \frac{5}{4}\Delta_s, \qquad s := H + \delta = s_G - \Delta_s, \qquad q := q_G - 2\Delta_s, \qquad D := 39\sqrt{K}.$$
We verify Lemma II.6 and `(H1)–(H4)` of Lemma M for **every** integer $K \ge 4$:

1. **Lemma II.6 admissibility:** Let $g_1(x) = K - 2 + 3x$ and $g_2(x) = x + \frac{(K - 2 + x) + \sqrt{(K - 2 + x)^2 + 4(1 + x)}}{2}$. For $K \ge 4$ and $x \in (0, \frac12)$, $g_1'(x) = 3$ and $g_2'(x) = \frac32 + \frac{K + x}{2\sqrt{(K-2+x)^2 + 4 + 4x}} < \frac32 + \frac{\sqrt2}{2} < 3$. Hence $2q_{\max}(K, s) = \min(g_1(s), g_2(s)) \ge 2q_G - 3\Delta_s > 2q_G - 4\Delta_s = 2q$. Also $2q - (K - 3 + 2s) > 1 - 2\Delta_s > 0$ and $t = 2q - 1 - s > \frac32 > 0$. Thus Lemma II.6 holds strictly.
2. **Basic bounds:** $q > \frac32$ and $2q - 1 < K$. Hence $1 - p = \frac{q - 1}{2q - 1} > \frac14$, $p > \frac12$, and $m = \lceil 1/(1 - p) \rceil \le 4$. Also $H > 0.999\,s_G > \frac{1.998}{\pi\sqrt{K}}$, so $d = \frac{4}{H} < \frac{4\pi}{1.998}\sqrt{K} < \frac{13}{2}\sqrt{K}$ (certified).
3. **(H3) Payment floor:** $\eta = \frac{\Delta_s}{64(2q - 1)} > \frac{1}{64 \cdot 360000\,K^2}$, so $\frac{5m^2}{\eta} < 5 \cdot 16 \cdot 64 \cdot 360000\,K^2 = 1.8432 \times 10^9\,K^2 < e^{22} K^2$ (certified). Therefore
   $$\frac{1}{p}\left(d + \ln\frac{5m^2}{\eta}\right) < 2\left(\frac{13}{2}\sqrt{K} + 22 + 2\ln K\right) = 13\sqrt{K} + 44 + 4\ln K \le (13 + 22 + 4)\sqrt{K} = 39\sqrt{K} = D,$$
   using $44 \le 22\sqrt{K}$ and $\ln K \le \sqrt{K}$ for all $K \ge 4$.
4. **(H1) Angle and zero-mode gap:** By the Mean Value Theorem and $\sin(\pi x) \le \pi x$,
   $$\Delta = (\cos\pi H - \cos\pi s_G) + \left(\frac{1}{q} - \frac{1}{q_G}\right) \le \pi^2 s_G\cdot\frac54\Delta_s + \frac{2\Delta_s}{q q_G} < \left(\frac{5\pi^2}{4} + \frac{8}{3}\right)\frac{\Delta_s}{\sqrt{K}} < \frac{16}{\sqrt{K}}\Delta_s = \frac{1}{22500\,K^{3/2}},$$
   using $q > \frac32$ and $q_G > \frac{K}{4} \implies q q_G > \frac38 K \ge \frac34\sqrt{K}$. Since $\kappa = \sqrt{1 - 1/q} > \frac{1}{\sqrt3} > \frac12$, we have $1 - \frac{\rho}{\kappa} = \frac{1}{q(1 + \kappa)} - \frac{\Delta}{\kappa} > \frac{1}{K} - 2\Delta > \frac{1}{2K}$, so $F_0^{\mathrm{lb}} > \frac{1}{8K}$ and $\rho < \kappa$. Meanwhile $\gamma = \frac{1 - p}{4D} > \frac{1}{624\sqrt{K}}$, so
   $$\frac14 \gamma F_0^{\mathrm{lb}} > \frac{1}{4 \cdot 624 \cdot 8\,K^{3/2}} = \frac{1}{19968\,K^{3/2}} > \frac{1}{22500\,K^{3/2}} > \Delta.$$
   Moreover $\rho > 1 - 1/q > \frac13$, so $\frac{d^2\Delta}{2\rho} < \frac{(169/4)K}{2/3}\cdot\frac{1}{22500\,K^{3/2}} < \frac{1}{600} < 1$, and $\Delta < \min(\frac14, \frac{\rho}{2})$.
5. **(H2) & (H4):** $D\kappa > 39 \cdot 2 \cdot \frac12 = 39 > \frac34$, and $\delta + q u_0 < \frac{1}{10^6} + \frac{q}{q - 1} < 3.001 < 50$.

Applying Lemma M, literal Theorem II.4 ($M_0 = 50$), and Lemma II.6 yields $V_K(T) \le C_K\,T^{1 - 1/(K + s)}(\log 2T)^{2/(K + s)}$ with strict improvement
$$g_{\mathrm{Gauss}}(K) - g_{\mathrm{valley}}(K) = \frac{\Delta_s}{(K + s_G)(K + s)} > \frac{1}{360000\,K(K + \tfrac12)^2} > 0 \qquad \forall K \ge 4. \quad \square$$

---

## 3. Proof of Theorem B0 (Exact Literal-`(V6)` Obstruction at $r_*$)

For $K = 2$ and outer $\ell_r$ norm ($r \ge 1$), Lemma II.5 sets $q = 1 + \frac{s}{2r}$ ($s \in (0, \frac12)$). Any valley datum satisfying literal `(V6)` must satisfy $1 - u_0(q - 1) \le s$ and $\delta + q u_0 < 50$ with $\delta > 0$, hence
$$50 > q u_0 \ge q\cdot\frac{1 - s}{q - 1} = (2r + s)\frac{1 - s}{s} =: f_r(s).$$
Since $\frac{\partial f_r}{\partial s} = -\frac{2r}{s^2} - 1 < 0$, any datum with $s \le s_G(r)$ satisfies $f_r(s) \ge f_r(s_G(r))$. Because $\cos(\pi s_G(r)) = \frac{s_G(r)}{2r + s_G(r)}$, we have $2r + s_G(r) = \frac{s_G(r)}{\cos(\pi s_G(r))}$, giving the exact identity
$$f_r(s_G(r)) = \frac{1 - s_G(r)}{\cos(\pi s_G(r))}.$$
For $s \in [0.44, \frac12)$, $\frac{d}{ds}\left(\frac{1 - s}{\cos\pi s}\right) = \frac{\pi(1 - s)\sin(\pi s) - \cos(\pi s)}{\cos^2(\pi s)} > 0$ (as $\pi(1 - s)\sin(\pi s) > 1.5 > 0.2 > \cos(\pi s)$), and $s_G(r)$ is strictly increasing in $r \ge 1$ with $s_G(1) > 0.442$. Thus $r \mapsto f_r(s_G(r))$ is strictly increasing on $[1, \infty)$ with a unique root $r_*$ of $f_r(s_G(r)) = 50$. Our pure-`Fraction` verifier certifies:
- At $r_{\mathrm{lo}} = \frac{48866573}{2000000} = 24.4332865$: $f_{r_{\mathrm{lo}}}(s_G(r_{\mathrm{lo}})) < 50$.
- At $r_{\mathrm{hi}} = \frac{122166433}{5000000} = 24.4332866$: $f_{r_{\mathrm{hi}}}(s_G(r_{\mathrm{hi}})) > 50$.

Therefore $r_* \in [48866573/2000000, 122166433/5000000] = [24.4332865, 24.4332866]$, and for every $r \ge r_*$, no datum with $s \le s_G(r)$ can satisfy literal `(V6)`. $\square$

---

## 4. Proof of Theorems B1 & B2 (All Binary Outer Norms $r \in [1, 24]$ and $r \in [1, \infty)$)

Fix any real $r \ge 1$. Let $s_G = s_G(r) \in (0.442, \frac12)$ solve $\cos(\pi s_G) = \frac{s_G}{2r + s_G}$. Set the explicit closed-form parameters:
$$\Delta_s := \frac{1}{500000\,r(1 + \ln r)}, \qquad \delta := \frac{\Delta_s}{4}, \qquad H := s_G - \frac{5}{4}\Delta_s, \qquad s := s_G - \Delta_s, \qquad q := 1 + \frac{s}{2r}, \qquad D := 46(1 + \ln r).$$
1. **Lemma II.5 side inequalities ($r > 1$):** With $u = \frac{r + s}{r(r + 1 + s)}$, $\alpha_0 = \frac{1}{r + 1 + s}$, $\kappa_0 = \frac{r u}{r + 1}$, all four conditions $\kappa_0 \le \alpha_0$ ($s \le 1$), $\alpha_0 \le 2\kappa_0$ ($1 \le r + 2s$), $\alpha_0 < \frac12$ ($r + s > 1$), and $(r - 1)\alpha_0 \le 2r\kappa_0$ ($r^2 - 1 \le 2r^2 + 2rs$) hold automatically for all $r > 1$ and $s \in (0, \frac12)$. (At $r = 1$, Theorem I.1 applies directly.)
2. **Basic bounds:** Since $s_G(r) \ge s_G(1) > \frac{11}{25} + \frac{1}{1000}$ (certified) and $\frac54\Delta_s < \frac{1}{1000}$, we have $H > \frac{11}{25} = 0.44$ and $s \in (\frac{11}{25}, \frac12)$. Therefore:
   - $d = \frac{4}{H} < \frac{100}{11} < 10$, and $\rho = \cos(\pi H) < \cos(\frac{11}{25}\pi) < \frac13$ (certified) $\implies$ **(H2) holds automatically for all $r \ge 1$**.
   - $1 - p = \frac{s}{2(r + s)} > \frac{11/25}{2(r + 11/25)} \ge \frac{11}{72\,r} > \frac{1}{8r}$, so $p > \frac34$ and $m = \lceil 1/(1 - p) \rceil \le 8r + 1 \le 9r$.
   - $1 - \frac{1}{q} = \frac{s}{2r + s} > \frac{11}{61\,r} > \frac{1}{6r}$ and $1 - \frac{1}{q} < \frac{1}{4r}$, so $\kappa = \sqrt{1 - 1/q} \in (\frac{1}{\sqrt{6r}}, \frac{1}{2\sqrt{r}}) \subset (0, \frac12)$.
3. **(H3) Payment floor:** Since $2q - 1 = 1 + \frac{s}{r} < \frac32$, $\eta = \frac{\Delta_s}{64(2q - 1)} > \frac{\Delta_s}{96}$. Using $1 + \ln r \le r$ for all $r \ge 1$,
   $$\frac{5m^2}{\eta} < 5 \cdot 81 r^2 \cdot 96 \cdot 500000\,r(1 + \ln r) = 1.944 \times 10^{10}\,r^3(1 + \ln r) < e^{24} r^4$$
   (certified). Dividing by $p > \frac34$ gives
   $$\frac{1}{p}\left(d + \ln\frac{5m^2}{\eta}\right) < \frac43(10 + 24 + 4\ln r) = \frac{136}{3} + \frac{16}{3}\ln r < 46(1 + \ln r) = D.$$
4. **(H1) Angle and zero-mode gap:**
   $$\Delta = (\cos\pi H - \cos\pi s_G) + \left(\frac{s_G}{2r + s_G} - \frac{s}{2r + s}\right) \le \frac{5\pi}{4}\Delta_s + \frac{2r\,\Delta_s}{(2r + s_G)(2r + s)} < \left(\frac{5\pi}{4} + \frac12\right)\Delta_s < \frac92 \Delta_s.$$
   Since $\kappa < \frac12$ and $\Delta < \frac{9}{1000000\,r} < \frac{\kappa}{4}$, we have $1 - \frac{\rho}{\kappa} = 1 - \kappa - \frac{\Delta}{\kappa} > \frac14$, so $F_0^{\mathrm{lb}} > \frac{1}{16}$ and $\rho < \kappa$. With $\gamma = \frac{1 - p}{4D} > \frac{1}{1472\,r(1 + \ln r)}$,
   $$\frac14 \gamma F_0^{\mathrm{lb}} > \frac{1}{94208\,r(1 + \ln r)} > \frac{9/2}{500000\,r(1 + \ln r)} > \Delta.$$
   Finally, $\rho > 1 - 1/q > \frac{1}{6r}$ and $d < 10$ give $\frac{d^2\Delta}{2\rho} < \frac{100 \cdot (9/2)}{500000} \cdot 3 < \frac{3}{1000} < 1$.
5. **(H4) Cutoff:**
   - **Theorem B1 ($r \in [1, 24]$, literal `(V6)`):** By monotonicity of $r \mapsto f_r(s_G(r))$ and the certified bound $f_{24}(s_G(24)) < 49.2$, together with $|f_r'(s)|\Delta_s < (48/0.19 + 1) \cdot 2\times 10^{-6} < 0.001$, we have $\delta + q u_0 < 49.21 < 50$ for every $r \in [1, 24]$.
   - **Theorem B2 ($r \in [1, \infty)$, self-contained Parameterized Theorem II.4' with `(V6')`):** Taking $M_0(r) := \max(50, \lceil \delta + q u_0 \rceil + 1)$ (for instance, at $r = 10^6$, $\delta + q u_0 \approx 2000001.137 < M_0(10^6) = 2000003$), every hypothesis of Lemma M and **Theorem II.4' (§0 above)** holds for **every** real $r \in [1, \infty)$. Applying Theorem II.4' yields $M_q(n) \le n^{H+\delta}$ for every $n \ge 1$, and Lemma II.5 (Theorem I.1 at $r = 1$) gives
     $$u_{\mathrm{Gauss}}(r) - u_{\mathrm{valley}}(r) = \frac{\Delta_s(r)}{(r + 1 + s_G(r))(r + 1 + s_{\mathrm{valley}}(r))} > \frac{1}{500000\,r(1 + \ln r)(r + \tfrac32)^2} > 0. \quad \square$$

---

## 5. Arithmetic, Integrity Binding, and Standalone Verification

`verify_v59_infinite_k_r.py` is a self-contained pure `int`/`Fraction` verifier (only `math.isqrt` is imported from `math`). Its own AST audit enforces `0 float`, `0 assert`, and `0 ast.Div ('/')`. In addition to certifying Lemma M, Theorem II.4', Theorem A (up to `K1000000`), Theorem B0, Theorems B1/B2 (up to `R1000000` with $M_0 = 2000003$), and 27/27 semantic negative controls, `verify_v59_infinite_k_r.py` enforces live fail-closed SHA-256 and semantic binding across `PROOFS.md`, `CERT.json`, `REPORT.md`, `RESULT.json`, `GF1_UNIFIED_THEORY.md`, and `SHA256SUMS`.
