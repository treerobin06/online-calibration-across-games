# Pure-Power Upper Bound $V_3(T) \le C\,T^{2401/3401}$ for Exact Ternary Calibration (Occam 2-Pair $r=1$ Simplification)

## 1. Theorem and Architecture

**Theorem.** In the simultaneous $T$-round ternary ($K=3, r=1$) exact-price calibration game, a forecaster outputs $p_t \in \Delta_2$ and an opponent simultaneously outputs a vertex $Y_t \in \{e_1, e_2, e_3\}$, with public past pairs and independent current private randomness. For the exact-price $\ell_1$ calibration error and its minimax value
$$
C_T = \sum_{p} \left\|\sum_{t : p_t = p} (Y_t - p)\right\|_1, \qquad V_3(T) = \inf_{\mathcal{F}} \sup_{\mathcal{A}} \mathbb{E}\, C_T,
$$
there exists an absolute constant $C > 0$ such that for every $T \ge 1$,
$$
V_3(T) \le C\, T^{48019/68019}\,(1 + \log 2T)^8,
\tag{1}
$$
and consequently the **pure-power upper bound** (with zero logarithmic factor) holds:
$$
V_3(T) \le C\, T^{2401/3401}, \qquad \frac{2401}{3401} \in \left(\frac{705968832696265}{10^{15}},\; \frac{705968832696266}{10^{15}}\right) < \frac{353}{500} = 0.7060.
\tag{2}
$$
This is our sharpest $K=3, r=1$ upper bound (no prior published $K=3$ exact-price $\ell_1$ calibration exponent is known). It strictly improves both the sealed P4 exponent $24061/34061 \approx 0.7064091$ and the v57/v58 exponent $4807/6807 \approx 0.7061848$:
$$
\frac{24061}{34061} - \frac{2401}{3401} = \frac{51000}{115841461} > 0.000440256, \qquad
\frac{4807}{6807} - \frac{2401}{3401} = \frac{5000}{23150607} > 0.000215977.
\tag{3}
$$

**Proof architecture.** The proof combines two sealed upstream modules (verified live by SHA-256) with two structural simplifications/tightenings that require zero new analytic machinery:
1. **P4 ternary martingale/posterior-sign ledger** (`../../../v3_anti_earlystop/v3_final_package/modules/03_f3b_p4_k3_ub_07064/PROOFS.md`, SHA-256 `3dbfb072bf16fda78a753e1c60f4ed91ced305048aabda7d5402bffc35c75d0a`, §§2.3–9), simplified to **only two moment pairs** $\{(q, q), (a, 2)\}$ with activation exponent $r = 1$ (§3.2) and with the P4 `(12a)` width condition $d \le 1 + y$ restricted to the modes where `P_f^{wide}` is actually invoked (§3.3).
2. **P2 symmetric Poisson-valley master theorem** (`../../../v3_anti_earlystop/v3_final_package/modules/01_f2_p2_poisson_05895/PROOFS.md`, SHA-256 `323fab4b3a67e4c26a34bad770044d713e75f06f8d7cef998845adaf4e64f9d5`, Theorem II.4): Any feasible valley datum satisfying (V1)–(V6) certifies the strict-record suffix pressure bound
   $$
   M_{\alpha, \gamma}(N) \le N^{h_0} \qquad (\forall N \ge 1)
   \tag{4}
   $$
   for the symmetric pair $(q, q)$ at $h_0 = H + \delta$.

We instantiate P4 at outer overhead $h = 401/1000 = 0.4010$ and strict inner overhead $h_0 = 8019/20000 = 0.40095 < h$:
- The **symmetric pair** $(q, q) = (139/100, 139/100)$ is certified at $h_0$ by **Theorem II.4** with $H = 4009/10000$, $\delta = 1/20000$ ($H + \delta = h_0$), and Hölder order $m = 5$. Note that $q = 1.39$ lies strictly below the bare-Gaussian threshold $1/(1 - \cos(\pi h_0)) \approx 1.4413$, so Lemma II.2 does not supply (4) for $(q, q)$; Theorem II.4 does.
- The **single asymmetric pair** $(a, 2) = (12311/10000, 2)$ is certified at $h_0$ (and $h$) by **Lemma II.2** (P4 §2.2 bare-Gaussian excursion hypercontractivity, eq. (1a)). No third moment pair $(a', b')$ is needed.

---

## 2. Verification of the Symmetric Poisson-Valley Datum (V1)–(V6)

All valley datum parameters in `CERT.json` are exact rationals:
- Hurst and insertion parameters: $H = 4009/10000$, $\delta = 1/20000$, $\eta = 3/200000$, $s = H + \delta = 8019/20000 = h_0$, $q = 139/100$, $p_* = q/(2q-1) = 139/178$, $p = 7813/10000$, $e = 1 - p = 2187/10000$, $m = 5$.
- Spectral and entropy parameters: $\kappa = 5283/10000$, $\gamma = 2039/10000$, $C = 57/200 = 0.285$, $c = 717/10000$, $D = 521/10 = 52.1$, $\mathrm{cut} = 183/250 = 0.732$, $\mathrm{large} = 6$.
- Bump profiles (cosh caps $1 - \cosh(ax)/\cosh(ad/2)$):
  - Short profile $Z$: $(l, a, b) = (1027/250, 521/625, 4561/4000) = (4.108, 0.8336, 1.14025)$.
  - Long profile $W$: $(L, A, B) = (3653/100, 2593/5000, 881/1000) = (36.53, 0.5186, 0.881)$.
- Cutoffs and tolerances: $K_{\mathrm{upper}} = 19539/5000 = 3.9078$, $\Lambda = 40$, $u_0 = 10$, $\varepsilon = 10^{-7}$, $\varepsilon' = 10^{-6}$.

### 2.1. Complete P2 Parameter-Substitution Table

Because sealed P2 (`01_f2_p2_poisson_05895/PROOFS.md`) writes concrete constants for its own instance ($H = 0.4363$), every hardcoded constant in P2 is substituted and verified below:

| Sealed P2 constant (line) | Role in P2 proof | `v59` (`T1`) value and verified condition |
|---|---|---|
| $e^{40} n$ (lines 63, 108) | Longest Poisson interval cutoff | $\Lambda = 40 \ge L + 3.01 = 39.54$ |
| $36, 36.02, e^{-3}$ (lines 538–550) | Long-block cover, disjoint private buckets | $L = 3653/100 = 36.53 \ge 3$; $\lambda_0 = \eta e^{-(L+0.02)}(1 - e^{-3}) \approx 1.9074 \times 10^{-21} \in (0, 1)$ |
| 7th order (lines 647–652) | Hölder size-bias order | $1/(1-p) = 10000/2187 \approx 4.5725 \le 5 = m$; $B_5 = 52$, $1 + (B_5 - 1)\lambda_0 \le 2$ |
| $5$ and $0.45$ (lines 826–838) | V3 large/small-$x$ split and truncation | $\mathrm{large} = 6$, $\mathrm{cut} = 183/250 = 0.732 \ge c\sqrt{2D} \approx 0.731902$ |
| $p_*, \delta, \eta$ (lines 681, 763) | Insertion accounting | $p_* = 139/178 < p = 7813/10000$; $(2p_*-1)\delta - 2p_*\eta - \varepsilon' \approx 3.6629 \times 10^{-6} > 0$ |
| $q = 1 + H/2$ (line 27) | Binary exponent conversion to $g_*$ only | Not used here; P2 §9 insertion holds for any $q > 1$ with $p_* = q/(2q-1)$ |
| `r.hi < 1/5` (P2 script line 219) | Instance-specific check at $H = 0.4363$ | Proof uses only $0 < \rho < \kappa < 1$ and $p(1+\kappa^2) \le 1$; verified below |

### 2.2. (V1) Packing and (V2) Angle

Using exact rational `Box` interval arithmetic (outward rounding on a $10^{-32}$ grid) with Machin's $\pi = 16\arctan(1/5) - 4\arctan(1/239)$ and 25-term Taylor series with rigorous Lagrange remainders:
- **Angle (V2):** The outward enclosure satisfies $\rho = \cos(\pi H) \in [0.306326, 0.306327]$ (actual value $0.3063267138\ldots$), $0 < \rho < \kappa = 5283/10000 < 1$, and
  $$
  p(1 + \kappa^2) = \frac{7813}{10000}\left(1 + \left(\frac{5283}{10000}\right)^2\right) \approx 0.999362 \le 1.
  $$
- **One-arm minorant (V1):** With $M_0 = H + 2H(1-H) \approx 0.881258$ and $M_2 = H^3 + 2H(1-H)^3 \approx 0.236844$, we have $0 < B = 0.881 \le M_0$ and $M_2 \le A^2 M_0 \approx 0.237011$, proving $k(\omega) \ge B/(A^2 + \omega^2)$ for all $\omega \in \mathbb{R}$. The 16-term kernel expansion plus tail bound verifies $k(0) \le 19539/5000 = 3.9078$.
- **Private kernel minorant (V1):** For $k(\omega)(1 - R(\omega)/\kappa) \ge b/(a^2 + \omega^2)$, exact interval subdivision on $[0, 4]$ terminates in **179 subintervals** (max depth **12**), and the $[4, \infty)$ tail is strictly positive, with global minimum slack $> 1.201 \times 10^{-6}$.

### 2.3. (V3) Scalar Entropy Inequality

Set $d_{\mathrm{rat}} = p l / L \approx 0.087861$. Multiplying (V3) by $2$, we verify for all $x \ge 0$ and $v \in \mathbb{R}$:
$$
2e\, k_*(x) + C(x - c v)^2 + d_{\mathrm{rat}}(v^2 - 2D)_+ \ge \gamma x^2.
\tag{5}
$$
1. **Truncation threshold:** $2Dc^2 \approx 0.535681 \le (183/250)^2 = 0.535824$, so $b_0 := c\sqrt{2D} \le \mathrm{cut}$.
2. **Large-$x$ regime ($x \ge 6$):** Using $k_*(x) \ge 0$ and $(v^2 - 2D)_+ \ge (v - \sqrt{2D})_+^2$ for $v \ge 0$, minimizing the two squares yields
   $$
   C(x - c v)^2 + d_{\mathrm{rat}}(v^2 - 2D)_+ \ge \frac{C d_{\mathrm{rat}}}{d_{\mathrm{rat}} + C c^2}\left(1 - \frac{\mathrm{cut}}{6}\right)^2 x^2 > \gamma x^2,
   $$
   verified exactly via $C d_{\mathrm{rat}}(1 - \mathrm{cut}/6)^2 \approx 0.019303 > 0.018214 \approx \gamma(d_{\mathrm{rat}} + C c^2)$.
3. **Bounded-$x$ regime ($0 \le x \le 6$):** We verify $d_{\mathrm{rat}}\sqrt{2D} \approx 0.896876 \ge C c \cdot 6 \approx 0.122607$, so the minimum over $v$ is at least $C(x - \mathrm{cut})_+^2$, reducing (5) to
   $$
   h(x) \ge G(x) := \frac{(e + \gamma)x^2 - C(x - \mathrm{cut})_+^2}{2e} \qquad (0 \le x \le 6).
   $$
   Since $e + \gamma = 0.4226 > C = 0.285$, $G$ is increasing and convex. For $t \le -2$, $(e+\gamma)/(2e) \approx 0.9662 \le 3$, $Q(-2) > 9/10$, and $2\varphi(2) < 3/25$, giving $h(x(t)) \ge 3x(t)^2 \ge G(x(t))$. On $[-2, 6]$, exact Maclaurin enclosures (110 terms, rigorous Lagrange error) at the 129 dyadic knots $t_j = j/16$ ($-32 \le j \le 96$) confirm $x(6) > 6$ and strict positivity of all **128** supporting tangent lines of $h$ against $G$, with minimum slack $> 2.313717 \times 10^{-3}$.

### 2.4. (V4) Spectral Cancellation

For the cosh-cap profiles $Z, W$, we verify $\|W\|_\infty < 1$ (exact upper bound $0.316586 < 1$).
- **High-frequency tail ($|\omega| \ge 1$):** With $r_1 = \rho/\cosh(\pi)$, $D_z = 2\|Z\|_\infty$, $D_w = 2c(1+r_1)\|W\|_\infty$, and $C \ge \gamma$, the total-variation bound gives excess $> 0.395791 > 0$.
- **Low-frequency interval ($|\omega| \le 1$):** Exact `Box` interval subdivision on $[0, 1]$ certifies $l k(\omega) b_\pm (1 - p b_\pm) + \gamma z(\omega)^2 - C(z(\omega) - c w(\omega) b_\pm)^2 > 0$ for both signs $b_\pm = 1 \pm R(\omega)$ in **132 subintervals** (max depth **10**), with minimum slack $> 1.47092 \times 10^{-4}$.

### 2.5. (V5) Poisson Payment and (V6) Insertion Accounting

- **Payment (V5):** We have $1/(1-p) \approx 4.5725 \le 5 = m$, $\Lambda = 40 \ge L + 3.01 = 39.54$, $0 < \lambda_0 < 1$, and $1 + (B_5 - 1)\lambda_0 \le 2$ ($B_5 = 52$). The Bell-number moment bound yields
  $$
  \frac{2(1-p)}{L}\sum_{k=1}^{5} \binom{5}{k} 2\, e^{-p k D} \lambda_0^{1-k} \approx 7.3802 \times 10^{-8} < \varepsilon = 10^{-7}.
  $$
- **Insertion (V6):** Taking $\bar{p} = p_* = 139/178$, we have $1/2 < p_* < p < 1$, $q - (2q-1)p_* = 0$,
  $$
  (2 p_* - 1)\delta - 2 p_* \eta - \varepsilon' \approx 3.6629 \times 10^{-6} > 0,
  $$
  $1 - u_0(q - 1) = -29/10 \le H + \delta = h_0$, and $\delta + q u_0 = 13.90005 < 50$.

By **Theorem II.4**, $M_{139/100}(N) \le N^{h_0}$ for all $N \ge 1$.

---

## 3. Occam 2-Pair $r=1$ Simplification, Mode-1 Width Relaxation, and P4 Ledger

### 3.1. Single Asymmetric Bare-Gaussian Pair (Lemma II.2 / P4 §2.2)

For the sole asymmetric pair $(a, 2) = (12311/10000, 2)$, exact rational Machin $\pi$ brackets ($314159/100000 < \pi < 22/7$) and the 7-term alternating cosine upper bound confirm $\alpha, \gamma > 1$, $|\alpha - \gamma| < 1$, and
$$
\left(1 - \frac{1}{\alpha}\right)\left(1 - \frac{1}{\gamma}\right) > \cos^2(\pi h_0)
$$
with verifier conservative floor $114063305 / 10^{12}$ ($\approx 1.1406 \times 10^{-4}$) at $h_0$ and $205612357 / 10^{12}$ ($\approx 2.0561 \times 10^{-4}$) at $h$. By P4 §2.2 (Lemma II.2), $M_{a, 2}(N) \le N^{h_0}$ (in either order) for all $N \ge 1$.

### 3.2. Rigorous Proof of the Occam 2-Pair $r=1$ Simplification

In sealed P4 (`PROOFS.md` §§8.3–9, lines 470–499), the transverse-correction bound `(26a)` chooses between $(a, 2)$ and a third pair $(a', b')$ with $b' < 2$ because $r > 1$ introduces a negative power $b^{1/r - 1}$ in the spacing bound $P \lesssim A^{1/r} b^{1/r - 1} W_j'$ for the third term $2^{12} B \delta_k G / b$ of $P$, forcing $2 - b' + c(1/r - 1) > 0$.

Setting **$r = 1$** eliminates both the third pair $(a', b')$ and the separate $W_j'$ pair-selection branch:
1. **Uniform scaling of $W / b$:** On the `(26a)` range $B < (b A G / D_j)^{1/r} = b A G / D_j$, every one of the three terms in $W = \max\{B D_k,\, B D_j n_k / n_j,\, B \delta_k G\}$ is linear in $B$, so dividing by $b$ cancels $b$ identically:
   $$
   \frac{W}{b} < A \max\left\{\frac{D_k G}{D_j},\; G \frac{n_k}{n_j},\; \frac{\delta_k G^2}{D_j}\right\} =: A\, W_j^{\mathrm{all}}.
   $$
   Since $1/\delta_j \le G n_k / n_j$ (as $G \ge 1/\delta_k$), we have $P \lesssim A W_j^{\mathrm{all}}$ uniformly across all three branches.
2. **Zero $b$-exponent and no extra log factor:** Applying the single pair $(\alpha, \gamma) = (a, 2)$ to all bands in `(26a)` gives net $b$-exponent
   $$
   2 - \gamma + c\left(\frac{1}{r} - 1\right) = 2 - 2 + c\left(\frac{1}{1} - 1\right) = 0.
   $$
   Because $B \ge A$, $r = 1$, and $D_j / G < b \le 1$, there are $O(L_M)$ dyadic bands of $b$ and $O(L_M)$ dyadic values of $B$ per $A$; together with the $L_M$ current tag bins already present in `(26a)`, these yield $C L_M^3$ in `(27)` with **zero increase in the logarithmic exponent** (still $(1 + \log 2T)^8$).
3. **Geometric $A$-summability and parameter inequalities:** In `(26a)`, the $A$-sum is $\sum_A A^{-r} N_{k,a}(A W_j^{\mathrm{all}}) \propto \sum_A A^{c - 1}$, which converges geometrically since $c - 1 = -h_0 < 0$. In `(26b)`, the $A$-sum uses $r c - 1 = c - 1 = -h_0 < 0$, which also converges geometrically. All remaining P4 requirements ($r \ge 1$, $8 > 2^r = 2$, $K_0 = 2^{16} \ge 8 \cdot 8^r = 64$, $c < r$, $c / r < r$) hold strictly.

Thus `(27)` reduces to $C L_M^3 (M / D_j) N_{k, a}(W_j^{\mathrm{all}})$, retaining all three spacing branches $(d_k + g - d_j,\; g + y_j - y_k,\; \delta_k + 2g - d_j)$ under the single asymmetric pair $(a, 2)$.

### 3.3. Rigorous Proof of the Mode-1 Width-Relation Relaxation

Sealed P4 `(12a)` states $K_0 \le D_j \le G$ and $D_f \le K_0 u v \le G$, i.e., $0 < d, e \le g$ and $d \le 1 + y \le g$. Inspecting every reference to `(12a)` in sealed P4 (`PROOFS.md` lines 236, 387, 392–394, 435):
1. **`P_f^{wide}` (line 387):** The inequality $D_f \le K_0 u v$ ($d \le 1 + y$) is used **solely** to group all $f$-axis hits at the wider spacing $P \asymp K_0 u v$ in $P_f^{\mathrm{wide}} = n_f \delta_f N_f(K_0 u v)$. By `(22)` (lines 392–394), $P_f^{\mathrm{wide}}$ is used **only** on interpolation intervals 2 and 3 (`mode in {2, 3}`). On interval 1 (`mode == 1`), placement uses $(P_f^{\mathrm{own}}, P_l^{\mathrm{own}})$, grouping non-$f$-exceptional hits at $P \asymp D_f \le G$.
2. **Targeted coordinate §8.2 (line 435):** Uses $P = \lceil K_0 B G \rceil_{\mathrm{dyadic}} \ge K_0 / \delta_k$ and $P \ge 8(8B)^r D_j$, which rely **only** on $K_0 u v \le G$ ($1 + y \le g$) and $D_j \le G$ ($d, e \le g$); both remain enforced at every knot across all modes.
3. **$f$-exceptional hits on mode 1:** If $D_f > K_0 / \delta_l = K_0 u v$, the $f$-exceptional condition cannot occur (its hit set is empty), so $0 \le X_f$ remains a valid upper bound. At $y = 0$, the two axes $f$ and $l$ are symmetric, and P4 never imposed $e \le 1 + y$ on mode 1.

Therefore the relaxed condition $0 < d \le g$, $1 + y \le g$, $0 < e \le g$, and $(\mathrm{mode} = 1 \text{ or } d \le 1 + y)$ is 100% sound.

### 3.4. Reserve Schedule, All 220 Shape Slacks, and Pure-Power Absorption

Set $K_0 = 2^{16}$, $r = 1$, and define $(d, e, g)$ on $y = \log_u v \in [0, 18/25]$ by linear interpolation of the four knots:
$$
\begin{array}{c|ccc}
y & d & e & g \\ \hline
0 & 10313/10000 & 10313/10000 & 2 \\
11/50 & 10393/10000 & 8523/10000 & 18087/10000 \\
29/50 & 12587/10000 & 3123/5000 & 79/50 \\
18/25 & 293/200 & 1 & 43/25
\end{array}
$$
For $v > u^{18/25}$, set $D_f = D_l = G = K_0 u v$. Notice $d \le 1 + y$ holds strictly at $y = 11/50, 29/50, 18/25$ (all endpoints of modes 2 and 3), while $0 < d, e \le g$ and $1 + y \le g$ hold at all four knots. Moreover $g - 1 < d$ and $g - 1 - y < e$ at every knot, so P4 `(25a)`'s short targeted range is empty (its nonnegative monomial rows are retained in the budget check anyway).

All **110** affine endpoint slacks (20 on mode 1, 17 on mode 2, 17 on mode 3, plus 2 large-aspect bounds) are strictly positive at both $h$ and $h_0$ (**220** total):
- At $h = 401/1000$: minimum slack $= 2/625 = 0.003200$.
- At $h_0 = 8019/20000$: minimum slack $= 61/20000 = 0.003050$.

By P4 §§3–9, finite minimax gives $V_3(T) \le C\, T^{1 - 1/(3 + h_0)} (1 + \log 2T)^8 = C\, T^{48019/68019} (1 + \log 2T)^8$. Since $h_0 = 8019/20000 < 401/1000 = h$, we have $48019/68019 < 2401/3401$, so $(1 + \log 2T)^8 = O(T^{2401/3401 - 48019/68019})$, yielding the pure-power bound (2). $\square$

---

## 4. Verification Boundary

The standalone exact-rational verifier `verify_v59_k3_ub.py` (Python stdlib `int`/`Fraction` only; 0 `float` literals/calls, 0 `assert` statements, 0 true-division `/` AST nodes) independently certifies all finite rational inequalities in `CERT.json`, cross-checks `RESULT.json` (including the exact derived theorem string), and verifies the live SHA-256 digests of both upstream proofs:
- P2 (V1)–(V6): 179 kernel subintervals + tail, 128 dyadic normal entropy tangent segments + 5 algebraic reduction checks, 132 spectral subintervals + TV tail, $m = 5$ Bell-number Poisson payment ($< 10^{-7}$), and insertion accounting.
- P4: Machin $\pi$ + single asymmetric bare-Gaussian `(1a)` at $h$ and $h_0$, all 220 endpoint shape slacks under Occam 2-pair $r = 1$ and mode-1 width relaxation, geometry constants, directed martingale remainder check (1,056 pairs + 6,762 filtered pairs), displaced transverse-stop off-row example at $r = 1$ ($B = B^r = 2^{2500}$, $M = 2^{40000}$), and exact two-round fixed point on 321 histories.
- **43** semantic negative controls (including V3 support-line control `e = 1/5`, `mode 2` `d <= 1 + y` violation, `r != 1` violations, upstream SHA-256 tamper, `RESULT.json.theorem` tamper, and missing `CERT.json`), each verified against its exact expected rejection reason.

The uniform analytic arguments (heat-flow maximal correlation, Ornstein–Uhlenbeck entropy smoothing, Poisson size-biasing, excursion ledger, Brouwer fixed point, and finite minimax) are proved in the sealed upstream modules `../../../v3_anti_earlystop/v3_final_package/modules/01_f2_p2_poisson_05895/PROOFS.md` and `../../../v3_anti_earlystop/v3_final_package/modules/03_f3b_p4_k3_ub_07064/PROOFS.md`.
