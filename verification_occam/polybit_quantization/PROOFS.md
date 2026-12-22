# Explicit $O(\log T)$-Bit Adaptive Calibration Beating $3/5$ and $500/779$, and Exact Bit-vs-Time Complexity Separation (v59 v3 Sealed)

## 0. Setup and Exact Statements

We work in exact-bucket binary online calibration ($K=2, r=1$) over horizon $T \ge 2$ (`GF1_UNIFIED_THEORY.md` §0; `V3/12_f4_u4_g4_unconditional/PROOFS_G4_UNCONDITIONAL.md` §0). In each round $t \in \{1,\dots,T\}$, the forecaster draws $p_t \in [0,1]$ and the adaptive opponent simultaneously chooses $y_t \in \{0,1\}$ given the public history $h_t = (p_1,y_1,\dots,p_{t-1},y_{t-1})$ and independent private randomness. The exact-bucket scalar $\ell_1$ calibration error is
$$
\mathrm{Cal}_T(p, y) \;=\; \sum_{q \in [0,1]} \left| \sum_{t:\, p_t = q} (y_t - q) \right|.
$$
Write $L(T) = 1 + \lfloor \log_2 T \rfloor$, and for integer $m \ge 0$ define the uniform $m$-bit dyadic grid
$$
G_m \;=\; \left\{ \frac{j}{2^m} : 0 \le j \le 2^m \right\}, \qquad |G_m| = N_m = 2^m + 1.
$$
Let $V_T$ denote the minimax adaptive value over arbitrary prices $p_t \in [0,1]$, and $V_T(G_m)$ the minimax adaptive value when forecasts are restricted to $G_m$.

**Input theorems from read-only references (not reproved here).**
1. **Sealed U34** (`02_f2_u34_mixture_058949_wall/PROOFS.md` §1): $M_{243597/200000}(n) \le n^{s_{\mathrm{U34}}}$ for all $n \ge 1$ with $s_{\mathrm{U34}} = 436009/1000000$, hence
   $$
   g_* \;\le\; g_{\mathrm{U34}} \;=\; \frac{1 + s_{\mathrm{U34}}}{2 + s_{\mathrm{U34}}} \;=\; \frac{1436009}{2436009} \;\approx\; 0.58949248545 \;<\; \frac{3}{5}.
   $$
2. **Elementary zero-fBm geometric-step bound** (`v4_f2_nongauss/PROOFS.md` §3): $M_1(n) \le \sqrt{n}$, hence $M_{5/4}(n) \le n^{1/2}$ ($s = 1/2$) and $g_* \le 3/5$, using zero Gaussian, Fourier, or entropy machinery.
3. **Unconditional adaptive point transfer** (`V3/12_f4_u4_g4_unconditional/PROOFS_G4_UNCONDITIONAL.md` §5): for any $s \in (0,1]$ with $D_s(n) \le n^s$ for all $n \ge 1$ and $g = (1+s)/(2+s)$,
   $$
   V_T(G_{m_0}) \;\le\; C\, T^g L(T)^{2-g}, \qquad m_0 = \left\lceil \frac{\log_2 T}{2} \right\rceil.
   $$

---

## 1. Theorem A ($O(\log T)$-Bit / Polynomial-Support Predictor Achieving $g_{\mathrm{U34}} = 1436009/2436009 < 3/5 < 500/779$)

**Theorem A.** *Let $T \ge 2$ and $G_m = \{j / 2^m : 0 \le j \le 2^m\}$.*

1. **(General Grid Discretization — Deterministic and Memoized Unbiased Rounding).**
   - *(a) Deterministic nearest-grid rounding:* For any adaptive or oblivious forecaster $\mathcal{A}$ outputting real-valued prices $p_t \in [0,1]$, publishing $\tilde{p}_t = \mathrm{round}_m(p_t) \in G_m$ (nearest grid point, breaking ties downward) defines a valid adaptive forecaster on $G_m$ satisfying, pathwise on every realization,
     $$
     \mathrm{Cal}_T(\tilde{p}, y) \;\le\; \mathrm{Cal}_T(p, y) + \sum_{t=1}^T |p_t - \tilde{p}_t| \;\le\; \mathrm{Cal}_T(p, y) + T \cdot 2^{-(m+1)}.
     $$
     In particular, for $m = \lceil \log_2 T \rceil$ (so $2^m \ge T$), the additive penalty is at most $1/2 \le 1$ (and for floor rounding $\lfloor 2^m p_t \rfloor / 2^m$, at most $T \cdot 2^{-m} \le 1$).
   - *(b) Memoized (once-per-price) unbiased randomized rounding:* Lazily sampling $R_m(p) \in \{q_-(p), q_+(p)\}$ with $\mathbb{E}[R_m(p) \mid p] = p$ once for each distinct price $p$ and reusing $R_m(p)$ on all subsequent emissions of $p$ defines a valid adaptive forecaster on $G_m$ preserving exact first-visit unbiasedness $\mathbb{E}[R_m(p) \mid p] = p$ on the initial draw of each distinct price $p$ (and on any visit whose occurrence does not depend on previously published rounding bits; under a fully adaptive adversary who conditions on past published prices, conditional unbiasedness on repeated visits need not hold). Unconditionally on every realization—even against a fully adaptive adversary—the fiber-merging triangle inequality gives pathwise $\mathrm{Cal}_T(\tilde{p}, y) \le \mathrm{Cal}_T(p, y) + T \cdot 2^{-m}$ (and in expectation $\mathbb{E}[\mathrm{Cal}_T(\tilde{p}, y)] \le \mathbb{E}[\mathrm{Cal}_T(p, y)] + T \cdot 2^{-(m+1)}$ when visit indicators are independent of the cached rounding bits).
   - *(c) Exact Separation — Per-round independent unbiased randomized rounding fails $O(T \cdot 2^{-m})$:* Drawing $\tilde{p}_t \in \{q_-(p_t), q_+(p_t)\}$ independently at every round $t$ preserves $\mathbb{E}[\tilde{p}_t \mid p_t] = p_t$ but incurs an irreducible $\Omega(\sqrt{T})$ bucket-splitting error independent of $m$. Explicitly, for every even $T = 2k \ge 2$ and every $m \ge 1$, on the deterministic alternating sequence $y_t = t \bmod 2$ and constant forecast $p_t \equiv \frac{1}{2} + 2^{-(m+1)}$, the original error is $\mathrm{Cal}_T(p, y) = T \cdot 2^{-(m+1)}$, whereas per-round independent unbiased rounding incurs
     $$
     \mathbb{E}[\mathrm{Cal}_T(\tilde{p}, y)] \;\ge\; \mathbb{E}\big[|\tilde{B}_{1/2}|\big] \;>\; \frac{\sqrt{T}}{4\sqrt{3}}.
     $$

2. **(Explicit $O(\log T)$-Bit Forecast and $O(\log T)$-Bit Behavioral Probability Strategy).**
   On the native dyadic grid $G_{m_0}$ of `V3/12` §5 with $m_0 = \lceil (\log_2 T)/2 \rceil$ ($N_0 = 2^{m_0} + 1 \le 2\sqrt{T} + 1$), the finite extensive-form minimax game has a rational behavioral strategy $\mu^*$ attaining $V_T(G_{m_0})$. Quantizing every per-round behavioral distribution $\mu^*(\cdot \mid h_t) \in \Delta(G_{m_0})$ via largest-remainder rounding to denominator $2^{b_0}$ with $b_0 = \lceil \log_2(T^2 N_0) \rceil - 1 = \lceil \frac{5}{2} \log_2 T \rceil + O(1) = O(\log T)$ yields an adaptive forecaster $\tilde{\mu}$ such that:
   - every forecast $p_t \in G_{m_0}$ has bit-length $m_0 + 1 = \lceil (\log_2 T)/2 \rceil + 1 = O(\log T)$ (polynomial support $N_0 = O(\sqrt{T})$);
   - every per-round sampling probability $\tilde{\mu}(p \mid h_t)$ is a dyadic rational of bit-length $b_0 = O(\log T)$ (requiring $b_0$ fair coin flips per round);
   - against every adaptive adversary,
     $$
     \mathbb{E}_{\tilde{\mu}}[\mathrm{Cal}_T] \;\le\; V_T(G_{m_0}) + \frac{1}{2} \;\le\; C\, T^{1436009/2436009} L(T)^{3436009/2436009} + \frac{1}{2},
     $$
     and under the elementary zero-fBm proof (`v4_f2_nongauss`), $\mathbb{E}_{\tilde{\mu}}[\mathrm{Cal}_T] \le C'\, T^{3/5} L(T)^{7/5} + \frac{1}{2}$.

3. **(Exact Exponent Gaps Against $3/5$, Zou's Non-Constructive $3000/4703$, and Zou's Poly-Bit $500/779$).**
   $$
   \frac{1436009}{2436009} \;<\; \frac{71817}{121817} \;<\; \frac{3}{5} \;<\; \frac{200}{329} \;<\; \frac{3000}{4703} \;<\; \frac{500}{779} \;<\; \frac{2}{3},
   $$
   with exact reduced rational margins:
   - $\frac{500}{779} - \frac{1436009}{2436009} = \frac{5229131}{99876369} \approx 0.05235604 > 0.05235$;
   - $\frac{3000}{4703} - \frac{1436009}{2436009} = \frac{554476673}{11456550327} \approx 0.04839822 > 0.04839$;
   - $\frac{3}{5} - \frac{1436009}{2436009} = \frac{127982}{12180045} \approx 0.01050751 > 0.01050$;
   - $\frac{500}{779} - \frac{3}{5} = \frac{163}{3895} \approx 0.04184852$ and $\frac{3000}{4703} - \frac{3}{5} = \frac{891}{23515} \approx 0.03789071$.

### Proof of Theorem A

**Proof of Part 1(a).** Let $\mathcal{A}$ be any adaptive forecaster on $[0,1]$, and define $\tilde{\mathcal{A}}$ on $G_m$ by running $\mathcal{A}$ internally to obtain $p_t$, publishing $\tilde{p}_t = \mathrm{round}_m(p_t)$, and passing the adversary's reply $y_t$ back to $\mathcal{A}$. Any adaptive adversary $\mathcal{B}_{\mathrm{grid}}$ interacting with $\tilde{\mathcal{A}}$ induces a valid adaptive adversary $\mathcal{B}$ against $\mathcal{A}$ by computing $\tilde{p}_s = \mathrm{round}_m(p_s)$ deterministically for $s < t$. Pathwise on every realization, for each grid point $q \in G_m$,
$$
\tilde{B}_q \;=\; \sum_{t:\, \tilde{p}_t = q} (y_t - q) \;=\; \sum_{p:\, \mathrm{round}_m(p)=q} B_p \;+\; \sum_{t:\, \tilde{p}_t = q} (p_t - q).
$$
Applying the triangle inequality and summing over $q \in G_m$ gives
$$
\mathrm{Cal}_T(\tilde{p}, y) \;=\; \sum_{q \in G_m} |\tilde{B}_q| \;\le\; \sum_{p \in [0,1]} |B_p| + \sum_{t=1}^T |p_t - \tilde{p}_t| \;\le\; \mathrm{Cal}_T(p, y) + T \cdot 2^{-(m+1)}.
$$
Selecting an $\varepsilon$-optimal adaptive forecaster $\mathcal{A}$ on $[0,1]$ (satisfying $\sup_{\mathcal{B}} \mathbb{E}[\mathrm{Cal}_T(p, y)] \le V_T + \varepsilon$), taking expectations and the supremum over all adaptive adversaries $\mathcal{B}_{\mathrm{grid}}$ on $G_m$, and letting $\varepsilon \to 0$ yields the value inequality $V_T(G_m) \le V_T + T \cdot 2^{-(m+1)}$ (in particular $V_T(G_m) \le V_T + 1/2$ for $m = \lceil \log_2 T \rceil$).

**Proof of Part 1(b).** For each $p \in [0,1]$, let $q_-(p) = \lfloor 2^m p \rfloor / 2^m$, $q_+(p) = \min(1, q_-(p) + 2^{-m})$, and $\theta(p) = 2^m(p - q_-(p)) \in [0,1]$ (with $\theta(1) = 0$). Lazily draw $R_m(p) = q_+(p)$ with probability $\theta(p)$ and $q_-(p)$ with probability $1 - \theta(p)$ once per distinct price $p$. Then on the initial sampling of $p$ (and on any visit not conditioning on prior cached rounding bits), $\mathbb{E}[R_m(p) \mid p] = p$ (note that on adaptive repeated visits conditioned on past public prices, conditional unbiasedness can fail, as seen when an adversary reveals $R_m(1/4)$ via $y_2$ and the forecaster revisits $1/4$ only when $R_m(1/4)=1/2$). Nevertheless, no price bucket is ever split across two grid points, and the fiber-merging triangle inequality holds unconditionally pathwise:
$$
\mathrm{Cal}_T(\tilde{p}, y) \;\le\; \mathrm{Cal}_T(p, y) + \sum_{t=1}^T |p_t - R_m(p_t)| \;\le\; \mathrm{Cal}_T(p, y) + T \cdot 2^{-m}.
$$
In the oblivious / non-rounding-bit-conditioning regime, $\mathbb{E}[|p_t - R_m(p_t)| \mid p_t] = 2\theta(p_t)(1-\theta(p_t)) 2^{-m} \le 2^{-(m+1)}$, yielding $\mathbb{E}[\mathrm{Cal}_T(\tilde{p}, y)] \le \mathbb{E}[\mathrm{Cal}_T(p, y)] + T \cdot 2^{-(m+1)}$. Even in the fully adaptive regime, pathwise $\mathrm{Cal}_T(\tilde{p}, y) \le \mathrm{Cal}_T(p, y) + T \cdot 2^{-m}$ holds unconditionally ($\le \mathrm{Cal}_T(p, y) + 1$ at $m = \lceil \log_2 T \rceil$).

**Proof of Part 1(c).** Let $T = 2k \ge 2$, $m \ge 1$, $y_t = t \bmod 2$ ($k$ ones and $k$ zeros), and $p_t \equiv p = \frac{1}{2} + 2^{-(m+1)}$. Then $q_- = \frac{1}{2}$, $q_+ = \frac{1}{2} + 2^{-m}$, $\theta = \frac{1}{2}$, and $\mathrm{Cal}_T(p, y) = T \cdot 2^{-(m+1)}$. Under per-round independent unbiased rounding, let $N_1, N_0 \sim \mathrm{Binomial}(k, 1/2)$ be the independent counts of $y_t=1$ and $y_t=0$ routed to $q_+$. The ledger at $q_- = 1/2$ is $\tilde{B}_{1/2} = -(N_1 - N_0)/2$. Writing $D = N_1 - N_0 = \sum_{j=1}^k Z_j$ with i.i.d. $Z_j \in \{-1, 0, +1\}$ ($\Pr(Z_j = \pm 1) = 1/4$, $\Pr(Z_j = 0) = 1/2$), we have $\mathbb{E}[D^2] = k/2$ and $\mathbb{E}[D^4] = (3k^2 - k)/4 < 3k^2/4$. By Hölder's inequality,
$$
\mathbb{E}[\mathrm{Cal}_T(\tilde{p}, y)] \;\ge\; \mathbb{E}[|\tilde{B}_{1/2}|] \;=\; \frac{1}{2}\mathbb{E}|D| \;\ge\; \frac{1}{2}\frac{(\mathbb{E}[D^2])^{3/2}}{(\mathbb{E}[D^4])^{1/2}} \;>\; \frac{\sqrt{k}}{2\sqrt{6}} \;=\; \frac{\sqrt{T}}{4\sqrt{3}},
$$
independent of $m$.

**Proof of Part 2.** By `V3/12` §5 (lines 123, 154–159), $V_T(G_{m_0}) \le C T^g L(T)^{2-g}$ already restricts every emitted price to $G_{m_0}$ ($m_0 = \lceil (\log_2 T)/2 \rceil$, $N_0 = 2^{m_0} + 1$). By Kuhn's theorem and the sequence-form rational LP, an optimal rational behavioral strategy $\mu^*$ exists.

*Lemma (Largest-Remainder TV Bound).* For any $x \in \Delta_N$ and integer $Q \ge 1$, set $k_i = \lfloor Q x_i \rfloor$, $f_i = Q x_i - k_i \in [0,1)$, and $r = Q - \sum_{i=1}^N k_i \in \{0,\dots,N-1\}$. Increment $k_i$ by $1$ on the $r$ indices $S_+$ with largest $f_i$, and set $\tilde{x}_i = k'_i / Q$. Then $\tilde{x} \in \Delta_N \cap Q^{-1}\mathbb{Z}_{\ge 0}^N$ and
$$
\mathrm{TV}(\tilde{x}, x) \;=\; \frac{1}{2}\sum_{i=1}^N |\tilde{x}_i - x_i| \;\le\; \frac{r(N - r)}{N Q} \;\le\; \frac{N}{4Q}.
$$
*Proof.* Let $\tau \in [0,1]$ separate $\{f_i : i \in S_+\}$ from $\{f_i : i \notin S_+\}$. Since $\sum_i (\tilde{x}_i - x_i) = 0$, $Q \cdot \mathrm{TV}(\tilde{x}, x) = \sum_{i \in S_+} (1 - f_i) = \sum_{i \in S_-} f_i \le \min(r(1-\tau), (N-r)\tau) \le r(N-r)/N \le N/4$. $\square$

Applying this lemma at every history $h_t$ with $N = N_0$ and $Q = 2^{b_0}$ and telescoping over $T$ rounds gives $\mathrm{TV}(\mathbb{P}_{\tilde{\mu},\mathcal{B}}, \mathbb{P}_{\mu^*,\mathcal{B}}) \le T N_0 \cdot 2^{-(b_0+2)}$, whence $\mathbb{E}_{\tilde{\mu},\mathcal{B}}[\mathrm{Cal}_T] \le V_T(G_{m_0}) + T^2 N_0 \cdot 2^{-(b_0+2)} \le V_T(G_{m_0}) + 1/2$ for $b_0 = \lceil \log_2(T^2 N_0) \rceil - 1 = O(\log T)$.

**Proof of Part 3.** All rational inequalities and reduced differences are exact integer arithmetic verified by `verify_v59_polybit.py`. $\square$

---

## 2. Theorem B (Exact Bit-vs-Time Separation & Finite-Precision Algorithm B at $g_{\mathrm{alg}} = 2/3$)

**Theorem B.**
1. **(Exact Structural Separation Between Bit-Complexity and Time-Complexity).**
   Theorem A guarantees $O(\log T)$-bit forecasts and $O(\log T)$-bit per-round sampling distributions at $g_{\mathrm{U34}} = 1436009/2436009$ (and $3/5$ via `v4_f2_nongauss`), but does **not** yield a $\mathrm{poly}(T)$-time per-round online algorithm (`V3/12` §5 invokes finite minimax twice over $\exp(T)$-size trees; `v4_f2_nongauss` §3 chooses $t$ from future survival probabilities $u,v$ under a known prior).

2. **(Explicit Finite-Precision $O(\log T)$-Time, $O(\log T)$-Bit Online Forecaster — Finite-Precision Algorithm B at $g_{\mathrm{alg}} = 2/3$).**
   Let $T \ge 2$, $m = \lceil (\log_2 T)/3 \rceil$, $n = 2^m \in [T^{1/3}, 2T^{1/3}]$, and set the explicit $T$-scaled bit precisions
   $$
   b_{\mathrm{quant}}(T) \;:=\; \lceil \log_2 T \rceil + 2, \qquad b_{\mathrm{sqrt}}(T) \;:=\; b_{\mathrm{quant}}(T) + 4 \;=\; \lceil \log_2 T \rceil + 6.
   $$
   For any rational $x \ge 0$, write $\mathrm{sqrt\_hi}(x, b)$ for the outward upper rational square root computed via integer square root (`isqrt`) satisfying $\sqrt{x} \le \mathrm{sqrt\_hi}(x, b) \le \sqrt{x} + 2^{-b}$. Set the exact rational smoothing parameter
   $$
   \hat{\sigma} \;:=\; \mathrm{sqrt\_hi}\!\left(\frac{T}{2(n+1)},\; b_{\mathrm{sqrt}}(T)\right), \qquad \sigma^* := \sqrt{\frac{T}{2(n+1)}}.
   $$
   Maintain the $n+1$ exact rational ledgers $B_j(t) = \sum_{s \le t:\, p_s = j/n} (y_s - j/n)$ for $j \in \{0,\dots,n\}$ (always $B_0(t) \ge 0$ and $B_n(t) \le 0$). At round $t$:
   - Run **binary search** on $\{0, \dots, n\}$ using only the sign of $B_{\mathrm{mid}}(t-1)$ to find $j^* \in \{0, \dots, n-1\}$ with $B_{j^*}(t-1) \ge 0 \ge B_{j^*+1}(t-1)$ in at most $m = \lceil (\log_2 T)/3 \rceil$ steps.
   - If $B_{j^*} = 0$, output $j^*/n$ deterministically; if $B_{j^*+1} = 0$, output $(j^*+1)/n$ deterministically.
   - Otherwise, compute the two outward-bounded rational denominators $\hat{D}_+ = \mathrm{sqrt\_hi}(B_{j^*}^2 + \hat{\sigma}^2, b_{\mathrm{sqrt}}(T))$ and $\hat{D}_- = \mathrm{sqrt\_hi}(B_{j^*+1}^2 + \hat{\sigma}^2, b_{\mathrm{sqrt}}(T))$, form the rationalized gradients $\hat{g}_{j^*} = B_{j^*} / \hat{D}_+ > 0$ and $\hat{g}_{j^*+1} = B_{j^*+1} / \hat{D}_- < 0$, set the rational mixing weight
     $$
     \hat{q} \;=\; \frac{-\hat{g}_{j^*+1}}{\hat{g}_{j^*} - \hat{g}_{j^*+1}} \;\in\; (0, 1),
     $$
     quantize $(\hat{q}, 1 - \hat{q})$ via largest-remainder rounding to $b_{\mathrm{quant}}(T)$-bit dyadic rationals $(\tilde{q}, 1 - \tilde{q})$, and output $p_t = j^*/n$ with probability $\tilde{q}$ and $(j^*+1)/n$ with probability $1 - \tilde{q}$.

   Then **Finite-Precision Algorithm B** uses **zero irrational arithmetic**, runs in **$O(\log T)$ integer/rational operations per round**, uses **$m+1 = \lceil (\log_2 T)/3 \rceil + 1$ bits per forecast**, **$b_{\mathrm{quant}}(T) = \lceil \log_2 T \rceil + 2$ random bits per round**, **$O(T^{1/3})$ space**, and achieves against every adaptive adversary
   $$
   \mathbb{E}[\mathrm{Cal}_T] \;\le\; (n+1)\hat{\sigma} + \frac{T}{n} + \frac{T}{2\hat{\sigma}} + \frac{17}{16} T \cdot 2^{-b_{\mathrm{quant}}(T)} \;\le\; \frac{T}{n} + \sqrt{2(n+1)T} + \frac{5}{16} \;<\; (1 + \sqrt{6})\, T^{2/3} + 1 \;<\; 3.45\, T^{2/3} + 1.
   $$

3. **(Scope Boundary and External Compiler Remark [`X`]).**
   - Any single-scale static $n$-bin smooth-$\ell_1$ potential incurs $\min_{n \ge 1}(T/n + \sqrt{2(n+1)T}) = \Theta(T^{2/3})$.
   - **External Remark (`X`, not reproved here):** Pairing concurrent Noarov (`arXiv:2612.31356v1`, Dec 18, 2026) anytime $O(\log t)$-time compiler with our sealed U34 bound $g_* \le 1436009/2436009$ gives $T^{1436009/2436009 + o(1)}$ in $O(\log t)$ time per round; self-contained within GF1, Theorem A gives $O(\log T)$-bit complexity at $1436009/2436009$ (and $3/5$ zero-fBm) while Theorem B gives finite-precision $O(\log T)$-time complexity at $2/3$.

### Proof of Theorem B

Part 1 follows directly by inspecting `V3/12` §5 (lines 127 and 158) and `v4_f2_nongauss` §3 (line 55).

**Proof of Part 2 (Exact Accounting of Finite-Precision Square Roots and Quantization).**
Define the smooth-$\ell_1$ potential $\Psi(B) = \sum_{j=0}^n \psi(B_j)$ using the **exact rational parameter $\hat{\sigma}$** of Algorithm B: $\psi(x) = \sqrt{x^2 + \hat{\sigma}^2}$. Then $|x| \le \psi(x)$, $\psi'(x) = x / \sqrt{x^2 + \hat{\sigma}^2} \in (-1, 1)$, and $\psi''(x) = \hat{\sigma}^2 / (x^2 + \hat{\sigma}^2)^{3/2} \le 1/\hat{\sigma}$, so for all $x, \delta \in \mathbb{R}$,
$$
\psi(x + \delta) - \psi(x) \;\le\; \psi'(x)\,\delta + \frac{\delta^2}{2\hat{\sigma}}.
$$
Since $n = 2^{\lceil (\log_2 T)/3 \rceil} \le 2T^{1/3}$ and $T \ge 2$, we have $n + 1 \le 3T^{1/3}$, so
$$
\hat{\sigma}^2 \;\ge\; (\sigma^*)^2 \;=\; \frac{T}{2(n+1)} \;\ge\; \frac{T^{2/3}}{6} \;\ge\; \frac{2^{2/3}}{6} \;>\; \frac{1}{4}, \qquad \text{hence} \qquad \hat{\sigma} \;>\; \frac{1}{2} \quad (\forall T \ge 2).
$$

At round $t$, because $B_0(t-1) \ge 0$ and $B_n(t-1) \le 0$, binary search terminates in at most $m = \lceil \log_2 n \rceil$ steps at $j^*$ with $B_{j^*} \ge 0 \ge B_{j^*+1}$. If either $B_{j^*} = 0$ or $B_{j^*+1} = 0$, playing that zero-ledger point deterministically gives first-order term $0 \le 1/n$.

Otherwise, set $a := B_{j^*} > 0$, $c := -B_{j^*+1} > 0$, $D_a := \sqrt{a^2 + \hat{\sigma}^2}$, and $D_c := \sqrt{c^2 + \hat{\sigma}^2}$. The exact gradients are $g_+ = a / D_a \in (0,1)$ and $g_- = -c / D_c \in (-1,0)$, and the exact mixing weight is $q = \frac{-g_-}{g_+ - g_-} = \frac{c D_a}{c D_a + a D_c}$, which satisfies $q g_+ + (1-q) g_- = 0$ and hence for both $y_t \in \{0,1\}$,
$$
L(q) \;:=\; q g_+\!\left(y_t - \frac{j^*}{n}\right) + (1-q) g_-\!\left(y_t - \frac{j^*+1}{n}\right) \;=\; \frac{1}{n} q g_+ \;\le\; \frac{1}{n}.
$$
Now bound the finite-precision perturbation $|\hat{q} - q|$. Write $\hat{D}_a = D_a + \epsilon_a$ and $\hat{D}_c = D_c + \epsilon_c$, where $0 \le \epsilon_a, \epsilon_c \le \epsilon := 2^{-b_{\mathrm{sqrt}}(T)}$ by the outward `isqrt` specification. Then
$$
\hat{q} - q \;=\; \frac{c \hat{D}_a}{c \hat{D}_a + a \hat{D}_c} - \frac{c D_a}{c D_a + a D_c} \;=\; \frac{a c (\epsilon_a D_c - \epsilon_c D_a)}{(c \hat{D}_a + a \hat{D}_c)(c D_a + a D_c)}.
$$
Because $\epsilon_a, \epsilon_c \in [0, \epsilon]$ and $D_a, D_c > 0$, $|\epsilon_a D_c - \epsilon_c D_a| \le \epsilon \max(D_a, D_c)$. In the denominator, $\hat{D}_a \ge D_a$, $\hat{D}_c \ge D_c$, and AM–GM gives $(c D_a + a D_c)^2 \ge 4 a c D_a D_c$. Therefore,
$$
|\hat{q} - q| \;\le\; \frac{a c \, \epsilon \max(D_a, D_c)}{4 a c D_a D_c} \;=\; \frac{\epsilon}{4 \min(D_a, D_c)} \;\le\; \frac{2^{-b_{\mathrm{sqrt}}(T)}}{4 \hat{\sigma}} \;<\; 2^{-(b_{\mathrm{sqrt}}(T) + 1)} \;=\; 2^{-(b_{\mathrm{quant}}(T) + 5)} \;<\; 2^{-(b_{\mathrm{quant}}(T) + 1)}.
$$
Next, $b_{\mathrm{quant}}(T)$-bit largest-remainder rounding of $(\hat{q}, 1 - \hat{q})$ satisfies $|\tilde{q} - \hat{q}| \le 2^{-(b_{\mathrm{quant}}(T) + 1)}$ (Lemma in §1 with $N = 2$). By the triangle inequality,
$$
|\tilde{q} - q| \;\le\; |\tilde{q} - \hat{q}| + |\hat{q} - q| \;<\; 2^{-(b_{\mathrm{quant}}(T) + 1)} + 2^{-(b_{\mathrm{quant}}(T) + 5)} \;=\; \frac{17}{32}\, 2^{-b_{\mathrm{quant}}(T)}.
$$
Since $|g_+(y_t - j^*/n) - g_-(y_t - (j^*+1)/n)| \le 2$, replacing $q$ by $\tilde{q}$ perturbs the first-order term by at most $2|\tilde{q} - q| < \frac{17}{16} 2^{-b_{\mathrm{quant}}(T)}$. Together with the second-order bound $|y_t - p_t|^2 / (2\hat{\sigma}) \le 1/(2\hat{\sigma})$, we obtain for both $y_t \in \{0,1\}$:
$$
\mathbb{E}\big[\Psi(B(t)) - \Psi(B(t-1)) \mid h_t\big] \;\le\; \frac{1}{n} + \frac{1}{2\hat{\sigma}} + \frac{17}{16}\, 2^{-b_{\mathrm{quant}}(T)}.
$$
Summing over $t = 1,\dots,T$ and using $\mathrm{Cal}_T \le \Psi(B(T))$ and $\Psi(0) = (n+1)\hat{\sigma}$ gives
$$
\mathbb{E}[\mathrm{Cal}_T] \;\le\; (n+1)\hat{\sigma} + \frac{T}{n} + \frac{T}{2\hat{\sigma}} + \frac{17}{16} T \cdot 2^{-b_{\mathrm{quant}}(T)}.
$$
Finally, since $\sigma^* \le \hat{\sigma} \le \sigma^* + 2^{-b_{\mathrm{sqrt}}(T)}$, $2^{b_{\mathrm{quant}}(T)} \ge 4T$, $2^{b_{\mathrm{sqrt}}(T)} \ge 64T$, and $n + 1 \le 3T^{1/3} \le 3T$, we have $(n+1)\hat{\sigma} + \frac{T}{2\hat{\sigma}} \le \sqrt{2(n+1)T} + (n+1)2^{-b_{\mathrm{sqrt}}(T)} \le \sqrt{2(n+1)T} + \frac{3}{64}$ and $\frac{17}{16} T \cdot 2^{-b_{\mathrm{quant}}(T)} \le \frac{17}{64}$, yielding
$$
\mathbb{E}[\mathrm{Cal}_T] \;\le\; \frac{T}{n} + \sqrt{2(n+1)T} + \frac{5}{16} \;<\; (1 + \sqrt{6})\, T^{2/3} + 1. \qquad \square
$$
