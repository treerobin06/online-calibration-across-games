# SA_W3_MULTICLASS_CONE_UPPER: Exact Bilinear Heat-Board Multiclass Calibration Upper Bound and 2D Cone Obstructions

## 0. Model, Norm, and Frozen Reference Anchors

We work strictly in the exact-bucket vector-$\ell_1$ online calibration game matching `main_frozen.tex` (for $K = 2$) and its canonical $K$-class extension ($K \ge 3$), with **zero** model or norm swaps.

- **Game ($V_K(T)$).** Fix $K \ge 3$ and a known horizon $T \ge 1$. At each round $t = 1, \dots, T$:
  1. The forecaster (observing all past announcements and outcomes $p_1, Y_1, \dots, p_{t-1}, Y_{t-1}$ and using private randomness) announces a probability vector $p_t \in \Delta_{K-1} := \{p \in [0, 1]^K : \sum_{i=1}^K p_i = 1\}$.
  2. Simultaneously, an adaptive opponent (knowing the forecaster's algorithm and $p_1, Y_1, \dots, p_{t-1}, Y_{t-1}$, but not the current private draw $p_t$) selects a standard basis vector $Y_t \in \{e_1, \dots, e_K\} \subset \mathbb{R}^K$.
- **Objective.** Exact-bucket vector-$\ell_1$ calibration error:
  $$C_T^{(K)} := \sum_{p \in \Delta_{K-1}} \left\| \sum_{t : p_t = p} (Y_t - p) \right\|_1, \qquad V_K(T) := \inf_{\text{forecaster}} \sup_{\text{adaptive opponent}} \mathbb{E}\!\left[C_T^{(K)}\right].$$
- **Frozen Read-Only Inputs.** From `<repo-relative>`:
  - `HEAT_PROOF.md`: The 1D killed-walk potential $P = \frac{m}{2} - C$ on $m = n - 2$ interior columns with kernel $K(s, t) = \frac{1}{2} e^{-|s-t|}$ and injection $h(t) = \frac{1}{2} e^{-t}$, initial budget $P_0(n) = (2n - 1) c_{n-1} - \frac{3}{2}$ where $c_j = 4^{-j}\binom{2j}{j}$, insertion inequality (1), and cut inequality, proving $D_0(n) = M_1(n) \le \sqrt{n}$.
  - `GAUSSIAN_PROOF.md`: $M_q(n) \le n^{H_q}$ for all $q \ge 1$ with $H_q = \frac{1}{2} - \frac{\arcsin(1 - 1/q)}{\pi}$, and the unique root $s_G \in (0, 1/2)$ of $\cos(\pi s_G) = \frac{s_G}{2 + s_G}$, bracketed by
    $$\underline{s}_G := \frac{442060315901415}{10^{15}} < s_G < \bar{s}_G := \frac{442060315901416}{10^{15}} = \frac{55257539487677}{125000000000000}.$$
  - `main_frozen.tex`: Binary exact-bucket calibration game, $g(s) = \frac{1+s}{2+s}$, and prior strict-board multiclass transfer $u_K(s) = \frac{3K - 1 + s}{3K + 2 + s}$, which at $\bar{s}_G$ yields $u_3(\bar{s}_G) = \frac{351752513162559}{476752513162559} \approx 0.737809458$.

---

## 1. Main Theorem: Slashing $u_K$ Strictly Below $u_K(s_G)$ for All $K \ge 3$

**Theorem 1 (Bilinear Heat-Board Multiclass Upper Bound).**
For every integer $K \ge 3$, there exists a constant $C_K > 0$ such that for all horizons $T \ge 1$,
$$V_K(T) \;\le\; C_K \, T^{\frac{5K - 1}{5K + 4}} \left(\log(2T)\right)^{\frac{7}{5K + 4}}.$$
In particular, the asymptotic exponent is
$$\boxed{\; u_K^{\mathrm{heat}} \;=\; 1 - \frac{1}{K + 4/5} \;=\; \frac{5K - 1}{5K + 4} \;}$$
which yields:
- **$K = 3$:** $u_3^{\mathrm{heat}} = \frac{14}{19} \approx 0.736842105 < 0.737809458 = u_3(\bar{s}_G) < \frac{17}{23} \approx 0.739130435$ (strictly below $u_3(s_G)$ by $> 9.673 \times 10^{-4}$).
- **$K = 4$:** $u_4^{\mathrm{heat}} = \frac{19}{24} \approx 0.791666667 < 0.792273406 = u_4(\bar{s}_G) < \frac{23}{29} \approx 0.793103448$.
- **$K = 5$:** $u_5^{\mathrm{heat}} = \frac{24}{29} \approx 0.827586207 < 0.828001971 = u_5(\bar{s}_G) < \frac{29}{35} \approx 0.828571429$.
- **All $K \ge 3$:**
  $$u_K(s) - u_K^{\mathrm{heat}} \;=\; \frac{3K - 1 + s}{3K + 2 + s} - \frac{5K - 1}{5K + 4} \;=\; \frac{(5s - 2)}{(3K + 2 + s)(5K + 4)} \;>\; 0 \quad \Longleftrightarrow \quad s > \frac{2}{5}.$$
  Because $s_G > \underline{s}_G > \frac{2}{5}$, $u_K^{\mathrm{heat}}$ strictly improves $u_K(s_G)$ for **every** $K \ge 3$ (and even dominates the binary fixed-point transfer $u_K(s_*)$ for any future binary improvement down to $s_* = 2/5$, i.e. $g_* = 7/12 \approx 0.58333$).

Furthermore, the strict-board primitive used to prove Theorem 1 is **completely deterministic, explicit, every-prefix, and self-contained**, relying **only** on the 1D killed-walk potential of `HEAT_PROOF.md` (with zero dependence on `GAUSSIAN_PROOF.md`, `main_frozen.tex`'s Bernstein certificate, or non-constructive minimax for the board).

---

## 2. Proof of Theorem 1

### Step 2.1: Deterministic, Every-Prefix Online Strict-Board Algorithm from `HEAT_PROOF.md`

Recall the **strict-board game** on $n \ge 2$ ordered cells $\{1, \dots, n\}$ with positive sign prices $A, B > 0$:
- Initially the board is empty.
- At each request $x \in \{1, \dots, n\}$ from an arbitrary adaptive adversary:
  1. Erase any existing mark at $x$, all $+$ marks at columns $i > x$, and all $-$ marks at columns $i < x$.
  2. Write a new mark at $x$ with sign $\sigma \in \{+, -\}$ (of price $A$ if $+$ and $B$ if $-$).

**Lemma 2.1 (Deterministic Online Heat-Board).**
Fix $n \ge 2$, prices $A, B > 0$, and a write budget $v \ge 1$. Let $m = n - 2$ and
$$P_0(n) := (2m + 3) c_{m+1} - \frac{3}{2}, \qquad c_j := 4^{-j}\binom{2j}{j}.$$
Then $0 \le P_0(n) < \frac{2}{\sqrt{3}}\sqrt{n}$, and there is an explicit **deterministic** online strict-board algorithm such that for **every** adaptive word $x_1, \dots, x_v \in \{1, \dots, n\}$ and **every** prefix $t \in \{1, \dots, v\}$, the surviving total price $S_{\mathrm{total}}(t)$ satisfies:
- For symmetric prices $A = B$:
  $$S_{\mathrm{total}}(t) \;\le\; A \cdot \min\!\left(v,\; 1 + 2\sqrt{2 P_0(n)\, v}\right) \;\le\; A \cdot \left(1 + \frac{4}{3^{1/4}}\, n^{1/4} v^{1/2}\right).$$
- For general prices $A, B > 0$ with $\sqrt{\frac{2 P_0(n)}{AB v}} \le \frac{1}{2\max(A, B)}$:
  $$S_{\mathrm{total}}(t) \;\le\; \max(A, B) + \sqrt{2 P_0(n) A B\, v} \;<\; \max(A, B) + \frac{2}{3^{1/4}}\sqrt{A B}\, n^{1/4} v^{1/2}.$$

**Proof of Lemma 2.1.**
First, verify $P_0(n) < \frac{2}{\sqrt{3}}\sqrt{n}$. From `HEAT_PROOF.md`, $c_j \le \frac{1}{\sqrt{3j + 1}}$ for all $j \ge 1$ by induction on $j$: at $j = 1$, $c_1 = \frac{1}{2} = \frac{1}{\sqrt{4}}$, and
$$(3j + 1)(2j + 2)^2 - (3j + 4)(2j + 1)^2 = j > 0 \implies \frac{c_{j+1}}{c_j} = \frac{2j + 1}{2j + 2} < \sqrt{\frac{3j + 1}{3j + 4}}.$$
Hence for every $n \ge 2$ ($m = n - 2 \ge 0$, $j = m + 1 = n - 1 \ge 1$), since $3(2n - 1)^2 - 4n(3n - 2) = 3 - 4n < 0$:
$$P_0(n) = (2n - 1) c_{n-1} - \frac{3}{2} \le \frac{2n - 1}{\sqrt{3n - 2}} - \frac{3}{2} < \frac{2}{\sqrt{3}}\sqrt{n}.$$

Now construct the deterministic online board for $n \ge 3$ (for $n = 2$, write $-$ at $x = 1$ and $+$ at $x = 2$, so at most $1$ mark ever survives: $S_{\mathrm{total}}(t) \le \max(A, B)$).
Maintain the `HEAT_PROOF.md` spatial chain on the $m = n - 2$ interior columns $\{2, \dots, n - 1\}$:
- Each interior column $i \in \{2, \dots, n - 1\}$ has barrier $B_i = \mathbf{1}_{(0, t_i)}$ with $t_i \in [0, \infty]$ (initially $t_i = \infty$, i.e. no barrier).
- Define $L_i, R_i$ on $(0, \infty)$ by $L_2 = h$, $L_i = h + K(B_{i-1} L_{i-1})$ ($i = 3, \dots, n - 1$), $R_{n-1} = h$, $R_i = h + K(B_{i+1} R_{i+1})$ ($i = n - 2, \dots, 2$), where $K(s, t) = \frac{1}{2} e^{-|s-t|}$ and $h(t) = \frac{1}{2} e^{-t}$.
- Let $\overline{L}_i(t) := \int_t^\infty L_i(u)\,du$, $\overline{R}_i(t) := \int_t^\infty R_i(u)\,du$, and $P := \frac{m}{2} - \sum_{i=2}^{n-1} \int_0^\infty h B_i L_i$. Initially $P = P_0(n)$.

Fix $\eta := \sqrt{\frac{2 P_0(n)}{A B v}}$. If $\eta > \frac{1}{2\max(A, B)}$ (which for $A = B$ means $v < 8 P_0(n)$), simply use the trivial bound $S_{\mathrm{total}}(t) \le A v < A \cdot 2\sqrt{2 P_0(n) v}$ (write any sign). Otherwise $\eta \le \frac{1}{2\max(A, B)}$, so $\eta A \le \frac{1}{2}$ and $\eta B \le \frac{1}{2}$.

On each request $x \in \{1, \dots, n\}$:
1. **Erasure.** Remove the marks (and reset $t_i \leftarrow \infty$) at $x$, at all $+$ columns $i > x$, and at all $-$ columns $i < x$. By `HEAT_PROOF.md` (monotonicity of $C$ in $B_i$), removing barriers can only decrease $P$: $\Delta P_{\mathrm{erase}} \le 0$.
2. **Boundary cells.** If $x = 1$, write $-$ (no barrier inserted). If $x = n$, write $+$ (no barrier inserted). A $-$ mark at $1$ is erased by every subsequent letter $x' \ge 1$; a $+$ mark at $n$ is erased by every subsequent letter $x' \le n$. Hence at every prefix, at most one boundary mark survives, contributing at most $\max(A, B)$ to $S_{\mathrm{total}}(t)$.
3. **Interior cell ($x \in \{2, \dots, n-1\}$).** After step 1, column $x$ is free ($t_x = \infty$), all surviving interior $+$ marks lie strictly to the left of $x$, and all surviving interior $-$ marks lie strictly to the right of $x$. Because $L_x \ge h$ and $R_x \ge h$, we have $\overline{L}_x(0) \ge \frac{1}{2} \ge \eta A$ and $\overline{R}_x(0) \ge \frac{1}{2} \ge \eta B$. Since $\overline{L}_x, \overline{R}_x$ are continuous, strictly decreasing on $[0, \infty)$, and vanish at $\infty$, there exist unique thresholds $t_+, t_- \in [0, \infty)$ such that
   $$\overline{L}_x(t_+) = \eta A, \qquad \overline{R}_x(t_-) = \eta B.$$
   - If $t_+ \ge t_-$, insert barrier $t_x = t_+$ and write $+$. Since $t_+ \ge t_-$, monotonicity gives $\overline{R}_x(t_+) \le \overline{R}_x(t_-) = \eta B$.
   - If $t_- > t_+$, insert barrier $t_x = t_-$ and write $-$. Since $t_- > t_+$, monotonicity gives $\overline{L}_x(t_-) \le \overline{L}_x(t_+) = \eta A$.

   In **both** cases, by `HEAT_PROOF.md` eq. (1) ($\int_t^\infty L_x R_x \le \frac{1}{2}\overline{L}_x(t)\overline{R}_x(t)$), the potential increase upon inserting $t_x$ is
   $$\Delta P_{\mathrm{insert}} = \int_{t_x}^\infty L_x R_x \;\le\; \frac{1}{2} \overline{L}_x(t_x) \overline{R}_x(t_x) \;\le\; \frac{1}{2} (\eta A)(\eta B) \;=\; \frac{1}{2} \eta^2 A B.$$

**Cut-inequality accounting at every prefix $t \le v$.**
At every prefix $t \in \{1, \dots, v\}$, all surviving interior $+$ marks lie strictly to the left of all surviving interior $-$ marks. Moreover, while a $+$ mark at $i$ survives, no subsequent request $\le i$ occurs, so no barrier to the left of $i$ is ever added or removed; thus its left incoming tail $\overline{L}_i(t_i)$ remains **frozen** at its insertion value $\eta A$. Symmetrically, every surviving interior $-$ mark at $i$ has its right incoming tail $\overline{R}_i(t_i)$ frozen at $\eta B$. By `HEAT_PROOF.md`'s cut inequality ("Payment at a cut"), the sum of bills of all surviving interior marks is at most the current potential $P(t)$:
$$\eta \, S_{\mathrm{int}}(t) \;=\; \sum_{\text{surviving int. } +} \eta A \;+\; \sum_{\text{surviving int. } -} \eta B \;\le\; P(t) \;\le\; P_0(n) + \frac{1}{2} \eta^2 A B \cdot t \;\le\; P_0(n) + \frac{1}{2} \eta^2 A B \cdot v.$$
Dividing by $\eta = \sqrt{\frac{2 P_0(n)}{AB v}}$ gives $S_{\mathrm{int}}(t) \le \sqrt{2 P_0(n) A B v}$. Adding the boundary mark $\le \max(A, B)$ completes the proof. $\square$

---

### Step 2.2: Unknown-Length Adaptive Heat-Board via Doubling Phases

In the Row Lemma, each ordinal board $j$ receives an a priori unknown number of writes $v_j \ge 0$. Partition board $j$ into independent doubling phases $r = 0, 1, 2, \dots$: writes with serial index in $[2^r, 2^{r+1} - 1]$ are processed by a fresh instance of Lemma 2.1 with budget $v^{(r)} = 2^r$ and symmetric price $A$.

**Corollary 2.2 (Adaptive-Length Online Heat-Board).**
For symmetric price $A > 0$, any $n \ge 2$, and any adaptive word of arbitrary length $v \ge 1$, the doubling-phase online heat-board guarantees at every prefix $t \le v$ (with $R = \lfloor \log_2 t \rfloor$):
$$S_{\mathrm{total}}(t) \;\le\; \sum_{r=0}^{R} S_{\mathrm{sub}}^{(r)} \;\le\; A \sum_{r=0}^{R} \left(1 + \frac{4}{3^{1/4}}\, n^{1/4} 2^{r/2}\right) \;\le\; A \left((1 + \log_2 t) + c_{\mathrm{hb}}\, n^{1/4} t^{1/2}\right),$$
where $c_{\mathrm{hb}} := \frac{4\sqrt{2}}{3^{1/4}(\sqrt{2}-1)} < 10.4$.
*(Proof: Any mark from phase $r$ surviving in the full board to time $t$ also survives to the end of phase $r$, since later phases only add erasures. Summing the geometric series $\sum_{r=0}^R 2^{r/2} = \frac{2^{(R+1)/2} - 1}{\sqrt{2}-1} \le \frac{\sqrt{2}}{\sqrt{2}-1} t^{1/2}$ yields the bound. $\square$)*

---

### Step 2.3: Paid-Support Dyadic Tree Row Lemma at $(g, \rho) = (\frac{1}{2}, \frac{1}{4})$

Fix an epoch of capacity $m \ge 1$ with adversarial rational requests $x_1, \dots, x_m \in [0, 1]$. Set the exact rational exponents:
$$g = \frac{1}{2}, \qquad \rho = \frac{1}{4}, \qquad \lambda = \frac{3 - \rho - g}{5 - 2\rho - 2g} = \frac{9}{14}, \qquad d = 2\lambda - 1 = \frac{2}{7}, \qquad c = 1 - d = \frac{5}{7}.$$
Note that $0 < d = \frac{4}{14} < 1 - \lambda = \frac{5}{14}$. Define dyadic resolutions and split capacity:
$$n_0 := 2^{\lfloor d \log_2 m \rfloor}, \qquad N := 2^{\lceil (1 - \lambda) \log_2 m \rceil}, \qquad C := \lceil m^c \rceil.$$
Subdivide $[0, 1]$ by dyadic intervals $[i/n, (i+1)/n)$ (closed at $1$ for $i = n - 1$) across resolutions $n \in \{n_0, 2n_0, \dots, N\}$.
- Each internal node $(n, i)$ ($n < N$) maintains two signed accounts $(n, i, +)$ and $(n, i, -)$ with fixed prices $p_+ = \max(0, (i - 1/2)/n)$ and $p_- = \min(1, (i + 3/2)/n)$, so any $x$ in cell $i$ satisfies $0 \le \sigma(x - p_\sigma) \le 2/n$.
- Each leaf node $(N, i)$ maintains one unsigned midpoint account $p = (i + 1/2)/N$, so $|x - p| \le 1/(2N)$.
- Maintain the virtual balance $Z_a = \sum (x - p_a)$ of each account $a$.

**Deterministic Row Policy:**
1. **Correction priority.** On request $x$, check all previously used internal signed accounts $a = (n, i, \sigma)$ across all depths. If any satisfies $\sigma Z_a > 1$ and $\sigma(x - p_a) < 0$, update exactly one such account (by fixed deterministic priority) with $x - p_a$ and stop (advancing no board or placement counter).
2. **Paid-split placement.** Otherwise, start at the root cell of resolution $n_0$ containing $x$ and descend through any internal node that has already received $C$ direct placements.
   - If descent reaches a leaf $(N, i)$, place $x$ at the unsigned midpoint account.
   - If descent stops at an internal node $(n, i)$ with $< C$ direct placements, let $k \in \{1, \dots, C\}$ be the ordinal of this direct placement at $(n, i)$, and let $r = i \bmod 4 \in \{0, 1, 2, 3\}$. Send cell $\lfloor i/4 \rfloor$ to the adaptive-length online heat-board (Corollary 2.2) indexed by $(n, r, k)$ (with alphabet size $\lceil n/4 \rceil \le n$ and price $A = 2/n$), receive sign $\sigma \in \{+, -\}$, and place $x$ in account $(n, i, \sigma)$.

**Lemma 2.3 (Row Lemma).**
At every prefix $t \le m$, the deterministic row policy satisfies:
1. **Support:** The total number of ever-used accounts (internal + leaf) is $D_{\mathrm{row}} \le 2 n_0 + 4 t / C = O(m^{2/7})$.
2. **Virtual bias:** The sum of absolute virtual balances over all accounts satisfies
   $$\sum_a |Z_a| \;=\; O\!\left(m^{9/14}\right)$$
   with **zero** logarithmic factors.

**Proof of Lemma 2.3.**
1. *Support.* Every parent whose child is ever visited has received $C$ direct placements, disjoint from the $C$ direct placements of every other split parent (including descendants). Hence at most $t/C$ parents ever split, creating at most $2t/C$ non-root nodes and at most $n_0 + 2t/C$ total nodes, i.e., at most $2n_0 + 4t/C = O(m^{2/7})$ accounts.
2. *Virtual bias.*
   - **Unsigned leaves:** Each leaf placement contributes at most $1/(2N)$, summing to $\le m / (2N) \le \frac{1}{2} m^{9/14}$.
   - **Internal signed accounts:** A correction only triggers when $\sigma Z_a > 1$ and changes $\sigma Z_a$ by at most $1$ toward zero, so $\sigma Z_a \ge 0$ always. If an account ends with $\sigma Z_a > 1$, consider its final uninterrupted stretch with $\sigma Z_a > 1$. Just before the placement that entered this stretch, $\sigma Z_a \le 1$. Corrections during the stretch only decrease $\sigma Z_a$. Every placement in this stretch (including the entry placement) is a **strict survivor** on its own $(n, r, k)$ board: a later placement at the same cell on the same board is impossible because each node uses ordinal $k$ at most once; and a later adverse different cell on the same residue-$4$ board is at least $4$ cells away in the adverse direction, so its $x$ would satisfy $\sigma(x - p_a) < 0$ while $\sigma Z_a > 1$, which would have been preempted by Step 1 (correction priority).
   - Thus the total internal virtual bias is at most $1$ per used account ($O(m^{2/7})$) plus the sum of surviving board prices over all resolutions $n \in \{n_0, 2n_0, \dots, N\}$ and all $4C$ boards $(n, r, k)$.
   - At resolution $n$, let $v_j$ ($j = 1, \dots, 4C$) be the write counts of the $4C$ boards, so $\sum_{j=1}^{4C} v_j \le m$. By Corollary 2.2 and Cauchy–Schwarz ($\sum_{j=1}^{4C} v_j^{1/2} \le (4C)^{1/2} m^{1/2}$):
     $$\sum_{j=1}^{4C} S_j \;\le\; \frac{2}{n} \left(4C (1 + \log_2 m) + c_{\mathrm{hb}}\, n^{1/4} (4C)^{1/2} m^{1/2}\right).$$
   - Summing over dyadic $n = n_0, 2n_0, \dots, N$ gives convergent geometric series in $n^{-1}$ and $n^{-3/4}$, dominated by $n = n_0 \asymp m^{2/7}$:
     - Additive-log term: $O\!\left(\frac{C \log(2m)}{n_0}\right) = O(m^{5/7 - 2/7} \log(2m)) = O(m^{3/7} \log(2m)) = O(m^{9/14})$ since $\frac{3}{7} = \frac{6}{14} < \frac{9}{14}$.
     - Leading survivor term: $O\!\left(n_0^{-3/4} C^{1/2} m^{1/2}\right) = O\!\left(m^{-(2/7)(3/4) + (5/7)(1/2) + 1/2}\right) = O\!\left(m^{-3/14 + 5/14 + 7/14}\right) = O(m^{9/14})$.
   Combining all four terms yields $\sum_a |Z_a| = O(m^{9/14})$. $\square$

---

### Step 2.4: One-Round Preview LP, Exponential-Weights Monitoring, and $K$-Class Simplex Lift

We lift Lemma 2.3 to $\Delta_{K-1}$:
1. **Row decomposition.** Fix a dyadic mesh $\Delta \in (0, 1]$ (chosen below). For any candidate probability vector $q = (q_1, \dots, q_K) \in \Delta_{K-1}$, floor $q_2, \dots, q_{K-1}$ to multiples of $\Delta$ to obtain row index $z = (z_2, \dots, z_{K-1}) \in (\Delta \mathbb{Z}_{\ge 0})^{K-2}$ with $\sum_{j=2}^{K-1} z_j \le 1$. The number of possible rows is $B \le (\Delta^{-1} + 1)^{K-2} = O_K(\Delta^{-(K-2)})$.
   Let $u := 1 - \sum_{j=2}^{K-1} z_j \ge q_1$. If $u > 0$, pass $x = q_1 / u \in [0, 1]$ to row $z$'s current epoch of the deterministic row policy (Lemma 2.3), which outputs scalar price $p \in [0, 1]$ and account identity $a$; emit the simplex forecast
   $$p(q) := \bigl(u p,\; z_2,\; \dots,\; z_{K-1},\; u(1 - p)\bigr) \in \Delta_{K-1}.$$
   If $u = 0$, emit $p(q) = q$ in a dedicated singleton account for row $z$.
   Inside each row $z$, run independent doubling epochs of capacities $m = 1, 2, 4, \dots$ (counting both placements and corrections as visits). For a row with $t_z$ total visits, $\sum_{r : 2^r \le 2 t_z} (2^r)^\theta = O_\theta(t_z^\theta)$ for every $\theta > 0$.
   In analysis, keep distinct `(row, epoch, account)` ledgers separate; merging any identical physical prices $p \in \Delta_{K-1}$ can only decrease the vector-$\ell_1$ calibration error by the triangle inequality.

2. **One-round preview LP and exponential-weights monitoring.**
   Declare in advance all `(row, epoch, account, coordinate i in [K], rate eta)` masks, where $\eta$ ranges over dyadic rates $\pm 2^{-s} \in [-1/2, 1/2]$ down to $O(1/T)$. There are $\mathrm{poly}_K(T)$ declared masks, each initialized with weight $1$.
   At round $t$, for every candidate $q$ on the $M$-denominator simplex lattice ($M$ dyadic in $[8KT^3, 16KT^3)$), deterministically preview the active masks $m_t(q) \in \{0, 1\}$ without mutating row state. Upon committing $q$ and observing $Y_t$, each weight multiplies by $1 + \eta m_t(q)(Y_{t,i} - q_i)$, so the net change in total weight $U$ is $a(q) \cdot (Y_t - q)$ with $\|a(q)\|_\infty \le U/2$.
   For every distribution $e \in \Delta_{K-1}$, rounding gives a lattice point $q$ with $\|e - q\|_1 \le 2K/M$, yielding expected drift $\le KU/M$. By finite-matrix von Neumann minimax, there exists a private distribution over lattice candidates $q$ guaranteeing expected drift $\le KU/M$ for **every** pure outcome $Y_t \in \{e_1, \dots, e_K\}$. Drawing $q_t$ privately from this mixture and committing $p_t = p(q_t)$ gives $\mathbb{E}[U_T] \le U_0 (1 + K/M)^T \le 2 U_0$.
   By Markov's inequality, outside an exceptional event of probability $\le T^{-2}$ (which contributes $\le 2T \cdot T^{-2} = 2/T$ to expected error), $\log U_T = O_K(\log(2T))$. Since $\log(1 + y) \ge y - y^2$ for $|y| \le 1/2$, optimizing over dyadic rates $\eta$ yields simultaneously for **every** used account $a$ (with $v_a$ visits) and **every** coordinate $i \in [K]$:
   $$\left|\sum_{t \in a} (Y_{t, i} - q_{t, i})\right| \;\le\; O_K\!\left(\sqrt{v_a \log(2T)}\right).$$

3. **Combining virtual bias and actual-minus-virtual noise.**
   On the high-probability monitoring event:
   - **Virtual bias:** For each account $a$ in row $z$, coordinate $1$ has virtual bias $u Z_a$ ($0 \le u \le 1$), coordinates $2, \dots, K - 1$ satisfy $|q_{t,j} - z_j| \le \Delta$ on every round (total $\le (K - 2) T \Delta$), and coordinate $K$ is minus the sum of coordinates $1, \dots, K - 1$ (at most doubling the $\ell_1$ sum). Summing Lemma 2.3 over all $B$ rows by concavity of $t_z \mapsto t_z^{9/14}$ gives total virtual $\ell_1$ bias
     $$O_K\!\left(T \Delta + B^{5/14} T^{9/14}\right).$$
   - **Actual-minus-virtual noise:** By Lemma 2.3 and concavity of $t_z \mapsto t_z^{2/7}$, the total number of used accounts across all rows and epochs is
     $$D \;=\; O_K\!\left(\sum_{z=1}^B t_z^{2/7}\right) \;=\; O_K\!\left(B^{5/7} T^{2/7}\right).$$
     Summing the monitoring bound over all $D$ accounts and $K$ coordinates via Cauchy–Schwarz ($\sum_{a=1}^D \sqrt{v_a} \le \sqrt{D T}$) yields
     $$O_K\!\left(\sqrt{D T \log(2T)}\right) \;=\; O_K\!\left(B^{5/14} T^{9/14} \sqrt{\log(2T)}\right).$$
   - **Optimal mesh balance.** Substituting $B = O_K(\Delta^{-(K-2)})$ gives total expected calibration error
     $$O_K\!\left(T \Delta + \Delta^{-\frac{5(K-2)}{14}} T^{\frac{9}{14}} \sqrt{\log(2T)}\right).$$
     Choose dyadic $\Delta \asymp T^{-\frac{5}{5K + 4}} (\log(2T))^{\frac{7}{5K + 4}}$ (capped at $1$). Check the balance:
     $$\Delta^{1 + \frac{5(K-2)}{14}} = \Delta^{\frac{5K + 4}{14}} \asymp T^{-\frac{5}{14}} \sqrt{\log(2T)},$$
     so both terms equal
     $$O_K\!\left(T^{1 - \frac{5}{5K + 4}} (\log(2T))^{\frac{7}{5K + 4}}\right) \;=\; O_K\!\left(T^{\frac{5K - 1}{5K + 4}} (\log(2T))^{\frac{7}{5K + 4}}\right).$$
This completes the proof of Theorem 1. $\square$

---

## 3. Theorem 2: Unique Global Optimality of $q = 1$ over the Gaussian Pressure Curve $q \ge 1$

For any $q \ge 1$, `GAUSSIAN_PROOF.md` proves $M_q(n) \le n^{H_q}$ with $H_q = \frac{1}{2} - \frac{\arcsin(1 - 1/q)}{\pi}$. Applying Hölder's inequality with exponents $2q$ and $\frac{2q}{2q - 1}$ to the strict-board payoff $\sum_v r_v \sqrt{a_v b_v}$ gives strict-board exponents
$$g(q) = 1 - \frac{1}{2q}, \qquad \rho(q) = \frac{H_q}{2q},$$
which in the paid-support Row Lemma and $K$-class simplex lift yield $u_K(q) = 1 - \frac{1}{K + b(q)}$ where
$$b(q) = \frac{1}{2 - \rho(q) - g(q)} = \frac{2q}{2q + 1 - H_q} = \frac{1}{1 + \phi(q)}, \qquad \phi(q) := \frac{1 - H_q}{2q}.$$

**Theorem 2 (Exact Monotonicity on $[1, \infty)$).**
The function $q \mapsto b(q)$ is **strictly increasing** on $[1, \infty)$. Consequently, $q = 1$ is the **unique global minimizer** of $u_K(q)$ over the entire Gaussian pressure curve $q \ge 1$, attaining $b(1) = \frac{4}{5}$ and $u_K(1) = \frac{5K - 1}{5K + 4}$.

**Proof.**
Write $u = 1/q \in (0, 1]$, so $1 - H_q = \frac{1}{2} + \frac{1}{\pi}\arcsin(1 - u)$ and $\phi(q) = \frac{u}{2}\left(\frac{1}{2} + \frac{1}{\pi}\arcsin(1 - u)\right)$. Differentiating in $q$ (with $\frac{du}{dq} = -u^2$):
$$\phi'(q) = \frac{u^2}{2}\,\psi(u), \qquad \psi(u) := \frac{1}{\pi}\sqrt{\frac{u}{2 - u}} - \frac{1}{2} - \frac{1}{\pi}\arcsin(1 - u).$$
For every $u \in (0, 1)$,
$$\psi'(u) = \frac{1}{\pi}\cdot\frac{1}{\sqrt{u}(2 - u)^{3/2}} + \frac{1}{\pi}\cdot\frac{1}{\sqrt{u(2 - u)}} = \frac{3 - u}{\pi \sqrt{u}(2 - u)^{3/2}} > 0.$$
Hence $\psi$ is strictly increasing on $(0, 1]$, so for every $u \in (0, 1]$,
$$\psi(u) \le \psi(1) = \frac{1}{\pi} - \frac{1}{2} < 0.$$
Therefore $\phi'(q) < 0$ for all $q \ge 1$, so $b(q) = \frac{1}{1 + \phi(q)}$ is strictly increasing on $[1, \infty)$. $\square$

---

## 4. Theorem 3: Exact Structural Obstructions to Going Beyond $u_3 = \frac{14}{19}$ via 1D-Curve or Naive 2D Cone Reuse

Why does neither extending `GAUSSIAN_PROOF.md` below $q = 1$ nor directly lifting 1D sign reuse to 2D quadrants/cones yield a further drop below $14/19$? We record three exact obstructions.

**Proposition 3.1 (Sub-Bilinear Barrier for $q < 1$).**
1. In `GAUSSIAN_PROOF.md` §2, achieving $Q = \frac{p}{2p - 1} < 1$ requires an insertion bound $J(t) \le C_0 (A(t) B(t))^p$ with $p > 1$. This is **impossible** even for independent half-fields: when $E_L(y)$ and $E_R(y)$ are independent with constant probability $f_0, h_0 \in (0, 1]$ on $[t, t + 1]$ and $0$ beyond, $A(t) = f_0$, $B(t) = h_0$, and $J(t) = f_0 h_0 = A(t) B(t)$, so $J(t) / (A(t)B(t))^p = (f_0 h_0)^{1-p} \to \infty$ as $f_0, h_0 \to 0$.
2. Tightness at $q = 1$ and $q = 1/2$: By `VALLEY_PROOF.md`, the slide walk on $n = 2H + 1$ attains $M_1(n) = \Theta(\sqrt{n})$ (certifying $H_1^* = 1/2$ is tight) and satisfies $M_{1/2}(n) \le n$ with tightness $M_{1/2}(n) = \Theta(n)$ (certifying $H_{1/2}^* = 1$ is tight). Linear log-convexity interpolation between $(1/2, 1)$ and $(1, 1/2)$ gives $H_q \le \frac{3}{2} - q$, for which $b(q) = \frac{2q}{3q - 1/2}$ is strictly decreasing on $[1/2, 1]$ and minimized at $q = 1$ ($b(1) = 4/5$).

**Proposition 3.2 (2D Order & Quadrant-Reuse Imbalance Obstruction).**
1. *Order obstruction ($d = 2$):* In $[n]^2$, $(0, 1)$ and $(1, 0)$ are incomparable under the coordinatewise partial order, so no 1D cut separates surviving $+$ and $-$ barriers in $d \ge 2$.
2. *Dominated-quadrant reuse imbalance witness:* Consider a 2D $(+,+)$ bucket at $p = (p_1, p_2)$ of cell width $h \in (0, 1/4]$ (where placements have drift $q - p \in [h, 2h]^2$ and dominated-quadrant $Q_{--}$ reuses have $q' - p \in [-1, -h]^2$). Suppose $m = \lceil 2/h^2 \rceil$ placements at $q = p + (h, h)$ bring the virtual balance to $Z^{(0)} = (mh, mh)$ with $mh \ge 2/h$. Now apply $r = mh - 1$ reuses at the valid $Q_{--}$ point $q' = p + (-1, -h)$. After $r$ reuses:
   $$Z_1^{(r)} = mh - r = 1, \qquad Z_2^{(r)} = mh - r h = mh(1 - h) + h \ge \frac{2(1 - h)}{h} + h.$$
   At this state, $Z_1^{(r)} = 1$ is no longer $> 1$, so any further $Q_{--}$ reuse at $q'$ drives $Z_1$ negative (and repeating drives $Z_1 \to -\infty$), yet $Z_2^{(r)} = \Theta(1/h)$ remains uncancelled. Thus $Q_{--}$ arrivals cannot preempt final-stretch placements of a $(+,+)$ bucket while maintaining nonnegative coordinatewise balances.
3. *Euclidean half-space reuse rotation stall witness:* If instead reuse is governed by $\Phi(Z) = \sqrt{\|Z\|_2^2 + R^2}$ with half-space eligibility $\langle Z, q' - p \rangle \le -h \|Z\|_2$, start from $Z^{(0)} = (0, M)$ ($M > R$) and repeat $q' = p + (-1, -h) \in Q_{--}$. After $k$ reuses, $Z^{(k)} = (-k, M - kh)$, so
   $$\langle Z^{(k)}, q' - p \rangle = k(1 + h^2) - h M.$$
   This reaches $0$ (halting further reuse at $q'$) at $k_* = \frac{h M}{1 + h^2}$, where
   $$\frac{\|Z^{(k_*)}\|_2^2}{\|Z^{(0)}\|_2^2} = \frac{h^2 + 1}{(1 + h^2)^2} = \frac{1}{1 + h^2} = 1 - \frac{h^2}{1 + h^2}.$$
   Hence a single $Q_{--}$ direction rotates $Z$ orthogonal to $q' - p$ while reducing $\|Z\|_2$ by only a factor $(1 + h^2)^{-1/2} \approx 1 - h^2/2$, failing to discharge the balance.

**Conclusion of Obstructions.** Beating $u_3 = 14/19$ requires either (a) a genuine multidimensional potential that controls *angular* balance drift across all directions on $S^{K-2}$ simultaneously, or (b) a sharper $q \in (1/2, 1)$ 1D pressure bound $H_q^* < \frac{3}{2} - q$ strong enough to make $\frac{1 - H_q^*}{2q} > \frac{1}{4}$ (i.e., $H_q^* < 1 - \frac{q}{2}$).
