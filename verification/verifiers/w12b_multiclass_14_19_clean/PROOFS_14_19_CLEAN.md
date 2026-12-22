# Heat-board calibration on the simplex

A scalar correction can reduce a signed balance without changing its sign. Two simultaneous coordinates need not behave this way: a legal correction can exhaust the first coordinate while the second still carries a balance of order the inverse cell width. We use scalar correction only within a simplex row. The key improvement is the price of each row's surviving signs, not a change of calibration metric.

## 1. Game and results

Fix a known integer horizon $T\ge1$ and $K\ge3$. On round $t$ the forecaster announces one private-randomized $p_t$ in the closed probability simplex $\Delta_{K-1}$. Simultaneously an opponent chooses $Y_t$ from the $K$ unit vectors. Both know the algorithm and the public past. The opponent may adapt to the past and use private randomness, but cannot see the current forecaster draw before committing. With no smoothing, rounding of the scored forecasts, or fractional scoring, let
\[
 C_T=\sum_p\Big\|\sum_{t:p_t=p}(Y_t-p)\Big\|_1,\qquad
 V_K(T)=\inf_{\mathcal F}\sup_{\mathcal A}\mathbb E C_T.
\]
Only forecasts actually emitted contribute. For $K=2$ each bucket's vector is $(z,-z)$, so its norm is $2|z|$. Half of the vector cost, not the unnormalized vector cost, agrees with the binary scalar convention of the frozen manuscript.

**Theorem 1.** For each fixed integer $K\ge3$ there is a constant $C_K$ independent of $T$ such that
\[
 V_K(T)\le C_K T^{(5K-1)/(5K+4)}(\log(2T))^{7/(5K+4)}.
\]
In particular the three-class power is $14/19$, with log power $7/19$.

**Theorem 2.** On the Gaussian pressure curve $q\ge1$, the transfer parameter $b(q)$ and exponent $1-1/(K+b(q))$ are strictly increasing. The heat endpoint $q=1$ is the unique optimum on this curve. Its exponent is also strictly smaller than the distinct fixed-point comparison $(3K-1+s_G)/(3K+2+s_G)$ for every $K\ge3$, where $\cos(\pi s_G)=s_G/(2+s_G)$ and $0<s_G<1/2$. Neither assertion is a minimax lower bound.

We prove the heat-board primitive, the paid row construction, and its simultaneous-outcome lift in §§2–4. Section 5 separates the two comparisons; §6 identifies what fails in two proposed extensions. Throughout, logarithms without a base are natural.

## 2. A priced strict board at every prefix

A request names a rank in $[n]=\{1,\ldots,n\}$. Erase the mark at the rank, pluses strictly to its right and minuses strictly to its left. Write one sign there. A plus costs $A>0$ and a minus $B>0$. A mark survives exactly when the entire suffix of requests is strictly on its indicated side, including the empty suffix. We bound the sum of surviving prices.

**Heat accounting.** On the $m=n-2$ interior ranks, ordered from left to right, set $h(y)=e^{-y}/2$, $K(s,y)=e^{-|s-y|}/2$ on positive heights (the letter $K$ in this paragraph denotes an integral kernel). A threshold $t_i\in[0,\infty]$ passes heights via $B_i=1_{(0,t_i)}$, initially $1$. Use left and right incoming densities
\[
 L_i=h+K(B_{i-1}L_{i-1}),\qquad R_i=h+K(B_{i+1}R_{i+1})
\]
with missing neighbor terms zero. Both are integrable, at least $h$, and at most 1 by $K1=1-h$. Write $\overline f(t)=\int_t^\infty f$. Since $K(s,t+w)\ge e^{-w}K(s,t)$ for $w\ge0$, and the same holds for $h$, both fields satisfy $f\le\overline f$. Put
\[
 P=m/2-C,\qquad C=\sum_i\int h B_i L_i .
\]
Expanding the recurrence, $C$ counts completed paths with endpoint factors $h$, one factor $K$ per edge and a pass factor at every visited column, including both endpoints. Removing barriers raises $C$. At a free column, splitting a completed path at its unique height there shows that inserting threshold $t$ increases $P$ by
\[
 \int_t^\infty L_iR_i\le-\tfrac12\int_t^\infty(\overline L_i\overline R_i)'=
 \tfrac12\overline L_i(t)\overline R_i(t).
\]
Here $2LR\le L\overline R+\overline L R$.

A plus bills its left incoming tail at its threshold; a minus bills its right tail. If all pluses precede all minuses, choose a separating cut between columns $k,k+1$. Write $U=B_kL_k$, $W=B_{k+1}R_{k+1}$, taking zero on an empty side. On the left, injection equals the sum of completions wholly there, plus bills, and spill $\int KU$: at each step the mass passed by the barrier splits into absorption $h$ and transport $K$, whose total is 1. The reversed identity on the right uses symmetry. Cross-cut completions have mass $\langle W,KU\rangle$. Thus $P$ minus all bills is $\int KU+\int KW-\langle W,KU\rangle\ge0$ since $0\le W\le1$. This also covers end cuts.

With no barriers, the spill gives $P_0=\int L_{m+1}-1/2$ with a fictitious next column. For $0<z<1$, $G=\sum_{j\ge1}z^{j-1}L_j$ solves $G=h/(1-z)+zKG$, uniquely among bounded functions by contraction. Put $a=\sqrt{1-z}$. Integrating the kernel on the two sides of its kink gives $K(e^{-a\cdot})(t)=e^{-at}/(1-a^2)-e^{-t}/[2(1-a)]$. Substitution yields $G(t)=(1-a)e^{-at}/[z(1-z)]$. Termwise nonnegative integration gives $\sum_{j\ge1}z^j\int L_j=(1-z)^{-3/2}-(1-z)^{-1}$. Comparing coefficients gives
\[
 P_0(n)=(2n-1)c_{n-1}-3/2,\qquad c_j=4^{-j}\binom{2j}{j}.
\]
This is zero for $n=2$, positive for $n>2$ (the unobstructed spill has positive mass). From $c_1=1/2$, $c_{j+1}/c_j=(2j+1)/(2j+2)$ and $(3j+1)(2j+2)^2-(3j+4)(2j+1)^2=j$, we get $c_j\le(3j+1)^{-1/2}$. Since $3(2n-1)^2-4n(3n-2)=3-4n<0$, $P_0(n)<2\sqrt{n/3}$.

**The sign rule.** For a known budget $v\ge1$, write minus at rank 1 and plus at rank $n$. Either boundary mark dies upon the next write; these writes still erase interior marks. For $n=2$ this finishes the algorithm with at most one mark: $\eta=0$ and no division by it is used. For $n>2$ set $\eta=\sqrt{2P_0/(ABv)}$. When $\eta\le1/(2\max(A,B))$, erase first, removing all barriers of erased marks. At an interior request $i$ solve $\overline L_i(t_+)=\eta A$, $\overline R_i(t_-)=\eta B$. The tails are continuous, strictly decreasing from at least $1/2$ to zero; a threshold at zero is allowed. Take the larger threshold and its sign, breaking ties in favor of plus. Both tails there are at most their targets and the selected tail equals its target. Insertion therefore costs at most $\eta^2 AB/2$.

The erasure rule preserves separation. At birth of a plus all marks to its left are plus. While it survives, subsequent requests are strictly to its right; no left mark can then be erased or added. Its incoming left bill is frozen. A minus has the reflected property. At each prefix $t\le v$ the cut inequality gives $\eta S_{\rm int}\le P_0+t\eta^2AB/2$, so total price is at most $\max(A,B)+\sqrt{2P_0 ABv}$. This asymmetric estimate is asserted only in its indicated regime (and the boundary-only case). For $A=B$, every policy also costs at most $Av$. Outside the threshold regime $v<8P_0$; arbitrary signs suffice and $Av<2A\sqrt{2P_0v}$. Combining, the symmetric bound is
\[
 A\min\{v,\ 1+2\sqrt{2P_0v}\}\le A(1+4\,3^{-1/4}n^{1/4}\sqrt v).
\]
This off-regime argument does not assign cost $A$ to an arbitrary asymmetric sign.

For unknown length, sign writes $2^r,\ldots,2^{r+1}-1$ using a fresh instance of budget $2^r$. The true erasure rule still applies across phases. A global survivor from a past phase survived the end of that phase. Summing the bounds over nonempty phases gives, at each $v\ge1$,
\[
 S(v)\le A[1+\log_2 v+C n^{1/4}\sqrt v].
\]
At $v=0$ there is no cost. On the singleton alphabet always write plus: each new request erases its predecessor, so $S(v)\le A$. No heat chain is needed there.

## 3. Paying for support within one row

An epoch of capacity $m$ receives scalar requests $x\in[0,1]$. A virtual account at price $p$ accumulates $Z=\sum(x-p)$ over its updates. We need few accounts as well as small total bias. Set
\[
 (g,\rho)=(1/2,1/4),\quad \lambda=(3-\rho-g)/(5-2\rho-2g)=9/14,
 \quad d=2\lambda-1=2/7,\quad c=1-d=5/7 .
\]
Let $n_0=2^{\lfloor d\log_2m\rfloor}$, $N=2^{\lceil(1-\lambda)\log_2m\rceil}$, $C=\lceil m^c\rceil$. Use dyadic resolutions $n_0,2n_0,\ldots,N$. Index cells from zero; intervals are left-closed, right-open except for the last which contains 1. At cell $i$ of internal resolution $n$ use prices $p_+=\max(0,(i-1/2)/n)$ and $p_-=\min(1,(i+3/2)/n)$. A placement in that cell has $0\le\sigma(x-p_\sigma)\le2/n$ with $\sigma=\pm1$. At leaves use the midpoint.

1. If any used signed account has $\sigma Z>1$ and $\sigma(x-p_\sigma)<0$, choose one by fixed priority and update it. Stop: this is a correction, with **no** placement count or board write.
2. Otherwise descend along $x$ past nodes with $C$ prior direct placements. At a leaf update its midpoint account. At any other stopping node place directly. If this is its $k$th direct placement, send **one-based rank** $1+\lfloor i/4\rfloor$ to the board indexed by $(n,i\bmod4,k)$. Its alphabet has $\lceil n/4\rceil$ ranks (unused high ranks are harmless); use the singleton rule when this equals 1. Write its chosen sign, and update the corresponding signed account. Each board prices both signs at $2/n$.

At a prefix of length $t\le m$, each visited nonroot child has a parent with $C$ disjointly counted direct placements. At most $t/C$ such parents create at most $2t/C$ nonroots. Thus at most $2n_0+4t/C=O(m^d)$ accounts have ever been used, even if the root resolution equals the leaf resolution.

A correction changes $\sigma Z>1$ by at most one toward zero. Hence all signed balances remain nonnegative in signed units. For an account ending above 1, consider the last stretch strictly above 1. Its crossing is a placement and its starting balance is at most 1. Charge every placement in this stretch, crossing included, to its own sign on its ordinal board. No later write in the same cell can use that ordinal. An adverse later write for a plus at $i$ would be at $j\le i-4$, with $x\le(i-3)/n<p_+$; this direction requires $i\ge4$ so clipping cannot intervene. For a minus it would be at $j\ge i+4$, with $x\ge(i+4)/n>p_-$, now with $i\le n-5$. Immediately before this later write the old account was already above 1. Some correction must preempt **every** placement, whether or not it selects that very account. Hence every charged mark survives strictly to the prefix. Distinct charged placements are distinct marks. Corrections have negative signed contribution.

Leaves cost at most $m/(2N)$, and balances up to the crossing threshold cost at most one per used account. At each internal resolution write counts $v_j$ over at most $4C$ boards sum to at most $m$; $\sum_j\sqrt{v_j}\le\sqrt{4Cm}$. Adding the phase bounds at that scale costs
\[
 O(C\log(2m)/n+n^{-3/4}\sqrt{Cm}).
\]
Both dyadic sums are bounded by constants times their first terms. The first term is $O(m^{3/7}\log(2m))=O(m^{9/14})$; the second has power $-3d/4+c/2+1/2=9/14$. Since $m/N\le m^{9/14}$, the conclusion at **every** prefix is
\[
 D_{\rm row}=O(m^{2/7}),\qquad \sum_a|Z_a|=O(m^{9/14}).
\]

## 4. One actual forecast per round

Floor coordinates $2,\ldots,K-1$ of a candidate simplex point $q$ to a dyadic mesh $\Delta\le1$, obtaining the row $z$. The number of rows satisfies $B\le(1+1/\Delta)^{K-2}$. Put $w=1-\sum_jz_j=q_1+q_K+\sum_{j=2}^{K-1}(q_j-z_j)$. Thus $w\ge q_1$. If $w>0$, query the row algorithm at $x=q_1/w$; when it returns $p$, emit $(wp,z_2,\ldots,z_{K-1},w(1-p))$. If $w=0$, nonnegativity forces $q_1=q_K=0$ and $q_j=z_j$ throughout; emit $q$ using one singleton ledger. In each nonsingleton row use consecutive epochs of capacities $1,2,4,\ldots$, counting all visits, even corrections. Retain separate ledgers by row, epoch and account, including at repeated physical prices. Merging ledgers can only lower the scored norm.

**A simultaneous preview.** Fix the large dyadic denominator $8KT^3\le M<16KT^3$. Declare in advance all possible ledger labels, coordinates, and signed monitoring rates $\eta=\pm2^{-s}$, $1\le s\le\lceil\log_2(2T)\rceil$. Each monitor starts at weight 1. With the mesh chosen below, $B$ is polynomial in $T$ at fixed $K$. Per row there are $O(\log(2T))$ epochs, each having at most $O(1+T^{5/14})$ potential node labels by the dyadic sum; allow both signs and a singleton label. Consequently the initial total weight $U_0$ is polynomial at fixed $K$.

Freeze the pre-round state, including **all past private** forecast draws, the ledgers and weights, and fix the opponent's independent tape if necessary. For each denominator-$M$ simplex candidate $q$, preview without mutating any state: the deterministically selected ledger defines a mask $m(q)\in\{0,1\}$ for each monitor. Committing this candidate and observing $Y$ multiplies the monitor for coordinate $i$ by $1+\eta m(q)(Y_i-q_i)$. Its weight stays positive. The total change is $a(q)\cdot(Y-q)$, with $\|a(q)\|_\infty\le U/2$ since $|\eta|\le1/2$. For any outcome law with mean $e$, floor its coordinates and distribute the leftover lattice units to obtain a candidate $q$ within $2K/M$ in $\ell_1$. The drift for this single candidate versus $e$ is at most $KU/M$, irrespective of discontinuities of the preview masks. Finite matrix minimax gives **one** candidate distribution with drift at most $KU/M$ against each pure outcome. Draw freshly and privately, commit its single transition and emit exactly its forecast. The opponent cannot condition on that draw. Iteration conditional on the enlarged past gives $\mathbb EU_T\le U_0(1+K/M)^T\le2U_0$.

Except with probability at most $T^{-2}$, $U_T\le2U_0T^2$. Let $L=\log(2U_0T^2)$. For any used ledger with $v$ visits and coordinate sum $S=\sum(Y_i-q_i)$, $\log(1+y)\ge y-y^2$ on $[-1/2,1/2]$ implies $\eta S-\eta^2v\le L$ simultaneously for all signed rates. If $v\le 4L$, $|S|\le v\le2\sqrt{vL}$. Otherwise choose the aligned dyadic magnitude between $\sqrt{L/v}/2$ and $\sqrt{L/v}\le1/2$; the rate list reaches low enough since $L\ge\log2$ and $v\le T$ (the branch requires $T>2$). Thus $|S|\le O(\sqrt{vL})$.

**Summing the ledgers.** For a visited row of $t_z$ rounds, each started epoch has capacity at most $t_z$, so the sum of its capacities to any fixed positive power $\theta$ is $O_\theta(t_z^\theta)$. A singleton row has zero virtual bias and costs one used account. On each ledger coordinate 1 virtual drift is $wZ$; the middle drifts are nonnegative and at most $\Delta$ per coordinate per visit. The last coordinate is the negative sum of the preceding ones and at most doubles their total absolute value. Concavity over rows gives virtual cost $O_K(T\Delta+B^{5/14}T^{9/14})$, and used account count $D=O(B^{5/7}T^{2/7})$. Cauchy–Schwarz gives noise $O_K(\sqrt{DTL})$. The exceptional event costs at most $2T$ pathwise, thus $2/T$ in expectation. Combining,
\[
 V_K(T)=O_K\left(T\Delta+\Delta^{-5(K-2)/14}T^{9/14}\sqrt{\log(2T)}+2/T\right).
\]
Choose $\Delta$ within a dyadic factor of $T^{-5/(5K+4)}(\log(2T))^{7/(5K+4)}$, capped at 1. Capping affects only a bounded range of horizons. Writing $a=5(K-2)/14$, we have $1+a=(5K+4)/14$. Balancing $\Delta^{1+a}$ against $T^{-5/14}\sqrt{\log(2T)}$ gives the common power $(5K-1)/(5K+4)$ and the same log power $7/(5K+4)$ in both terms. This proves Theorem 1. The construction is an existence bound; no polynomial running-time assertion for the game solver is needed.

## 5. Which pressure parameter improves the exponent?

At entry $v$ of a finite random word tree on $n$ ranks let $r_v$ be its reach probability. Conditional on the full entry history, let $a_v,b_v$ be the probabilities that all later ranks are strictly larger, respectively smaller, than the current rank. Both include the empty suffix. Define $M_q(n)=\sup\sum_v r_v(a_vb_v)^q$. The curve being compared is the Gaussian certificate $H_q=1/2-\arcsin(1-1/q)/\pi$ for $M_q(n)\le n^{H_q}$, $q\ge1$ (frozen GAUSSIAN_PROOF, statement and §§1–4). Only its explicit formula is needed for the monotonicity claim; no Gaussian input enters Theorem 1.

Here is the transfer defining that comparison. For words of at most $v$ requests, Hölder gives
\[
 \sum_jr_j\sqrt{a_jb_j}\le(\sum_jr_j)^{1-1/(2q)}M_q(n)^{1/(2q)}
 \le v^{g}n^\rho,\quad g=1-1/(2q),\quad \rho=H_q/(2q).
\]
Indeed, against any fixed distribution of words one can choose the cheaper conditional survival sign with expected cost at most this sum at unit prices. Finite minimax over words of length at most $v$ and deterministic policies gives a mixed policy with that bound for every word, truncations included. For each deterministic input prefix compute the two sign marginals under the policy seed run on that prefix, and choose the majority sign. For every fixed word the cost of each surviving chosen sign is at most twice the mixed policy's expected cost at that arrival, because strict suffix survival for a specified sign depends only on the word. This deterministic rounding therefore costs at most twice the bound on every word, including adaptively produced words. Phases give an unknown-length bound by geometric summation since $g>0$.

Substituting this general board bound in §3 gives the survivor power $g+(\rho-1)d+(1-g)c$. Matching this with $\lambda=(1+d)/2$, with $c=1-d$, yields $\lambda=(3-\rho-g)/(5-2\rho-2g)$. For this curve $g+\rho<1$, so $d<1-\lambda$ and the geometric sums converge. The lift balances the row bound against $T\Delta$ as in §4, giving power $1-1/(K+b)$, $b=1/(2-\rho-g)$. For clarity, $1/(1-\lambda)=2+b$; balancing implies $1/(1-u_K)=K-2+1/(1-\lambda)=K+b$.

Write $s=1/q$ and
\[
 \phi(s)=\tfrac{s}{2}\big(\tfrac12+\pi^{-1}\arcsin(1-s)\big),
 \quad b(q)=\frac1{1+\phi(1/q)},\quad
 \psi(s)=\pi^{-1}\sqrt{\frac{s}{2-s}}-\tfrac12-\pi^{-1}\arcsin(1-s).
\]
For $0<s\le1$, $\phi'(s)=-\psi(s)/2$ and $d\phi(1/q)/dq=s^2\psi(s)/2$. Indeed $s/\sqrt{1-(1-s)^2}=\sqrt{s/(2-s)}$. Also
\[
 \psi'(s)=\frac{1+(2-s)}{\pi\sqrt{s}(2-s)^{3/2}}>0.
\]
Thus $\psi(s)\le\psi(1)=1/\pi-1/2<0$; the last strict inequality needs only $\pi>2$. It follows that $b$ strictly increases in $q$, and $1-1/(K+b)$ strictly increases in $b$. At $q=1$ we have $H_1=1/2$ and $b=4/5$. This establishes uniqueness on the stated certificate curve, not among all possible pressure bounds.

For the separate fixed-point comparator define $U_K(s)=(3K-1+s)/(3K+2+s)$, the multiclass transfer formula compared in the earlier multiclass proof, **not** a formula attributed to the binary frozen manuscript. One can recover it algebraically from the pressure parametrization: a certificate $M_{1+s/2}(n)\le n^s$ gives $g=1-1/(2+s)$ and $\rho=s/(2+s)$, whence $b=(2+s)/3$. The Gaussian endpoint condition $H_{1+s/2}=s$ is precisely $\cos(\pi s)=s/(2+s)$. The cosine side strictly decreases and the rational side strictly increases for $0<s<1/2$; opposite signs at the ends give a unique root. Exact rational enclosures (below) give
\[
 442060315901415/10^{15}<s_G<442060315901416/10^{15}.
\]
For either endpoint bound the cosine using monotonicity in its argument and the alternating cosine series through the adjacent even/odd truncations. A rational bracket of $\pi$ comes from $16\arctan(1/5)-4\arctan(1/239)$ and alternating arctangent truncations: $\tan(2\arctan(1/5))=5/12$, $\tan(4\arctan(1/5))=120/119$; subtracting $\arctan(1/239)$ gives tangent 1 on the principal branch. Section 7 specifies the finite computations. In particular $5s_G-2>0$, so
\[
 U_K(s_G)-\frac{5K-1}{5K+4}
 =\frac{5s_G-2}{(3K+2+s_G)(5K+4)}>0
\]
for every $K\ge3$. The root comparison and monotonicity finish Theorem 2.

## 6. What the witnesses rule out

**The half-pressure endpoint is linear.** At each entry both strict events imply no later visit to the current rank. Hence $\sqrt{a_vb_v}$ is at most the conditional probability of that last-visit event. Sum with reach weights: each realized word has at most $n$ last visits, so $M_{1/2}(n)\le n$. For the reverse inequality take an even $N\ge2$ and let a symmetric nearest-neighbor walk on $0,\ldots,N$ start at $N/2$. Emit its current rank, stopping after the first endpoint $\tau$ or step $L$, including that final rank. Before those stopping times at $x$, strict future increase in the untruncated walk means first step right, followed by hitting $N$ before returning to $x$; the right-hand probability is $1/(N-x)$ by the affine solution of the two-boundary harmonic recurrence. The reflected probability is $1/x$. Shortening a suffix cannot destroy strict survival. Thus the truncated probabilities obey
\[
 a_x\ge[2(N-x)]^{-1},\qquad b_x\ge(2x)^{-1},\qquad
 \sqrt{a_xb_x}\ge[2\sqrt{x(N-x)}]^{-1}\ge1/N .
\]
There are $\min(\tau,L)$ preterminal entries. The exit time has finite mean: blocks of $N$ fair steps have probability at least $2^{-N}$ to force an exit. Its expectation solves $e_0=e_N=0$, $e_x=1+(e_{x-1}+e_{x+1})/2$, uniquely by the difference recurrence; $e_x=x(N-x)$. Monotone convergence gives $\mathbb E\min(\tau,L)\uparrow N^2/4$. Taking the supremum over finite horizons yields $M_{1/2}(N+1)\ge N/4$. Choose the largest even $N\le n-1$ and embed the ranks for all large $n$. This proves $M_{1/2}(n)=\Theta(n)$ independently of the slide law. VALLEY_PROOF establishes its stated $q=1$ score, not this $q=1/2$ assertion. With the $q=1$ upper bound $\sqrt n$, Hölder interpolation gives the upper exponent $3/2-q$ for $1/2\le q\le1$. The corresponding $b=2q/(3q-1/2)$ decreases to $4/5$: this interpolation certificate does not improve the endpoint; it does not certify optimal intermediate exponents.

**A legal insertion law with no super-bilinear uniform estimate.** Use three spatial columns and two independent centered increments of density $e^{-|x|}/2$. At the free middle column of height $y>0$, the left neighbor is nonpositive when the first increment is at least $y$ and the right when the second is at most $-y$. These are independent admissible half-events, each of probability $f(y)=h(y)=e^{-y}/2$. Consequently the integrated tails $A(t)=B(t)=e^{-t}/2$ have product $e^{-2t}/4$, while $J(t)=\int_t^\infty f h=e^{-2t}/8=AB/2$. As $t\to\infty$, $AB\to0$ and $J/(AB)^p=(AB)^{1-p}/2\to\infty$ for every $p>1$. No fixed finite $C_0$ gives $J\le C_0(AB)^p$ for this law/configuration for all thresholds. In the insertion template $Q=p/(2p-1)$, forcing $Q<1$ in this manner would need $p>1$. The example does not preclude another law or potential.

**A legal quadrant witness.** Project $\Delta_2$ onto its first two coordinates, with last coordinate fixed by the sum. Set $h=1/8$ and
\[
 p=(1/2,1/4),\quad q=(5/8,3/8),\quad q'=(0,1/8).
\]
The points have nonnegative slack $1/4,0,7/8$ respectively; legality uses the **closed** simplex. At the same bucket $128$ placements of $q-p=(h,h)$ yield $(16,16)$. Each update with $q'-p=(-1/2,-h)$ decreases both coordinates. The first $30$ are eligible under the guard that both balances exceed 1 before correction. They leave $(1,49/4)$. The guard then fails; ignoring it would give first coordinates $1/2,0,-1/2$ over the next three updates, not immediate negativity. More generally set $h=1/(8j)$ for integer $j\ge1$, keep $p$, take $q=p+(h,h)$ and $q'=p+(-1/2,-h)$. These points belong to the simplex for every $j$. Use $m=2/h^2$ placements and $r=2(2/h-1)$ corrections, both integers. The residual is $(1,2/h-4+2h)$, with second coordinate $\Theta(1/h)$. This defeats the coordinatewise threshold's proposed uniform discharge by repeated arrivals in one dominated quadrant.

**A fixed-direction guard can stall after one step.** In the abstract Euclidean calculation let $h=1/8$, $Z_0=(0,M)$, $M=100$, and $d=(-1,-h)$. Permit a step only if $d\cdot Z+h\|Z\|_2\le0$. At $k=0$ there is equality. At $Z_k=Z_0+kd$, the gap is
\[
 k(1+h^2)-hM+h\sqrt{k^2+(M-kh)^2}\ \ge\ k(1+h^2)-hM+h(M-kh)=k .
\]
Thus every integer $k\ge1$ strictly violates the guard (indeed every real $k>0$ does). Exactly one step is executed. Its dot product is $-735/64$ and remaining squared norm is $638465/64$, hence the squared ratio is **$127693/128000$**. On the unconstrained real line the quadratic is minimized at $k_*=hM/(1+h^2)=160/13$ with squared ratio $1/(1+h^2)=64/65$. This is a lower bound on all line residuals, not an achieved guard stop.

The unscaled vector $d$ itself cannot be a difference of two projected three-class simplex points: its negative coordinate parts sum to more than 1. To realize the same one-step example in the closed simplex scale all drifts, the initial state, and the guard parameter by $1/2$. Use the same $p=(1/2,1/4)$, accumulate $(0,50)$ by $800$ placements at $p+(0,1/16)$, then repeatedly offer $p+(-1/2,-1/16)=(0,3/16)$ with guard parameter $1/16$. All points are feasible, and the gap scales by $1/4$, the ratio is unchanged. This initialization realizes a prescribed ledger of admissible requests; it does not claim reachability under an unspecified placement-selection strategy or via strictly positive drift in both coordinates. Finally $(0,1)$ and $(1,0)$ are incomparable in the product order. They refute a universal product-order comparison, not all planar cuts. Nothing here excludes direction switches, other correction rules, or multidimensional potentials.

## 7. Verification boundary and next questions

The companion Python program takes 22 and 23 terms of each arctangent series, rounds the Machin bounds outward to denominator $10^{30}$, and uses the cosine partial sums through degrees 38 and 40. For $F(s)=\cos(\pi s)-s/(2+s)$ it obtains $10^{19}F(s_-)\in[29266,29267]$ and $10^{19}F(s_+)\in[-4985,-4984]$ at the respective rational root endpoints. In particular neither sign depends on a floating-point cosine. The program also checks the derivative identities after clearing their radical and positive denominator factors. It tests finite ranges of the exact budget, both mesh powers, board combinatorics and exit-time recurrence. These checks exercise arithmetic, signs, and boundary cases; neither finite enumeration nor matching interpreter outputs proves the continuum cut inequality, conditional minimax argument, unbounded-$K$ result, or all-$q$ monotonicity. Those claims follow from the preceding proofs. No discretized heat quadrature is used.

**NEXT_HEADROOM.** A strictly better one-dimensional certificate at some $1/2<q<1$ would need $H_q<1-q/2$ to beat $b=4/5$ by this transfer. A separate open direction is a two-dimensional correction policy that can choose among non-collinear legal updates while controlling the cost of maintaining their availability. The fixed-direction obstruction gives a test case for such a policy, not an exhaustive classification of improvements.
