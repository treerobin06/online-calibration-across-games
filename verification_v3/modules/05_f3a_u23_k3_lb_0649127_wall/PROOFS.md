# Ternary exact-price calibration: a variable-jump return-sign prior and a method barrier

**Theorem A (oblivious lower bound).** In the ternary game defined below, there exists an absolute constant $c>0$ such that for every integer $T\ge1$,
$$B_3(T)=O_3(T)\ge c\,T^{649127/1000000},\qquad O_3(T)\le V_3(T).$$
The liminf logarithmic exponent is at least $1622818057/2500000000$; no constant at this endpoint is asserted. **Theorem B (restricted ceiling, not a game bound).** For the fair-center posterior family, path-only entropy tilts, product directional witnesses, per-digit space charge at least one bit on average, peak-walk rates and ledger transfer specified in §8, the certified power is strictly below $64991/100000$ even with perfectly known horizontal drift. This is not an impossibility theorem for other oblivious laws or for more efficient analyses of the same laws.

The counting, peak-walk and ledger arguments in §§1,3–6 below are reproduced/adapted from the local P3 proof, not claimed as new. Its 19-state advance and its older binary law are comparators. The variable jumps and saturation law used here, recomputed quintic drift, joint exact witness, and the continuous-family pressure obstruction are the additions. Theorem C (§9) strengthens this to **$6497/10000$** even with free centers and only one bit of charged space per active flank on average. The proof below contains all definitions, numerical inputs, and analytic transfers; it requires no external proof file. In directed finite calculations fractions, rather than decimal approximations, define every constant.

## Assumptions and notation

On each date the two players simultaneously select a point $q_t\in\Delta_2$ and a coordinate vector $Y_t$ in three dimensions. The horizon is known. Previous pairs are public, current private draws independent given the past and individual information. The exact ledger and score are
$$
 B(q)=\sum_{t:q_t=q}(Y_t-q),\qquad C_T=\sum_q\|B(q)\|_1 .
$$
Only equality of entire vectors identifies two prices. $V_3$ is the infimum over forecasters of the worst expected score against adaptive opponents. $O_3$ restricts the opponent to fixed strings. $B_3$ is the supremum over priors on strings of the best-response expected score with the prior known. A single prior for each $T$ suffices for our lower bound, with its realization hidden. In fact the current mean and the indicated generating history may be shown before forecasting.

In finite time a fixed private forecaster tape gives a pure policy tree. For the basic game its cost vector has $3^T$ coordinates and lies in $[0,2T]^{3^T}$. The closed convex hull of all pure vectors is compact. Finite mixtures are dense there, and integration over any policy tape gives a vector there by linear separation. Both the maximum-coordinate objective and the prior-weighted linear objective are continuous on this hull. Finite-dimensional compact convex bilinear minimax against the probability simplex of strings gives $B_3=O_3$. Inclusion gives $O_3\le V_3$. No adaptive play is used for the lower bound. In the minimax reduction only the base game is used. Optionally disclosing already-generated prefixes in the construction can only help a forecaster.

### 1. Words, counts and caps

A finite random word on ordered ranks has an entry history at each reached letter, including that letter. A guard $g$ means that conditional on every such history the probability that **all** later letters are strictly on a specified side is at least $g$, separately for either side. An empty suffix passes both tests. Entry-measurable deletions preserve the bound if the original trace through the retained letter is kept. Future choices remain hidden.

**Counting lemma.** Suppose the expected length is $F_0>0$, the expected count of entry type $i$ is $F_0P_i$, and the type supplies lower bounds $g_{i,+},g_{i,-}>0$ for the two guards. Types are finite and known at entry. For a probability $Q$ supported on positive $P_i$, write
$$
 D=\sum_i Q_i\log(Q_i/P_i),\qquad R_\pm=\sum_i Q_i\log(1/g_{i,\pm}).
$$
Omit zero $Q_i$. Replace every occurrence by an independent word, recursively to depth $k$, keeping the lexicographic rank tuples. The expected number with a specified type list is $F_0^k\prod_j P_{i_j}$ by conditioning on each parent. Keep lists of positive $Q$-weight whose three sample averages of the displayed log ratios and guard costs are each at most their $Q$-mean plus $\epsilon$. Under $k$ independent $Q$ draws the kept probability is at least $1/2$ for large $k$, by the variance of an average, Chebyshev's inequality and a union bound. Therefore the kept mean count is at least
$$
 \tfrac12\exp(k(\log F_0-D-\epsilon)),\qquad
 \text{guard}\ \ge\exp(-k(\max(R_+,R_-)+\epsilon)).
 \tag{1}
$$
Indeed on the kept set the product $P$ probability is at least $e^{-k(D+\epsilon)}$ times the product $Q$ probability. The directional events on the unfinished ancestors use independent continuations given their prefixes. First divergence gives strict comparison. No future test was used for retention. The lemma works in base two throughout with $2$ replacing $e$. When every realization of the seed has distinct ranks, so does the thinned construction.

**Bounded continuation.** A finite distinct-rank word of mean at least $4m$ can be rerooted at a deterministic reached prefix and the next at most $m$ letters kept, with expected length at least $m/2$. If all prefixes of lengths divisible by $m$ had conditional probability less than $1/2$ of another $m$ letters, the tail probability at $jm$ would be at most $2^{-j}$, giving mean at most $2m$. Choose a qualifying prefix, conditioning on having reached it and its history, with no requirement on its future. Conditional guards at later entries and distinctness persist. This argument also works when the history contains extra signals.

**Spreading lemma.** For horizontal use, suppose seeds on $N\to\infty$ ranks with type data satisfy
$$
 \liminf\frac{\log F_0-D}{\log N}\ge a>1,\qquad
 \limsup\frac{\max(R_+,R_-)}{\log N}\le r .
$$
Then for some finite laws on $n\to\infty$ ranks, with maximum length $H$, mean $\mu$, occurrence cap $m$ at each rank and guard $\rho$,
$$
 \frac{(\log H,\log\mu,\log m,-\log\rho)}{\log n}
 \longrightarrow(a,a,a-1,r).
 \tag{2}
$$
One may always decrease a certified guard. First apply (1), choosing errors negligible relative to $\log N$, then use independent thinning at entries if necessary to get a seed on $N_0=N^k$ ranks with log mean ratio tending to $a$. Write its mean and variance as $b>1,v_0$. Independent recursive substitution to depth $j$ has uncut count $Z_j$ with mean $b^j$ and second moment ratio at most $A=1+v_0/(b(b-1))$. This follows by conditioning on $Z_{j-1}$, since the additional term in the ratio is $v_0 b^{-j-1}$. By Cauchy–Schwarz, $\Pr(Z_j\ge b^j/2)\ge1/(4A)$. Keeping the first $B=\lceil b^j\rceil$ leaves gives mean at least $b^j/(8A)$ on $N_1=N_0^j$ ranks. Take $j$ sufficiently large for each fixed seed.

Substitute this capped word $t$ more times. A height-$i$ subtree has width $(2N_1)^i$. Give each rank a disjoint ordered interval of length $2W$, $W=(2N_1)^{i-1}$. Offset each occurrence's subtree independently and uniformly by an integer in $[0,W-1]$ within the interval. Conditional on all words and one leaf's path offsets, each earlier leaf diverging in such a parent has coincidence probability at most $1/W$, by conditioning also on the internal offsets of the sibling. At most $B^i$ such leaves are available. Expected earlier coincidences are bounded by
$$
 B\sum_{j'=0}^{t-1}(B/(2N_1))^{j'}\le 2B(B/(2N_1))^{t-1}
$$
for large $N_1$, as $B/(2N_1)\ge2$. Keep the first $m=\lceil4B(B/(2N_1))^{t-1}\rceil$ at any site. By Markov's inequality each leaf has retention probability at least $1/2$. This whole-word conditioning is for the count alone. The actual rule uses past offsets and visits. Distinct coarse ranks stay ordered and the product guard holds. With $H=B^t$, $n=(2N_1)^t$, taking $t$ sufficiently large gives (2), using also $m\ge\mu/n$. All choices in this diagonal construction concern finite words.

**Distinct ranks at low density.** Suppose the desired log count, spatial and guard costs per unit size have bounds $0<W<R$ and $S\ge0$, respectively. That is, along a sequence indexed by a size $b_*\to\infty$, log mean is at least $(W-o(1))b_*$, log alphabet at most $(R+o(1))b_*$, minus log guard at most $(S+o(1))b_*$. The words may contain repeats. We can attain the same bounds with distinct ranks, on a possibly larger sequence of sizes. Pad the rank set to have rate $R$ and thin independently at entry to give mean rate $W$. As in the proof of (2), first take the depth $j$ substitution and truncate at $B$. Now $B<N_1$ for all sufficiently large seeds, and log mean and log cap still have rate $W$ at size $jb_*$. In the next $t$ substitutions the expected earlier collisions of a specified leaf conditional on the words and its path offsets are at most $2B$, by summing the same geometric series with ratio at most $1/2$. Mark leaves independently with probability $1/(4B)$ and keep the first marked leaf at each rank. Conditional on the specified leaf being marked, the expected number of earlier marked collisions is at most $1/2$. Thus its probability of retention is at least $1/(8B)$. This fixed factor disappears at size $tjb_*$ by taking $t$ sufficiently large. The rule is online, the guard is at least the product guard, and the extra $\log 2$ in $\log(2N_1)$ is negligible at size $jb_*$. The use of $j$ and $t$ in this proof always takes the previous seed fixed first.

**Interval version of (1).** A letter can be a closed nondegenerate subinterval of $[0,1]$. A right success means that every later interval has its left endpoint at least the current right endpoint. Reverse for left success. Only the success events require ordering. Use fresh affine copies inside the current interval for substitution. Along with the three tests in (1) impose the same upper test on the average minus log interval length. The type must include that length, and at any fixed seed size the cost is a finite random variable. The same variance proof applies with four tests. If all kept lengths are at least $\eta>0$, give each interval an integer rank by the index of the first point of the grid $\{j/J:0\le j\le J\}$ strictly inside it, where $J=\lceil 2/\eta\rceil$. Success then gives **strict** order of the integer ranks by first divergence. The additional log alphabet cost is bounded independently of $\eta$. These are latent schedule ranks chosen before any play. No forecast label is assigned to a grid. Any repeated ranks can be removed by the low-density argument when $W<R$.

### 2. The 49-state interval law; no reactive choices

States are signed integers $i=-24,\ldots,24$, $h=1/80$, $p_i(s)=1/2+sih$ for $s=\pm1$. Define $j(i)=2$ for $|i|\le8$ and $j(i)=3$ otherwise. Set $\lambda=11/50$ and $c'=6/80$. A block recursively emits intervals and, **after its last entry**, returns a sign and an anchor. At height zero emit the given interval, draw the terminal sign with law $p_i$, and use the interval as anchor. At positive height:

1. Run a fresh state-zero block inside the middle $\lambda$ fraction of the parent interval $[a,b]$. Let $T$ be its returned sign and $[l,r]$ its anchor.
2. Allocate the flank $[r,b]$ if $T=+1$, and $[a,l]$ otherwise. Let $m=i+Tj(i)$, $v=\max(-24,\min(24,m))$ and $A=1-|m-v|/(40-24)$. With probability $A$, run a fresh block in state $v$ there, using its returned sign and anchor as the parent output. Otherwise emit no flank, return $T$ and use the singleton flank midpoint as the anchor.

Every unneeded coin can be sampled on an infinite private tape before the game. Depth, node states, activation, intervals, categorical means and all outcome samples depend on these tapes alone. $Q$ below is an auxiliary counting law, not a forecast-dependent policy. Disclosing the entire realisation or return signs ahead of time would be a different, invalid filtration.

**Return and guard.** By induction the center's sign is fair, and conditional on every completed central trace the return law has mean $2mh$: the activation identity is $Avh+(1-A)T/2=mh$. Averaging recovers $p_i$. A right witness requires a right return sign, all subsequent intervals weakly beyond the tested right endpoint, and the final anchor's right endpoint at least the tested right endpoint; use left endpoints in the left witness. At a leaf require its return sign $s$, costing $p_i(s)\ge1/5$. Inside a flank inherit the child witness (factor one). Inside a center require its child witness of sign $s$. This forces $T=s$, hence the entire flank and final anchor lie on the required side, even if it was skipped. The additional chance for the parent output to equal $s$ is
$$\gamma_i(s)=1/2+(si+j(i))h.$$
This probability is constant given any such central completion. Thus at the full revealed entry history the product of the factors is a sufficient-event probability. Sharing the current forecast, or choosing $T$ to agree with the forecast, is never needed. Strict rank separation after discretization follows from §1, also for touching interval endpoints.

**Spatial charge.** Normalize the parent interval to $[0,1]$. For a returned anchor with endpoints $L,R$ set $U=L+R-1$, $W=R-L$. With center child suffix C set $Z=TU_C+W_C$ and $J=(1-\lambda Z)/2$, the fractional flank length. Reflection about the midpoint swaps signed states and signs; since the center starts at zero the law of $J$ conditional on $T$ does not depend on $T$. Set $U_F=W_F=0$ for an inactive flank. The parent's $U=T(1-J)+JU_F$, $W=JW_F$. Since $J\le(1+\lambda)/2<1$, terminal width tends to zero uniformly with height. The equality $\mathbb EU=0$ follows at every state/height by induction, using conditional independence of the fresh flank given $T$. Also $0\le\mathbb E[US]\le c'$ for the returned sign $S$: the term from $T(1-J)S$ equals $2j(i)h\,\mathbb E(1-J)$, and that from $J U_F S$ lies between $0$ and $c'\mathbb EJ$ by induction. Thus $0\le\mathbb EZ\le c'+o(1)$ and $\mathbb EZ^2\le m_n+o(1)$ for a height-$n$ center, where $m_n$ is the maximum second moment of $U$ over states. In the square of $U$ the cross term vanishes by the conditional zero mean of $U_F$. Writing $m=\limsup m_n\le1$, the terms $\mathbb E(1-J)^2$ and $m_n\mathbb EJ^2$ give
$$3m\le 1+2\lambda c'+\lambda^2(m+m^2).$$
Here the negative linear term in $4\mathbb E J^2$ may be dropped as $\mathbb E Z\ge0$. Starting $M_0=(1+2\lambda c')/(3-2\lambda^2)$ (use $m^2\le m$), substitute $M_{k+1}=(1+2\lambda c'+\lambda^2(M_k+M_k^2))/3$ three times. Then $m\le M_3$. Since $|Z|\le1$, the power series gives
$$-\ln(1-\lambda Z)\le\lambda Z+[-\ln(1-\lambda)-\lambda]Z^2.$$
Hence the expected negative binary log of the flank width is at most $F'+o(1)$ with
$$F'=1+\{\lambda c'+[-\ln(1-\lambda)-\lambda]M_3\}/\ln 2.$$
This also holds conditional on the orientation and any subsequent active path in the fresh flank: given $T$, the flank's independent future and activation tell nothing else about $J$. At a center step the space charge is exactly $-\log_2\lambda$. Each height occurs once on a path and bounded errors sum to $o(d)$ at depth $d$.

**Two tilt rows, supplied entirely here.** At sign-reflected state $i$, take center, outward, inward path probabilities $z_i,o_i,u_i=1-z_i-o_i$. At zero the latter two coincide. Indices below are $0,\ldots,24$. Divide integers by $10^6$.

* Row 1 center: `35364,35353,35321,35266,35189,35088,34960,34805,34620,38991,38755,38487,38184,37838,37454,37030,36553,36030,35460,34824,34132,33385,32555,31659,30698`; outward: `482318,480128,477949,475783,473631,471497,469383,467294,465236,451164,447998,444775,441476,438144,434731,431211,427644,423960,420123,416219,412140,407829,403418,398731,393672`.

* Row 2 center: `36358,36346,36315,36259,36182,36079,35952,35794,35608,40060,39824,39557,39252,38906,38524,38099,37623,37101,36530,35894,35202,34452,33619,32719,31752`; outward: `481821,479646,477481,475333,473195,471081,468982,466918,464878,450829,447655,444430,441120,437782,434366,430837,427264,423577,419730,415820,411739,407420,403004,398320,393256`.

The expected child counts are $b_0=1$, $b_\pm=A_\pm/2$. On folded states the center resets to zero and the other transitions move to $|v|$. Compute the stationary probability $\pi$ by solving $\pi P=\pi$, $\sum\pi=1$; the center probability is positive everywhere, so there is exactly one closed communicating class. Lift it symmetrically to signed states (split nonzero masses equally). Use this same root law in the word and the path tilt. Conditional on the path take the original conditional law of all other observations. For a given signed path the expected count is the root mass times the product of its $b$'s by fresh recursion. Normalizing by $F_0$ gives the actual type-count distribution. Thus the following are respectively per-digit mean log visit rate after relative entropy payment, spatial upper charge, and guard upper charge (neglecting $o(1)$ for space and bounded terminal cost for the whole guard); folded state expectation is over $\pi$:
$$w=\mathbb E_\pi\sum_{a}Q_a\log_2(b_a/Q_a),\quad R=\mathbb E_\pi[-z_i\log_2\lambda+(1-z_i)F'],\quad S=-\tfrac12\mathbb E_\pi z_i\log_2[(1/2+j(i)h)^2-(ih)^2].$$
Reflection equates the two directional costs after averaging. Apply §1 interval counting to independent substitutions at each fixed $d$, using the full entry history as the type, then take $d$ large. Since $0<w<R$, the distinct-rank argument applies. With combined spatial-plus-guard budget, the normalized visit and guard coordinates are $(w/(R+S),S/(R+S))$. Smaller certified $w$ and larger $R,S$ are permissible: pad the ambient alphabet, charge additional guard if needed, thin entries or scale the allocated budget, and retain the same lower/upper inequalities. Products of independent words concatenate counts and costs in bits; proportions in the **combined budget** therefore give chords between normalized points. For any growing budget first fix sufficiently large finite seeds and repeat them, then improve the seeds; integer rounding costs at most one seed per row and a diagonal choice makes those errors negligible.
### 3. A horizontal profile and its attainable pair

Let $U,V$ start at zero, with unit sign steps. For a fixed upper prefix $U$ the lower walk $V$ is always independent and fair. At time $j$ define
$$
 A_j=\{V_i\le U_i\ (1\le i\le j)\},\quad R_j=2+U_j-V_j,\qquad
 M_l=\mathbb E_V[\mathbf1_{A_j}R_j^l]\quad(0\le l\le3).
$$
Use $P=M_0$, $b=P/M_1$, $u=M_1^2/(P M_2)$, $v=M_2/(b M_3)$ and $x=M_3 M_1/M_2^2=u/v$. These symbols are local to the walk. The all-minus path survives and $0<b\le1/2$. For an upper step $e=\pm1$, new deaths have gap zero. The positive moment recursions by averaging the lower step are
$$
 M'_1=M_1+eP,\quad M'_2=M_2+2eM_1+2P,\quad
 M'_3=M_3+3eM_2+6M_1+4eP.                         \tag{7}
$$
The lower step equal to $e$ keeps every old gap, so each updated moment is at least half the old one.

#### 3.1. Two bounds on $x$

The surviving law of $N=R_j/2$ is log-concave on positive integers with no internal gaps. Initially it is a point. Both steps transform the masses by adjacent addition, a shift, truncation and rescaling. In the adjacent-addition inequality one gets the two consecutive log-concavity inequalities and the additional term $p_i p_{i-1}-p_{i-2}p_{i+1}\ge0$ by decreasing adjacent ratios. Boundaries with zero masses also satisfy it. If $T_i=\Pr(N\ge i)$, then $T_{i+1}/T_i$ is nonincreasing where defined. Indeed $T_i/p_i$ is a sum of products of decreasing adjacent ratios on the support, and before it the tail ratio is one. Thus $T_{i+j+1}\le T_{i+1}T_{j+1}$ for $i,j\ge0$. Summing yields
$$
 \mathbb E[N(N+1)]\le 2m^2,\qquad m=\mathbb E N=1/(2b).
$$
Also $1-p_1=T_2/T_1$ gives $m\le1/p_1$ for $p_1>0$ by geometric summation. In particular $1/2\le u\le1$ and the fractional mass loss $1-P'/P$ on a step is at most $p_1/2\le b$. Moment Cauchy–Schwarz gives $x\ge1$.

Set $s=\sqrt{1/u-1}$. We need the following uniform interval, up to an additive $O(b)$ at either end,
$$
 0\le s\le1,\qquad
 \frac{1}{1-\beta s^2}\le x\le
 \frac{1+3s^2+2s^3}{(1+s^2)^2},\qquad \beta=29/100.              \tag{8}
$$

To pass to densities, conditionally on $N=n$ take $W$ with density $e^{-w}w^{n-1}/(n-1)!$ on $w>0$. Its first three raw moments are $n,n(n+1),n(n+1)(n+2)$ by integration by parts. The mixture density $e^{-w}\sum_{i\ge0} p_{i+1}w^i/i!$ is log-concave. Give $D=i$ probability proportional to the summand. The second log derivative of the density is $(\operatorname{Var}D-\mathbb E D)/w^2$. For positive mean the size-biased $D$ is stochastically at most $D+1$, since the likelihood ratio at $i$ is proportional to $p_{i+1}/p_i$ and decreases. Unmatched support endpoints favor smaller size-biased values. The single sign change proves the tail order and $\operatorname{Var}D\le\mathbb E D$. For zero mean the variance is zero. All sums are finite at any time.

Write $X=W/m$. Its mean is one, second moment $h=1+s^2+1/m\le2$ and third moment $l=x(1+s^2)^2+O(1/m)$ by the preceding identities. For $t=\sqrt{h-1}>0$ compare its density with a translated exponential of mean one and standard deviation $t$, starting at $1-t$. The two distributions agree in moments of orders zero through two. The difference of densities has sign pattern contained in $+,-,+,-$ because the log of the comparison density is affine on its support and the mixture is log-concave. If there were at most two sign changes and the difference were nonzero, a polynomial of degree at most two with roots at the changes and suitable overall sign would integrate strictly positively against it. This contradicts moment matching. With three changes the monic cubic with those roots integrates nonpositively. Gaps of equality allow any root in the gap. Hence $l\le1+3t^2+2t^3$. The bounded derivative of $a^{3/2}$ on $[0,1]$ gives the upper side of (8).

For the other side we prove
$$
             (1+\beta-\beta h)l\ge h^2.                       \tag{9}
$$
For $1<h<2$ there is a density proportional to $e^{-a y}$ on $[0,1]$, rescaled to mean one, with second moment $h$. Indeed the ratio of the second raw moment to the squared mean is continuous in real $a$ and tends to one as $a\to-\infty$ and two as $a\to+\infty$. For the first limit the law concentrates at one by the exponential density, and for the second, rescale by $a$ to get the exponential integrals truncated at $a$. The comparison support now starts at zero and ends at a finite positive point. The difference of densities has sign pattern contained in $-,+,-,+$. The same moment-matching argument, this time with nonnegative cubic integral, gives a lower bound on $l$ by the comparison third moment. At $h=2$ compare with the full mean-one exponential. At most two sign changes force equality. Thus it suffices to prove (9) for the truncated exponentials and their limits. The coefficient of $l$ is positive.

Put $A_j(a)=\int_0^1 y^j e^{-a y}\,dy$. The scale-free form of (9) is
$$
 (1+\beta) A_1^2 A_3-A_1 A_2^2-\beta A_0 A_2 A_3\ge0.
$$
Here is an integer polynomial test covering the whole real parameter. At $a=0$ the moments are $1/(j+1)$ and the inequality is strict. For $a=\pm w$ with $w>0$ replace $A_j$ in the polynomial respectively by
$$
 B_j^+=j!(e^w-\sum_{k=0}^j w^k/k!),\qquad
 B_j^-=(-1)^j j!(e^w\sum_{k=0}^j(-w)^k/k!-1).
$$
By integration by parts these replacements multiply the expression by $e^{3w}w^8$ or $w^8$. For either resulting polynomial $\sum c_{jk} e^{jw}w^k$, $0\le j\le3$, $0\le k\le5$, compute $n!$ times its Taylor coefficient
$$
 c(n)=\sum_{0\le j\le3,\ 0\le k\le\min(n,5)} c_{jk} j^{n-k} n^{\underline k}.
$$
The sum ranges over all exponential indices $j$ and $0\le k\le n$, with $0^0=1$ and falling powers. For both signs it is zero for $n<8$ and positive for $8\le n\le48$. For the plus sign $j=3$ has only the positive constant coefficient, and at $48$ its term exceeds the sum of absolute negative terms. Each negative term for $j>0$ grows by a factor at most $2(n+1)/(n-4)<3$ thereafter. Terms with $j=0$ vanish. For the minus sign, for each $j=1,2,3$ expand $\sum_k c_{jk} j^{48-k}(48+z)^{\underline k}$ in $z$. All its nonzero coefficients are positive, with positive constant. Multiplying by $j^z$ gives the claim for every integer $z\ge0$. The functions are entire, so coefficient positivity proves (9). These finite checks are in `check_skew`. Substitution of $h,l$ into (9), with the coefficient bounded away from zero, proves (8).

#### 3.2. Tilt and growth

Use the auxiliary upper law $Q(e\mid U_{0:j})=(1+e\theta b)/2$ with $\theta=3/4$. It is used only in (1). The fair lower law in (7) is unchanged. Define $S=M_2/M_1$ and $J=M_3/M_1$. In the following expectations the upper path uses $Q$.

We record a bound controlling Taylor errors. By coupling the upper signs with fair signs via independent uniforms, $U_j$ dominates a fair walk. A fair endpoint $V_j$ has either tail at distance $H$ at most $\exp(-H^2/(2j))$ by the exponential moment $(\cosh z)^j\le e^{jz^2/2}$ at $z=H/j$. In particular $U_j\ge-B$ except on probability $(j+2)^{-6}$, where $B=\sqrt{12j\log(j+2)}$. For a fixed upper path the conditional survival probability given $V_j=i$ decreases with the attainable endpoint $i$. Place the positive steps at the first $(j+i)/2$ indices of a uniform permutation to see this by ordered bridges. Thus the surviving endpoint is stochastically smaller than the fair endpoint truncated to $V_j\le U_j$ alone, by reweighting the latter by a decreasing function.

For large $j$, given $w=U_j\ge-B$, compare the $h_0=\lfloor j/(100B)\rfloor$ endpoints $w-2l$, $0\le l<h_0$, with their translates $2h_0$ lower. Each downward step by two from $i$ has mass ratio $(j+i)/(j-i+2)\ge1-4B/j$ over these comparisons since $i\ge-B-4h_0$. All endpoints are attainable for large $j$. The product for $h_0$ steps is at least $1/2$. Consequently the truncated endpoint has probability at least $1/3$ of a gap at least $2h_0$ and so does the surviving endpoint. Thus $b=O(\sqrt{\log(j+2)/(j+1)})$ off the exceptional event. Since $b\le1/2$ this proves $\sum_{j\ge0}\mathbb E b_j^3<\infty$.

Relative increments of $M_1,M_2,M_3$ from (7) are $eb$, $2eub+2ub^2$, $3evb+6uvb^2+4euvb^3$. All are uniformly $O(b)$ and at least $-1/2$. The second-order log expansion has uniform remainder $O(b^3)$ by the bounded third derivative on this domain. Conditional drifts of $\log M_1,\log S,\log J$ are $b^2$ times
$$
 \theta-1/2,\qquad
 F=(2+2\theta)u-2u^2-\theta+1/2,\qquad
 G=(6u+3\theta)v-9v^2/2-\theta+1/2                       \tag{10}
$$
respectively, up to $O(b^3)$. The concave quadratic $F$ lies between $1$ and $1+\theta^2/2$ by the endpoints and the vertex. As $S\le2N+2$ at time $N$, telescoping gives $K_N=\sum_{j<N}\mathbb E b_j^2=O(\log(N+2))$.

In fact $\mathbb E\log S(N)=\tfrac12\log N+o(\log N)$. For the lower bound use $S\ge1/b$ and the exceptional-event estimate. For the upper bound the centered sum of the log $M_1$ increments has second moment $O(K_N)$ by martingale orthogonality. Its leading drift is nonnegative and its expected absolute error summable, so $\mathbb E(-\log M_1(N))_+=o(\log N)$. Centering the upper signs and applying Cauchy–Schwarz gives $\mathbb E|U_N|\le\sqrt N+\theta\sqrt{N K_N}$. The lower fair-walk tail at $B_N=\sqrt{12N\log(N+2)}$ contributes at most one to $M_2$ for large $N$. Hence
$$
 S(N)\le 2+|U_N|+B_N+1/M_1(N).
$$
Taking logarithms, bounding by the log of the first three terms plus $\log 2+(-\log M_1(N))_+$ and applying Jensen proves the upper bound.

### 4. A polynomial correction to the log drift

Let $D_x=x\partial_x$, $D_u=u\partial_u$. Write $Y=4x-5$, $Z=4u-3$, and define
$$
 10^6\phi(x,u)=\sum_{j=0}^5\sum_{i=0}^{5-j} A_{ji}Y^i Z^j.
$$
The integer rows of $A_{ji}$, in increasing $j$ and then increasing $i$, are: `0,-18643,-7261,1642,841,1181`; `2549,3528,-505,-101,2484`; `-2593,-6349,231,1501`; `-2351,1820,-1670`; `3118,373`; `391`.

Set $A=3v+1-4u$ and $B=2(1-u)$. Throughout the closed region in (8) without its $O(b)$ tolerance, at $v=u/x$ we have
$$
 \begin{aligned}
 D_u\phi &>0,\\
 F+(G-2F)D_x\phi+(\theta-1/2-F)D_u\phi
 +\tfrac12(A^2 D_x^2\phi+2AB D_x D_u\phi+B^2 D_u^2\phi)
 &> f_0=124747/100000 .                                     \tag{11}
 \end{aligned}
$$

**Finite calculation.** Take $s,t\in[0,1]$ and let $a=1+s^2$, $b_0=1-\beta s^2$, $D=a^2 b_0$, $U=a b_0$, $X=(1-t)a^2+t b_0(1+3s^2+2s^3)$. Substitute $u=U/D$, $x=X/D$, $v=U/X$. This interpolates the endpoints of (8), including the degenerate interval at zero. To see the endpoint order, the numerator difference $b_0(1+3s^2+2s^3)-a^2$ equals $s^2[(1-\beta)+2s-(1+3\beta)s^2-2\beta s^3]$, whose bracket is concave with positive endpoints. Test the two left sides after subtracting their right sides by multiplying the first difference by $D^5$ and the second by $D^7 X^2$. Both multipliers are positive.

For a power polynomial $\sum c_{kl}s^k t^l$ of bidegree $(n,m)$ compute the Bernstein array
$$
 b_{ij}=\sum_{k\le i,l\le j} c_{kl}
 \frac{\binom i k\binom j l}{\binom n k\binom m l}.
$$
This identity follows by expanding each monomial using the binomial theorem. The polynomial is a convex combination of the array entries on the square. Stop on a strictly positive array. Otherwise bisect both variables, taking the two boundary lists of successive adjacent averages on each row and then each column, the right list in reverse order. The binomial theorem, or the Bernstein subdivision identity at $1/2$, gives the coefficients on the four subsquares. The first polynomial has degree $(28,4)$ and needs 7 terminal squares at maximum depth two. The second has degree $(52,7)$ and needs sixteen at maximum depth three. The functions `moment_polys` and `positive` implement these operations.

**Why the correction is valid at a killing step.** The ratio $x=J/S^2$ uses only the positive moments. First update $u$ provisionally to $\tilde u=(M'_1)^2/(P M'_2)$ with **old** $P$. Then $u'=\tilde u P/P'\ge\tilde u$. The log increments of $(x,\tilde u)$ have linear parts $e b(A,B)$, and conditional means $b^2(G-2F,\theta-1/2-F)+O(b^3)$ by (10) and $\tilde u=M'_1/(P S')$. Taylor expansion in both log variables gives exactly the second line of (11), times $b^2$, for the conditional increment of $\log S+\phi$ with this provisional update, up to $O(b^3)$. All arguments stay in a compact positive rectangle by (7), (8) with its uniform tolerance, and the relative increment bounds.

The fractional killing loss is at most $b$ by §3.1. Thus the entire segment from $(x',\tilde u)$ to $(x',u')$ is within $O(b)$ of the closed region in (8), since the old point is and the update is $O(b)$. By strict positivity of $D_u\phi$ on that compact region the actual correction is nonnegative for all sufficiently small $b$. For the complementary fixed range of $b$ any bounded error is $O(b^3)$. The provisional drift coefficient on the actual region differs from its clipped value by $O(b)$ by bounded first derivatives. Therefore the true drift is at least $f_0 b^2-O(b^3)$. No time increment of a fitted parameter is present.

Since $\phi$ is bounded, telescoping (11), using §3.2 and $F\le1+\theta^2/2$, gives for any subsequential limit $K$ of $K_N/\log N$ along odd $N$,
$$
 K_0=1/(2+\theta^2)=16/41\le K\le1/(2f_0)=50000/124747=K_1.
 \tag{12}
$$
Such a limit exists by boundedness. The log likelihood ratio of the tilted upper walk to the fair one has increments $\log(1+e\theta b)$, of conditional expectation $\theta^2 b^2/2+O(b^3)$. Also $P=bM_1$, $1/b=uS$. The preceding growth and (10) yield, along this same subsequence,
$$
 \frac{D(Q\Vert\text{fair})}{\log N}\to\tfrac12\theta^2 K,\qquad
 \frac{\mathbb E_Q[-\log P_N]}{\log N}\to\tfrac12-(\theta-1/2)K.
 \tag{13}
$$

### 5. Turning the horizontal profile into a word

Here we give the peak-walk argument behind the use of (13). Start at a peak at zero on the integers with exterior slopes independent fair signs. The two adjacent slopes in the orientation of increasing site index are $+1,-1$. At each visited peak record its position, lower it by two and slide uphill in a fresh fair direction until the next peak. All slopes remain unit signs. On a right move the distance $i\ge1$ has probability $2^{-i}$ from the exterior run of $i-1$ plus signs and then a minus. At the new peak, reading the left exterior from the nearest edge outwards in the original orientation, one finds $i-1$ plus signs then a minus, followed by a fresh tail. Mixing in $i$ restores a fair sequence independent of the unused right tail. Reflecting and negating slopes proves the left case. Thus the exterior law is stationary at deterministic times. Infinite slides have probability zero.

At a visited peak use local coordinates and its exterior slopes $a_j$ on edge $(j,j+1)$ for $j\ge1$. The probability of reaching $R$ or farther to the right before a later nonpositive position is
$$
 \tfrac12\Pr\left(\sum_{j=1}^i\zeta_j\le\sum_{j=1}^i a_j
                     \text{ for all } 1\le i<R\right)                \tag{14}
$$
for independent fair signs $\zeta_j$. On the left use the reflected slopes. For $R=1$ the first coin suffices. For $R>1$ first require the right move. In the excursion stop slides at the endpoints of $[0,R]$, forcing left after lowering at $R$, and finish on return to zero. This agrees up to the first endpoint hit even for an overshoot. If $N_j$ counts departures, edge $j$ has slope $a_j+2N_j-2N_{j+1}$, with $a_0=-1$. Since the departure at zero occurs once, $N_1\le1$ and $N_{j+1}\le N_j+1$. The finite bounds force eventual return. Edge zero then has slope $-1$, so $N_1=1$.

A right crossing leaves the edge at $+1$, and the first crossing back uses it at $-1$. While the path stays to its right, exactly one departure at the right endpoint of that edge must have changed it, including the possible return departure. This also accounts for a site crossed in transit. Hence zero departure count forces every farther count to be zero. At its last departure an interior site with positive count leaves its right edge finally at $+1$ for a left choice and $-1$ for a right choice. Indeed in the first case any reentry from the left would force another departure by the crossing argument. In the second a return crossing is necessary and cannot stop at the site, and later reentry is again impossible. Assign fresh independent stacks of coins to the sites. Until extinction the relation
$$
                   N_{j+1}=N_j+(a_j-\zeta_j)/2
$$
uses the sign at stack index $N_j$ at site $j$, with plus for left. That index depends only on the profile and stacks strictly to the left, starting at $N_1=1$. Thus the signs are fair independent. Extend them by fresh signs after extinction. Positivity up to $N_R$ is exactly the partial-sum condition, proving (14).

At a deterministic time the event for each fixed direction has unconditional probability at most $1/\sqrt R$. The difference of the two fair walks divided by two has steps $-1,0,1$ of probabilities $1/4,1/2,1/4$. Reflecting after the first hit of $-1$ and using symmetry gives the survival probability as the sum of endpoint masses at zero and one. At time $j=R-1$ each is at most $4^{-j}\binom{2j}{j}\le1/\sqrt{j+1}$, the latter by the ratio $(2j+1)/(2j+2)$ and induction. The first coin gives the additional half.

For integers $m'\ge2$ and $N=2m'-1$ run $(m')^2$ entries. Begin a new segment whenever displacement from its start reaches at least $m'$, and use positions relative to the start plus $m'$ as ranks in $[N]$. At an entry the two outward slope strings of length $N$ form its type. The two events (14) for $R=2m'$ suffice for strict order throughout the remaining segment, since reaching this distance already forces exit. To count the number $L_0$ of segments, put $h=\lfloor m'/2\rfloor$. For a completed right exit take the $h$ unit cuts immediately to the right of the segment start. At each last right crossing through exit the departure position is at least $h$ short of the exit and all subsequent positions through exit are strictly higher. Thus the distance-$h$ event in (14) holds at that departure. A step serves at most its jump magnitude $J_t$ cuts. Left exits obey the reflected statement. Charged steps of different segments are disjoint. With $l=\lceil\log_2 m'\rceil$, splitting at $J_t=l$ bounds the expected contribution at each deterministic time by $2l/\sqrt h+2(l+2)2^{-l}$ from the geometric tail. Consequently
$$
 \mathbb E L_0\le1+O((m')^2(1+\log m')(m')^{-3/2}).
$$

Mix possible segment starts and slope windows of radius $4m'$ with their occurrence probabilities divided by $\mathbb E L_0$. From such a window simulate the segment with fresh coins until exit or exhaustion of the remaining finite time budget. The window suffices for truncated slides and entry types, and future coins are independent given a deterministic start time, its start event and its window. This gives one finite word whose mean equals $(m')^2/\mathbb E L_0$ and whose expected type counts are the sum of the deterministic-time type probabilities divided by $\mathbb E L_0$. Thus its log mean ratio is at least $3/2-o(1)$ and its count distribution consists of two independent fair strings. In (1) take two independent copies of the tilted law. Entropy costs add and each guard sees only one string. Equations (13), (14) and the spreading lemma give (2) with
$$
       a=3/2-\theta^2K,\qquad r=1/2-(\theta-1/2)K,\qquad e=1+r .
       \tag{15}
$$
In particular $a>1$ and $r>0$. The actual walk uses fair direction coins throughout.

### 6. From random words to the original score

#### 6.1. The prior

Fix the horizontal word in (2). Use a vertical word on $P_y$ ranks with no repeated letter, guard $\tau$, and mean at least $4m$. By the bounded-continuation lemma take a vertical law of length at most $m$ and mean at least $m/2$. At each node draw a horizontal word and a separate independent copy of this vertical law for each horizontal rank. For the $j$th arrival of a rank take its $j$th vertical letter, omitting that child if none exists. Omission is decided from the trace at that point. If a rank is visited $l\le m$ times and its independent vertical length is $Z$, then $\min(l,Z)\ge lZ/m$. Thus the actual mean number $\bar\mu$ of children is between $\mu/2$ and $\mu$, and the maximum is at most $H$. The pairs of ranks are distinct on each realization. Finish each independent child subtree before querying the next sibling. At depth $D\ge1$ the mean number of visited leaves is $M=\bar\mu^D$ by conditioning on the counts, and at most $H^D$ are visited.

Write
$$
 \delta=\min\{\rho/(2n),\tau/(2P_y)\},\quad
 h_i=(\delta/\rho)^i/8,\qquad l_i=\delta(\delta/\tau)^i/8 .
$$
Take horizontal and vertical root intervals starting at $1/8,1/4$ of lengths $h_0,l_0$. For a parent starting at $a$, horizontal child rank $j$ starts at $a+2(j-1)h_i$ and has length $h_i$ at level $i$. Use $l_i$ in the vertical rule. They fit and different ranks leave gaps at least the child length. Use the two leaf midpoints $x,y$ as the first two probabilities, and $1-x-y$ as the third. We have $1/8\le x\le1/4$, $1/4\le y\le3/8$. Conditional on the complete active schedule, draw independent categorical outcomes for $L$ dates per leaf. At the end pad to the known horizon by repeating one independently uniform vertex. The schedule and outcomes can all be drawn in advance. Future word choices and the padding vertex remain undisclosed.

It suffices to prove a bound for $C=\mathbb E\sum_q\|B_{\rm active}(q)\|_1$. Indeed at an old price, a negative coordinate stays at least as negative in padding unless the corresponding vertex was drawn. Every ledger sums to zero across coordinates, so the norm is twice the total negative mass. Taking expectation over the padding vertex gives $\mathbb E C_T\ge 2C/3$, including empty padding and any subsequent policy. Freeze the private forecaster tape. The finite full tree of schedule and outcome prefixes then has only finitely many distinct exact price labels. All bounds below are uniform in that tape.

At any reached child, the unused horizontal continuation of its parent retains its original conditional law given its horizontal trace. This holds through completion of the child's subtree because vertical choices and descendant randomness are independent of that continuation. Thus all horizontal tests for a specified side through level $i$ succeed with conditional probability at least $\rho^i$ and give strict comparison at the first divergence. We use the **entire** horizontal word before omissions. For each vertical test use the whole remaining vertical word at the corresponding horizontal rank. If its actual directional success probability at the current prefix is $p'\ge\tau$, intersect that success with a hidden independent mark of probability $\tau/p'$. Use a separate mark per visited child and direction, shared by all its descendants. Conditional probability is then exactly $\tau$. Along any visited path the joint probability through level $i$ is $\tau^i$ even given the trace through any descendant leaf. Only the corresponding reached prefix of each unfinished ancestor has been exposed, and the laws at the different nodes are independent. The marks never affect the game. In particular one must use the conditional law at the reached entry, not the unconditional sign marginals.

#### 6.2. Mismatches and drift

Conditional on the schedule put $w_t(q)=\Pr(q_t=q\mid\text{schedule})$. The expected increments at this exact label are $w_t(q)(p_t-q)$ by predictability and independent innovations, where $p_t$ is the scheduled mean. Their cumulative sums are called mean balances. Through each completed subtree these weights use only its already generated trace and that of preceding play, because all continuations give the same law of previous outcomes and disclosed signals. The expected sum of terminal mean-balance norms is at most $C$ by convexity.

For a scalar mean balance $B$ across a block let $e'=B'-B$ and $d=\operatorname{sign}(e')$, with plus on ties. Then
$$
 U=(dB')_+-(dB)_+\ge0,\qquad 2U=|B'|-|B|+|e'|.
$$
Fix a fair sign $d_0$ independent of all schedules and all hidden marks for proof tests. For the first coordinate take full level-$i$ subtrees as blocks. Select an increase if $d=d_0$ and all $i$ horizontal tests succeed for $d$. The amount and sign are fixed through the subtree, so each positive increase is selected with conditional probability at least $\rho^i/2$. A positive increase implies at least one used mean on that side of the price. At first divergence every later active mean is on that side too. From the first selection for a price the other increases of the same positive part are nonnegative, so selected increases sum to at most the terminal magnitude. Summing the identity telescopes the absolute changes to a nonnegative remainder. Consequently
$$
 C\ge(\rho^i/4)\mathbb E\sum_{q,\,\text{level }i\text{ blocks}}|e'| .
$$
Let $m_i$ be the expected active mass at distance at least $h_i/3$ from its level-$i$ horizontal interval in the first price coordinate. These prices are on one side of the entire block. Their aggregate absolute drift is at least $h_i/3$ times their mass, giving
$$
                    m_i\le96 C\delta^{-i}.                         \tag{16}
$$

Let $D_y=\mathbb E\sum_{t,q}w_t(q)|p_{t,2}-q_2|$ over active dates. Take the vertical increases at leaf blocks. Exclude a leaf-price pair if there is a first horizontal mismatch at level $i$ as in (16) and $q_2$ lies in the vertical parent interval at level $i-1$. Its increase is at most its absolute drift, bounded by $l_{i-1}$ times mass. The total excluded increases have expectation at most $B_0=\sum_i l_{i-1}m_i$. Select remaining increases if $d=d_0$ and the full vertical test succeeds. Their expected sum is at least
$$
                     (\tau^D/2)(D_y/2-B_0).                         \tag{17}
$$

Fix a schedule, marks and price, and start at its first selected positive increase in leaf $a$. If no selection occurs there is nothing to bound. A later decrease of the $d_0$ positive part can occur only at a leaf $b$ with $q_2$ between the two means. At their first divergence $i$, equal horizontal ranks imply that $b$ uses a later occurrence from the same vertical word. The success at $a$ then rules out opposition. For different horizontal ranks the price must have matched $a$ through level $i$, since an earlier or current mismatch would have triggered exclusion using the common vertical ancestor interval. The gap forces a mismatch at $b$ at level $i$. Its decrease is at most $l_{i-1}$ times its mass. Moreover the first $i-1$ vertical tests at $b$ must have succeeded for $d_0$ since they are the same tests as at $a$. For an upper bound retain only that necessary event and the mismatch at $b$. Count each $(b,q,i)$ at most once. The shared tests have conditional probability $\tau^{i-1}$ given the trace through $b$ and $d_0$, when the mass and mismatch are known. We have dropped the condition on the first selected leaf before taking this conditional expectation. Thus selected increases sum in expectation to at most $C+B_1$ with
$$
 B_1=\sum_{i=1}^D\tau^{i-1}l_{i-1}m_i\le12 DC,\qquad \tau^D B_0\le B_1.
$$
Here $\tau^{i-1}l_{i-1}=\delta^i/8$. By (17),
$$
                  D_y\le(4+72D) C/\tau^D.                          \tag{18}
$$

#### 6.3. Noise at exact prices

For each visited leaf take the set of prices with coordinates within distances strictly less than $h_D/3,l_D/3$ of its two intervals. These sets are disjoint on the schedule by the gaps at first divergence. Expected mass missing its own set is at most
$$
 m_D+3D_y/l_D\le (192+1728D) C\delta^{-D-1}.                        \tag{19}
$$
Suppose this mass is at most $ML/16$. Fix the complete schedule. The total centered class-two outcome sum on a leaf has variance $v=L y(1-y)\ge3L/16$, and fourth moment $3v^2+v(1-6y(1-y))\le3v^2$ by expansion of independent Bernoulli increments. Hölder interpolation gives expected absolute value at least $\sqrt{v/3}\ge\sqrt L/4$.

For each visited leaf $i$ let $a_{it}$ be the indicator that the exact price on active date $t$ belongs to its set, and $S_i(u)=\sum_{t\le u}a_{it}(Y_{t,2}-p_{t,2})$ on active dates. These are martingales conditional on the schedule since the masks are predictable there. Write $Z_i$ for the increment on its own block. The difference from the full centered sum has conditional second moment at most one quarter the expected missed mass there, by orthogonality. Summing and using Cauchy–Schwarz over schedules and leaves yields
$$
 \mathbb E\sum_i|Z_i|\ge M\sqrt L/4-\tfrac12\sqrt{M\cdot ML/16}
                  =M\sqrt L/8 .
$$
Both block endpoints are deterministic given the schedule. Each endpoint martingale value is a conditional expectation of its value at the active end. The sum is thus at most $2\mathbb E\sum_i|S_i(\text{end})|\le 2(C+D_y)$ by the triangle inequality. The latter estimate expands the sums over **the original individual price labels** and uses disjointness. The sets are masks for bounding noise. No price is changed and no grouped score is substituted for $C_T$. In particular the proof pays $\tau^{-D}$ in (18). A contrast perpendicular to one local drift need not be perpendicular to any later drift at the same price.

Choose $L=\lceil(\tau/\delta)^{2D}\rceil$ and assume $T\ge2(H\tau^2/\delta^2)^D$, which covers all active dates. Since $\tau/\delta\ge2$, in the high-miss case use (19) with mass above $ML/16$, and in the other use (18) with the noise bound just proved. Both give
$$
 C\ge\frac{\delta}{30720(D+1)}(\bar\mu\tau^2/\delta)^D .             \tag{20}
$$
Indeed $16(192+1728D)\le30720(D+1)$ and $16(1+4+72D)\le30720(D+1)$. This proves the finite transfer.

### 7. Endpoints, exact arithmetic and all horizons

Use the first 20 terms of $2\sum_{j\ge0}z^{2j+1}/(2j+1)$ for $\ln x$, $z=(x-1)/(x+1)$, after binary reduction to $1\le x\le2$. The tail is at most $2z^{41}/(41(1-z^2))$. Normalize with directed bounds on $\ln2$, restoring binary shifts. Round individual lower/upper binary logs down/up at $10^{-14}$ and final visit/space/guard per-digit charges down/up/up at $10^{-12}$. For the positive and negative terms in $F'$ divide by opposite directed endpoints of $\ln2$. The integer enclosures, in units $10^{-12}$, are

* Row 1: 218162683573, 1078979219346, 33636807474.
* Row 2: 222998487403, 1080131644240, 34582260713.

Write $s(z)$ for the chord of §2 through the resulting two normalized points. At $K_0=16/41$ and $K_1=50000/124747$, respectively, $z=(a-1)/e$ equals $1/5$ and $68497/349241$. Both lie on the chord. With $U=a/e-2s(z)$ the two floors of $10^{10}(1+U)/(2+U)$ are $6492479112$ and $6491272228$. All intermediate $K$ satisfy the same lower comparison: $e>0$, and clearing $e$ in the chord and power comparisons leaves affine functions of $K$. The word construction makes no assumption that the limiting $K$ is an endpoint.

Use $e\log_2 n$ of vertical combined budget for the chosen horizontal seed. The logarithm of its needed count is $(a-1+o(1))\log_2n$ from (2). Section 2 supplies that count, guard charge at most $(s(z)+o(1))e\log_2 n$, and combined charge at most $(1+o(1))e\log_2 n$. Cover the constant factor $4m$ or any $o(\log n)$ shortfall using $o(\log n)$ copies of the distinct three-rank word consisting of the middle then a uniformly chosen extreme (positive guard and mean two). Apply bounded continuation in §1. Extract a subsequence with $-\log\tau/(e\log n)\to s_0\le s(z)$. In the minimum defining $\delta$ the horizontal term fixes $-\log\delta/\log n\to e$, and $\log\bar\mu/\log n\to a$.

In (20) choose the greatest affordable integer $D$. For fixed finite seeds it differs from $\log(T/2)/\log(H\tau^2/\delta^2)$ by less than one for all sufficiently large $T$. As the seeds enlarge the achievable power before the $D+1$ factor tends to
$$\frac{1+a/e-2s_0}{2+a/e-2s_0}\ge\frac{1+U}{2+U}.$$
For every strictly interior power choose fixed finite seeds giving a larger power, then absorb $D+1$ and fixed constants for all sufficiently large horizons. For the finitely many smaller positive horizons the prior of independent fair draws on two vertices gives at least one in expectation: conditional on past and current forecast, the final ledger arrays for the two last labels have distance two. Decrease the common positive constant over this finite set. Taking the supremum of interior powers gives the stated liminf, not a constant at that endpoint. This proves Theorem A.

### 8. A continuous-family obstruction for the proof, not for calibration

**Precisely what is bounded.** Use peak-walk rates $a=3/2-\theta^2K$, $e=3/2-(\theta-1/2)K$, $1/2\le\theta\le1$, and the two-coordinate transfer $U=a/e-2s$, power $(1+U)/(2+U)$. The vertical construction uses a finite set of hidden return biases $x\in(-1/2,1/2)$; extra finite bookkeeping is allowed. The center has one occurrence, resets to return bias zero and supplies a fair sign. For a state (or predetermined history) let $d\ge0$ be an arbitrary sign gain with $|x|+d\le1/2$. On side $t=\pm1$ the conditional *mean next return bias* is $x+td$. There may be mixing over active successor states and inactive terminations, the latter represented by their terminal sign bias $\pm1/2$. Expected active flank-child counts are the corresponding probabilities including the fair factor $1/2$. These rules cover clipping plus activation in §2. Use the advertised product directional witness: center log guard cost in direction $s$ is $-\log_2(1/2+s x+d)$, flank cost zero, with bounded terminal terms. The two-sided cost covers the larger of the two averaged directional costs. Count the visits by path entropy/expected child multiplicities as in §2. The charged mean log spatial cost $R$ is at least one bit per digit. The central widths and flank allocations of §2 meet this condition for all reflection-symmetric state-dependent $0<\lambda\le1/2$ with centered fair child, independent activation and unchanged conditional path geometry: on center the cost is at least one; on flank $J=(1-\lambda Z)/2$ has $\mathbb E J\le1/2$ since $\mathbb E Z\ge0$, and Jensen applies. Here $\mathbb E[US]\ge0$ follows by the same induction as §2 with $2d\ge0$. More generally one may simply assume the mean cost condition. We do **not** replace a different spatial allocation or a different path tilt by one satisfying it.

**A one-step potential.** Set $b=3/50$, $r=1/24$, $q=5/2$, $V(x)=1-4x^2$. It vanishes at the two terminal sign biases. Jensen for concave $V$ gives an upper bound on the expected *sum* of the active flank potentials (both sides together):
$$\tfrac12[V(x+d)+V(x-d)]=V(x)-4d^2.$$
It is legitimate to insert the omitted terminal contributions because they are zero. Set $v=V(x)$ and $G=(1/2+d)^2-x^2=v/4+d+d^2$. We claim
$$ G^{5/2}\le r v+4d^2,\qquad r<2^b-1. $$
Indeed $4d(1-d)\le v\le1$. At the left endpoint $G=2d$ and $(2d)^{5/2}\le4d^2$. At the right endpoint we need $(1/2+d)^5\le r+4d^2$ on $[0,1/2]$. After setting $d=y/2$ the quintic difference is strictly positive by the degree-five Bernstein test of §4 (22 terminal squares, depth 3; second coordinate unused). The difference of the convex function of $v$ and the affine right side is at most the larger of its endpoint values. Finally $(25/24)^{50}<8$ by integers. Since the center resets to $V(0)=1$, this establishes the row super-solution
$$G^{q}V(0)+\sum_{\rm active\ flank\ a} b_a V(x_a)\le 2^b V(x). \tag{24}$$
It holds for any such $d$, not only the selected integer jumps or the CUDA grid.

**Counting consequence.** Normalize the nonnegative terms on the left of (24) (or retain them as a subprobability after dividing by its right side). For any auxiliary path probabilities $Q_a$, the log-sum inequality gives
$$\sum_a Q_a\log_2(b_a/Q_a)
\le b+Q_0 q\log_2(1/G)+\log_2 V(x)-\sum_a Q_a\log_2 V(x_a).$$
This includes the center $b_0=1$; zero-mass branches are omitted. The last two terms telescope. For any fixed finite state set with positive $V$ on active states, endpoint logs are bounded and disappear per digit at large depth (or cancel identically in stationarity). The center term is five times the mean of the two sign guard costs. Thus for the certified per-digit rates $w\le b+5S\le bR+5S$. For independent products, mixtures in budget, or grouping $L=2,3,4,6$ consecutive steps **without changing the witnesses or accounting**, (24) iterates with factor $2^{Lb}$, so the same inequality holds. For a sequence of larger state sets the stated conclusion applies to stationary laws or the order of limits keeping each finite state set fixed first. It does not cover state spaces for which a nonstationary endpoint term stays linear.

**Finish.** With combined budget $R+S$, meeting $z=(a-1)/e$ necessitates $s\ge(z-b)/(5-b)$: $w/(R+S)\le b+(5-b)S/(R+S)$, also valid with slack from unused budget when expressed in absolute bits. Let $\beta_*=64991/100000$, $u_*=(2\beta_*-1)/(1-\beta_*)$, $D=u_*(5-b)-2b$, $E=3-b$. It suffices that $De-Ea-2>0$ to force $U<u_*$. From §3, $1/(2+\theta^2)\le K\le1/2$ without the benefit of any potential. The expression is affine in $K$; at the low endpoint multiply by $2+\theta^2$ to obtain
$$ (3D/2-E/2-2)\theta^2-D\theta+7D/2-3E-4. $$
At the high endpoint it is
$$ (E/2)\theta^2-(D/2)\theta+7D/4-3E/2-2.$$
Both leading coefficients are positive. Their discriminants respectively equal $-37857073/9065311250$ and $-6952865727/18130622500$. This proves the strict family barrier. It is loose, and no equality or optimal threshold is asserted.

**Outside the theorem.** Macroblocks with fresh joint witnesses that need not return the sign at each center, different horizontal visit/guard rates, tilts with a reduced spatial bill, or a ledger bound better than the $2s$ subtraction need not obey this obstruction. A coordinate-wise response to the realized forecast is not a valid route outside it: such a process changes the adversary in the game. Numeric pressure optimization does not upper bound the game, nor does failure at 0.650 establish an adaptive/oblivious separation.

### 9. Sharpening the wall, even with free centers

**Theorem C (stronger than B).** Retain the posterior, witness, visitation and horizontal/ledger assumptions of §8. Now allow *zero* charged space at every center, requiring only that the total spatial rate $R$ cover the auxiliary frequency of active flank digits. In particular a bias-symmetric centered-anchor geometry of any fixed widths $0<\lambda_i<1$ works under the same conditional path law: each center costs nonnegative space, and conditional on each side Jensen gives a flank charge at least one bit as above. There is no $\lambda_i\le1/2$ requirement. Every power certified by this template is strictly less than **$6497/10000$**.

Use the same $V,v,G$, now with $q=11/4$, $b=81/2000$, $r=711/25000$, and $L=1+r<2^b$ (integer powers). We prove the sharper discounted row
$$G^q V(0)+2^{-b}\sum_{\rm active\ flank\ a} b_a V(x_a)\le V(x).$$
It is enough to prove $L G^q\le r v+4d^2$ and $G^q\le v$, since then the same first inequality holds with $2^b$ replacing $L$ and $2^b-1$ replacing $r$. By convexity in $v$ check both at its endpoints $4d(1-d)$ and $1$. At the smaller one $G=2d$, $G^q\le4d^2\le v$, which proves both. At $v=1$, $G^q\le1$ immediately. For the other test set $y=2d\in[0,1]$, square the nonnegative sides, and check
$$H(y)=(r+y^2)^2-L^2[(1+y)/2]^{11}\ge0.$$
It vanishes at $y=1$. After division by $1-y$ the polynomial is strictly positive by exact Bernstein subdivision, degree $(10,0)$, 94 leaves, maximum depth 5. For reproduction, the power coefficient of $y^i$ in the quotient is the prefix sum of the power coefficients of $H$ through $i$ ($0\le i\le10$); multiplication by $1-y$ is also checked identically.

The same log-sum inequality and telescoping give $w\le b\,p_{\rm flank}+2q S\le bR+2qS$. The difference from §8 is deliberate: **only flanks pay** the $b$-discount. For a vertical normalized budget this gives $s\ge(z-b)/(2q-b)$. To test $\beta_*=6497/10000$, set $D=u_*(2q-b)-2b$, $E=2q-b-2$. The same two endpoint quadratics in §8 now have positive leading coefficients and discriminants respectively $-41884974147/24542018000000$ and $-25545138717853/49084036000000$. They prove the claimed strict ceiling for all allowed $\theta,K$. For fixed-product grouping the row inequality iterates by positivity at every history, with discounts on the actual flank digits. Neither the numerical grid nor an assumption about how closely the potential LP approached its optimum is used. There is still a nonzero gap between this method ceiling and our proved lower exponent; neither equality nor a game upper bound has been established.
