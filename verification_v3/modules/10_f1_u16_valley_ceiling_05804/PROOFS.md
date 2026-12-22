# Scout 16: an occupation bound for the public fair peak tree

## 1. Precisely which ceiling?

Write W17 for the supplied `ref_proofs/LB_W17_5COORD_PROOFS.md`. We take the inequalities and polynomial positivity established there as premises; this is not a fresh audit of its Gaussian coefficient files. Set
$$
 q=1250/1049,\quad s=2q-2=402/1049,\quad a=7/4-q=2343/4196.
$$
Thus $1/2<a<3/5$, $3/2-2a=s$, and $g(s)=1-1/(2q)=1451/2500$.

Use the finite interval I={1,...,n}, including the edges to sites 0 and n+1. Mark any fixed starting site c, give it the peak slopes +,-, and pick the remaining n-1 slopes independently and fairly. **Reveal the profile**. At each peak emit its site, lower it by two, then choose a side by a new fair coin and slide uphill to the next peak. Stop before emitting the first site outside I. One may truncate slides on exit. Let Z(n,c) be the sum of reach times the q-th power of the product of the two exact conditional strict-suffix probabilities, including empty suffixes. The histories may be expanded into a tree or merged into the Markov state; here the probabilities agree.

**Asymptotic theorem (using W17 §8).** Uniformly in c, $Z(n,c)\le n^{s+o(1)}$. This also holds with an arbitrary *deterministic* cap H on word length, uniformly in H, and for an independent publicly chosen mixture of initial sites/caps. For the natural exit tree without early truncation, the same bound holds with an ordinary simple-walk bridge conditioned on equal endpoint heights (on admissible parities). For clarity, a one-point distribution on a *chosen landscape* is not an iid initial law.

Consequently the fixed-point **rate** threshold $\inf\{u:\limsup_n \log(\sup_{c,H} Z_u(n,c,H))/\log n\le u\}$ has g at most 0.5804 for that iid family. Exponents u between 0 and 1 parameterize q(u)=1+u/2 in this definition. This does not show $Z_s(n,c,H)\le n^s$ at every n; indeed subpower factors are retained. W17 §1 defines its threshold using *all finite constraints*. A single overshoot there can be tensorized in the **larger** class (§7). Tensorization is not known to preserve the single stationary peak construction. No identification of these two meanings of g is made.

## 2. W17's direction; geometry of the exact suffix

Equation (1) of W17 §2 is a **lower** bound on a supremum over finite probability trees, not an upper bound on a specified tree. Equation (3) is an equality for two equal-radius auxiliary excursions under the deterministic-time stationary profile. It is not an equality at the randomly selected arrival of a finite word. The factor $1+\log m$ does not affect the polynomial exponent, but discarding it does not reverse any implication. Equation (21) of §8 as stated is for a fixed compact OU event, not an upper bound on an unrestricted walk moment; constant dependence matters in decompactifying.

At peak i let $d_-=i-1,d_+=n-i$. Write L,R for the exterior slope strings in the two *outward* orientations, of lengths $d_-,d_+$. Exclude the two fixed central slopes. For a sign string B let $F(B)=\Pr_V[V_j\le B_1+\cdots+B_j,1\le j\le |B|]$, with V a fresh simple walk. Let $A(B)$ mean that B consists entirely of + signs (including an empty B). The **exact** uncapped conditional law at a state is
$$
 p^+=\begin{cases}1&A(L),\\F(R)/2&\text{otherwise},\end{cases}
 \qquad
 p^-=\begin{cases}1&A(R),\\F(L)/2&\text{otherwise}.\end{cases}                 \tag{2.1}
$$
In fact the hill on the opposite side after lowering has no intervening peak just when A holds. If the right excursion ever crosses back through i before exiting right, the left slope incident to i has not changed since the initial lowering; i cannot be a landing peak on this first return. The slide must continue up the untouched opposite hill to its first peak or out of I. Thus, if the left hill is empty, even a first left choice or a later first return exits without a forbidden emitted letter. If it has a peak, a left first choice or first return gives a forbidden letter. Success is then exactly the event of W17 §2.2 with radius $d_++1$, proving (2.1); reflect for the other sign. The future randomness in the two probabilities need not be coupled: these are two conditional numbers at the *same* state.

## 3. The exact arrival law, by time reversal

Use the unnormalized measure $\pi(i,M)=2^{-(n-1)}$ on each pair of a peak i and compatible binary slope mask M. It has mass one at each location. Let K be the substochastic transition matrix of the killed forward chain. With respect to $\pi$ its transpose $K^*$ chooses a side fairly, slides **down** from the *current* peak to the nearest trough, raises that trough by two and marks it; an exit is killed. Indeed this undoes the swap of one +,- to -,+ and the intervening hill is monotone. Each forward edge has exactly its inverse with weight 1/2. Equivalently on the whole line $ (h,i)\mapsto(-h+2\mathbf1_i,i)$ conjugates this reverse chain to the forward chain. Thus viewed from the peak at deterministic times its exterior signs are iid under an iid start by W17 §2.1. There is no assertion of reversibility of the forward rule itself.

Write $G^*_{c}(i,M)=\sum_{t\ge0} (K^{*t}\mathbf 1_{i=c})(i,M)$, the expected number of visits to c before killing in the reverse chain **started at (i,M)**. The exact forward occupation mass is
$$
 \mu_c(i,M)=\pi(i,M)G^*_{c}(i,M).                                      \tag{3.1}
$$
This follows by transposing each finite power from initial measure $\pi\mathbf1_{i=c}$. In particular the joint *arrival* distribution of $(p^+,p^-)$ is the pushforward of (3.1) through (2.1), normalized by the expected word length (or restrict to a site and divide by its expected visit count). It is not the pushforward of a product of unweighted fair-ray laws. A common absolute height cancels from all the slope formulas; the occupation weight and the opposite-side exit exceptions do not cancel.

For a deterministic cap H, there is an equally exact time-indexed joint law. Fix a comparison site x and sign d. Put $U_0^{x,d}\equiv1$ and
$$
 U_{h+1}^{x,d}(z)=1-(K\mathbf1)(z)+
 \sum_{w:\,d(i_w-x)>0}K(z,w)U_h^{x,d}(w).
$$
At time $t<H$ the unnormalized mass of z is $\pi(z)(K^{*t}\mathbf1_{i=c})(z)$. Push it through $(U_{H-1-t}^{i_z,+}(z),U_{H-1-t}^{i_z,-}(z))$, sum over t, and normalize if a probability measure is wanted. This is exact even on the final entry; the argument in §6 bounds its moment without assuming a product law.

Here and below n sufficiently large is understood; finitely many smaller values can be absorbed in constants for **rate** bounds. Either killed chain has at most $C n^2$ interior states along any sampled path counting multiplicity: the height at each interior site stays within its distance of the fixed exterior height at 0, and all changes at a given site have the same sign and size two. For the reverse rule the initial visit is counted separately. The final exiting slide does not alter an exterior anchor before our count stops.

**Typical reverse Green bound in integrated form.** Given any B>0, for every $0\le f_i(M)\le1$,
$$
 \sum_M\pi(i,M)G^*_{c}(i,M) f_i(M)
 \le C_B\sqrt{n\log(n+2)}\ \mathbb E_{\pi_i} f_i + O_B(n^{-B}).          \tag{3.2}
$$
The initial state here has a fixed *reverse* site i and random mask with law $\pi_i$. Extend it outside I with independent signs, and couple to the unrestricted reverse walk. Except on an event of probability $O(n^{-B-3})$, for every deterministic time up to $C n^2$, every height within distance n+2 of the current peak differs from peak height by at most $C_B\sqrt{n\log(n+2)}$. Use deterministic-time stationarity, union over sites and times, and the fair-sign bound $2\exp(-u^2/(2l))$ for l signs $from (\cosh t\le e^{t^2/2})$; the central edge costs only a constant. This is also valid at the random last interior visit because the event is simultaneous. Up to then anchor 0 is unchanged, and both c and 0 are in the controlled window at the first and last interior times. The total height increase at c, twice its number of reverse arrivals apart from its possible initial mark, is therefore $O(\sqrt{n\log n})$. On the exceptional event bound the count by $C n^2$. Multiplication by a nonnegative f at the initial reverse state proves (3.2). **Not** a uniform Green bound for each fixed mask.

## 4. Taking §8 from compact OU to the unrestricted discrete order moment

Here $S_N(q)=\mathbb E_U F(U_{1:N})^q$ for a simple-walk upper sign string. We prove $S_N(q)\le N^{-a+o(1)}$, not a matching lower bound.

**Compact constants.** The last paragraph of W17 §8 derives (21) with prefactor at most $(\max H/\min H)^v$ on $[e,K]^2$, $v=q/2$. The $O_{e,K}(\Delta^{3/2})$ errors vanish by first taking the mesh limit for each fixed triple e,K,T; no uniform mesh error in the triples is required. In §8.2, $H(r,u)=ru(r+u)^{k-2} w(4ru/(r+u)^2)$, $k=10-14g_0\in(1,2)$; w has finite positive min and max on [0,1] by its certificate. Hence for fixed $0<e<1$ the prefactor grows only polynomially in K: maximum at most $C K^k$, minimum at least $c e^2(2K)^{k-2}$. This extra quantitative observation is essential. Put $K=T+2$; probability of either $|X+Y|$ or (|X-Y|) reaching K in [0,T] is $O((T+1)e^{-cK^2})$ by splitting into unit intervals, Gaussian starting tails and the OU Brownian representation plus reflection. Since $q>1$, the q-th moment of a conditional probability of this exceptional event is at most its ordinary probability. Thus with stationary independent X,Y,
$$
 \mathbb E_X\Pr(X-Y>e\ \text{on }[0,T]\mid X)^q \le e^{-aT+o_e(T)}. \tag{4.1}
$$

**Small negative gaps.** For fixed $0<e<1$ relax the event to $X-Y\ge-e$. Shifting the entire independent lower OU path down by (3e) turns this into an event with gap strictly above e. For any fixed $p>1$, conditional Hölder bounds its original probability by the unshifted strict-gap probability to power $1/p$, times $\exp(V/(2(p-1)))$, with $V\le9e^2(1+T/4)$. Indeed on a mesh of step d the norm-squared of the shift in independent standard innovations is $9e^2[1+\sum(1-e^{-d/2})/(1+e^{-d/2})]$, at most the asserted value. The Gaussian density likelihood has the stated Hölder norm. The bound extends to the full path by increasing nested meshes: for example use shifted closed gap $\ge2e$ on the mesh and then continuity to get a subset of gap $>e$. This works for each fixed continuous X. Raise to q, average, and use concavity of power $1/p$ on the q-th moment. The relaxed rate is bounded above in log mass per time by
$$
             -a/p + 9q e^2/(8(p-1)).                                    \tag{4.2}
$$
Choose $p=1+e$, finally let e decrease to zero. This compares *conditional* moments without substituting an annealed gap event.

**Coupling with polynomially negligible exceptional probability.** For N large put $M=\lceil(\log N)^{16}\rceil<N$. On each of two independent Brownian motions mark the first successive displacements of size one as in W17 §5.2. The embedded signs are fair iid; the iid durations have mean one and an exponential tail (proved there). For every integer $M\le j\le N$, the clock differs from j by at most $j^{3/4}$ except with probability $2\exp(-c j^{1/2})$, by applying the exponential Markov bound to centered durations at parameter proportional to $j^{-1/4}$ $their log mgf is (O(t^2)) near zero$. On the interval of radius $j^{3/4}+2$ around j, Brownian motion differs from its value at j by at most $j^{7/16}$ except with probability $C\exp(-c j^{1/8})$, by reflection on both sides. Union over j and both drivers costs $O_A(N^{-A})$ for every fixed A. Therefore on good paths, discrete order at all j implies $B_1(t)-B_2(t)\ge-e\sqrt t$ on [M,N] once N is large for fixed e. This uses the nearest integer j and at most a constant times $j^{7/16}$ error per path. Crucially, each coupling is performed only within its own driver. For fixed upper Brownian driver, average over the lower: the conditional discrete order probability is bounded by the relaxed Brownian one plus the upper bad indicator and the lower bad probability. Its distribution on the left is exactly the original conditional order probability (the upper sign string is fixed there). Raise to q using $(x+y+z)^q\le3^{q-1}(x^q+y^q+z^q)$, then average. This justifies the coupling for **fractional** moments.

Under $t=M e^u$, the independently normalized $B_j(t)/\sqrt t$ have the stationary OU law of the reference on duration $T=\log(N/M)\sim\log N$; their values at M are independent normals after normalization. Apply (4.2) and then send e to zero. This proves
$$
              S_N(q)\le N^{-a+o(1)}.                                   \tag{4.3}
$$
Equivalently $S_l(q)\le C_\epsilon(1+l)^{-a+\epsilon}$ for each fixed $\epsilon>0$. We do not read this upper transfer from W17 §5, whose transfer was in the other direction.

## 5. Spatial boundaries and the full exit tree

On every forward sample path the number of visits at site i is at most $1+\min(i,n+1-i)$: the height drops by two at every departure, and its distance from the nearer fixed exterior height never exceeds the distance to that exterior site. Hence sites at distance $O(\log n)$ from either edge contribute at most $O(\log^2 n)$ to Z, even with no restriction on their suffix probabilities. This deals with empty suffixes and large opposite-side exit probabilities, not by claiming that (2.1) factors there.

For the remaining sites, (3.2) applied to the two monotone-ray exceptions in (2.1) bounds their entire cost by $o(1)$ upon choosing the width of the edge strip to be a sufficiently large multiple of $\log n$, since $\pi_i(A(L))=2^{-d_-}$ and similarly on the right. For all other states (2.1), (3.2) and iid signs under the **reference** law $\pi_i$, not under the **arrival** law, give
$$
 Z(n,c)\le O(\log^2 n)+ C\sqrt{n\log n}\sum_{i=1}^n S_{i-1}(q)S_{n-i}(q).
$$
For $i\le(n+1)/2$ the long factor is at most $C_\epsilon n^{-a+\epsilon}$ and the sum of the short factors is $O_\epsilon(n^{1-a+\epsilon})$, since $a<1$; reflect the other half. Now (4.3) proves the exit theorem. In particular the argument did **not** discard occupation or a possibly singular edge layer.

## 6. Optional deterministic word-length cap (iid initial law)

The cap can increase exact suffix probabilities, so one cannot just delete later summands. Here is a separate argument. Couple to the infinite stationary-in-peak-coordinates forward chain starting at c, ignoring it after exit when computing the word. Caps beyond $C n^2+1$ are redundant. With probability at least $1-O_B(n^{-B})$ the following holds simultaneously for deterministic times through $2C n^2+4$ and dyadic $r\le 2(n+2)$: all heights at distance at most $2r+4$ from the current peak are within $C_B\sqrt{r\log(n+2)}+C_B$ of its height. This follows from the sign bound and union argument of §3. Enlarge constants for small r.

On this good event, a contiguous stretch of arrivals confined to a strip of width r, immediately to one side of a starting peak x with no later visits to x, before return or exit, lasts at most $C'_B r^{3/2}\sqrt{\log(n+2)}+C'_B$. Indeed use x as the fixed anchor after its initial lowering; compare initial and final heights site-by-site to this anchor (the final peak is in the strip), and count the decreases of two at each departure. An unlowered final entry or the initial departure changes the bound by at most a constant. This elementary path estimate replaces any appeal to a meander or a local-time scaling limit.

At an active entry of deterministic time t put $h=H-1-t$ (entries still available after this one). When $h=O(\sqrt{\log n})$ merely charge 1 per time. Otherwise take R the largest dyadic radius no greater than $n$ for which $C'_B R^{3/2}\sqrt{\log(n+2)}+C'_B+3<h$, increasing $C'_B$ if necessary. Apart from the largest dyadic R, the number of such times for a fixed R is $O(R^{3/2}\sqrt{\log n})$. For either side use the excursion of radius $r_\pm=\min(R,d_\pm+1)$. Unless the opposite-side downhill-to-exit exception from (2.1) occurs, a successful capped suffix must reach this directional radius on the initial excursion or remain strictly on the indicated side in a strip of width at most R until the cap. If it exits before the cap in the successful direction it has reached the appropriate radius; a first return yielding an opposite exit is already covered by the exception. The long confinement alternative is impossible on the good event. The coin test for reaching the directional radius has conditional probability $F(\text{first }r_\pm-1\text{ signs})/2$.

Formally the two conditional probabilities are bounded by these ray probabilities plus the fixed-profile exit exceptions plus the conditional probability of failure of the simultaneous good event. Taking products and q-th powers costs at most a constant times the sum of the error probabilities because $u\mapsto u^q$ is q-Lipschitz on [0,1] (or clamp first). Over all t the last error costs $O(n^2 n^{-B})$ by the tower property. For sites within $C_0\log n$ of the boundary the pathwise charge is still $O(\log^2 n)$; on the other sites rare empty-direction hills cost $o(1)$ by (3.2) applied to all-time occupation. No future information is revealed by this proof device.

It remains to sum the truncated-ray products. Put $D\le \min(d_-+1,d_++1)<2D$ into dyadic shells, splitting left and right halves. For $D<R$ we can shorten the tested rays to lengths of order D and R, respectively: the long distance is at least $n/2$, and losing a constant factor in length costs nothing by (4.3). Choose these lengths deterministically for the shell, e.g. $\max(0,\lfloor D/2\rfloor-1)$ and $\max(0,\lfloor R/2\rfloor-1)$, in the relevant orientations. When $D\ge R$ take both of order R. Write $b=a-\epsilon\in(1/2,3/5)$ for sufficiently small fixed $\epsilon>0$.

* For $D<R$ the expected sum on a shell of times and sites is bounded, up to polylogarithmic factors and negligible errors, by
$$
       \min(R^{3/2},D\sqrt n)\,D^{-b}R^{-b}.
$$
The first bound uses the deterministic-time stationary law of the unrestricted chain: drop the killed/history/position indicator, then the two shell-shortened rays at that deterministic time are independent in peak coordinates. The second uses only the all-time occupation (3.2) for at most $O(D)$ fixed sites. These are alternative estimates, not a conditional independence assertion. To see the displayed bound is $O(n^{3/2-2b})$, set $D_*=R^{3/2}/\sqrt n$. The two branches increase then decrease as D passes $D_*$, so the maximum over all positive real D is $n^{b/2}R^{(3-5b)/2}\le n^{3/2-2b}$, also if $D_*<1$.
* For $D\ge R$ use the time estimate $O(R^{3/2-2b})$. On the top R shell the time window might be longer, but $R\asymp n$ and the spatial bound alone is $O(\sqrt n D^{1-b} n^{-b})=O(n^{3/2-2b})$ for $D<R$; for $D\ge R$ use at most $n$ sites times $O(\sqrt n R^{-2b})$.

There are only $O(\log^2 n)$ shells. Sending $\epsilon$ to zero proves the uniform claim. This argument concerns *deterministic* early termination, not arbitrary history-dependent thinning or ending a tree on a favorable observed event.

## 7. Bridges and other genuine trees

The sum of physical edge slopes $a_0+\cdots+a_n=h(n+1)-h(0)$ is invariant under every internal lowering/raising: a swap changes neither sum nor endpoints. For n odd, condition $\pi$ on this sum being zero. The normalization is independent of the peak site because its central signs cancel. The reverse killed kernel remains the same transpose, so (3.1) holds with the conditional reference. In (3.2) the exceptional-event bound survives this conditioning: at its initial reverse site it costs at most $C\sqrt n$ by the central binomial bound for $n-1$ signs, and B in the good-event proof is arbitrary. No bridge stationarity at a deterministic time after unrestricted exit is assumed.

Under the bridge at each fixed site the marginal law on *any fixed subset* of at most $(n-1)/2$ exterior signs has density at most C relative to iid. For each assignment, the chance that the unused signs attain the required sum is at most $C/\sqrt n$ by the central binomial maximum; the denominator is at least $c/\sqrt n$ by the central binomial lower bound (both follow e.g. by Stirling or the Wallis product). Outward sign flips do not affect this comparison. Upper bound the (2.1) ray tests by testing only the first $\lfloor d_\pm/2\rfloor$ signs, and upper bound each exception by checking only that half ray for all pluses. Thus the main term in §5 is bounded by a constant times the same convolution with both lengths halved; the exponential exception bound is still enough. This proves the **uncapped equal-endpoint bridge** result. It allows the genuine shared-height constraint and does not posit independent bridge halves. It does not handle positivity conditioning of a bridge, atypically high endpoint displacements, optimizing an initial profile, or arbitrary conditioning. A Brownian meander/excursion at a selected high local maximum is not the unweighted fixed-time sign law, nor is an invariance principle alone an upper bound for a fractional persistence moment.

Actual finite extensions tested below retain unit slopes, a public initial signal, fresh fair coins and the exact killed DAG; no order-moment surrogate is used for their scores.

1. Condition the initial simple bridge also to have every height nonnegative relative to the left endpoint. Sample this entire admissible discrete excursion before first entry. The nonnegativity is **initial**, not renewed after lowerings.
2. An integer heavy-tail analogue: on each outward ray take iid symmetric jumps $\sigma J$ of a discrete-time Lévy walk, with $\Pr(J\ge l)=1/l$ for $l\ge1$. Lay down $J$ consecutive unit slopes $\sigma$ per jump, clipping at the edge. The primitive vertices are a random-clock embedding; the actual peak tree sees the expanded nearest-neighbor landscape, **not** unmodified Lévy increments on a fixed grid. In the exact row recursion each finished jump of length j and given sign has mass $1/(2j(j+1))$; a censored last jump of available length l has mass $1/(2l)$. Consecutive equal-sign jumps are allowed. This is a finite signal after truncation.
3. Fractional Gaussian example at n=5, center three: take two independent fBm rays, use the signs of their first two unit increments as the two outward signs on each. For $H=(\log_2 3)/2\ne1/2$, neighboring increments have correlation $2^{2H-1}-1=1/2$. The probability of each specified equal-sign pair is $1/3$ and of each specified unequal pair is $1/6$: rotate a two-dimensional isotropic Gaussian and use the angle $\arccos(1/2)=\pi/3$ between the two linear forms. These rational masses specify the **actual** finite tree. This is not a scaling result for unquantized fBm heights; directly lowering a peak by two in real-valued slopes does not preserve the W17 dynamics. More generally any specified rounding/first-hit scheme producing finite sign strings can be used as a public signal and is covered at the enumerated sizes by the *all profiles* upper. No asymptotic law for a fractional hitting skeleton follows.

## 8. Verification, interpretation, and the remaining gap

The accompanying integer/Fraction program independently computes both directional probabilities via threshold recursions on the killed DAG, checks (2.1) at every compatible state for all tested sizes, checks both directions of every reverse edge, evaluates an independent Green identity at n=5, and encloses the fractional-power sums with integer exponentiation and outward rounding. It tests all 67,356 choices of initial site and compatible profile for odd n=3,5,7,9,11,13. It does not machine-verify the asymptotic argument. The per-site n=5 arrival covariance is strictly positive (RESULT.json); even the exact fixed-position joint law is not the product of its marginals. A selected shared height alone would not describe (3.1).

For the public-iid family, no arbitrary initial conditioning is allowed in (3.2). In particular W17's averaging over completed segments in §2.3 can select a start/window with a different prior on masks; that lower-bound argument does not identify it with the fresh iid fixed-center finite word. More specifically, for an initial density w relative to the iid law at c the exact reverse multiplier is the expected sum of w at the reverse visits to c, not just their expected number. Bounded or $n^{o(1)}$ density extends the rate for the uncapped public-law mixture by linearity, but polynomially rare adaptive selections need not obey it. Hidden profiles require pooling directional success masses *before* powers; (2.1) is conditional on the revealed profile. No proof here of a universal finite threshold, an optimal nonstationary or Palm-start threshold, a sharp persistence exponent, or an improved game lower bound. Existing finite lower and upper tests of different models must not be quoted as an interval for an unidentified common g.
