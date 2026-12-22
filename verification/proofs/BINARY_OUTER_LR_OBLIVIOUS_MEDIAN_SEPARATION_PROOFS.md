# A presampled binary prior for strict outer-norm calibration lower bounds

## 1. Statement and quantifiers

Fix a real q>1. On date t≤T a (possibly privately randomized) forecaster, using its previous prices and bits, outputs one real p_t∈[0,1] before seeing y_t∈{0,1}. For an exact price p put B_p=∑_{t:p_t=p}(y_t−p). The loss C is the ordinary ℓ_q norm of this finite ledger, not its q-th power. T is known. An oblivious prior μ is a distribution on complete strings independent of the forecaster's private tape, known to the forecaster but not revealed through any other channel. B=sup_μ inf_π E C, O=inf_π max_y E C. V is the analogous minimax rooted cost against an opponent using public *past* prices and bits but not the current price draw. F uses finite probability-vector forecasts with residual entries ∑_t z_t(p)(y_t−p).

**Theorem.** Let H≥3 be odd, K=2^H−1, J=(H+1)/2,

    A=K J^(1+1/q),   D=H(KJ)^(q+1),   γ=log A/log D.

For all sufficiently large T there is a single explicit prior on strings, independent of π, such that **every** point policy, including a policy tailored to that prior, satisfies

    E C_T ≥ c_(q,H) T^γ / (log(2T))^[4(1−1/q)].

This is a rooted-expectation result, not a constant-probability lower bound. Taking H=2^(ceil(q)+1)+1 gives γ>1/(q+1); any b strictly between these two exponents is certified. For q=2 take H=17: the strict power 336777/1000000 is certified. This is outcome B as defined in the question; it does not identify the sharp exponent or establish O=V. The proof below does not mollify the W26 adaptive source or presample its innovation tape; it constructs a different law.

## 2. The prior, down to the random choices

At depth d≥1 put k=K^d, N=H^d, S=J^d, R=kS, G=R S^(1/q), n=ceil(R^(q+1)). Use d maximal with Nn≤T (for small T the asymptotic claim is vacuous). Partition [1/3,2/3] into k ordered cells of width 1/(3k), half-open except for the last right endpoint. A cell has midpoint θ. Prices outside it are at distance ≥δ=1/(6k); prices in it are strictly left of each later cell midpoint to its right, and strictly right of each midpoint to its left.

Label leaves by their *time-order* addresses i∈{1,…,H}^d in lexicographic order, not by physical price. In any supercell split its physical cells into K equal consecutive groups. Visit the median group, then, after each of the first H−1 visits, use a fresh fair sign to choose the left or right remaining half and visit that half's median. Each visit processes the entire depth-(d−1) subtree inside the chosen group; depth zero is one physical leaf. All signs have independent presampled values indexed by time-order node and child ordinal, regardless of the actual physical group. An H-step median traversal always fits, by K=2^H−1. All visited leaf cells are distinct. No sign is computed from a ledger. The sign after a child first affects the schedule *after* that entire child, including any zero-length leaves.

Independently for each leaf draw its length L: with probabilities 1/3,1/3,1/3 take respectively 0, n, or uniform on {0,…,n−1}. Presample n iid Bernoulli(θ) bits for that leaf, using independent uniforms independent of all lengths and signs, with θ determined by the geometry. Use the first L bits. This produces a board of duration at most Nn. For i let a_i count its nonfinal coordinates (coordinates <H), h_i=2^(−a_i). Then ∑_i h_i=(1+(H−1)/2)^d=S.

Independently choose one of two stops with equal probabilities: stop at the end of the whole board, or choose an address I with probabilities h_i/S and stop at the end of that leaf. Pad from the stop to T by repeating a single independent fair bit. Reveal only successive bits to the policy. This is a distribution on strings before *any* forecast is made. In particular, a duration, the stop branch, a physical mean, and a forthcoming sign are not side information. Its construction has no efficiency requirement.

For any one policy for this known mixed prior, couple a base run of the whole board using the same decision rule and an independent private tape. Let C_* be the base-run norm at board end, U_i the base-run global norm and L_i the base-run local norm (restricted to the physical leaf's cell) at its end. Write x=E_μ C_T, u=∑(h_i/S) E U_i, v=∑(h_i/S) E L_i. Before either chosen stop the actual and base histories coincide, even for a policy taking account of how likely a stop is from the public history. After a stop an all-one suffix never decreases any coordinate and protects its positive part; an all-zero suffix protects its negative part. The two part norms sum to at least the norm at the stop. These facts include an empty suffix and allow arbitrary subsequent prices. Therefore

    E C_* ≤ 4x,    u ≤ 4x.                                     (1)

## 3. Random-duration local clock: a first-moment dichotomy

We prove max(v/R,u/G)>ε with ε=1/1024. Draw one index I with law h_i/S, independently of the full board (no actual premature stop in this argument). Generate its entering history as on the base run. Now keep its mean θ fixed for n fictitious rounds with the same policy at the same absolute dates. This fits the horizon. Its actual length is independent of its entering state and prospective path; a forecaster observing only the bits follows that path up to the actual leaf end. Thus the mixture average of its local norm at start, full end, and independent uniform pre-round time is exactly v. Each of these three expectations is at most 3v; the analogous three global expectations are ≤3u. This identity does not hold if the true length is announced. The current forecast can depend on prior bits, including through Bayesian inference. On the extended path the next bit, conditional on θ, entering hidden history, the previous extended history and the current forecast, still has mean θ.

Suppose v≤εR and u≤εG. In the chosen inside group take scale b=R; in the outside group take b=G. Group norms at each of the three observation times have expectations ≤3εb, by domination by the global norm outside. Fix a group. Credit the first m=ceil(b^q) distinct prices touched there in the extension and all of their visits. A credit is decided after the price and before the bit. Write Q=m^(1−1/q)≤2b^(q−1). Put σ=+1 for p≤θ and −1 otherwise. The function f(z)=(σz)_+ has nonnegative expected increments on a credited visit by convexity and σ(θ−p)≥0. On the first touch of a coordinate with |initial B_p|≤1/32, its expected gain is at least (1/3)(1/3−1/32)−1/32=5/72>1/16: a favorable innovation has probability and oriented magnitude ≥1/3. The number of exceptional credited first touches is at most

    min(m,(32‖B_start,group‖_q)^q) ≤ 32Q‖B_start,group‖_q.

Telescoping f on the individually credited coordinates, bounded above by the final sum of |B_p|, gives E min(#distinct,m) ≤ Q(32 E‖B_start,group‖_q+16 E‖B_end,group‖_q) ≤144 ε b Q. Hence the probability of more than m distinct group prices is ≤144ε, since b≤m^(1/q). Noncredited dates in the two groups cost at most 288ε n in expectation. No conditioning on a small final support occurred.

On credited outside dates, σ B_p has expected increment |θ−p|≥δ. Its total telescoped increase has expectation ≤Q(E‖B_start,out‖+E‖B_end,out‖)≤12ε G^q, with all norms rooted. The expected number of such dates is ≤72 ε R^(q+1)≤72ε n because G^q/δ=6R^(q+1).

On credited inside dates set a=R+1. Use φ(z)=z² on |z|≤a and φ(z)=2a|z|−a² otherwise. The convex function ψ_p(z)=φ(z)+2aσz is nondecreasing in the oriented coordinate σz, and |ψ_p(z)|≤4a|z|. Jensen and favorable drift give nonnegative expected increments. Whenever the pre-round local norm ≤R, both successors are in the quadratic region and the expected increment is
    2(B_p+aσ)(θ−p)+E(y−p)² ≥ θ(1−θ) ≥ 2/9.
The expected number of dates with pre-round local norm >R is at most 3ε n by the uniform-time identity and Markov. Telescoping over the credited set bounds the potential increase above in expectation by 4a Q(3εR+3εR)≤96ε R^(q+1). Thus the expected number of credited inside dates is ≤(432+3)ε n. Summing all dates gives n≤795ε n<n, a contradiction. This proves the dichotomy without an r-th moment assumption. All inequalities tolerate nonzero initial balances and unused/zero-length real leaves.

## 4. Protection through independent branch choices, in expectation

At the end of each real base leaf choose s_i∈{+,−} maximizing z_i=‖(s_i B_cell)_+‖_q≥2^(−1/q)L_i, breaking ties deterministically. If z_i>0 choose w_p=((s_i B_p)_+/z_i)^(q−1) on its cell, zero elsewhere; take w=0 if z_i=0. Its dual norm is at most one. The oriented linear functional Z_i=s_i∑w_p B_p equals z_i at the write. These are analysis witnesses, not signals controlling the source.

For a fixed direction s, let E_i(s) mean that at each nonfinal coordinate on this leaf's address, the fair choice made after the corresponding child is s. These are a_i different coins, all as yet unused through this leaf's end, independent of the latent past, current ledger, price tape, and the chosen s_i. Thus P(E_i(s_i) | history at this leaf end)=h_i, where the history here may include the past hidden schedule but not its future coins. If E_i(s) occurs, every later visited physical leaf is on the s-side of i: for any later address use the first differing coordinate and the nesting of the median halves after the earlier child. The condition is sufficient; no claim about accidental extra survivals is needed.

Condition also on the full geometry and lengths to analyze *future* bits. On E_i(s_i) every future update in the frozen support has conditional signed expected increment w_p s_i(θ_future−p)≥0, as future innovations are independent even with this conditioning. Off support the increment is zero. Finite summation through board end gives
    E[1_{E_i(s_i)} Z_i(end)] ≥ h_i E z_i.
One can first fix the schedule for this drift inequality and then average the starting term; only the latter uses independence of the unused directional coins. There is no conditioning on a future event involving forecast residuals, and no argument requiring nonnegative real-time projected increments.

Let M be the number of leaves for which E_i(+) or E_i(−) occurs, irrespective of ledger signs. Their price cells are disjoint. Pathwise, by Hölder,
    ∑_i 1_{E_i(s_i)} Z_i(end) ≤ M^(1−1/q) C_*.
Individual projections can be negative; an upper bound by the local norms remains valid. Thus
    2^(−1/q) S v ≤ E[M^(1−1/q) C_*].                       (2)
It would be incorrect to factor this expectation. We next truncate M with a sufficiently small unconditional error.

## 5. Number of geometrically eligible leaves

For each fixed s, the number Z_l of eligible prefixes at level l starts at Z_0=1. Every eligible prefix has one always-eligible last child and Binomial(H−1,1/2) eligible earlier children. Consequently Z_(l+1)|Z_l=z has law z+Binomial((H−1)z,1/2), mean Jz. This follows by exposing coins by address *levels* for this geometry count; this exposure is not the forecaster's filtration. Positive and negative counts need not be independent.

Let b_l=(d+1)^4[J(1+1/d)]^l. If Z_l≤b_l, the conditional chance of Z_(l+1)>b_(l+1) is at most exp(−2J² b_l/[(H−1)d²]). Indeed for m fair independent bits the centered sum has m.g.f. cosh(λ/2)^m≤exp(mλ²/8) (differentiate log cosh and use tanh(t)≤t); the exponential Markov bound gives exp(−2t²/m) for excess t. Here the excess above conditional mean is ≥Jb_l/d and m≤(H−1)b_l. Union over l and the two signs shows
    P(M>2e(d+1)^4 S) ≤ 2d exp(−[2J²/(H−1)]d²),
using (1+1/d)^d≤e. Deterministically M≤N and C_*≤Nn; the contribution of this bad event to the right of (2) is at most N² n times its probability, hence ≤1 eventually (q,H fixed, log(N² n)=O_(q,H)(d)). We used a bound on the *contribution*, not just o(1) probability. Therefore
    2^(−1/q) S v ≤ [2e(d+1)^4 S]^(1−1/q) E C_* + 1.       (3)

## 6. Conclusion and exponents

If u>εG then x>εG/4 by (1). Otherwise v>εR by the clock. For large d the +1 in (3) is at most half of 2^(−1/q)SεR, giving x≥c_q R S^(1/q)/(d+1)^[4(1−1/q)] via (1). In both cases the numerator is G=A^d. Since D^d≤Nn≤2D^d, maximality gives D^d>T/(2D) and d=O_(q,H)(log(2T)). Substitution proves the theorem.

(q+1)log A−log D=(1+1/q)log J−log H. Taking H=2^(ceil(q)+1)+1 gives J>2^q, so J^(1+1/q)>2J>H. A log loss is absorbed by any fixed exponent strictly below γ, e.g. b_q=(γ+1/(q+1))/2. For q=2,H=17, A=27·131071 and D=17(9·131071)^3. The accompanying verifier proves 10^6 log A>336777 log D by rigorous rational logarithm enclosures; 3·336777>10^6. Hence B=O≥Ω(T^(336777/1000000)). The source also provides an adaptive high-probability result, which we do not transfer.

For completeness, for each deterministic point policy form its 2^T-vector of rooted losses on pure strings. This is bounded; its closed convex hull is compact in finite dimension. Random tapes give vectors in this hull, and finite mixtures of deterministic trees approximate every point in it (on a finite outcome tree a random tape may be fixed). Taking the closure leaves the infimum of the maximum coordinate unchanged and leaves each linear infimum for a known prior unchanged. Finite-dimensional bilinear minimax with the string simplex gives B=O. Fixed strings are special adaptive opponents, hence O≤V. For F, distributing weight 1/m over m distinct prices every date gives C≤T m^(1/q−1), which tends to zero. These facts do not identify a common sharp point-game exponent.

## 7. Checks on the would-be upper bound and scope

The W26-S4 segment guarantee restricts the conditional means of the source. The present presampled source can have up to N+1 segments, not two. At q=2 an upper bound T^(1/3)J_segments^(1/6) with polynomial J_segments does not deliver the requested upper exponent; indeed (6 log A−2 log D)=3 log 9−2 log 17 < log 17 since 9<17. Hashing a conditional mean to fresh prices does not cancel an exact-price residual across buckets, and presampling the W26 adaptive innovations does not remove that construction's dependence on forecast-ledger writes, choices and padding. Conversely, the law here is not iid fair; no iid lower of this exponent is asserted. The strict power lower rules out an all-priors upper of exponent below 336777/1000000, even with fixed polylog factors. It neither precludes a different O-versus-V separation above this threshold nor improves the general point upper from W24.

Read-only source audit: the two named W26 proofs were present. The specified w24_p2_outer_lr_and_separation/PROOFS.md was absent; w24_p2_binary_l2_outer_push/PROOFS.md is the W24-P2 file whose definitions, §5 fractional collapse, §6 minimax, §7 oblivious baseline and §4 exponent match the requested inputs. W26-S4 explicitly distinguishes write-time adaptivity from obliviousness. All steps for the new lower above are written out independently of numerical tests or claims about manuscript novelty.
