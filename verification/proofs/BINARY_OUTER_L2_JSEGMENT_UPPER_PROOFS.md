# A sidestepping lower bound for binary point calibration in outer ℓ₂

## Statement (and the order of play)

At date t the forecaster chooses one exact price p in [0,1]; the opponent cannot see its current random draw before generating the bit. Both observe completed rounds. B_p is the sum of y-p over the dates with *exactly* that price. Put C=||B||₂ and P=C². For K=131071, put

    A=27K,  D=17(9K)³,  γ=log(A)/log(D).

For every sufficiently large integer T there is a single nonanticipating adaptive randomized opponent, independent of the forecaster's policy, such that every randomized point forecaster has

    Pr{ C_T ≥ c (T/log(2T))^γ } ≥ 3/4.

Here and below constants are absolute. In particular E C_T=Ω(T^(336777/1000000)), and E P_T=Ω(T^(336777/500000)) for this same opponent. These rational powers are chosen *strictly below* the limiting powers to absorb the logarithm. They are not optimality claims. The construction does not provide a presampled string distribution or a fractional lower bound.

## 1. A stopped, local visit estimate

Fix arbitrary past history. For the next at most n dates the conditional law of each bit, given the past and the current price, is Bernoulli(θ) for fixed θ∈[1/3,2/3]. I is an interval with midpoint θ; every p outside I is at distance at least δ>0 from θ. Write L=||B_I||₂, where B_I means the restriction to prices in I. Fix r,G≥1. If initially L≥r or C≥G stop immediately. Otherwise process at most n dates, stopping just after either L reaches r or C reaches G. Let τ≤n be the number processed. Initially L≤r, C≤G, and at the end L≤r+1, C≤G+1 since one bit changes at most one coordinate by at most one. Initial balances are NOT assumed to vanish.

**Predictable support credit.** For a group U (inside or outside I), use the bound u=r or u=G on its initial norm and u+1 on its final norm. Credit the first m=(4096 ceil(u+1))² distinct prices *touched in U in this subblock* and all their subsequent visits up to stopping. Membership on a date is decided after the price, before the bit. For σ_p=sign(θ-p) with + at equality, F_p(b)=(σ_p b)_+. Every credited conditional expected increment of F is nonnegative by convexity and σ_p(θ-p)≥0. At the first touch, b equals the initial balance. If |b|≤1/32, the favorable bit has probability at least 1/3 and its oriented increment is ≥1/3. Hence the expected gain is at least (1/3)(1/3-1/32)-1/32=5/72>1/16. At most 1024u² initial coordinates have |b|>1/32. For N_U distinct touched prices, the credited increments telescope, price by price, to terminal minus initial F on the random credited set. Their sum is at most (u+1)√m, by Cauchy and F≥0. Therefore

    E min(N_U,m) ≤ 1024u²+16(u+1)√m,
    Pr{N_U>m} ≤ 1024/4096²+16/4096 < 1/64.

This argument neither predicts the final support nor conditions a martingale on a small-support event. Any noncredited visits have total expected count at most n/64 per group.

**Local clock.** On each credited inside date use Ψ_p(b)=b²+2(r+1)σ_p b. Its conditional expected increment is

    2(b+(r+1)σ_p)(θ-p)+E[(y-p)²] ≥ θ(1-θ) ≥ 2/9,

because |b|≤r before processing. The sum telescopes without clipping, since we actually stop; an upper bound on the sum is (r+1)²+2(r+1)(2r+1)√m. This uses Cauchy on the initial and stopped ledgers, including preexisting balances, not a sign assumption on Ψ. Since √m≤8192(r+1), the expected number of credited inside dates is at most 150000(r+1)³.

**Outside clock.** Credit as above with u=G. The test σ_p b increases in expectation by |θ-p|≥δ per credited date. Its total telescoped increase is ≤(2G+1)√m, so there are at most 16384(G+1)²/δ credited outside dates in expectation. Altogether

    E τ ≤ 150000(r+1)³ + 16384(G+1)²/δ + n/32.     (1)

The restriction to one price per bit is essential throughout.

## 2. Ordered board, with proof

A word visits unused ordered cells. After a visit write + or −. A sign is preserved if every later cell is respectively larger or smaller (vacuous on the last visit). On K=2^17−1 cells one can visit 17 medians: after each given sign continue in the indicated half. All 17 signs survive. On K^d cells one can visit N=17^d distinct cells while preserving at least S=9^d signs, whatever signs are supplied. For d=0 use one cell/visit with an arbitrary supplied sign. Split into K contiguous supercells for d≥1; play the median procedure on them and play a complete depth d−1 board within each chosen supercell before moving on. The virtual sign is the majority among internally preserved signs, ties arbitrary. All 17 outer signs survive; each of the first 16 inner boards contributes at least half its guaranteed survivors in the matching direction, and the last contributes all. The multiplicative guarantee is 16/2+1=9. This is Qiao–Valiant's ordered-board tensorization, here reproduced with base depth 17; no optimal sign-game value is assumed. Primary reference: [Qiao and Valiant, Lemma 5 / Appendix A](https://arxiv.org/pdf/2012.03454). The analytic clocks and the following weighted persistence estimate concern a *different loss* from theirs.

## 3. Adversary and persistence

Fix d≥1, k=K^d, N=17^d, S=9^d, r=kS, G=r·3^d/8, δ=1/(6k). Partition [1/3,2/3] into k disjoint intervals of width 1/(3k) (half-open, last right endpoint included). In a board cell use its midpoint as θ. At every date first act on public completed history: if the global norm has hit G, switch to a constant suffix as described below. Otherwise, if the cell's current norm is already ≥r, write a sign immediately, possibly without generating a bit. Otherwise generate the next iid Bernoulli(θ) innovation and test the same thresholds. Never inspect the current price draw when choosing the bit law.

For each cell allow l=ceil(log₂(32N)) consecutive subblocks of n=2^25 r³ dates, checking thresholds throughout. Reaching a threshold ends the cell's search. If both thresholds fail throughout its allowance, abort the board and fill arbitrarily; this is a failure event. In (1), r,G≥1, G²/δ=(6/64)r³, so E τ/n ≤ (8·150000+4·16384·6/64)/2^25+1/32<1/2. Conditional on any unsuccessful prefix, the bound applies anew. The chance of failing to hit either threshold within l subblocks is ≤2^(-l); the probability any of at most N cells fails is ≤1/32. No independence between subblocks or board cells is needed.

When L≥r, choose the sign s∈{+1,−1} maximizing ||(sB_I)_+||₂. Its value Z₀≥r/√2≥r/2. Fix the nonnegative, finitely supported unit vector w=(sB_I)_+/Z₀ at that write. Track Z=Σ_{p∈I} w_p s B_p. Whenever future board choices have stayed strictly on the sign's side, an update to its support has conditional oriented drift ≥δw_p and magnitude ≤w_p (the distance of neighboring midpoints to I is at least δ). Off support Z does not change. Kill tracking just *before* the first wrong-side cell, or upon ending the stochastic board, so no later wrong-side bit enters the estimate. This is implementable without looking into the future. For λ=δ/2, e^(-u)≤1-u+u² for |u|≤1 gives

    E[e^(-λ ΔZ) | past, price] ≤ 1−λδw_p+λ² w_p² ≤1.

(The elementary exponential bound follows from the Taylor series, since Σ_{j≥2}1/j!<1.) Thus exp(−λ(Z−Z₀)), stopped as specified, is a nonnegative supermartingale starting at one. The chance it ever reaches exp(λr/4) is at most exp(−δr/8), by stopping at the first crossing and taking expectations. Conditioning at the write and then summing over at most N actual writes, the chance of any such adverse excursion is at most N exp(−S/48), ≤1/32 for all large d (already for d≥4: 9⁴/48>12·4+5, 17^d≤e^(3d), and the exponential dominance persists). This is not an expectation conditioned on a sign's *future* survival.

If neither failure occurs and the whole board finishes without a global hit, at least S disjoint price intervals have preserved signs. On each, Z≥r/4 at completion, hence ||B_I||₂≥r/4 by Cauchy. Therefore C≥r√S/4=2G, a contradiction. With probability ≥15/16 a global hit occurred (so ≥3/4 is conservative). On hitting choose all ones if the positive part has larger norm, else all zeros. The protected part is coordinatewise nondecreasing in magnitude on every continuation, so C_T≥G/√2, regardless of future actions. Pad to the horizon in this way; on failure use any fixed fill.

## 4. Every horizon and the rational certificate

The budget is T_d=Nln=2^25 l D^d, and G=A^d/8. For any large T take the largest d with T_d≤T and run the construction for this same, known T. From T<T_(d+1)=2^25 ceil(log₂(32·17^(d+1)))D^(d+1), and d=O(log(2T)), we have D^d ≥ cT/log(2T). No shorter-horizon policy is substituted. This proves the probability and rooted/power claims. The exact integer comparison A^1000000>D^336777 certifies γ>336777/1000000>1/3 without trusting any decimal. That strict inequality absorbs the polylogarithm. The file verify.py checks it by direct exact integer powers (and finite controls that do not prove the theorem).

## 5. Complement: an upper bound for an unknown piecewise-constant opponent

This is NOT a general point upper bound. Suppose the opponent privately selects a conditional Bernoulli mean θ_t before the current forecast draw, using history/its own state; the realized mean sequence has at most J contiguous constant segments pathwise. Endpoints, switching dates, and values need not be announced. Conditional on the selected mean and history the outcome has that law. A hidden list of two *values* with unbounded switches is not a two-segment process.

We prove E P≤O(T^(2/3) J^(1/3) log³(2T)) uniformly, and hence E C≤Õ(T^(1/3)J^(1/6)). First fix any finite prior over such opponent policies, and use a deterministic best-response construction. Let e_t be the public-history conditional mean after mixing that prior. It is computable in the mathematical best response before choosing the price (not an oracle given to the final minimax strategy).

**Prediction error budget.** A universal probability law Q on strings mixes uniformly all partitions into ≤J nonempty segments and assigns each segment an independent uniform [0,1] Bernoulli parameter. There are ≤(T+1)^J partitions. On a segment of length v with a ones, the probability of the particular string is 1/[(v+1) binom(v,a)], by integration; this is ≥θ^a(1−θ)^(v−a)/(v+1), since the corresponding binomial mass is ≤1. Thus for every realization, even with history-dependent segmentation, the negative log Q loss is at most the negative log loss of the realized θ_t's plus 2J log(T+1). Predicting e_t minimizes conditional expected log loss given the public history, so its expected loss does not exceed that of Q's sequential label predictions. Subtract the expected true conditional log loss: E Σ KL(Ber(θ_t)||Ber(e_t))≤2J log(T+1). Bernoulli KL≥2(θ−e)² by curvature in θ (second derivative ≥4; take limits at endpoints). Thus E V≤J log(T+1), V=Σ(θ_t−e_t)². This argument neither treats the hidden means as revealed nor conditions on a future change.

**Point list.** Choose h=1/L≤1/8 with integer L≤T. Route by the bin of e_t in L equal-width bins. For the first L² visits per bin use totally fresh physical prices, never reused. Thereafter use one live price per bin until its signed balance reaches +1; freeze it permanently then start the next at zero. In a bin with midpoint c≥1/2 take orientation σ=+ and distinct prices in (c−3h,c−2h); otherwise use σ=− and prices in (c+2h,c+3h). Thus every active bin visit has signed expected increment σ(e_t−p) in [h,4h]. All main and warmup prices are preassigned and different, with at most TL+T candidates (a single global fresh warmup list suffices); positive-length windows allow this without changing exact-price identities. No segment boundary needs to be detected.

Pathwise, at most 4J bins have some point within distance h of one of the realized segment means (allow 5J to avoid endpoint conventions). Every visit to another bin spends ≥h² in V. Thus the number W of warmup dates is ≤(5J+V)/h² and the number M of bins passing warmup is ≤5J+V. These are counting inequalities, not a conditioning event. Charge W for warmup square cost. For any main price with n_p visits, signed residual b_p satisfies with probability ≥1−T^(-3), simultaneously for all mains, b_p≥−a for a=10 log(2T)/h. Indeed for a visit, E exp(−hσ(y−p)/2)≤1−h²/2+h²/4≤1 using the exponential inequality above; off-mask the multiplier is one. Markov at the terminal time and a union bound over ≤T² candidates give failure ≤T² exp(−ha/2)≤T^(-3). On failure any particular |b_p|≤T and at most T prices were touched. Each completed main ends in [1,2]; there are at most M unfinished mains. If H counts completions and S_b sums signed active updates, then H≤S_b+M a on the good event, H≤S_b+T² otherwise; E S_b≤4hT. In expectation the squared cost of unfinished mains is at most (a+1)² E M+O(1): on failure their *total* energy is at most T². Thus

    E P ≤ O(hT+(J+E V)(1+log²(2T))/h²+1).

Choose L=floor((T/J)^(1/3)) when this is ≥8; otherwise T≤512J and the always-fresh rule gives P≤T. This yields the stated power bound. The price dictionary and h do not depend on the finite prior. For any finite set of opponent policies, finite minimax over the finitely many deterministic forecast tables on this dictionary and those opponent columns converts the best responses to a simultaneous mixed point forecaster. The compact simplex of forecast tables has the finite intersection property for the closed halfspaces specifying the common bound; hence one mixed policy works for every constrained opponent. This step does not imply anything for unrestricted means, for which J can equal T.

In particular the old two-segment oblivious fair/stop/freeze law already gives the matching exponent lower bound for the class with J=2 (see the accompanying report). Polynomially many adversarial segments are not excluded, exactly as used by the new lower bound above.
