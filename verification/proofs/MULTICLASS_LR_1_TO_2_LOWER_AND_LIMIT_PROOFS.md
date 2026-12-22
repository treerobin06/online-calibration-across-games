# oblivious lower bounds for rooted multiclass exact-price calibration

Throughout, forecasts are points of the closed probability simplex, made before the current categorical outcome. Write B_q(t)=Σ_{u≤t:q_u=q}(Y_u−q), C_r(t)=(Σ_q ||B_q(t)||₁^r)^{1/r}. A horizon-T prior is a distribution on complete strings, independent of the policy. Denote its best-response expected loss by its Bayes risk, the supremum of these risks by B, the oblivious minimax value by O, and the simultaneous adaptive value by V. Logs in exponents are base 2. All lower exponents below bound the liminf of log(value)/log(T); upper exponents bound the limsup. Thus no existence of a fixed-K growth limit is needed. Rates and leading constants below are for fixed K and r, with T→∞ first.

## 1. Results

Let 1<r<2 and Δ=1/r−1/2>0. Every K≥3 has an oblivious point-calibration lower exponent **strictly above 1/2**. Specifically:

* Choose any integer k>1/Δ, m=2^k, and an integer H≥k+1 with HΔ≥m+k/r+kΔ−1. For K≥3 a lower exponent is 1/2+(kΔ−1)/H. At r=3/2 choose k=8,m=256,H=1570; this gives exactly 1178/2355, not 1/2. Arbitrary extra labels do not invalidate this construction.
* For K≥4 set a=K−3. A simpler sampled-cut grid gives 1/2+Δ²/(1/a+1/r+Δ). At r=3/2 this is 1/2+a/[6(6+5a)].
* For K≥4 put b=3(K−1)/8>1. An additional lower exponent is 1/r−5/(10+log b). This third bound tends to 1/r (from below). Fresh distinct point forecasts give C_r≤2T^{1/r} on every path. Consequently **both lower and upper growth powers converge to 1/r as K→∞**, for B,O and V. This does not say the fixed-K power equals 1/r.
* At r=3/2 the smallest dimension in the requested strip for strict separation is K=3. The exact finite-K minimax exponents remain unknown. The finite-K lower certificates do not assert the sharp finite-K rates or close their upper gaps.

All proofs below concern E[C_r], not (E[C_r^r])^{1/r}. §5 pays the worst-case T support penalty explicitly. The small-K mechanism of §§2–4 never converts discarded ℓ₁ mass directly into an ℓ_r terminal score for free.

## 2. Shared hidden-cut experiments and accounting

Freeze a forecaster tape; its finite tree of outcome prefixes contains finitely many prices, however close or equal as simplex coordinates. Keep distinct exact values distinct, including in every normalized spatial calculation. Integrating the tape at the end is legitimate since the prior is the same for all tapes.

Fix M active leaves, each of length L, with ML≤T. The schedule of their means may be random but is independent of outcome innovations and the policy. The **comparison run** executes the full schedule. In the actual prior choose with equal probabilities (i) that full run, (ii) its prefix ending after I leaves with I uniform on {0,…,M} independently. In either case pad remaining dates by repeating one independent categorical vertex uniformly chosen from the h supported labels (h=3 or K below). All hidden choices, duration, vertex and innovations can be drawn before round one. Neither the future schedule nor the cut is disclosed. Forecaster decisions can depend on the prior and known T. Coupling uses the same policy tape and observations through a cut, not the same policy optimized for a different game.

Set x=E C_r(T) under the mixture and let C_j denote the comparison-run norm just after block j (C_0=0). At a cut, any old positive coordinate of any bucket cannot shrink throughout padding if the repeated vertex equals that coordinate. A negative coordinate cannot move toward zero if the vertex differs. Outside the supported labels every balance coordinate is nonpositive and never increases. For each old q the expected final ℓ₁ magnitude given prepadding history is thus ≥||B_q(cut)||₁/h. Convexity of the outer norm on nonnegative arrays gives E C_r(T)≥E C_r(cut)/h for each branch; this allows completely arbitrary policy reactions during padding. Consequently

```
E C_M ≤ 2hx,     Σ_{j=0}^M E C_j ≤ 2h(M+1)x.                 (1)
```


Give each visited leaf j a price set P_j, disjoint on the realized schedule, defined from its mean μ_j. Suppose a price outside P_j has ||μ_j−q||₁≥δ. Conditional on the entire mean schedule, the expected vector increment of any q in this block is (μ_j−q) E n_{jq}, since n_{jq} is the number of predictable visits and fresh outcomes have mean μ_j. Jensen and then pathwise Hölder give

```
δ E[number of misses in block j] ≤ E Σ_q ||B_q(j)−B_q(j−1)||₁ ≤ L^{1−1/r} E(C_j+C_{j−1}).
```

Here and below B_q(j) at a block index denotes its boundary value. The differences have at most L nonzero prices on EACH path. We apply this cardinality bound AFTER taking the expected sum of actual magnitudes, not to the possibly much larger support of a conditional expectation. If at least ML/2 visits miss in expectation, (1) gives

```
x ≥ δ L^{1/r}/(16h).                                          (2)
```


**Centered noise on well-visited cells.** The remaining case has E Σ_j n_{j,matched}≥ML/2. For each cell and each q in it choose a unit vector v_j(q) supported on the used h labels, perpendicular to their all-ones vector and to μ_j−q (taking the first h coordinates suffices). Such a vector exists for h≥3; a deterministic measurable choice is obtained by projecting successive coordinate basis vectors onto the common orthogonal complement and normalizing the first nonzero projection. Let S_j be the vector indexed by q in P_j, with entries ⟨v_j(q),B_q⟩, including the accumulated history from before the block. Within the block its increment W is a Hilbert martingale sum, conditionally on the schedule. At a matched visit its one-coordinate increment has magnitude ≤2 and variance ≥c whenever every supported label has probability ≥c: Σ μ_i(v_i−Σ μ_l v_l)²≥cΣ(v_i−Σ μ_l v_l)²≥c. All other visits give zero. For a uniform comparison leaf J independent of the run, E||W||₂²≥cL/2.

For completeness E||W||₂⁴≤80L², uniformly over predictable bucket choices and starting history (W starts at zero). Given the accumulated W with A=||W||₂², expand ||W+X||₂⁴. Centering kills 4A⟨W,X⟩; the other increments are at most 8A+16A+32√A+16≤40A+32. Since E A≤4t after t dates, summation gives the claimed fourth moment. Hölder (or two applications of Cauchy–Schwarz) yields E||W||₂≥(E||W||₂²)^{3/2}/(E||W||₂⁴)^{1/2}≥c_1√L with c_1=(c/2)^{3/2}/√80. At the block end E||S_j(end)||₂≥E||S_j(start)||₂ by conditional Jensen; triangle gives, after averaging,

```
Σ_{j=1}^M E ||S_j(end)||_r ≥ (c₁/2) M√L.                     (3)
```

Here r<2 and S_j(end) only uses current/past outcomes and that leaf's location. We next show how enough of this signal survives later updates; (3) alone is NOT a terminal direct-sum bound.

## 3. Three labels: a nested median plus a terminal dual sign

Use μ(θ)=(θ,1/4,3/4−θ,0,…,0), θ∈[1/4,1/2], so c=1/4, h=3. Divide this interval into A=2^m equal cells. In each base node visit m distinct child ranks: start at integer 2^{m−1} among ranks 1,…,A. After each visit take the midpoint of the strictly higher or strictly lower remaining half-rank interval according to a fresh fair sign; equivalently at visit l+1 add ±2^{m−1−l} to the current rank, for 1≤l<m. Rank A is unused. Thus choosing a sign after a given visit puts ALL later visits to this base on that strict side, by the geometric tail of step sizes. Presample an unused dummy sign for the last visit.

Compose D independent levels in depth-first order: each visited child has its own fresh copy of the base in its own spatial cell, and its whole subtree completes before the parent uses its outgoing sign. There are M=m^D leaves and no repeated depth-D cell. All random choices can be indexed by nodes, including the unused ones, and presampled. Each leaf's θ parameter equals its cell midpoint. Assign |q_1−θ|<δ to this leaf where δ=1/(8A^D); these sets are disjoint, even for adjacent cells, and satisfy the separation of §2.

At a leaf end fix s∈{−,+}. Require the outgoing sign at each of its D ancestor choices to equal s, using dummy signs when needed. Conditional on the past latent prefix, policy tape, observed outcomes and this leaf's geometry, these D coins are independent and unexposed, hence the event has probability 2^{-D}. At the first divergence any later visited leaf lies on the s-side of the present leaf under this event. This is a sufficient event, not an assertion that all true records are detected.

Freeze the norming outer dual w of S_j(end) in its leaf (w_q=sign(S_q)|S_q|^{r−1}/||S||_r^{r−1}, or all zero). Partition its coordinates according to the sign of w_q⟨v_j(q),e₁−e₃⟩, putting zeros on the positive side. Retain the part with larger sum w_q S_q; each summand is nonnegative, so its value is ≥||S||_r/2 and the restricted dual norm is ≤1. Choose the corresponding s (ties fixed). On the event just described, for every later active date of mean μ(θ′) any update to its support has conditional drift

```
w_q ⟨v_j(q),μ(θ′)−q⟩ = (θ′−θ) w_q ⟨v_j(q),e₁−e₃⟩ ≥ 0.
```

For this drift calculation one may condition on the entire schedule **after** computing the event probability at the leaf end; future categorical innovations remain independent. There is no conditioning on future forecasts/noise or on terminal support. Even when a policy guesses which leaf it is in, unused coins remain independent. Thus the expected terminal projection at the active full endpoint, multiplied by the guard indicator, is ≥2^{-D} E||S_j(end)||_r/2. For distinct visited leaves the inspected price sets are disjoint. Pathwise the sum of retained terminal tests is bounded above by M^{1−1/r} C_M by Hölder, even for negative test values. Combining (1),(3),

```
x ≥ [c₁/(8h)] 2^{−D} M^{1/r} √L.                              (4)
```

In particular c_1≥1/256. Both this and (2) concern the same presampled mixture. No assertion that each leaf uses O(R^r) distinct prices was necessary or made.

Take T₀=2^{HD}, M=2^{kD}, L=2^{(H−k)D} and the largest D with T₀≤T. Bound (2) has exponent 1/r−(m+k/r)/H in T₀; (4) has exponent 1/2+(kΔ−1)/H. Our choice of H orders these correctly. Replacing T₀ by T costs only a fixed factor since T₀>T/2^H. The construction already works in dimension three, including against all off-face forecasts when K>3. At r=3/2 the two exponents coincide exactly at the reported value. Constants can be very small: this is a genuine asymptotic statement and not a claim about manageable horizons.

## 4. Four or more labels: eliminate the guard by a spare transverse direction

Let a=K−3≥1, take v_i=e_i−e_K for 1≤i≤a, and θ_i=(u_i+1/2)/n, u_i=0,…,n−1. Use the M=n^a distinct means μ=(1/K,…,1/K)+Σ_i θ_i v_i/(2Ka), in any deterministic order. All entries are ≥1/(2K). Distinct means are separated in ℓ₁ by at least 1/(2Kan), so open ℓ₁ balls of radius δ=1/(4Kan) are disjoint. For every q choose a unit test vector orthogonal to all-ones, to the a directions v_i, and to (1/K,…,1/K)−q. Their span has dimension ≤a+2=K−1. As in §2, normalization of a projected basis vector is enough. The projection drift is now exactly ZERO at every active date, not just during the designated block. Hence conditional Jensen through active end preserves each projected norm in (3). By disjointness, Σ_j ||S_j(full end)||_r≤M^{1−1/r} C_M. In the low-miss case x≥c_K M^{1/r}√L.

Set β=(1+a/r)/Δ, L=ceil(n^β), and choose the largest n with n^a L≤T. Here βΔ=1+a/r balances n^{-1}L^{1/r} in (2) with n^{a/r}√L. Since n^a ceil(n^β) is comparable to T for fixed a,r, the exponent is (a/r+β/2)/(a+β)=1/2+Δ²/(1/a+1/r+Δ). This is a first-moment result, not an inference that the number of forecast prices on a leaf is bounded. The deterministic means alone could be defeated by knowing their terminal average; it is the secret *random cut with protected padding* in the same prior that enforces localization.

## 5. High dimension and the exact limit

We give the calibration ingredient from W27 P5 §9 explicitly here to make the asymptotic squeeze independently readable. Let A=K−1≥3, p=3/8, t=1−p=5/8, η=3/40, α=3/5, c₀=α−η=21/40, B₀=32 and b=pA. At each node of an A-ary tree independently keep each ordered child with probability p. Visit in increasing order, depth first. In child i map a spatial simplex point z to (1−η)e_i+η z. At depth s use the uniform A-vector inside the composed maps; denote the actual spatial mean by z. Each retained leaf generates L=B₀^{2s} independent categorical draws of mean (z/2,1/2). Stop after N=floor(b^s) reached leaves; fill any remaining dates with independent categorical innovations at mean (e_Z/2,1/2), Z an independent uniform spatial coordinate. Take s=floor(log T/log(b B₀²)). The cap ensures NL≤T; coins, Z and innovations are presampled. A skip always refers to the original Bernoulli coin, even in already capped parts.

For the uncapped leaf count X_s, E X_s=b^s and E X_s²≤A₀ b^{2s}, A₀=1+Ap(1−p)/(b(b−1)): condition on the previous generation, using offspring variance Ap(1−p), and sum the resulting geometric series after dividing by b^{2s}. From E[X_s 1_{X_s≥b^s/2}]≥b^s/2 and Cauchy–Schwarz that event has probability ≥1/(4A₀). The expected retained count M₀≥N/(8A₀) is therefore order b^s.

**Mean ledgers.** Condition on the schedule, not on the future innovations. For each exact price weight an active date by its probability of emitting that price in the comparison policy, conditionally on the schedule. Mean increments then use these weights times (mean−price); weights depend only on generating prefixes through that date. The expected sum of terminal mean-balance norms is ≤x₁=E C₁(T) by Jensen. For a price q replace its spatial coordinates by u=q_{1:A}/(1−q_K) when q_K<1 and any simplex point otherwise. Half its normalized terminal spatial balance equals the actual first A mean balances plus u times the last mean balance. This gives a sum of expected normalized terminal norms ≤2x₁. Negative coordinates of the active normalized balance cannot shrink in magnitude during padding unless that coordinate is Z. Each balance sums to zero, so its norm is twice its total negative part. The expected sum of active root norms is at most 2x₁/(1−1/A)≤4x₁.

**Single node and one exact label.** Condition on entry before its own coins. Use normalized local spatial means and represent the label by u. Write H_i for its assigned mass throughout child i, H=Σ H_i, T′ for its complete node balance and C=E||T′||₁. Earlier H_i is independent of each later original skip. All below are statements conditional on entry; unused or unreachable nodes have zero mass. If every u_i<α, discard all. Set F=Σ_i H_i Σ_{j>i}u_j and G=Σ_i H_i Σ_{j<i}u_j. On skipped coordinates the pure means e_i contribute zero; all perturbations supply at most ηH total to them. The summed deficits on skipped coordinates bound the pre-skip contributions from F, minus this error, yielding t E F≤C/2+η E H. Test the pure mean balance against the vector z_i=Σ_{j<i}u_j−Σ_{j>i}u_j. Its coordinates have magnitude ≤1, and ⟨u,z⟩=0 by pair cancellation. Hence E(G−F)≤C+2η E H. Since F+G≥(1−α)H, we get
(1−α−2η(1+1/t))E H≤(1+1/t)C, or E H≤260 C.

Otherwise tag the unique i with u_i≥α. Keep its child mass; call the outside masses U (earlier), W (later), its own child balance R in parent coordinates, D′=E||R||₁, and I the event its coin kept it. Write C_a=E[1_I ||T′||₁], C_b=C−C_a. Each outside unit has i-coordinate deficit ≥c₀. On a skip R=0; U is independent of the skip. Thus E U≤C_b/(2tc₀) and E[1_I U]≤p C_b/(2tc₀). Also c₀ W≤(||T′||₁+||R||₁)/2 by the i-coordinate deficit. After this child, a given coordinate receives no later *pure* mass with conditional probability at least t (automatically for earlier ranks, else its independent skip suffices). On I the negative mass of R on such coordinates can be offset by at most U+η W. Therefore
tD′/2≤C_a/2 + E[1_I U]+η E[1_I W].
Substitution gives (t c₀−η)D′≤α C_a+(p/t)C_b=α C, hence D′≤(64/27) C. The above bounds imply E(U+W)<5C for C>0, with both zero if C=0. For the next normalized price, set z=(u−(1−η)e_i)/η and u′=z_+/||z_+||₁. This map does not increase the distance of z to any simplex point: truncating the negative coordinates saves their total magnitude, and renormalizing spends exactly that amount. Apply this to the weighted mean in the chosen child. Its normalized balance has expected norm ≤D′/η≤(2560/81) C≤32 C. Even when two representatives coincide we keep the original exact labels separate.

Each exact label follows at most one chain of tags. Summing the conditional bounds through levels 0,…,s−1 gives expected missing mass (visits not in the owning leaf's tag set) ≤4·260 x₁ Σ_{j<s}32^j≤34 x₁ 32^s. If it exceeds M₀L/16 then x₁≥M₀ 32^s/544. Otherwise consider, for each reached leaf i, the last-class centered Bernoulli innovation masked throughout play by whether the price is in that leaf's tag set. Given a schedule, its cumulative masked sum S_i is a martingale. The full unmasked innovation on the designated block has expected absolute value ≥√L/4 (its variance is L/4 and fourth moment ≤3(L/4)²; interpolate as in §2). The masked-off error has variance ≤one quarter the expected number of misses on the block. Summing over the visited leaves and using Cauchy–Schwarz over both schedules and blocks, the sum of expected absolute designated masked increments is ≥M₀√L/4−(1/2)√(M₀·M₀L/16)=M₀√L/8. Conditional on the schedule, the two designated endpoints are deterministic; Jensen for each endpoint bounds their increment's expected absolute value by 2 E|S_i(T)|. The tag sets are disjoint. Summing |S_i(T)| costs at most the total raw score plus the total absolute last-coordinate drift. Per label that drift has constant sign since the last-class mean is always 1/2. Its absolute value in expectation is the magnitude of the corresponding mean drift (conditional on schedule), whose sum is ≤x₁. Hence x₁≥M₀√L/32. In both cases
\[
 x_1 \gtrsim_K (b\,32)^s \gtrsim_K T^{(\log b+5)/(\log b+10)} .
\]
This prior does not assume a bound on the number of prices per leaf. Pathwise at most T exact prices are occupied, so Hölder yields **C_r≥T^{1/r−1} C₁** (the full dilution penalty). The lower exponent becomes exactly 1/r−5/(log b+10). Neither the single-price estimates alone nor exchanging a conditional mean with a norm power would give this. Combining the last bound with the fresh-price upper gives the dimension limit. For fixed r, this particular bound alone beats 1/2 when log b>5/Δ−10; at r=3/2 this means b>2²⁰, first K=2796204. The genuinely smaller dimension threshold K=3 follows instead from §§2–3.

## 6. Game quantifiers, status and reproducibility

The finite string space has K^T coordinates; a pure policy has a bounded vector of losses indexed by strings. The closed convex hull of these vectors is compact. Finite mixtures are admissible; any distribution over tapes yields a vector in the closure by separation. Closure preserves both the minimum worst-coordinate infimum and each prior's linear infimum. Bilinear minimax on this hull and the simplex of string priors yields B=O≤V, without continuity of exact-price loss in forecasts or equality with V. For all games, using T distinct prices makes each bucket a singleton of ℓ₁ magnitude ≤2 even against an adaptive adversary. This proves the required universal upper; no appeal to the more delicate powered-Sperner upper is needed. The different lower constructions can use different priors: taking their maximum for each K,r is valid.

Reference scope: W29 G1 §§1–3 give the game and old transverse baseline; W29 C1 §§2–5 motivate sign guards, but its single-mean binary clock is not imported; W27 P5 §§9.1–9.3 supplies the ℓ₁ construction reproduced in §5. The hidden global cut, the L-supported increment bound, the price-dependent ternary dual split and the K−3 grid argument are the separate finite-dimension argument here. No novelty priority, finite-horizon tightness, or independent formal proof checking is claimed. Exact tests in the companion verifier cover finite instances and identities; they do not replace the probability inequalities and all-real-r proof above.
