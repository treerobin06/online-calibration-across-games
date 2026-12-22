# Ternary exact-price calibration: fractional transfer, observable finite fans and wedge obstructions

## 1. Results and dependencies

Let P be the ternary simplex and let z_t(q) be an arbitrary finitely supported probability allocation chosen before the categorical Y_t, from past labels (additional already revealed signals may be allowed as specified). Exact prices, not bins, have ledgers L_q=Σ_t z_t(q)(Y_t-q). The fractional value F_3 is infimum over such deterministic policies of worst label-string Σ_q ||L_q||_1. A point policy has z_t a delta; unrestricted O_3=B_3 concerns randomized points against oblivious strings/known laws. Do not infer fractional lower bounds from that ordering.

**Theorem A (unrestricted fractional).** For some absolute c>0 and every integer T≥1,
F_3(T) ≥ c T^(649127/1000000). More precisely
liminf_T log F_3(T)/log T ≥ 1622818057/2500000000 = 0.6491272228.
No constant at the latter endpoint is asserted. This is a transfer of a specified prior and proof, not of the order F≤O. In particular it does not prove O_3> T^0.6500, a game upper bound, or a new wedge lower bound.

**Theorem B (even one nondegenerate interior ternary segment).** The common slice exponent in the supplied Thm 9 is at least 16/25 = 0.640000; its stated upper bound, from [S] Theorem 10 Eq. (56), is 9/14. We give an independent proof of this strengthened rate in §4. It neither implies the stronger unrestricted A nor needs A's near-bucket transfer.

**Inputs.** [U] is the supplied U23 PROOFS.md, §§1–5 for the exogenous words; §§6–7 for the point proof which we audit and extend; §9 for the restricted template ceiling. [S] is the supplied multiclass PROOFS.md, §§1–3,12–14. Both digests are pinned in CERT.json. The horizontal word and tilted vertical word/pressures are results used from [U], not independently rediscovered or claimed here. This package recomputes the endpoint arithmetic from the directed per-digit rates printed there; it does not independently recertify the statewise log estimates or Bernstein tree underlying those supplied rates. All new transfers below are analytic. Finite tests illuminate and falsify particular implementation errors; they do not establish the all-T statements.

## 2. Fractional version of the original two-coordinate schedule

Use exactly the independent exogenous word tree of [U] §6.1, not a response to forecasts. Horizontal alphabet n, guard ρ, mean μ, caps H in total and m at a rank; independent distinct vertical words, alphabet P_y, guard τ, truncation at m with mean ≥m/2. At a horizontal arrival use the next vertical entry at that rank, omitting if exhausted. The resulting number of children has mean μbar≥μ/2, at most H. At depth D let M=μbar^D be the **expected** leaf count. Given the entire schedule, a visited leaf gets L independent categorical draws of mean p=(x,y,1-x-y), with 1/4≤y≤3/8. Distinct child ranks have a gap at least the child's width on that axis. With δ=min(ρ/(2n),τ/(2P_y)), the level-i horizontal/vertical widths are h_i=(δ/ρ)^i/8 and l_i=δ(δ/τ)^i/8. Projection of a future forecast onto a slice is never imposed.

Here is a direct audit identifying every use of point play in [U] §6. Fix any fractional policy on the ternary tree. There are only finitely many relevant exact prices for finite T (finite histories, finite supports). Given the full schedule set w_t(q)=E[z_t(q)|schedule]. It is nonnegative, sums to one, and depends only on the schedule prefix relevant to dates through the allocation: simulated previous labels depend only on previous scheduled means, and any disclosed past signals are already in the prefix. Each current categorical draw is conditionally independent of z_t given the schedule and label past. Hence the exact *mean* active ledgers are Σ w_t(q)(p_t-q). Their expected sum of norms is at most C=E Σ ||L_q(active)||_1 by conditional Jensen. In both statements equality of labels means equality of the entire forecast vector.

For completeness the inherited drift inequalities use only these w, never their integrality. On any completed block let e be the signed mean-balance increment in one coordinate at one price. For d=sign(e), U=(dB')_+-(dB)_+≥0 and 2U=|B'|-|B|+|e|. Thus sums of U pay half of total absolute block changes, since the absolute differences telescope from zero. For the first coordinate, on matching a single common fair test sign and success of every horizontal guard through level i, an increase cannot be undone (first divergence puts all subsequent means on its required side). The guard and fair sign are test events, not signals used by the policy. They select with probability ≥ρ^i/2 after observing the completed subtree. If a price is at distance ≥h_i/3 from the block interval, its mean increment has common sign and magnitude ≥(h_i/3) times its mass. Thus the expected mismatched mass m_i ≤ 96 C δ^(-i), as in [U](16).

For y, put D_y=E Σ_{active t,q} w_t(q)|p_{t,2}-q_2|. All y increments in a leaf are proportional to the same y-q_2 at that price. Remove the first horizontal mismatch when the price is still in the immediately preceding vertical parent. Removed increases total at most B0=Σ l_{i-1}m_i in expectation. Select the surviving positive parts on the common sign and vertical guards through the leaf. Use [U]'s **shared** hidden thinning marks, so conditional guard probabilities equal τ at each level. Selected expected sum is ≥τ^D(D_y/2−B0)/2. Once selected, a later contrary increment is impossible at equal horizontal rank at first divergence (vertical success). At a different horizontal rank the earlier leaf had to match there or it would have been excluded: if q_2 lies between the two leaf means, it lies in their common parent vertical interval and in its ancestors. The later leaf must then mismatch at this level since the sibling horizontal intervals have a gap. Its contrary decrease is at most l_{i-1} times its mass, and shares the first i−1 successful marks. Drop the identity of the earlier selection before conditioning at the later leaf; those shared unfinished tests still have probability τ^(i−1). Count each later price/leaf/level at most once. The total is bounded by C+B1 with B1=Στ^(i−1)l_{i−1}m_i≤12DC; τ^D B0≤B1. Therefore D_y≤(4+72D)C/τ^D. This is the drift leakage charge, not zero, regardless of fractional versus point play.

Leaf i's near set A_i consists of **original** prices within h_D/3 and l_D/3 of its two intervals in the corresponding coordinates (strict). On one realized schedule these sets are disjoint by sibling gaps. The expected total mass missed from its own set is ≤m_D+3D_y/l_D ≤(192+1728D)C δ^(-D-1), using δ≤1 and the displayed widths. No merging on behalf of a forecaster anywhere in this proof.

### The change which matters: predictable masks are fractional

Condition on the schedule. For each visited leaf i, on every active date set a_it=Σ_{q∈A_i} z_t(q)∈[0,1]. Its dependence on the fixed schedule does not spoil predictability in the remaining label filtration; it is generally **not** an indicator. Let E_t=Y_{t,2}-p_{t,2}, S_i(u)=Σ_{t≤u} a_it E_t, Z_i its increment on i's own block, U_i=Σ_{own block} E_t. For the independent Bernoulli block, var(U_i)=v=Ly(1-y)≥3L/16, and E U_i^4=3v²+v(1−6y(1−y))≤3v². Hölder interpolation gives E|U_i|≥sqrt(v/3)≥sqrt(L)/4.

By conditional martingale orthogonality,
E[(U_i−Z_i)^2 | schedule] = E[Σ_own (1−a_it)^2 p_{t,2}(1−p_{t,2}) | schedule]
≤ E[Σ_own (1−a_it) | schedule]/4.
This uses (1−a)^2≤1−a for *all* a∈[0,1]. Cauchy–Schwarz on the joint measure on schedules/visited leaves (total mass M) gives EΣ|U_i−Z_i|≤sqrt(M·miss)/2. If miss≤ML/16, then EΣ|Z_i|≥M sqrt(L)/8. The martingale endpoints immediately before/after an own block are fixed conditional on the schedule, so conditional Jensen bounds this sum by 2 EΣ_i |S_i(active end)|. Disjointness, followed by triangle inequality over the original exact q, gives
EΣ_i |S_i(end)| ≤ EΣ_q |Σ_t z_t(q)(Y_{t,2}-q_2)| + EΣ_{t,q} z_t(q)|q_2-p_{t,2}| ≤ C+D_y.
The second term equals D_y by conditional expectation. This establishes the low-miss lower bound without ever simulating a sample from an allocation. Finite tests include fractional own-bucket shares, prior-label-dependent splits, across-bucket reuse, and a common off-block price.

Take L=ceil((τ/δ)^(2D)), T≥2(Hτ²/δ²)^D. High miss follows from the mismatch bound; low miss from the preceding martingale bound and D_y. Together they give exactly [U](20):
C ≥ δ (μbar τ²/δ)^D /[30720(D+1)].
For example, high miss gives C≥ML δ^(D+1)/[16(192+1728D)]. In the other branch C≥M sqrt(L) τ^D/[16(1+4+72D)]. These imply the stated common weaker bound. For the actual known horizon, pad by repeating a fresh, independently uniform vertex. At each exact price a negative active ledger coordinate cannot become less negative unless its own vertex is drawn, since every subsequent stake is nonnegative. Zero-sum vectors have norm twice their total negative mass. Conditional expected final cost is ≥2C/3, even if the policy reacts to filler labels. For small positive T an independent final fair choice of two labels gives expected cost ≥1: the two final scenarios differ by Σ_q 2 z_T(q)=2 in ledger-array distance. The usual triangle inequality then suffices.

### Endpoint and horizons

[U] §§1–5,7 supply a sequence of actual finite words with log H/log n and log μbar/log n → a=3/2−(9/16)K, −log δ/log n→e=3/2−K/4; the guard ratio limsup −log τ/(e log n) ≤s(z) where z=(a−1)/e, K in [16/41,50000/124747]. Here s is the affine chord of points (w/(R+S),S/(R+S)) for (w,R,S)=(218162683573,1078979219346,33636807474),(222998487403,1080131644240,34582260713), common scale 10^-12. Boundaries are not extrapolations. Taking greatest affordable integer D for each fixed seed gives all large T (not merely a subsequence of horizons); floor loss is bounded for each seed, the D+1 factor subpolynomial. Let the seed improve only to select a fixed seed for each strict interior power. The limiting floors of 10^10(1+u)/(2+u), u=a/e−2s(z), at the two K endpoints are 6492479112 and 6491272228. Since s is affine, after clearing e and the positive 2+u the comparison to either fixed target is affine in K. Positivity of 2+u follows by the same endpoint interpolation. Taking the lesser bound proves the liminf; choose an interior power strictly between 649127/1000000 and the liminf, and absorb fixed and logarithmic factors as in [U]. This proves A. Symmetrizing this whole prior by an independent uniform permutation of the three label coordinates preserves the lower bound: conditional on each permutation, undo it on all forecasts and allocations to obtain a policy in the original game of identical cost. One may even disclose this one permutation in advance. This gives an S3-invariant prior, not a new excursion construction. Since the observable fixed-segment exponent is ≤9/14, Theorem A gives an exponent gap strictly larger than 0.00626 between full fractional play and the fixed-segment comparison. The pre-existing axis-family ceiling <6497/10000 for the specified proof accounting still applies. No argument extends that ceiling to the full game.

## 3. Finite-fan theorem and the public/hidden distinction

For a fixed known label law, suppose its actual **observable-prefix conditional means** are within l1 distance ε of one of m fixed line segments inside P on every date. Also valid if the conditional means and segment are publicly revealed at each round, with centered labels relative to this enlarged filtration. There is a point response of expected cost
  ≤ εT + C_β m^(1−β) T^β
for every g_slice<β<1, where C_β is independent of the segments and m. In particular β arbitrarily above 9/14 suffices. This is not an upper bound on the unrestricted value, nor on an unknown-prior family lacking the stated filtration property.

Project each conditional mean onto a nearest segment and run a distinct virtual scalar controller there, splitting exact physical prices into virtual buckets by line, epoch and scalar price for the analysis; when physical labels coincide true cost can only fall. The scalar parameterization p(s)=(1−s)A+sB is l1-Lipschitz with constant ||A−B||_1≤2. The deterministic H_2^V controller of [S] §12.3 bounds drift and Σ sqrt(N_q) on each path prefix up to its declared budget: its decorated-word problem ranges over words **of at most T**, and the correction/charging proof through (52) charges surviving placements through the actual final abstract request. Thus it works if this line ceases to receive requests unpredictably. Run per-line doubling horizons 1,2,4,...; completed and unfinished epochs contribute at most C_β N_i^β on any realized line, using (48),(50), geometric summation and the prefix property just noted. The mean drift between a physical conditional mean and its proxy adds ≤ε per date summed across virtual prices. For centered label noise, [S](3) gives E||Σ 1_{bucket}(Y_t−E_{t-1}Y_t)||_1≤b_3 E sqrt(N_bucket) per predictable bucket, without conditioning on its future use count. Sum, then use Σ_i N_i^β≤m^(1−β)T^β. Physical predictions need not be restricted by the problem: a valid response happens to use the chosen segments. Their intersection points, near intersections, parallelism, angles and the predictably selected switching frequency are immaterial. It follows that when ε=0 and m=T^(κ+o(1)), a lower exponent 13/20 requires κ≥1/50 by the upper endpoint 9/14; necessity is not sufficiency. For ε>0 the additive term must separately be small for the obstruction to apply.

A hidden per-date slice index is different. Any conditional law q in the convex hull of a collection of means can be generated by sampling a hidden component with that barycenter, then sampling a categorical label. Drawing such an index freshly at each prefix realizes exactly the marginal label tree with original observable mean q. Thus even a tiny fixed collection of hidden component types may generate a full-dimensional set of observable means. Concretely, every [U] active mean has all coordinates ≥1/8, so use the three permutations v_i of (14/16,1/16,1/16) with their large coordinate at i. The mixture probabilities are (16p_i−1)/13 and sum to one. Each v_i lies on its own centroid-to-vertex interior line, the three directions being 120 degrees apart. Fresh independent conditional mixture choices reproduce the original active label sequence, including independence conditional on the schedule. If these types are instead disclosed *before* prediction, forecasting v_i gives three predictable centered ledgers on active dates; trace variance ≤1 gives expected sum of their l1 norms ≤3 sqrt(T) by Cauchy–Schwarz. For a disclosed padding phase, the first repeated vertex costs at most two and its subsequent repeats can be forecast exactly. This illustrates why a provably hard hidden mixture on an apparent finite fan is not geometric noise amplification by observable rotation. Routing on undisclosed latent means is not a legal upper bound. Conversely, a lower bound for players forced to stay on the selected line, or collected by separately summing scores across matched exact physical prices, is not a lower bound for unrestricted players. A common centroid can cancel drift when a balanced cycle of three noncollinear directions has that centroid as its mean; this says nothing about zero stochastic score.

## 4. A strict-word lift and the strengthened slice theorem

Take the actual horizontal words of [U](2),(15), maximum m uses per rank, mean μ, spatial alphabet n and two strict conditional guards ρ_0. Replace the j-th visit to i by (i−1)m+j, a rank in [nm]. This is an online map: every new letter is distinct on a path and the event that every later original rank is strictly on a specified side implies the corresponding lifted event. From [S] §12.1, M(nm/ρ_0)≥μ. The exponent ρ of [S] Theorem 9, whose full limit exists, is therefore at least a/(a+r).

For completeness, the tilt is a free parameter θ in [3/4,1). [U] §§3.2 and 5 use only θ≥1/2, 0<b≤1/2, and u∈[1/2,1]; [U] §4's correction is not needed. Put

    F(u)=(2+2θ)u−2u²−θ+1/2,
    1/(2+θ²) ≤ K ≤ 1/2,
    a=3/2−θ²K,
    r=1/2−(θ−1/2)K.

The endpoint identities are F(1/2)=1 and F(1)=1/2+θ. The concave quadratic has vertex u=(1+θ)/2 and value 1+θ²/2, hence 1≤F(u)≤1+θ²/2 on [1/2,1]. This gives the displayed K interval in every subsequential limit. Since θ<1 and K≤1/2, a≥3/2−θ²/2>1, so the [U] expansion and the strict-word lift remain valid.

The derivative determinant is

    a′r−ar′ = −θ²/2+3θ/2−3/4.

Its derivative in θ is 3/2−θ>0 on [3/4,1], and its value at 3/4 is 3/32>0. Thus a/(a+r) increases with K. At the worst K=1/(2+θ²), direct cancellation gives

    ρ ≥ (6+θ²)/(9−2θ+2θ²).

The exponent ρ is the fixed number supplied by [S] Theorem 9; it does not vary with the auxiliary proof parameter θ. For each rational θ<1 the preceding argument is an unconditional lower bound for this same ρ. Taking the supremum over θ<1 is therefore legitimate and gives ρ≥7/9. Since g_slice=(1+ρ)/(2+ρ), monotonicity gives

    g_slice ≥ (1+7/9)/(2+7/9) = 16/25.

For θ=3/4 the same formula gives ρ≥35/46 and 81/127, recovering the frozen theorem. The rational sequence θ_n=1−1/n (n≥4) approaches the endpoint from below; no uniformity in n is needed because each fixed n proves a bound on the same ρ, and the supremum argument is pointwise in θ. The upper endpoint 9/14 is cited to [S] Theorem 10 Eq. (56), not Theorem 9. Consequently

    16/25 ≤ g_slice ≤ 9/14,
    9/14−16/25 = 1/350.

The all-T constant at 16/25 is not established. This theorem remains a fixed nondegenerate interior slice statement and does not imply an unrestricted O₃ game upper bound.

## 5. What a 300-degree wedge does not buy

The classical isotropic planar Brownian survival exponent in an interior-start opening α is π/(2α), e.g. 3/10 at 5π/3 versus 1/2 at π (Bañuelos–Smits, DOI supplied in the frozen proof). This is a geometric survival probability; it does not certify the sign of a linear drift or the shared-innovation infimum over every legal price.

Exact counterexample in the barycentric tangent plane: remove the closed 60-degree chamber x1≥x2≥x3, Σx=0. Walk through
(1,−1,0), (0,−1,1), (−1,0,1), (−1,1,0), (0,1,−1).
Consecutive differences are permutations of (1,0,−1). Every point is outside the chamber, but the first, third and fifth are noncollinear and sum to zero. Thus no nonzero tangent covector is nonnegative on all of them. Small scaling around the simplex centroid keeps every point strictly interior. This refutes any implication from 300-degree survival to a fixed half-plane guard even with the first direction and orientation known. The wrapping_path is retained as a counterexample, not as a rate estimate.

**General terminal-code obstruction.** In the bounded-innovation D_3 of [S](8)–(10), if the entire terminal price field has the form Z_p=f_p(J) for one finite hidden code J, then E Σ r_t (also with positive parts) ≤3√(2T H(J)). Taking p=x_t kills drift; Pinsker and conditional-entropy telescoping give the bound. This does not cover path-dependent price-indexed last-exit fields of high entropy.

## 6. Exact checks, limits of evidence

`verify_v58_slice_16_25.py` uses only integers and `Fraction`, with no floating literals, assertion statements, or division AST nodes. It binds the two read-only source digests, computes the exact endpoint and gap arithmetic, checks the concave `F(u)` range, the `K` interval, `a>1`, determinant positivity, the fixed-`rho` theta supremum, and the rational sequence `theta_n=1−1/n`. It checks the predictable martingale isometry `metrics[6] == metrics[9]`, exact-price and online-visit guardrails, and the five-step wrapping path. Nineteen semantic mutations are generated and each fails an independent mathematical invariant; none is rejected merely by certificate spelling. Optimized and unoptimized runs have byte-identical output. This verifier does not formalize the upstream statewise Bernstein estimates, the full asymptotic proofs in [U] and [S], or an unrestricted O3 game bound.
