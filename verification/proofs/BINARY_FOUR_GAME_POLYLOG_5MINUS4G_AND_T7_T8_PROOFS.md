# Binary exact-bucket calibration: extracting dense prefixes before scale matching

## 1. Model; what is new

A bit y and a private point p in [0,1] are chosen simultaneously. The scalar loss is the terminal sum over exact real labels of the absolute signed residual. In the fractional game the forecast is a predictable finitely supported law z and a label receives z(p)(y−p), not a sampled update. F is the fractional minimax risk; O is the fixed-string point minimax risk; B is the largest known-prior point best-response risk; V allows the opponent to use earlier reported points and bits but not the current private point. All are expectations of cumulative, unnormalized loss, known integer horizon. Prefix marginals and convexity give F≤O; finite minimax on the closed convex hull of pure trees' finite payoff vectors gives B=O; O≤V by strategy inclusion. Binary two-coordinate vector normalization doubles each value but leaves ratios unchanged. The argument is for the scalar outer l1 score, not an outer power above one (where unrestricted fractional splitting can give zero).

Let L(t)=1+floor(log_2 t), s=s_* the fixed critical word exponent from C2, 0<s≤1, a=1+s/2, and g=(1+s)/(2+s). In particular 1−g=1/(2+s)≥1/3. We prove, with positive horizon-independent constants,
    
    c T^g / L(T)^{3(1−g)} ≤ F_T ≤ B_T=O_T ≤ V_T ≤ C T^g L(T)^{2−g},
    1 ≤ V_T/F_T ≤ C' L(T)^{5−4g}                        (every integer T≥1).

Only the lower transfer is changed. The refinement is not obtained by deleting a log in the upper board or by treating Cauchy as better than sharp. A uniform-per-emission strict word admits a *dense bounded continuation*, and one can choose the nominal extraction horizon larger than the actual playing horizon. The latter compensates for the shorter hard cap. This boosts the earlier lower exponent of L in the denominator from 3 down to 3(1−g); the ratio saves 3g log powers. Here and below “input” refers to an existing mathematical result. The new implications from the inputs are proved below, rather than inferred from finite computations.

## 2. Input ledger and accounting of C2

Source C2 is the authorized c2_logratio_sep/REPORT.md (sections “Critical-power ratio” and “Finite-horizon certificates”), checked against its AUDIT_REPORT.md. There is no PROOFS.md at the requested C2 path. The following are the specific previously established input lemmas, with no appeal to a guessed sharpness property of the words:

* A homogeneous strict word on m ordered symbols is a law on a finite alphabet of finite words, with an entry guarantee ξ in each direction at **every** emission: given its entry signal, including the current symbol but not its future, the probability all later emitted symbols are strictly on the designated side is at least ξ. Empty futures qualify in both directions. Internal entry signals may be forgotten by conditioning down to the emitted prefix. If its length Z is at most B almost surely, its word budget is m² B and its gain is m ξ E Z (or the analogous sum for variable guarantees). These are capacity and expected weighted emission count, not calibration scores. The separated-block input converts gain to a fractional calibration lower bound at least gain/384 at any prescribed horizon covering the budget, by presampling a mean word, independent block noise and the fill. Independent ordered lexicographic substitution multiplies budgets and at least multiplies gains. Indeed, to contribute at a substituted letter a directional success inside its copy and one outside suffice; copies use fresh randomness, and entry conditional directional guarantees multiply. Distinct future outer indices dominate their entire inner subwords. Empty copies can be continued past, and a future subword ending early cannot spoil a success.
* C2's already proved all-horizon word filler: for *every* positive integer t there is a strict word of budget ≤t and gain ≥c_f t^g/L(t)^3 (its final word just **before** applying the separated-block lemma; the bounded-horizon adjustment is by one letter). Only one application of a separated-block lemma will be needed below. A lower bound on F by itself would not be a filler.
* Upper: weak-to-strict fair marks; a sign chain of length K has probability ≤2^(−K). At most T starts and T unit scores per bad event lead to K=O(L) and an inflated alphabet O(nL), pressure O(n^s L^s+1). Four coupons/modulo-eight colors are constants, finest-scale loss O(sqrt(T)); U2 carries h^s against the occupancy bound h^(−s)L^s. Exit posterior rearrangement, Hardy at a>1, and ranking with a hidden fair direction have horizon-independent constants. There are O(L) widths; applying the moment root pays (γ L^{1+s})^{1/(2+s)}. Pruning D=Theta(L) menu choices loses one L in the opening coefficient; simultaneous interval/label/sign control is a single opening log Γ=O(L). Hence γ=2DΓ=O(L²). Suffix placement discrepancy accounts for additive O(L²), not a leading multiplicative loss. Hölder contributes T^g. The leading power (3+s)/(2+s)=2−g is unchanged. No independent epoch, peeling or loglog factor is inserted.
* Here is the lower extraction input with its parameters exposed. At any sufficiently large integer **nominal horizon** N, U=sqrt(N)/1024, D=L(N). There is a good set of groups i=(j,h,b,d), with n=2^j alphabet scale, P the dyadic product of the two side parameters, b the rare-direction bin, and
       
      R=n^s/P^a, H=n²R, R'=Rb^a, H'=n²R'=Hb^a,
      P/b≤4, H≤8U, H≥U D^(−D0), b≥D^(−D0)

  for some fixed D0. The good sum satisfies Σ_i w_i k_i≥c_0>0, where w_i=(H/U)^α b^β, α=(a−1)/a>0, β=a−1. C2's critical pressure bounds the normalized counts k_i above by a constant. In obtaining this sum, the descending-doubling/critical crossing requires no convergence rate, the child-bin products give a geometric tail with exponent α, type-change distances a summable dyadic tail, and discarding the bad tails costs O(D^{1−D0 α}+D^{1−D0 β})=o(1). Thus no new imbalance-count factor has been hidden before k_i.
* In each such group, balanced marking gives a strict word with expected count ≥c k_i R'. Pair a copy with a fresh reflected copy, matching dyadic imbalance type. With at most C D types, E Z ≥Σ_u(E Z_u)^2 ≥ c k_i² (R')²/D. The first inequality counts the matching pairs by independence, the second is Cauchy–Schwarz. The product alphabet has m=(7n)² ordered symbols (pad unused labels), and **each emitted pair**, at entry, has both strict guarantees at least ξ=P/(32b). These facts, not just an aggregate score against an unknown prior, are essential. One can equally start from C2's already capped word: its cap floor((R')²) retains a constant fraction of this mean by the conditional future-count estimate. The previous proof used this hard cap as the budget. We will not. The matching law is finite; its public prefixes do not include future bits or a presampled random tape.
  
For fixed K one can take one good group with

    v=1+log_2(8U/H')≥1,        k_i ≥ c_K v^K / D.               (1)

Indeed put r=log_2(8U/H), z=log_2(1/b); then v=1+r+az. At a fixed j the r values lie on a shifted a-spaced lattice in [0,∞), and z runs over nonnegative integers. Since w_i is a constant times 2^(−αr−βz), the double sum of w_i v^K is bounded uniformly over the shift, by the convergence of two geometric series with polynomial moments. Sum over two directions and O(D) j's. Dividing the positive lower on Σw_i k_i by the upper on Σw_i v^K proves (1). Here j-pigeonholing costs D, squaring the count costs D², matching types costs the third D. The old proof's weighted extraction removes a loglog cost, leaving precisely D^(−3) in the mean fraction, not in the pressure bound itself. None of these input costs is being declared necessary in the actual games.

## 3. A bounded continuation with constant occupancy

**Prefix lemma.** Let μ be any law of bounded finite words, and let Z count its emitted symbols, not latent time steps. Suppose E Z≥4k for a positive integer k. There is a fixed positive-probability *reached* prefix h (possibly empty) such that the conditional remaining word truncated at its first k letters has mean length at least k/2. Any common per-entry strict-side lower bound survives in this new word.

Proof. Write “reach h” for the event the word begins with h, including paths on which it then stops. Do not condition on exact termination at h or on the event that k further letters arrive. Suppose every reached h whose length is a multiple of k has conditional probability <1/2 of emitting k more letters. Conditioning successively at these multiples yields Pr(Z≥jk)≤2^(−j), j≥0. The tail-sum formula E Z=Σ_{i≥1}Pr(Z≥i)≤k Σ_{j≥0}2^(−j)=2k contradicts E Z≥4k. Thus some h works, and E min(Z−|h|,k) conditional on reaching h is at least k/2. Select that *specific word prefix* offline. In the rerooted law, at every nonempty new entry prefix u up to the cap, reaching u has exactly the original conditional law of reaching hu given h. The future tail after hu in the capped law is a prefix of its original future. Every old directional success implies the new one. Any richer entry signals can first be averaged given hu, because the lower guarantee is uniform. No conditioning on a successful suffix, choice based on the calibration history, rebasing of price residuals, or simulated free calibration rounds occurs. Only a new presampled word law is constructed. □

Important failure modes: At the empty root E Z large need not make E min(Z,k) comparable to k (rare long paths). Nor can one pick a prefix on the event that the *future* succeeds; directional guarantees can change. An expectation-only score carried by some nonuniformly weighted letters would not suffice. This is why the step is applied after symmetric matching, before block noise.

## 4. Inflated nominal horizon and the improved theorem

Take actual integer T sufficiently large, J=L(T), and choose N=T J³, D=L(N); J≤D≤4J. Apply (1) with fixed K=5 at N. Put A=(R')² and v as above. The strict paired word satisfies

    E Z ≥ c_1 A v^10 / D³ .                                    (2)

Constants through this argument depend at most on the fixed critical data, not T or the chosen i. We have the exact identities

    m²A=7^4 (H')²,       m ξ A=(49/32)(H')^{2g},
    H'=16U·2^(−v),       U²=N/1024².                            (3)

For the middle identity, (P/b)^a=n^s/R', 2−1/a=2g, 2+s/a=4g. Thus m ξ A divided by (m²A)^g is the fixed positive constant c_*=49/(32·7^{4g}). Also R'≥4^(−a)n^s and therefore R'≥4^(−2a/(2+s))(H')^{s/(2+s)}. The good set gives H'≥U D^{−D0(1+a)}, hence A/D³→∞ uniformly there, since s>0. This justifies all floors below even if v=1; no assumption uniform as s→0 is used.

Choose a positive fixed η≤c_1/4 so small that

    η · (7^4·256/1024²) · sup_{v≥1} v^10·2^(−2v) ≤ 1.

The supremum is finite. Let k=floor(η A v^10/D³). For all large T this is between (η/2) A v^10/D³ and η A v^10/D³. By (2), E Z≥4k. The prefix lemma gives a strict word of same alphabet and ξ, hard cap k and E length ≥k/2. Set T0=m² k, its **new** integer budget. By (3) and N/D³≤T, T0≤T. Conversely N/D³≥T/64, so T0≥c_2 T v^10 2^(−2v). Consequently t=floor(T/T0)≥1, t T0≥T/2, and L(t)≤c_3 v. The last estimate uses t≤C 2^(2v)/v^10 with v≥1, not t≤C D³ 2^(2v); this is precisely what inflation of N fixes.

The gain before filling is bounded below by
    
    m ξ k/2 = (c_*/2) T0^g (k/A)^{1−g}
            ≥ c_4 T0^g v^{10(1−g)}/D^{3(1−g)}.                  (4)

Substitute the previously proved strict filler of budget ≤t into each emission. The total budget is ≤tT0≤T. The new gain is at least
    
    c_5 (tT0)^g v^{10(1−g)}/[D^{3(1−g)} L(t)^3]
       ≥ c_6 T^g / J^{3(1−g)},

because 10(1−g)≥10/3>3, v≥1 and D≤4J. All factors spent on the (possibly short) filler are accounted for at the chosen group. Apply the separated-block input once. Bounded T can be covered by decreasing c: against a fair random constant string, after the first fractional forecast every further update has the same sign at each bucket, so the expected loss is at least 1/2. The point upper for bounded T follows from V≤T. This proves §1. No use of a critical exponent limit with a horizon-dependent constant, or of unproved equality cases, is involved. With the supplied strict g>0.5802965, 5−4g<2.678814. This proves the requested O(L^{4−g}) and a strictly stronger bound; not O(L^{3−g}), O(L²), O(log T) or a constant by this calculation.

## 5. Finite certificates, what they establish, and what they cannot

For each T=7,8, RESULT.json gives a complete fractional policy at all 2^T−1 outcome prefixes. Row i, in zero-based breadth-first order, contains nine nonnegative integer weights w_ij of sum S=10^7 at prices j/8. For each possible outcome word y of length T the score in integer units is

    A_y=Σ_{j=0}^8 |Σ_{t=1}^T w_{i_t,j}(8 y_t−j)| ,
    loss=A_y/(8S),  i_1=0, i_{t+1}=2i_t+1+y_t.

Because the policy is deterministic as a fractional policy, the maximum over all outcome strings is also an upper bound against even an adaptive choice of bits. These prices are legal real prices in the unrestricted game; one feasible policy proves an upper, not grid exactness or equality. Complete integer enumeration gives maxima 129025880 and 140583435, respectively, and hence F_7≤3225647/2000000, F_8≤28116687/16000000. Discovery used an LP; checking does not.

External finite input: Z. Zou, “The Exponent of Sequential Calibration Against Adaptive and Oblivious Adversaries,” arXiv:2612.26869v1, Theorem 5 and Appendix E, https://arxiv.org/html/2612.26869v1 (also see the Appendix E tables in the same version). The paper establishes unrestricted O=B exactly at T=3,...,8, plus V>O over arbitrary real reports; the quoted T=7,8 fractions are recorded exactly in RESULT.json. Its outward lower bounds on V_7,V_8 are 16803848/10^7 and 18270874/10^7. Compare exact rational numbers: F_hi<O<V_lo for both. The local certificate extends the C2 four-game chain through T=8: the F<B parts at 7 and 8 use **new independently verifiable strategies**, the O<V parts use Zou's existing theorem. We do not claim to reprove its minimax certificates. Zou's Theorem 1 bounds V/O, not V/F: its D=1+floor(log_2 T) and V/O≤2^68 D^{9−2E}=O(D^8); O≥F prevents simply substituting F. No identification of its numerical lower exponent bound with the supplied sharper g bound is needed for our theorem.

At T=1 the full ratio is 1 and at T=2 it is (3/4)/(13/18)=27/26. For T=3 the exact V_3=29/28 and C2’s certified F bracket imply V_3/F_3>11168/10000; for T=4,...,6 the crossing brackets remain bounds. T=7,8 give rigorous lower ratios V_lo/F_hi, not exact V/F. A constant C valid for all T must exceed the three-round lower bound; that is not growth. Independent hard short blocks do not force their *absolute* residuals to add when an old price can be reused with opposite sign (even two visits to 1/2 with bits 1 and 0 cancel). Multiplicativity here concerns strict-word gains and budgets, not minimax ratios. Neither constancy of transfer nor a divergent ratio or monotonic trend is established. The exact computation tests finite statements and basic proof identities, not the all-horizon theorem by enumeration.
