# Finite Gram obstruction at the Gaussian half-field angle

## 1. Statement and quantifiers

On an alphabet of n=m+1 letters let T be the m by m real PSD covariance of the increments of a centered Gaussian path. The starting value is immaterial: use S_0=0 and the successive partial sums S_j. These increments need not be stationary, have equal variances, be nondegenerate, or be restrictions of an infinite process. Define

    d = tr(T)/m,   R² = max_{0≤i<j≤m} Var(S_j-S_i).

Fix 0≤ρ<1. At each cut k require, for all real coefficient vectors a,b supported on the two respective sides,

    |a' T b| ≤ ρ sqrt[(a' T a)(b' T b)].                         (A)

This is a canonical correlation, not the scalar correlation of neighboring increments. Equivalently the matrix with diagonal blocks T_LL,T_RR and off-diagonal blocks T_LR/ρ and its transpose is PSD when ρ>0. This follows by testing the quadratic form on scaled block vectors. Real PSD also tests complex vectors, hence the complex form of (A) holds.

**Theorem.** Put α=2 asin(ρ)/π. For m≥2,

    R² ≥ [(1-ρ)/(9(1+ρ) 2^(1+α))] d m^(1-α).                   (1)

At ρ=0 one even has R²=m d. In particular, for arbitrary triangular arrays with a fixed uniform cut bound, their normalized Gaussian range cannot have exponent below H(ρ)=acos(ρ)/π. The exponent is sharp for this method. There is no limit covariance or uniform *local* scaling premise in (1).

For the uniform comparison over **all events of the two Gaussian halves** with exponent p, one necessarily has ρ≤1/p-1, where ρ denotes the worst canonical correlation. Indeed choose linear forms with positive correlation c approaching the largest singular value, flipping one sign if necessary. Their unit-variance upper tails at level t have logarithm −t²/2+o(t²); for c<1 the joint upper tail has logarithm −t²/(1+c)+o(t²). The upper bound follows by using the sum; the lower follows by integrating the bivariate density on [t,t+1/t]^2. For c=1 the common upper-tail event gives p≤1/2 directly. A fixed multiplicative constant does not affect this test. The sharp all-events estimate with p=1/(1+ρ) is the heat inequality proved in the supplied GAUSSIAN_PROOF.md §3; necessity above does not use that inequality. The accounting needs p≥q/(2q−1) or a limiting sequence of such exponents, so the admissible cut radius is at most 1−1/q (up to that limit). Substituting in (1) gives H_G(q). This theorem does NOT deduce (A) from inequalities on just hard first-crossing events, nor does it lower-bound actual word-tree pressure.

## 2. Exact finite-block stationarization

It suffices to prove (1) for positive definite T. Add δI, which preserves (A) since it adds no cross term and only increases both marginal variances; then take δ↓0. If d=0 the result is trivial. For positive definite T, tile the integer line by independent copies of the length-m increment block. For each fixed tile origin, a cut between tiles has zero cross term. At any interior cut only the split tile contributes; (A) there and nonnegative variance contributions from all other tiles prove (A) on the whole line, for all finitely supported vectors. Average the covariance over all m origins. The average still obeys (A), by Cauchy–Schwarz over the origins (equivalently convexity of the cut LMIs). This averages covariances, not nonlinear event probabilities and not process laws that must themselves remain Gaussian.

The new covariance is Toeplitz with lag coefficients

    γ_h = m^(-1) Σ_{j=1}^{m-|h|} T_{j,j+|h|}   (|h|<m),  else zero.

Its symbol w(z)=m^(-1) v(z)* T v(z), v=(1,z,…,z^(m−1))', is even, strictly positive and bounded on the circle, with mean d. No cyclic wrap between the end and start of a tile is allowed. All circular integrals below use normalized arc length. For finite coefficient vectors the Toeplitz bilinear form is the integral of the associated Laurent polynomials against w.

## 3. A sector forced by the cut (proof, not a stationarity assumption)

At the cut between positions 0 and 1, the negative-side polynomial can be chosen to have conjugate any analytic polynomial f on the boundary; the positive-side polynomial is z g. Thus (A) gives

    |∫ z f g w| ≤ ρ (∫ |f|² w ∫ |g|² w)^(1/2).

For every analytic polynomial h, factor h=f g with |f|=|g|=sqrt(|h|) on the circle. For h nonzero take its finite Blaschke product I of open-disk zeros with multiplicities; h/I is bounded, holomorphic and has no zeros in the open disk, so it admits a bounded analytic square root O. Take f=I O and g=O; zero polynomial is trivial. The displayed inequality extends to these bounded analytic factors by dilation and polynomial approximation in L² (bounded w; boundary zeros do not change the argument). Therefore |∫ z h w|≤ρ ∫ |z h|w. Apply the complex Hahn–Banach extension theorem to this linear functional on z times analytic polynomials in L¹(w), then L¹–L∞ duality. There is a measurable c with |c|≤ρ and ∫ z^j w=∫ z^j c w for every integer j≥1. Consequently A=w(1−c) has no negative Fourier coefficients and

    |A−w|≤ρ w.                                                     (2)

The Poisson extension of A is analytic, since the negative modes vanish; denote it by the same letter. Because w is even, replace A(z) by (A(z)+conj(A(conj z)))/2 without losing (2). On the real radius the analytic A is then real. On the boundary (2) puts A in the closed sector |arg A|≤θ=asin ρ, with (1−ρ)w≤Re A≤(1+ρ)w. The sector is convex, so the Poisson extension remains in this sector; its real part is strictly positive since w is bounded below. For ρ>0 choose the principal branch and form B=A^(π/(2θ)). Its real part is nonnegative and harmonic. For 0≤r<1 the lower Harnack bound gives

    A(r) ≥ A(0) [(1−r)/(1+r)]^α.

Indeed apply the mean-value Poisson formula on a circle of radius t>r to Re B, whose kernel has minimum (t−r)/(t+r); then let t↑1, using A(r),A(0)>0 real. Combining with (2), and writing P_r w for the Poisson mean centered at z=1, gives

    P_r w ≥ [(1−ρ)/(1+ρ)] d [(1−r)/(1+r)]^α.                    (3)

When ρ=0 every pair of distinct coordinates is uncorrelated, so the sum of all increments already has variance m d; no sector power is necessary.

## 4. Returning to the original finite block

Realize the averaged covariance as a Hilbert-space Gram family X_j. At each fixed tile origin a segment of k increments intersects at most k/m+2 tiles. Its within-tile fragments have variance ≤R² and its different tiles are independent. After averaging, every length-k sum has norm ≤sqrt(k/m+2)R≤(k/m+2)R. Put r=1−1/m and Abel-sum in that Hilbert space:

    ||Σ_{j≥0} r^j X_j|| ≤ (1−r)Σ_{k≥1} r^(k−1) (k/m+2)R = 3R.

Absolute convergence follows, for example, from the common finite marginal variance d. By the symbol integral the squared left side equals P_r w/(1−r²). By (3), using 1−r²≤2/m and (1−r)/(1+r)≥1/(2m), we obtain (1). In particular this argument does not infer short-scale regularity from a single estimate on a block's full span.

Sharpness in the exponent: for ε=asin(ρ)/π<1/2, the positive weight w_ε=|1−z|^(2ε) has positive finite mean. For left/right analytic test product zfg, its integral against (1−z)^(2ε) vanishes (analytic, zero constant term). The ratio of that weight to w_ε has modulus one and argument ≤πε in absolute value. Subtract cos(πε) times the vanishing expression: the residual multiplier has modulus ≤sin(πε), giving (A) by Cauchy–Schwarz. For l consecutive increments, the geometric polynomial has modulus ≤C min(l,1/|θ|); integration against w_ε≤C|θ|^(2ε) yields variance O_ε(l^(1−2ε)), uniformly in the starting position. Gaussian maxima of m+1 signed partial sums cost at most an additional O(sqrt(log(2m))) by the scalar tail and a union bound. Constant diagonal and the usual proof's height shifts hold for this family: Fourier Cauchy–Schwarz bounds (T^−1)_jj by ∫w_ε^−1<∞. This reproduces sharpness of the power, not optimality of the numerical prefactor.

## 5. Unequal variances, accounting normalization, and what is obstructed

Write c_j=E(X_j)_+=σ_j/sqrt(2π), σ_j²=T_jj. In the supplied proof the same c at every edge is a hypothesis, not automatic for arbitrary Σ. The direct global-budget extension is obtained by using C for the mass of surviving completed runs and P=Σ c_j−min c_j−C. At the cut on edge k, interior starts on the left and interior ends on the right have total mass Σ c_j−c_k. Therefore this P dominates the bills at every cut and insertion changes it by exactly the same J. With empty barriers the total mass of interior starts **including the last site** is Σ c_j, and after subtracting completed runs the residual consists of the runs that start after the first site and reach the last. At a fixed path the vertical shifts for precisely that last event have length S_m−min_{0≤j≤m} S_j. Taking expectations yields

    P_0 = E max_{0≤j≤m} S_j − min c_j,                            (4)

by centering and sign symmetry. The direct threshold selection of GAUSSIAN_PROOF §§1–2 uses λ≤min c_j; this is its minorization, not a forced rule for all conceivable accounts. For any segment attaining R², E max S≥E max(S_i,S_j)=R/sqrt(2π). Hence 1+P_0/λ≥R/min σ_j when min σ_j>0. Since d≥(min σ_j)^2, (1) rules out any improvement of the exponent in this normalized budget, even with arbitrary positive unequal diagonal, and even if the initial location is a random offset absorbed into the vertical translation. A zero increment is allowed by (1), but gives no positive λ by that minorization. Scaling all increments towards zero, or using the zero covariance, is not a word bound.

This is a sharp obstruction for **every finite Gaussian covariance using the unrestricted split comparison and this range/linear accounting**. It does not prove that every Gaussian proof, every choice of insertion rule, every hard first-crossing exponent, or the actual word pressure is obstructed. Upper-bounding costs by an all-events cut norm is a sufficient method, and its failure does not furnish a first-crossing counterexample for an arbitrary covariance. The constructions for a particular spectral law in w17 PROOFS §§1.3–1.4 do not establish such an implication.

## 6. Discrete countercheck: a pointwise gain can be useless

Take independent pairs of unbiased signs (X_{2j−1},X_{2j}) with masses (1−r ab)/4 for signs (a,b), r=1/5; use the first m signs, allowing a final singleton. At a pair boundary the halves are independent. At a split within a pair the other variables are independent auxiliary randomness on their respective sides. Conditional event probabilities given each of the two signs range in [0,1]. For fixed right factors, (Pr E Pr F)^p−Pr(E and F) is concave in the left factors for 0<p≤1, and conversely. It therefore suffices to check the 4×4 indicator rectangles of two signs. The worst mixed singleton has mass (1+r)/4 and marginal product 1/4, so the exact all-events point exponent is p*=1−log_4(1+r). In particular r=1/5, p=6/7 work since (6/5)^7<4; this exceeds q/(2q−1) at q=122103/100000 even though r is larger than 1−1/q. Thus covariance alone cannot imply the Gaussian *necessity* direction for non-Gaussian laws.

At an insertion column splitting the first dimer, block its neighbors at height 0 whenever they are interior; an endpoint already terminates the walk. Only an immediate first crossing is then possible on each side. At y in (0,1) the probabilities are 1/2,1/2,3/10; above 1 all vanish. Thus at t=1−h with 0<h<1, A=B=h/2 and J=3h/10. The ratio J/(AB)^p grows as a positive multiple of h^(1−2p), so no finite constant satisfies the required integrated bound for **any** p>1/2, already at n=4. Also Var S_m=m−2r floor(m/2), not a subdiffusive growth law. The exact n=4,…,32 dynamic program tracks (current height, attained maximum, last sign) only; it does not optimize over all non-Gaussian laws or certify a bound on M_q(n).

**Continuous heavy-tailed comparison.** Independently of the entire sign path multiply every increment by the same Pareto(3) radius Z, with Pr(Z>z)=z^(-3) for z≥1. This is a centered, finite-variance, continuous-marginal process with the same normalized increment correlations. E[Z]=3/2, E[Z²]=3, so every expected maximum and P_0 above scales by 3/2 and every terminal variance by 3. For the same immediate-neighbor barriers and t≥1 the tail integral of Pr(Z>y) is t^(-2)/2, so A=B=t^(-2)/4, J=3 t^(-2)/20, and J/(AB)^p diverges as t^(4p−2) for p>1/2. These formulas are checked for all 29 sizes and at 15 threshold scales. Thus adding this heavy tail removes the atoms but not the failure. It is not a test of all continuous non-Gaussian couplings.

**Critical-number check.** The defining equation is cos(πs)=s/(2+s), with decreasing left and increasing right sides on [0,1/2]. The verifier brackets π by the alternating series in Machin's identity π=16 atan(1/5)−4 atan(1/239) (the tangent double-angle formula twice gives tan(4 atan(1/5))=120/119; subtraction gives tangent 1). Alternating Taylor bounds for cosine and rational substitution bracket the unique root and its increasing transform (1+s)/(2+s). These enclosures describe the method's benchmark, not a matching lower bound for g_*.
