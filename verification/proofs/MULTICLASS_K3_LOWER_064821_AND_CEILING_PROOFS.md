# A predictable profile tilt for three-label exact-bucket calibration

## 1. Result and game

Let Δ₂ be the three-coordinate simplex. With simultaneous play, exact equality of forecast vectors as price labels, and coordinatewise outcome indicators, write
$$
 C_T=\sum_q \big\|\sum_{t:q_t=q}(Y_t-q)\big\|_1,
 \qquad V_3(T)=\inf_F\sup_A\mathbb E C_T .
$$
The law below is oblivious, so it does not depend on the current forecast. We prove
$$
 \liminf_{T\to\infty}\frac{\log V_3(T)}{\log T}\ \ge\ g=64821/100000 .
$$
In particular for every fixed exponent strictly below this number there is a positive constant for all integer horizons. We do not assert an endpoint constant. The old rational is strictly smaller. Neither 811/1250 nor 13/20 is reached. This is a new application of the existing finite-word theorem, not a new calibration game or a lower bound obtained by simulation.

**Local reference (W27).** Throughout, section and parenthesized equation numbers prefixed W27 mean `companion proof modules`, SHA-256 `dafb7168409dd86ada055965e77ac7923b5b9b1c08b6ad6d0222c2cdafa1eced`. We use its proved discrete lemmas on the same game, and detail below what changes in their hypotheses/calculations. The reference is not modified.

## 2. The adjustable horizontal law

Use two independent walks initially at zero, each with unit steps under the reference measure. Given upper path U, use the **fair** lower walk V to define P=M₀=Pr(Vᵢ≤Uᵢ, all i≤t), and Mⱼ=E[1(survival)(2+Uₜ−Vₜ)ʲ]. Put b=M₀/M₁, u=M₁²/(M₀M₂), v=M₂/(bM₃). All are defined on every upper history: the all-minus lower path survives. W27 (12),(13) give the moment recursions and 1/2≤u≤1, 0<v≤u, 0<b≤1/2. Use the following predictable, nonconstant tilt for the upper path:
$$
 t(u,v)=(646+216u-36v)/1000,\qquad
 Q(e\mid\text{upper history})=(1+e\,t(u,v)b)/2,\quad e=\pm1.
$$
Hereafter use θ for this t(u,v) and j for walk time. On the whole strip 7/10≤θ≤7/8: the extrema of the affine expression are bounded by its values at the vertices of 1/2≤u≤1, 0≤v≤u. For example at the initial history (u,v)=(1,1), θ=826/1000, not a parameter chosen after observing the next step.

For any bounded function f of the current profile define
$$
 I_N(f)=\mathbb E_Q\sum_{j<N} b_j^2 f_j/\log N.
$$
The two drifts used below have polynomials
$$
 F=(2+2\theta)u-2u^2-\theta+1/2,\quad
 G=(6u+3\theta)v-9v^2/2-\theta+1/2.
$$
We claim
$$
 I_N(F)=1/2+o(1),\qquad I_N(G)=1+o(1).                 \tag{A}
$$
Here are details justifying the change from constant tilt. In W27 §5.2 the **lower-walk** conditional bridge estimate is pathwise. To bound the exceptional upper paths, its monotone coupling with a fair walk still applies using the same independent uniforms, since at every time Q(+|past)≥1/2. Therefore W27 (14),(15) hold unchanged, in particular Σ E b³=O(1). Conditional on this past θ is fixed, the next sign has mean θb and square one; the relative increments from (12) are eb, 2eub+2ub², 3evb+6uvb²+4euvb³. Using the uniform log Taylor error for relative increments ≥−1/2 in W27 §5.3 shows the conditional drifts of log M₁, log S (S=M₂/M₁), log J (J=M₃/M₁) are respectively (θ−1/2)b², Fb², Gb² with uniform O(b³) errors. No derivative or increment of θ enters: these are logarithms of the moments, not of a θ-dependent potential.

For completeness F≥1 by concavity in u at fixed θ and values 1, θ+1/2 at the endpoints. Since S≤2N+2, telescoping yields EΣb²=O(log N). The centered log M₁ martingale has L² norm O(√log N) by orthogonality and bounded relative increments; nonnegative drift to leading order and summable expected errors imply E(−log M₁)₊=o(log N). The centered upper displacement has L² norm at most √N, hence E|U_N|≤√N+ΣE b=O(√(N log(N+2))). With H=√(12N log(N+2)), the fair lower endpoint tail gives Mⱼ/M₁≤(2+|U_N|+H)^{j−1}+1/M₁ for j=2,3 and large N, exactly as in W27 §5.3. Taking logarithms and using Jensen gives upper bounds (j−1)log N/2+o(log N). The lower bounds follow from S≥1/b, J≥S² and the high-probability bound b=O(√(log(N+2)/N)) off an exceptional set of probability ≤(N+2)⁻⁶ in W27 §5.2. Thus the growth of E log S and E log J gives (A). Completing the square also gives F≤1+θ²/2≤3/2.

On a common subsequence of odd N, take limits I(1), I(θ), I(θ²); these exist on a subsequence since F≥1 and θ is bounded. In identities involving other polynomials one may further extract limits for their finitely many bounded monomials; notation I denotes those limits. In particular 1/3≤I(1)≤1/2 and I is positive and linear. Taylor expansion of log(1+eθb) gives upper-path relative entropy cost I(θ²)log N/2+o(log N). From P=bM₁, 1/b=uS and 1/2≤u≤1 follows E_Q(−log P)/log N→1/2−I(θ−1/2).

Apply W27 §§6.1–6.3: under the **actual fair** stationary peak-walk construction the two outward profile strings are independent fair types in its expected entry count; conditional strict guard in each direction is at least half the fair-lower survival for that string, and log(base mean)/log N≥3/2−o(1). In W27 §4 use for the type change of measure two **independent** Q paths. Their entropy costs add, while each guard sees one path. W27 (11) and its cap/spreading construction now give horizontal words in the sense of W27 (10) with
$$
 a=3/2-I(\theta^2),\quad r=1/2-I(\theta-1/2),\quad e_0=1+r.
                                                        \tag{B}
$$
Specifically log H/log n, log μ/log n→a, limsup log m/log n≤a−1, limsup (−log ρ)/log n≤r. Here H bounds realized length, μ is mean length, m the per-rank cap and ρ the two-sided horizontal guard. One may weaken ρ to realize cost r+o(1). The tilt weights types in a counting proof, never looks at a future outcome and never changes the fair excursion dynamics. In particular a>1, r>0 from the displayed bounds.

## 3. Rate certificate, with integer endpoints

Use W27 §7 signed binary constant-composition words for the positive result. A digit block with d positions and k zeros affords 2^w visits on 2^{w+d-k} scalar ranks, two-sided guard 2^{-k}, where w=floor(log₂ binom(d,k)). Each realization uses distinct ranks. The points (Z,S)=(w,k)/(d+w) give visit bits and guard bits per bit of spatial-plus-guard budget. All rows use d=32768.

|k|w|λ numerator for the chord to the next row (denominator 100000)| minimizing cell | floor(10⁸ × cell lower bound minimum) |
|--:|--:|--:|--:|--:|
|300|2456|20797|4|1528602|
|450|3422|18446|5|836500|
|600|4314|16557|5|394114|
|750|5150|15111|6|152020|
|875|5812|14008|7|35929|
|1000|6448|13119|8|3649|
|1100|6940|12380|8|22802|
|1200|7418|11574|10|98480|
|1350|8112|10728|11|277129|
|1500|8781|9742|14|623288|
|1750|9846|8694|19|1314930|
|2050|11053|7802|26|2427843|
|2400|12376|7034|38|4499879|
|3000|14464| | | |

The table covers z=(a−1)/e₀: (B) bounds it below by [1/2−(7/8)²/2]/(3/2) and above by [1/2−(7/10)²/3]/[3/2−(7/8−1/2)/2], which lie between the first and last Z. Select a chord containing z, and let s=cz+h be its affine interpolation of the guard rate. W27 §7 realizes its two endpoint weights by taking ceilings of the respective copy counts at budget e₀ log₂ n; if necessary add o(log n) copies to cover m since m≥μ/n and (10) bounds the opposite direction. Then log(1/δ)/log n→e₀ and log(1/τ)/log n→s e₀ for the geometric scales δ=min(ρ/(2n),τ/(2P_vert)) and vertical guard τ. This is an actual finite schedule sequence, not a free noise factor.

It remains to show (a/e₀−2s)≥(2g−1)/(1−g). On each chord set
$$
 A=1-2c,\quad q=(2g-1)/(1-g)+2h,\quad B=3/2-c-3q/2,
 \qquad \gamma=B-\lambda/2 .
$$
After multiplying by e₀>0 the required comparison is exactly
$$
 B+I(q(\theta-1/2)-A\theta^2)\ge0.                         \tag{C}
$$
By (A), its left side equals I(D), with
$$
 D=q(\theta-1/2)-A\theta^2+\lambda F+\gamma G .
$$
We bound D below using the pathwise moment envelopes of W27 (17a). They concern the fair lower walk on each fixed upper profile, so they apply unchanged to our predictable selection law. Divide [1/2,1] into n₀=2048 closed cells [L,U] with L=(n₀+i)/(2n₀), U=L+1/(2n₀), i=0,…,n₀−1. Write H(x)=ceil(10⁷√x)/10⁷ and j=1/L−1. Use the enclosing interval for v
$$
 V_l=(1+j)/(1+3j+2jH(j)),\qquad
 V_u=\min\{U,1/[3(1-H(1-1/(2U)))]\}.
$$
The actual v differs by at most O(b) from this interval: use the monotonicity of the two W27 envelopes (§5.5) and outward rounding. D is a fixed polynomial in bounded u,v after substituting the affine θ, so clipping costs O(b); when integrated against b²/log N this error vanishes.

**Finite algebra, fully specified.** Write θ=α+βu+ηv with the coefficients in §2. For fixed u, set T=α+βu and compute
$$
 C=q(T-1/2)-AT^2+\lambda((2+2T)u-2u^2-T+1/2)+\gamma(-T+1/2),
$$
$$
 H_1=\eta[q-2AT+\lambda(2u-1)]+\gamma(6u+3T-\eta),\qquad
 H_2=-A\eta^2+\gamma(3\eta-9/2).
$$
Then D=C+v(H₁+H₂v). Minimize this quadratic on [V_l,V_u] for each u=L,U: if H₂>0 clip −H₁/(2H₂) to the interval, otherwise take the smaller endpoint value. Subtract
$$
 \max\{0,-A\beta^2+\lambda(2\beta-2)\}(U-L)^2/4
$$
from the smaller of the two minima. This is a lower bound for the entire rectangle: the coefficient of u² at fixed v is the expression inside the maximum, and linear interpolation of a quadratic has error coefficient times (u−L)(U−u). Iterate over all cells; choose the least pair (value, index) in lexicographic order. The last two table columns result. The integer floors w are independently obtained as the bit length of the integer binomial minus one; the indicated H is computed by the least integer satisfying the upper square test. All inputs, all loops and all degree-two evaluations are specified here and in the verifier. The smallest downward-rounded entry is 3649/10⁸>0. Thus D≥3649/10⁸−O(b) on every actual profile for each chord, and (C) follows since I(1)≥1/3. No stationarity or numerical fitting of the tilted moment law is assumed.

## 4. Coupling to the simultaneous exact-bucket value

For explicitness, apply W27 §§2–3 as follows. At each node take its independent horizontal word. On the j-th visit to a rank take the j-th letter of that rank's independent vertical word. The ordered pairs are distinct. Recurse to depth D₀; expected leaves μ^{D₀}, maximum H^{D₀}. Inside the separated nested intervals, assign the leaf midpoint means (x,y,1−x−y); W27 §2.1 ensures all are valid probabilities and 1/4≤y≤3/8. Draw independent categorical outcomes given the schedule, L rounds per leaf; use its independent padding sign to fill the horizon. Independent future word continuations are not disclosed. W27 (2),(5),(6) bound expected price mass that misses its own disjoint leaf neighborhood by (192+1728D₀) E C_T δ^{-D₀-1}. These are inequalities on the original mean ledger at each **exact** price. If that mass exceeds μ^{D₀}L/16, use this bound; otherwise W27 §3.2's predictable, fixed-schedule martingale estimate on disjoint sets gives (7), with ν=τ because class two varies. This estimate upper-bounds grouped noise by original exact price score plus absolute drift; it never scores rounded prices instead. With L=ceil((τ/δ)^{2D₀}), W27 (8) applies whenever T≥2(Hτ²/δ²)^{D₀}. Hence the finite-word lower power is
$$
 \frac{\log(\mu\tau^2/\delta)}{\log(H\tau^2/\delta^2)}
 \ \longrightarrow\ \frac{1+U_*}{2+U_*},\qquad U_*=a/e₀-2s .
$$
Positivity follows from (C). For each g' strictly below g choose the finite words **first**, so their finite-word power exceeds g'. Then increasing D₀ with the horizon absorbs the polynomial-in-D₀ loss of (8); finitely many remaining horizons are covered by the last-round bound in W27 §3.3. A single oblivious law at each horizon works for every predictable forecaster, even if disclosed current means are allowed. This proves §1 for the required inf–sup game.

Nothing changes for other K. W27 §8 gives lower power ≥2/3 for fixed K≥4. W27 §9.3 gives, for K≥87 and A=K−1, the all-horizon factor 2⁻²⁰ for its stated power ω(A) in (26). It is not the K=3 endpoint constant.

## 5. A family obstruction, including multisymbol radial words

This is an upper bound on a **certified formula**, not on the calibration game. First allow any predictable θ∈[1/2,1] in the same fair-lower/tilted-upper method, with the horizontal pair (B) and the original ternary repair ν=τ. The proof of (A) is unchanged. Write K₀=I(1)>0 and t₀=√(I(θ²)/K₀)∈[1/2,1]. Weighted Cauchy–Schwarz gives I(θ)≤K₀t₀. Since F≤1+θ²/2 and I(F)=1/2, K₀≥1/(2+t₀²). Thus the actual pair has a=3/2−K₀t₀² and r≥1/2−(t₀−1/2)K₀. The latter comparison pair has nonnegative r since K₀≤1/2. This takes account of the cost of changing the profile distribution, not merely convex combinations under a fixed law. It applies, in particular, to predictable gap-only and finite-regime tilts **in this bounded family**.

Second enlarge the vertical alphabet from two visits per digit to any number m≥2. At a prefix use the radial sequence
$$
 0, S_1, 2S_2, \ldots, (m-1)S_{m-1}.
$$
S₁ is fair; at step i≥2 retain the sign with prescribed probability qᵢ∈(0,1), independently given the preceding sign. Distinct temporal symbols have disjoint signed-rank supports. Independent prefix seeds and lexicographic constant-composition temporal source strings work as in W27 §7, now with radix m. This is a multisymbol temporal word on a scalar vertical axis, **not** a claim that all direct planar codes have this form. Conditional on reaching a temporal digit, a guard is the minimum probability that *all remaining ranks* lie on the specified side. A future positive (negative) rank lies above (below) the current one, since absolute radii increase. At the initial 0 this guard is ½∏_{i=2}^{m−1}qᵢ; at temporal j with 1≤j<m−1 it is min(q_{j+1},1−q_{j+1})∏_{i=j+2}^{m−1}qᵢ; the last guard is one. These statements condition only on revealed prefix signs; future decisions are fresh. Imposing the tests at the current string's prefixes suffices by the first different temporal digit, even for a pruned constant-composition source. This supplies guard cost S equal to the sum of minus base-two log digit guards across a string. The registered alphabet assigns one possible signed rank at a zero and two at every other temporal digit. At length d with temporal counts nⱼ and M retained source strings, its size is M·2^{d−n₀}: different temporal strings have disjoint supports and a given string's coordinate signs are independent across its strict prefixes. We only bound the formula for these **specified costs**, not any cost saved by a different encoding or a stronger guard proof.

Set b₀=59/1000, h₀=917/200, c₀=b₀+h₀, x=2^{-c₀}, y=2^{-b₀}. The integer checks 25^{1000}<24^{1000}2^{59} and 24^{200}<2^{917} imply x+y≤1, c₀>1. For digit j write lⱼ=0 at the initial 0 and 1 otherwise, and gⱼ for the specified digit guard. We claim
$$
 Z_m=\sum_j 2^{-b₀ l_j}g_j^{c₀}\le1.
$$
Base case Z₂=x+y. Appending a new signed radius with persistence q multiplies guards of all previous nonterminal visits by q, changes the old terminal guard to min(q,1−q), and creates a fresh terminal visit of cost l=1. Consequently
$$
 Z_{m+1}=q^{c₀}(Z_m-y)+y\min(q,1-q)^{c₀}+y .
$$
For q≤1/2 this is ≤q^{c₀}+y≤1. For q∈[1/2,1] the bound (1−y)q^{c₀}+y(1−q)^{c₀}+y is convex in q; its endpoint values are x+y and 1. This proves the claim, allowing a different q each transition.

Multiply Z_m over d digits and expand. All M retained words have the same nonzero digit count L=d−n₀ and same specified guard cost S by composition. Hence 1≥M 2^{-b₀L-c₀S}. In base-two units let W=log₂ M, E the spatial-plus-guard budget, so E≥W+L+S and W≤b₀ L+(b₀+h₀)S. These inequalities add for independent products. Eliminating L gives the W27 half-plane
$$
 2S\ge A_0 W-B_0 E,\qquad A_0=2118/4585,\quad B_0=118/4585.
$$
Here and below the quantities can all be normalized by log₂ n, passing to limits with vanishing errors. W≥a−1 to cover the visits, E≥1+r, and A₀<1. Thus U_*=(a−2S)/E≤B₀+[(1−A₀)a+A₀]/(1+r). Substitute the dominating constant-pair expression from the first paragraph. For completeness set P=3(1−A₀)/2, J=(3−A₀)/2. The derivative in K₀ of the fractional term has numerator −P t₀²+Jt₀−J/2<0 by 2P>J>0. Inserting K₀=1/(2+t₀²) bounds this term by [3−A₀+(1+A₀)t₀²/2]/[7/2−t₀+3t₀²/2]. Set v₀=(2(811/1250)−1)/(1−811/1250)−B₀. Its comparison with v₀ reduces to positivity of α₀ t₀²−v₀t₀+κ₀, where α₀=(3v₀−1−A₀)/2>0, κ₀=7v₀/2−3+A₀ and 4α₀κ₀−v₀²=9373794156/4051424224225>0. The t₀ interval is compact, so the strict gap is uniform. Since the rate (1+U_*)/(2+U_*) is increasing in the positive-numerator range, the formula stays strictly below **811/1250** in this enlarged family. Nonpositive numerators are harmless. This rules out neither other horizontal constructions nor vertical embeddings nor a different proof of the noise factor.

## 6. Planar candidates and noise-factor discipline

For a complete balanced ternary simplex recursion, consider children at offsets a(e_j−1/3·1), j=1,2,3, from their parent, with the same a at a given depth, small enough for validity; all three child subtrees are traversed, in any random order, with the same complete shape and equal leaf lengths. Root mean is the uniform vector. At every fixed depth the sum of child offsets is zero, hence for every schedule the sum of all leaf means, counting rounds, is T times the root. Conditional on the schedule the outcomes are independent. The legitimate constant forecast (1/3,1/3,1/3) therefore has one zero-mean terminal ledger. Its expected squared Euclidean norm is Σ_t(1−||p_t||₂²)≤2T/3. By Cauchy–Schwarz its expected ℓ₁ is ≤√(2T). This obstruction is only for this **complete balanced traversal** at the tested full horizons; it does not cover arbitrary pruning or feedback.

As a separate exact small-scale test, use the ten barycentric lattice vertices i+j+k=3, start at (1,1,1), count the current site as visited, and jump uniformly to a neighboring site with minimum cumulative visit count among its neighbors (one unit transferred between coordinates). At site x emit an independent categorical outcome of mean (1+x)/6 coordinatewise. The schedule uses no outcomes. For the constant uniform forecast symmetry makes E C_T=E|3N₁−T|, where N₁ counts outcomes of the first class. The exact dynamic program propagates the joint mass of (site, visit-count vector, N₁), performing the Bernoulli update and the least-visited jump each round. The recorded rational scores through T=10 are **one forecaster's scores against this one law**, not V₃, a minimax lower bound, or a fitted exponent. The asymptotic rate of a general two-coordinate self-repeller remains unresolved.

Finally, the W27 (9) parameter ν is not a free variable. W27 (7) controls the **actual** predictable exact-price noise plus absolute class drift. For K=3 its proof uses (5), which costs τ^{-D₀}; the fixed spare class for ν=1 in K≥4 does not exist in our schedule. A formal relaxation with ν>τ is not a lower bound without another drift/noise lemma. Neither a three-way spatial label nor the availability of several signs alone supplies such a lemma.
