# Sharp angle at fixed partial-sum variance exponent

Let a nonzero real second-order stationary sequence have finite spectral measure μ and
V(n)=Var(X_1+...+X_n). Center the increments. Assume precisely
limsup(log V(n)/log n)=2H with 0<H<1/2 (zero variances may be given log = −∞).
Let ρ be the supremum of absolute correlation over *all finite real linear combinations*
of past (indices ≤−1) versus future (indices ≥0). Then ρ ≥ cos(πH).
No continuity, asymptotic prefactor or pure-power assumption on μ is needed.
This is about linear correlation; for Gaussian processes this is the canonical
past–future quantity used in the proof. It does not identify the best bound for
the special run events or the game exponent.

**1. Locate the critical integrability index.** Write z=exp(iθ), s=|1−z|, and
b*=sup{b≥0: ∫s^(−2b)dμ<∞}. For |θ|≤1/n the squared geometric sum is at least
c n² (rotate the phases into an arc of length one radian). Thus for every η>0
μ(|θ|≤1/n) ≤ Cη n^(2H+η−2). Dyadic shells give integrability whenever b<1−H;
there is no atom at zero. Conversely, for 0<b<1 with that integral finite,
min(n,2/s)² ≤ C n^(2−2b)s^(−2b). The spectral variance formula gives H≤1−b,
so b*=1−H, strictly between 1/2 and 1. The same conclusion applies if the
two-sided logarithmic limit exists.

**2. One causal filter and its mirror.** For t∈(0,1/2), r=1−t and an exponent
a near b*, use F_t(z)=(1−rz)^(−a) on the future and z^(−1)F_t(conj z) on the
past. Their Taylor coefficients are real and absolutely summable for each fixed
t, so partial sums are admissible finite filters and converge uniformly. Both
squared norms equal N_a(t)=∫D_t^(−a)dμ, where D_t=|1−rz|²=t²+(1−t)s².
The real cross product is ∫Re Φ_t D_t^(−a)dμ with
Φ_t=z exp(−2ia arg(1−rz)). Reflection symmetry makes the complex integral real.
Consequently this integral is at least −ρN_a(t).

Assume ρ<−cos(πb*). Fix d>0 and a compact neighborhood I of b* in (1/2,1)
with cos(πa)<−ρ−2d throughout I. For constants K large and η small,
Re Φ_t≤−ρ−d on Kt≤|θ|≤η, uniformly for small t and a∈I. Indeed
1−rz=(1−z)+tz, |tz/(1−z)|=O(1/K) there; on either side the argument of
1−z is θ/2−sgn(θ)π/2. The phase error from ±πa is O(η+1/K).
The portion of N outside |θ|≤η is bounded by a constant independent of t,a.
Since Re Φ_t≤1 everywhere, comparison with −ρN gives a constant c>0 such that
μ_t(|θ|<Kt)≥c N_a(t)−C, where dμ_t=D_t^(−a)dμ. All constants in this step
are uniform over a∈I.

**3. Forcing too much growth.** On |θ|<Kt,
D_t−D_(t/2)=3t²/4−t s²/2 ≥t²/2 for t sufficiently small (depending on K),
while D_(t/2)≤(1/4+K²)t². Thus (D_t/D_(t/2))^a≥1+c1 there, uniformly in I.
Everywhere D_(t/2)≤(1+2t)D_t, by the explicit formula, so the same ratio is
at least 1−C1 t globally. Integrating the two bounds and using the forced
mass gives N_a(t/2)≥(1+κ)N_a(t)−C2 for sufficiently small t, with κ>0
independent of a∈I. For a>b*, N_a(t)→∞ by Fatou's lemma, whether or not
the critical moment at b* exists. Start below t0 where N≥2C2/κ; dyadic iteration
forces growth at least t^(−log2(1+κ/2)) along t=t0 2^(−j).
But for b<b*<a, D_t≥t² and D_t≥s²/2 give
N_a(t)≤2^b t^(−2(a−b))∫s^(−2b)dμ. Choose b<b*<a in I so close together
that 2(a−b)<log2(1+κ/2). Contradiction. Hence ρ≥−cos(πb*)=cos(πH).

**Attainment and scope.** For w=s^(2ε), the finite-cut phase subtraction in
GAUSSIAN_PROOF.md gives ρ≤sin(πε). Here V(n)≍n^(1−2ε): use the geometric
sum upper bound, and for the lower bound integrate θ∈[1/(2n),1/n].
The theorem now gives equality for the supremum of finite cuts (not for a
fixed finite matrix). Irregular positive modulations, multiple poles and
changes away from zero cannot give a smaller uniform angle at the same H.
An odd spectral component is not admissible for a real stationary sequence;
symmetrizing it removes that component. No claim about an α-stable process
of infinite variance is obtained from this theorem.

**If H is only an upper growth budget.** The same obstruction holds under
V(n)≤n^(2H+o(1)) for 0<H<1/2. Step 1 still gives b*≥1−H.
If b*<1, Steps 2–3 give ρ≥−cos(πb*)≥cos(πH). If b*=1 with the endpoint
moment divergent, the same contradiction proof works in a compact positive
neighborhood of 1 (no step uses the strict upper bound a<1 there; only
cos(πa)<−ρ−2d is needed when arguing against ρ<1). If ∫s^(−2)dμ is finite,
take a=1 directly: D_t^(−1)≤2s^(−2), and Φ_t→z(1−conj z)/(1−z)=−1
away from zero. Dominated convergence gives a correlation tending to −1.
This also handles b*>1, and μ cannot have an atom at zero under the assumed
variance growth. Thus allowing a smaller actual growth exponent cannot help.
