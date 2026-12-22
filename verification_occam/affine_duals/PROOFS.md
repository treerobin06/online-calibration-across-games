# Ordered-word Bellman dual, an affine obstruction and an elementary non-Gaussian bound

All statements about a new bound below are mathematical statements about the word functional, not claims of literature priority. The two supplied proof files use the same definition (lines 5–16). In particular n is the alphabet size, NOT a bound on word length or number of signals. Stops count on BOTH sides. Let q≥1 and c=4^{-q}. All displayed fractions and powers are exact.

## 1. Exact (continuous-state) dual, with no unproved minimax interchange

Let E consist of the empty symbol 0 and intervals [i,j], 1≤i≤j≤n. At a cut use the probability vector z of the discarded-information-free extrema of the remaining *whole* word: 0 if empty and [min,max] otherwise. The vector is conditional on the currently available history; it is not merely the span seen so far. For letter x, let T_x z be the pushforward of z under I→hull({x}∪I), including 0→[x,x]. Write d=z_0, u=sum(z_I:min I>x), v=sum(z_I:max I<x), and R_x(z)=((d+u)(d+v))^q. The following is an **exact dual**:
\[
 M_q(n)=\min_F F(\delta_{[1,n]})
 =\min_F\sup_z F(z),\quad
 F\text{ concave},\quad F(\delta_0)\ge0,\quad
 F(T_x z)\ge R_x(z)+F(z)\quad(\text{all } x,z).
\]
The equalities concern minima of objectives; arbitrary feasible F need not achieve its maximum at that point. All z in the simplex are feasible extrema laws (mix finite deterministic words). The dimension is n(n+1)/2, or 465 at n=30; even for fixed n this formula has continuously many constraints.

Proof: Given any feasible F, telescope the prepend inequalities and Jensen over branches with their actual full first-entry signals (including branches giving the same first letter). The stop-only outcome costs F(δ0)≥0. This bounds every finite tree by F of its extrema law. Conversely let V(z) be the supremum of finite-tree scores with that exact extrema law. It is finite, e.g. by the affine certificate below. Randomizing the root AND revealing the choice at/before the first entry proves concavity, by approximation for each finitely many input trees. Prepending a fixed x with no new information about the continuation, revealing the original tree's entry signals only after x, proves the required one-step inequality, again by approximation. V(δ0)=0. Hence V itself attains both dual minima. In fact V(δ_[i,j])=M_q(j-i+1): containment gives ≤, and prepending i,j to an arbitrary tree supported on [i,j] forces those exact extrema without lowering original entry scores. In particular a full-span pure state suffices. The process “already collected reward + remaining cost” has the upper-bound (supermartingale) sign, not the reverse.

The dual is finite-dimensional in its *state*, not a finite LP in the unknown function. Finite depth is a different definition; no theorem ruling out a different exact finite reduction is asserted.

## 2. Entire affine class solved, not just an ansatz

Normalize F(δ0)=0 by subtracting its constant. An affine F is expectation of a price φ(I) with φ(0)=0. For n≥2 set
\[
 \phi(I)=1+c\,\#(I\cap\{2,\ldots,n-1\})\quad(I\ne0).
\]
This is a supersolution. At endpoint x, one arm of the product equals d, so reward ≤d, paid by stopping. At an interior x, its expected increment is ≥ d+c(u+v): on a strictly separated, nonempty interval the hull gains at least this interior point, and on a stop the cost gained is ≥1. Let m=d+u+v. When m>0 put t=d/m and p=u/(u+v) if the denominator is positive (otherwise choose either p). Then
\[
 ((d+u)(d+v))^q=m^{2q}[t+(1-t)^2p(1-p)]^q
 \le m[t+(1-t)4^{-q}],
\]
by convexity and m≤1. The m=0 case is immediate.

Optimality over **all** affine F: φ([i,i])≥1 by prepending to empty. At each interior x choose z half on [1,x−1], half on [x+1,n]. The two dual marginal prices satisfy
\[
 [\phi([1,x])-\phi([1,x-1])]+[\phi([x,n])-\phi([x+1,n])]\ \ge 2c .
\]
They both equal c in the displayed certificate. Sum over x: two telescopes give φ([1,n−1])+φ([2,n])≥2+2(n−2)c. Pure extensions never decrease φ by the one-step inequality. In particular φ([1,n])≥1+(n−2)c. This proves the affine optimum EXACTLY for every n≥2, and shows a pointwise infimum of globally feasible affine prices cannot improve its cost at the full-span state. It does not rule out genuine nonlinear supersolutions whose supporting planes are not themselves feasible. Pure endpoints and one-half/one-half separated intervals suffice as a short dual optimality certificate for this restricted optimization.

M_q(1)=M_q(2)=1. M_q(3)=1+c exactly, attained by 2 then either terminal 1 or 3 with equal probabilities. For horizon at most two the same value holds for every n≥3 (the first entry earns ≤ d+c(1−d); nonempty second entries earn 1). This truncated value is false already for n=4 at the stated target q's: emit 2, then terminal 1 with probability 1/4, otherwise 3 followed by terminal 2 or 4 with equal probabilities. Score is exactly 1+(3/32)^q+3c/4. Its excess above 1+c is c[(3/8)^q−1/4]>0 when q≤5/4 since (3/8)^5>(1/4)^4. In particular a binary-search-only recursion with the next word constrained to stay on the first chosen side cannot be assumed exact; on four letters such a tree has at most one productive interior pivot per branch under this no-stop-at-interior search convention. The overlapping three-step word is a concrete counterexample to that convention, not to all finite reductions.

## 3. Purely discrete field attains the 3/5 boundary

Here is a non-Gaussian proof of the exact uniform bound M_1(n)≤sqrt(n), hence g_*≤3/5. It does **not** break 3/5. It uses the deterministic excursion accounting (the supplied U34 proof, §9, lines 706–795), but replaces all Gaussian, Fourier, Poisson and entropy estimates by a single geometric mass ratio. For clarity the accounting is included.

Let S_1=0 and S_{j+1}−S_j be iid integers with law P(X=k)=2^{-|k|}/3. Then E X=0, E X_+=2/3, E X²=4 by summing geometric series. Add a vertical shift w with Lebesgue measure. Mark interior columns with thresholds and signs, with plus signs left of minus signs. A mark blocks a positive height ≥ its threshold. A completed positive run has a nonpositive neighbor at both ends. Define the ledger P=(n−2)(2/3) minus the integrated expected number of completed unblocked runs (n≥2). Erasure cannot increase P. Initially P≤E range(S), as the only uncharged interior starts belong to runs hitting the final boundary.

Bill a plus for runs with a preceding nonpositive neighbor on which it is the first block, and a minus for runs with a following nonpositive neighbor on which it is the last. Total integrated bills ≤P: choose a cut between signs, using interior starts at or left of the cut and interior ends to its right. Each sign bill uses its associated resource, no two bills use the same one, and each unblocked completed run uses at least one separate resource. The expected integrated resource count is (n−2)(2/3) since each start or end at each eligible interior point has mass 2/3.

At a free column x, with starting height y>0, let f(y),h(y) be the probabilities of outward success to the left and right: reach a nonpositive height before any positive block or exiting. At endpoint columns there is no mark. Write A(t)=∫_{t}^∞ f, B(t)=∫ h, J(t)=∫ f h with the same limits. Left and right walks are independent so J is the actual cost of insertion, i.e. the mass of completed unblocked runs lost. A or B is the new bill for the corresponding sign. For 0≤b≤1, reducing just the first outward increment by 1 offsets increasing y by b and makes the whole outward path no higher. Success is monotone in this direction (an earlier nonpositive height already succeeds). The shifted step law has density ratio at most 2. Consequently f(y)≤2 f(y+b), so f(y)≤2A(t) for y≥t, and
\[
 J(t)\le2A(t)B(t).
\]
Ties for a translated integer walk lie in a null set of w, also for finite deterministic marks. The integrals are continuous in t, tend to zero (expected range finite), and A(0),B(0)≥2/3 by immediate crossing.

At each entry erase previous pluses not strictly smaller than x and minuses not strictly larger. The column is free. Skip if uv=0; otherwise x is interior. Choose t so that A(t)B(t)=uv/16, possible by continuity. The insertion costs ≤uv/8; add a plus on a higher next letter, a minus on a lower one, neither on equality or stop. A surviving plus's bill never changes because it depends only on its left and no mark there changes while it survives; mirror for minus. On the event of a nonempty wholly higher suffix the plus survives to the end; mirror for lower. Thus expected terminal bills per entry are at least uA+vB≥uv/2. Adding over entries and comparing with the initial P plus all costs gives (3/8)∑r uv≤E range(S). The immediate q=1 reward is (d+u)(d+v)≤d+uv, and ∑r d≤1. The L² maximal inequality for partial sums gives E range≤2 E max|S_j|≤4(E S_n²)^{1/2}=8 sqrt(n−1). (Equivalently stop at the first crossing of |S| above t, integrate t P(max|S|≥t)≤E[|S_n|1_{max≥t}], and apply Cauchy–Schwarz.) We obtain M_1(n)≤1+(64/3)sqrt(n−1).

To remove the constant, substitute fresh independent copies at the letters of an outer tree on a lexicographic product alphabet, including empty copies; reveal only the corresponding history at each entry. Success of the entire later outer word and remaining inner suffix suffices in either strict direction. Independence gives product lower bounds for both probabilities and then for score, so a tree of score Z on n letters gives ≥Z^k on n^k. Taking k-th roots yields M_1(n)≤sqrt(n), including n=1 directly. Monotonicity in q gives the claimed boundary at q=5/4. Randomized vertical translation is accounting, not a Gaussian assumption.

## 4. Why two natural attempts at a strict improvement fail

**Independent symmetric steps: actual initial ledger, not just a loose range bound.** For any deterministic path with all thresholds infinite, its integrated count of interior starts reaching n is exactly S_n−min_j S_j−(S_n−S_{n−1})_+. Indeed levels leaving a positive run ending at n with some earlier nonpositive height have length S_n−min_j S_j; levels starting this run at n are precisely the last upward step. In expectation this count is the initial P for stationary centered steps. With iid symmetric increments of finite positive mean step bill b=E X_+, P_initial≥E(S_n−S_1)_+−b. Conditional on step magnitudes a_i, write the symmetrized sum Y=∑ε_i a_i. E Y²=∑a_i² and E Y⁴≤3(∑a_i²)². Hölder yields E|Y|≥(E Y²)^{3/2}/(E Y⁴)^{1/2}≥(∑a_i²/3)^{1/2}≥(∑a_i)/sqrt(3(n−1)). Thus P_initial/b≥sqrt((n−1)/3)−1. For iid symmetric strictly α-stable steps, 1<α<2, the defining scaling gives the stronger P_initial/b≥(n−1)^{1/α}−1. This is a barrier for paying that unconditional ledger at bounded unit bill; it does not prove a lower bound for M_q or rule out a different way of charging initial runs. The verifier also computes exact initial ledgers for iid signs at n=3..30 by reflecting the endpoint-minus-running-minimum chain, and enumerates all paths through ten steps as a separate check.

**Heavy-tailed shared scale:** take a three-site symmetric random walk with two independent fair step signs multiplied by a common R=2^K, P(K=j)=3·4^{−j}/4. Its first absolute moment is finite. Take the two one-step arms at the middle and t=2^k. For almost every y≥t, f(y)=h(y)=P(R≥y)/2 but the joint success probability is P(R≥y)/4. Integrating gives A=B=E(R−t)_+/2=2^{−k−2}, J=2^{−k−3}. Hence J/(AB)^p diverges for each p>1/2 along k→∞. This also gives a fixed-law counterexample to a uniform pointwise higher-power decoupling without a tail remainder. It rules out this shared-scale shortcut, not every dependent stable process or every tail-truncated argument at growing n.

## 5. What the finite tables do and do not solve

RESULT.json supplies certified intervals for four q values, n=3..30. Lower witnesses are the best of the explicit four-letter gadget, inclusion on a larger alphabet, binary splits with p∈{1/4,1/2,3/4} on disjoint left/right subalphabets (cost (p(1−p))^q plus the weighted children), and tensor lower bounds with ij≤n. A tensor entry is a guaranteed lower bound and not necessarily the exact realized score of the substituted tree. Therefore “best restricted witness” denotes the best recursively guaranteed value in that grammar, not an optimum over all trees. Our upper columns take min(1+(n−2)c,sqrt(n)). U34's separately labeled finite-n bound is imported directly from its theorem, via monotonicity, not recertified by this verifier. The v2.1 q corresponds only to the rounded input label 0.5905; no assertion of an exact source constant there. No finite-n slope is used.

All arithmetic in the verifier is integer/Fraction, including outward-rounded products, binary square roots, and rational powers. For x^q, enclose q between two exponents on the 2^{−55} grid and use monotonicity plus outward integer square roots on the 10^{−30} grid. Probabilities and local integral tests are fractions, not Monte Carlo. The q=1 affine grid and finite threshold/regime tests corroborate, not replace, the all-law proofs.

**Status:** the nonlinear optimum at n=4..30 has not been computed. The continuous state, concrete truncation counterexample, and sharp affine lower certificate explain precisely why the finite searches performed cannot provide it; they are not a proof that an exact algorithm is impossible. No strict sub-3/5 wholly non-Gaussian upper exponent or improvement over P2/U34 is established.

