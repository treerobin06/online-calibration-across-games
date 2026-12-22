# Ternary exact-bucket calibration: exact two-round value and scoped obstructions

**Conclusion.** We prove \(V_3(2)=32/15\) on the *continuum* simplex, determine finite mesh game values through three rounds, and isolate three specific failures of proposed 2D transfers. We neither improve W17's asymptotic upper bound nor prove a universal obstruction.

## 1. Game and exact benchmark

At each round both players move simultaneously with independent current private draws; the forecast is a single point \(p\in\Delta_2\); the outcome is \(e_y\). Both become public after the round. The cost is \(C=\sum_p\|R_p\|_1\), where \(R_p=\sum_{t:p_t=p}(e_{y_t}-p)\). In particular a distribution over grid vertices is not a fractional update at those vertices.

W17 Theorem 1 gives polynomial power \(5/7\). W17 Theorem 3, equations (25a), (26a), (35), (36), (43), uses a coloring of a **cube of log resolutions**, followed by row-residue counting for rectangular ledgers; the coloring does not produce a path of spatial length \(M^2\). For \(K=3\), \(H_p=\arccos(1-1/p)/\pi\), and the critical pair obeys \(h=H_q,\ 2q=1+3h\). Its estimate is \(C[T/M+M^{2+h}\log^2(2T)]\). Choosing dyadic \(M\asymp(T/\log^2(2T))^{1/(3+h)}\) gives \(T^{1-1/(3+h)}\log^{2/(3+h)}(2T)\), not a pure power claim at the endpoint. The bracket for the *polynomial exponent* is
\[
  0.710295264105953 < u < 0.710295264105954,\qquad
  0.451790309585169 < h < 0.451790309585170 .
\]
Our verifier checks the signs of \(\cos(\pi h)-1+2/(1+3h)\) at the latter two rational endpoints by the alternating arctangent series in Machin's formula and the alternating cosine series. This expression is strictly decreasing. If the bias and invoice form remain unchanged, targets \(u<0.705\) and \(u<0.700\) require respectively \(h<23/59\) and \(h<1/3\).

W25 Theorem A is stronger than an independent-row statement: an actual word embeds scalar pressure on all three *aligned* direction tests, even with adaptive choice of the tested reference line. Its Theorem B concerns a different object, a simultaneous feasible array for a positive factorized invoice relaxation. At the critical isotropic shape \(n=M^{1-x}\), \(D\asymp M^{2x}\), \(x=\eta/(2+3\eta)\), \(\eta=1/(\pi q\sqrt{2q-1})\). Indeed (35) at isotropy scales as \(M^{2q-1} n^{3-2q+h}D^{1-h}\); the base branch of (36) as \(M^{2q+1}n^{1+h-2q}D^{-h}\). Their ratio is \(n^2D/M^2\). Substitution of that \(D\) and \(2q=1+3h\) gives \(M^{2+h}\) in both. The derivative in the moment parameter vanishes when \(2x=(1-3x)\eta\). Optimizing over moments or tolerances in that relaxation is therefore not a new upper bound. W26 realizes simultaneous charges of order \(M^2\) on one history, not charges of order \(M^{2+h}\). Neither fact lower-bounds the forecasting value.

## 2. Direct simplex Bellman game

Let \(G_M=\{g\in\mathbb Z_{\ge0}^3:\sum g_i=M\}\), representing prices \(g/M\). Rescale the state by \(M\). Each of its \(\binom{M+2}{2}\) exact buckets has a tangent vector \(s_g\); \(U_{gy}\) adds \(Me_y-g\) at bucket \(g\) and zero elsewhere. With terminal function \(D_0(s)=\sum_g\|s_g\|_1\),
\[
 D_h(s)=\min_{a\in\Delta(G_M)}\max_y\sum_g a_g D_{h-1}(s+U_{gy})
       =\max_{b\in\Delta_2}\min_g\sum_y b_y D_{h-1}(s+U_{gy}).
\]
The answer on this grid is \(D_T(0)/M\). Backward induction applies because the whole realized pair is observed before the next move, the state is sufficient for payoffs and transitions, and the stage game is finite simultaneous zero-sum. One can use optimal continuation strategies separately at each realized pair. No commutation of the observed outcome and private forecast is assumed. This is a Bellman recurrence for *actual calibration*, not a definition of a 2D scalar sign pressure. The line and cell comparators take the minimum of the respective matrix-game values over a single physical coordinate line or elementary triangle at each state, including in all continuations. The support set is deterministically selected at the public state; the forecast drawn inside it stays private. A hidden lottery mixing across sets would remove the restriction.

The solver treats each row \(r_g\) as a three-outcome payoff and maximizes \(t\) over \(x,y\ge0,\ x+y\le1,\ t\le r_{g,3}+(r_{g,1}-r_{g,3})x+(r_{g,2}-r_{g,3})y\). Exact simplex pivots with Bland tie-breaking produce a primal and dual distribution. At **every** LP call both are checked against **every** row/column used in that LP. All memoization identifies only full simultaneous permutations of bucket coordinates and residual coordinates, a symmetry of all three games. The unrestricted values for horizons 1,2,3 are:

| M | T=1 | T=2 | T=3 |
|---:|---:|---:|---:|
| 2 | 4/3 | 7/3 | 17117/5301 |
| 3 | 4/3 | 32/15 | 214/75 |
| 4 | 4/3 | 20/9 | 37079/12312 |
| 5 | 4/3 | 416/189 | 549885604/180573975 |
| 6 | 4/3 | 32/15 | 214/75 |

At \(M=3,T=2\), unrestricted, single triangle, single line give respectively \(32/15,16/7,7/3\); at \(T=3\) they are \(214/75,28/9,16/5\). The concrete two-round winning mixture below uses only two prices, but joins the center to a *non-neighbor* off the three axial lines through the center. Thus a strictly positive finite gain need not mean a complicated 2D random field. The comparators are not W17. An integer multiple mesh contains the coarse mesh; unrelated mesh sizes are not ordered by inclusion. Full data for every support class appear in RESULT.json.

**Exact last-round support compression, at any prior history (including continuum prices).** At each pure vertex \(e_j\), the accumulated residual has coordinate \(j\) nonpositive and the other two nonnegative; every future update at this vertex has the same sign pattern. Therefore its l1 increment on outcome \(y\) is *always* \(2\mathbf1_{j\ne y}\), even if this vertex has already been used. For any unoccupied price \(p\), the payoff row against \(y\) in the last round is \(C+2(1-p_y)=\sum_j p_j[C+2\mathbf1_{j\ne y}]\). This is an **exact convex combination of the three vertex rows**, not a relaxation. So at any history, all three vertices plus the currently nonzero nonvertex buckets suffice to attain the unrestricted last-round continuum minimax; one solves a finite LP with at most three plus the number of nonzero nonvertex buckets. The vertex balances themselves can be tracked as an additive offset independently of their detailed vectors at any horizon. This does not imply that an optimal policy only opens vertices when there are two or more rounds left: the new bucket may then be repaired later.

### Theorem 1. The exact continuous-simplex two-round value is 32/15.

**Upper.** First use \(p_*=(1/3,1/3,1/3)\). After outcome \(y\), repeat \(p_*\) with probability \(3/5\); otherwise use \(e_y\). If the second outcome equals \(y\), the two possible total costs are \(8/3,4/3\); otherwise they are \(4/3,10/3\). Both expected costs equal \(32/15\), regardless of how the opponent chooses the second outcome given the first round.

**Lower.** The opponent chooses the first outcome uniformly, independently of the first forecast. Condition on that forecast \(p\). At the second round the opponent knows both \(p\) and the first outcome \(y\) but not the new price. Write \(d=1-p_y\). If the second outcome has distribution \(b\), *any* price different from \(p\) costs in expectation at least \(2d+2(1-\max b)\): the first residual remains permanently in its own bucket. For a repeated price, equal outcomes cost \(4d\), and if the two outcomes differ the cost is at least four times the mass of the unused coordinate, from zero sum of the residual and its value there \(-2p_k\).

Write \(u\le v\) for the other two price coordinates, so \(u+v=d\). When \(v\le1/2\), set \(b_y=m=(1+u-v)/(1+2u)\) and place the remaining probability on the outcome with coordinate \(u\), leaving \(v\) unused on that branch. Ties are arbitrary. Here \(1/2\le m\le1\). A new price costs at least \(2d+2(1-m)\); a repeated one costs at least \(4dm+4v(1-m)\). The two displayed bounds equal
\[
                         2d+\frac{2d}{1+2u}.
\]
Sort the coordinates of \(p\) as \(a\le b'\le c\).
1. If \(c\le1/2\), apply this rule for all first outcomes. Averaging gives at least \(4/3+(2/3)S\), where
\[
 S=\frac{1-a}{1+2b'}+\frac{1+a}{1+2a}
   \ \ge\ \frac{1-a}{2-a}+\frac{1+a}{1+2a}\ \ge\ \frac65.
\]
The first inequality uses \(b'\le(1-a)/2\), the second follows because both fractions on its left decrease with \(a\le1/3\). Thus the lower bound is \(32/15\).
2. If \(1/2<c<3/4\), after either nonlargest first outcome choose the preceding two outcomes (the observed one and the other nonlargest one) with equal probabilities. New prices then cost at least \(2d+1\); repeating costs at least \(2d+2c\). After the largest outcome use the first rule. The sum over all three first outcomes is at least \(4+2+2(1-c)/(1+2a)\). Since \(2a\le1-c\) and \(1-c>1/4\), one has \((1-c)/(1+2a)\ge1/5\). Dividing by three gives at least \(32/15\).
3. If \(c\ge3/4\), use a uniform second outcome. For first outcome at \(a\) the three repeated-price costs are \(4(1-a),4c,2(1-2a)\): on the last branch the largest coordinate gets one outcome but has negative residual, and only the \(a\) coordinate is positive (or zero). Their mean is \((6+4c-8a)/3\), no larger than the new-price cost \(2(1-a)+4/3\). Likewise replace \(a\) by \(b'\) after first outcome there. After a first outcome at \(c\), the repeated-price costs are \(4(1-c),2(1-2a),2(1-2b')\), averaging to \(4/3\); a new price costs at least this. The combined guarantee is \((8+16c)/9\ge20/9>32/15\).
The strategy guarantees the bound for every initial \(p\) and any randomized second price; integrate over the actual first-price distribution. This proves equality. In particular it gives exact two-round values on *every* grid containing the center and vertices. The proof works without compactness claims about exact-price equality.

## 3. Correlated Gaussian field: a real cancellation, two failed transfers

On the nearest-neighbor graph of the triangular grid let each edge have an arbitrary orientation and carry an independent Gaussian vector of covariance \(P=I-\mathbf1\mathbf1^\top/3\). Define \(Z_v\) as the signed divergence at vertex \(v\). Its coordinate sum is zero almost surely; its law does not depend on the orientations and respects vertex/coordinate permutation symmetry. Its covariance is \(L\otimes P\), with graph Laplacian \(L\). Neighboring vertices have covariance \(-P\), disjoint nonneighbors are independent. For a unit tangent vector \(w\) and site set \(S\), internal edges cancel, so
\[
             \mathrm{Var}\sum_{v\in S}\langle w,Z_v\rangle=|\partial_E S|.
\]
A strictly interior \((\ell+1)\times(\ell+1)\) coordinate square has \(8\ell+6\) boundary edges (count the two axial directions and one diagonal), despite area \((\ell+1)^2\). This is genuinely 2D variance saving, not yet a bound on calibration.

**Scalar additive smoothing is blind to these correlations.** For any integrable field, \(\mathbb E\sum_v\|R_v+Z_v\|_1=\sum_v\mathbb E\|R_v+Z_v\|_1\). Replacing the field with independent site vectors of the same site marginals changes the potential at no state. Applying the deterministic Bellman operator to the resulting function preserves equality, at any horizon. This does not cover expectation *outside* a random action minimum or a fresh history-dependent joint potential.

**Theorem 2 (connected-cut obstruction).** Let \(X_{ij}\) be any centered finite-variance scalar field on a square \([0,\ell]^2\) of a triangular grid, \(\ell\ge2\) even. Write \(S_A=\sum_{v\in A}X_v\). Suppose every connected bipartition \((A,B)\) of this square satisfies
\[
 |\mathrm{Cov}(S_A,S_B)|\le\rho\sqrt{\mathrm{Var}(S_A)\mathrm{Var}(S_B)},\qquad \rho<1 .
\]
Both parts must be connected, and the condition is only for complementary parts *of this patch*. Then
\[
 \mathrm{Var}(S_{\Lambda})\ \ge\ \frac{1-\rho}{2}
       \sum_{\substack{0<i<\ell\\0<j<\ell,\ j\ {\rm odd}}}\mathrm{Var}(X_{ij}).
\]
In particular if the site variances are uniformly bounded below, variance of order \(o(\ell^2)\) and a fixed \(\rho<1\) cannot coexist. The generality includes nonstationary Gaussian fields and non-Gaussian finite-variance fields. A canonical correlation bound on all linear observables on the two sides implies the assumed bound by choosing their sums.

*Proof.* Fix the left column red and the right blue. Interior vertices of even rows are red when \(j=0\bmod4\), blue otherwise. Color each interior odd-row vertex red or blue by an independent fair coin independent of the field. Both colors are connected for every coin assignment: every fixed tooth attaches to its own spine, and every free vertex is vertically adjacent to fixed teeth of both colors. There are \(\ell(\ell-1)/2\) independent choices. For each partition the hypothesis and \(2\sqrt{ab}\le a+b\) give \(\mathrm{Var}(S_\Lambda)\ge(1-\rho)(\mathrm{Var}(S_A)+\mathrm{Var}(S_B))\). In the Hilbert space of centered random variables with norm \(\|X\|^2=\mathbb E X^2\), averaging over the coins gives
\[
 \mathbb E_{\rm coins}\|S_A\|^2
   =\|\mathbb E_{\rm coins}S_A\|^2+\tfrac14\sum_{v\,\mathrm{free}}\|X_v\|^2 .
\]
Independent centered coin bits eliminate all cross terms even when field sites are dependent. The same identity holds for blue. Discard the two nonnegative squared norms. This proves the claim.

For the edge field a deterministic comb already illustrates the failure. At \(\ell=32\) the patch has 1089 sites; its whole-sum variance is 262. The two combs, with all free sites blue, have 1041 crossing edges and respectively 193,69 edges to the exterior. Their squared correlation is \(1041^2/[(1041+193)(1041+69)]=361227/456580\). The general theorem implies that if patch variance is surface-order and single-site variances stay normalized, *some* connected-cut correlation must have magnitude \(1-O(1/\ell)\). W17 uses ordered cuts, for which this 2D comb construction is unavailable. Arbitrary connected cuts can have very long boundaries; a transfer restricted to straight, bounded-perimeter or algorithmically reachable cuts is not disproved. We do not assert that W17 specifically needs arbitrary connected cuts.

**Corollary (two much smaller separator families).** First suppose the same cap holds only for a single vertical interface with independent single-site wiggles. Fix all columns left of a middle column red, all columns right of it blue, and let the entire middle column be fair independent bits. Every resulting cut has two connected sides, is a graph over the rows with offsets differing by at most one, and has at most \(6(\ell+1)\) crossing edges. The identical averaging proof forces \(\mathrm{Var}(S_\Lambda)\ge(1-\rho)\sum_{v\,\mathrm{middle}}\mathrm{Var}(X_v)/2\). This rules out **subperimeter** variance here, not surface-order variance.

Second, suppose *only the prescribed straight cuts in a dyadic four-way subdivision* obey the same cap on sums. More precisely, on an \(n\times n\) square of sites, \(n=2^k\), bisect each square into left/right children and bisect each such rectangle into bottom/top children; repeat on all four squares down to singletons. At every split of a node into disjoint children \(A,B\),
\[
   \mathrm{Var}(S_{A\cup B})\ge(1-\rho)(\mathrm{Var}(S_A)+\mathrm{Var}(S_B)).
\]
Induction through \(2k\) splits gives \(\mathrm{Var}(S_\Lambda)\ge(1-\rho)^{2k}\sum_{v\in\Lambda}\mathrm{Var}(X_v)\). If each site variance is at least a fixed \(s>0\), this is \(s[4(1-\rho)^2]^k\). **Surface-order variance \(O(n)\) requires \(\rho\ge1-1/\sqrt2\)**. This version needs neither combs nor arbitrary long contours. Trying both to keep surface variance and to reuse W17's scalar critical Gaussian split cap \(\rho=1-1/q<1/5\) unaltered on this hierarchy is impossible: \(2q=1+3h<5/2\) and \(4(4/5)^2>2\). For the explicit divergence field the absolute correlation of the two half-square sums is already \((2n-1)/(6n-2)\): each half's boundary has \(6n-2\) edges and \(2n-1\) cross the interface. These restrictions concern precisely this **variance-plus-split-correlation** proof interface. Neither makes a statement about a joint field algorithm that uses no such inequalities.

## 4. What a price-uniform Bellman potential loses

**Proposition.** Suppose \(F_0(R)\ge\sum_p\|R_p\|_1\) and the comparison
\[
 F_s(R)+\epsilon_s\ge \mathbb E_{Y\sim p}F_{s-1}(R+U_{pY})
\]
holds for **every grid price** \(p\), at every relevant state (here use unscaled increments). Then \(F_T(0)+\sum\epsilon_s\ge c\min(T,M\sqrt T)\) for all sufficiently large \(M\). Thus a strategy budgeting this whole comparison and \(T/M\) can certify no better polynomial power than \(3/4\) by tuning \(M\). This is not the true minimax recursion in Section 2.

*Proof.* Take the interior patch whose first two coordinates are between \(1/4\) and \(1/3\). It has \(N=\Theta(M^2)\) grid prices. Force a round-robin schedule there and draw independent categorical outcomes with exactly the scheduled price as their distribution. A fixed price's first-coordinate residual after \(n\ge1\) visits is a sum \(S\) of centered Bernoullis, with \(\mu=\mathbb E S^2=np_1(1-p_1)\ge3n/16\). Expanding its fourth moment gives \(\mathbb E S^4\le\mu+3\mu^2\le9\mu^2\). Cauchy–Schwarz applied to \(S^2\mathbf1_{S^2\ge\mu/2}\) gives \(\Pr(S^2\ge\mu/2)\ge1/36\), hence \(\mathbb E|S|\ge c\sqrt n\). For \(T\ge N\), each of the \(N\) buckets receives at least \(\lfloor T/N\rfloor\ge T/(2N)\) visits. For \(T<N\) there are \(T\) distinct single visits. Summing and telescoping the assumed comparison proves the lower budget. If \(M\le\sqrt T\), balancing \(T/M\) against \(M\sqrt T\) gives \(T^{3/4}\); larger \(M\) already costs order \(T\) in this comparison. The explicit grid bias scale is real: independent outcomes with constant mean \((1/(2M),1-1/(2M),0)\) have distance at least \(1/M\) in vector l1 from every grid price. Test each bucket against the fixed componentwise sign of mean minus that price and take expectation by simultaneity to obtain \(\mathbb E C_T\ge T/M\) for grid-restricted forecasters. **The price-forced schedule in the first part is not a legal forcing adversary for the unrestricted forecasting game.** Selective corrective actions do evade the comparison.

## 5. Three adaptive axes and the six-bucket obstruction

Suppose one retains, for each of the three coordinate directions, the vector residual totals on every coordinate line, optionally summed into coarser nested coordinate intervals. These are stronger statistics than the separate signed scalar coordinate balances. In \(G_6\), use once each price \(p=\pi(1,2,3)/6\), for six rounds at that bucket. In its six outcomes use counts \(6p+\operatorname{sgn}(\pi)(1,-1,0)\), all nonnegative integers of sum six. This fixed, publicly realizable 36-round path has exact score \(6\cdot2=12\). Yet for every fixed coordinate and value there are two opposite-parity permutations, so every line's full vector sum is zero. Coarsenings and all state-dependent convex combinations of those terminal summaries also vanish. The same price schedule with counts \(6p\) at every bucket has score zero and the same terminal summaries. Repeating the first cycle \(r\) times gives score \(12r=T/3\); throughout, any one-axis projected l1 score stays at most 72, since each increment adds at most two to that score and the line totals reset every 36 rounds. Thus terminal summaries, or just maximum magnitudes of projected discrepancies, cannot yield sublinear bounds on every path. This does not rule out an action-dependent update retaining joint history or full 2D locations, nor does this fixed word force a minimax forecaster to choose its prices.

## 6. Verification boundary

The program checks every finite LP certificate exactly; the two-round unrestricted roots also satisfy a separate polygon-clipping dual check and the root symmetry identity. It checks 562 exact rational first prices against the analytic continuum two-round lower strategy (finite checks supplement, not replace, its proof), the field perimeter and comb covariances, all 64 combs at side 4, exact mask variance identities, exact binomial moments, the six-bucket witness and the scalar critical equation. The analytic quantifiers in Sections 3–5 are established by their proofs, not by fitting finite tables. The step not obtained is a price-selective, nonadditive joint potential with an all-horizon estimate below W17's \(M^{2+h}\) invoice at every necessary shape.
