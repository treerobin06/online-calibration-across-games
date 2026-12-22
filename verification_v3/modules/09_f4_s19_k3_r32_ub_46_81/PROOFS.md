# A smaller powered opening fee for the ternary exact-price game

**Theorem (relative to the two local primary pressure/transfer lemmas specified below).** For every positive integer horizon in the simultaneous categorical game with three outcomes, a point forecasting policy satisfies
$$
 V_{3,3/2}(T)\le C (1+\log(2T))^{C'} T^{46/81}.
$$
In particular the upper logarithmic exponent is at most 46/81 and a pure upper power 71/125 is attained. The endpoint constant without logs is not claimed. This is an existence theorem for worst adaptive opponents observing past completed pairs but not the current private action. It implies the corresponding oblivious upper; it does not assert equal adaptive and oblivious exponents, a lower bound, or efficient computation.

Throughout, loss is E of the outer rooted norm of exact physical price ledgers, with inner vector 1-norm. We prove an expected-power upper first, on the very same policy. Finite labelled clones are represented by different nearby physical probabilities; in an outer power bigger than one, arbitrary merges of labels are **not** free.

## 1. Inputs and modifications

Let G = ../ref_proofs/GRAND_UNIFIED_KR_PHASE_DIAGRAM_PROOFS.md and W = ../ref_proofs/MULTICLASS_W17_5_7_AND_07103_PROOFS.md. G:5 defines the game. W:575–601, (30), gives for any finite rank word without equal neighbours, observed at entry with arbitrary available signals, both one-sided weak-record probabilities at least eta at the counted entries: expected count at most C N^h eta^(-2q); expected count of either successful side at most C N^h eta^(1-2q). The theorem applies to the filtered run-head words here; constants can depend on our fixed q. W provides h_q=acos(1-1/q)/pi; any h>=h_q is admissible. G:61–79 describes the dyadic price charts, decorated words, high-neighbour coloring and count reductions; G:101–129 details prefix determinization, the correction inequality, all-suffix concentration, physical-label separation and finite minimax. These are local mathematical inputs; we re-estimate the changed prices, reserves, clone counts and paid terminal powers below. This proof does **not** depend on either moving f3a/f3b draft.

Use r=3/2, c=r-1=1/2, k=c^2=1/4, q=13/8, h=3/8. Indeed cos^2(3pi/8)=(2-sqrt(2))/4 < (5/13)^2: both sides in the equivalent sqrt(2)>238/169 are positive, and the squared slack is 478/28561. Therefore h_q<h. Set M dyadic with M comparable to T^(1/(3+h)); small T costs a constant. A shape in the two nonpivot coordinates has dyadic sizes n_j in [n_*,M], n_*=32. Write m=max n_j, u=M/m, w_j=m/n_j, v=max w_j. In dimension two the product of w_j is v. A constant multiple of the following reserve is used:
$$
 D=16 n_* D_0,\qquad D_0=\max(uv, u^{3/2} v^{-5/3}).
$$
Thus D >=16 n_* M/n_j for both axes. All u,w,v,D and the placement weights below are comparable across the adjacent shape vertices used for coloring, by dyadic nesting and fixed exponents. No upper bound D<=n_j is needed. A subdivision larger than an axis gives a singleton rank alphabet.

**Three changes, all necessary for the displayed accounting.**
* Cap placements to each physical clone at J=ceil(M^(2-r) m^r), not M m. Here m^2 <= J <= 2 M m. Corrections do not count against the cap and old clones always remain eligible.
* Price the chosen placement events on coordinate j at lambda_j/n_j, with lambda_j=u^(-k) w_j^c. Price an opening witnessing threshold b at b^r/M^c, and a used ledger's base opening at M/D^r. These are exact normalized power costs, not rewards assumed conditionally independent.
* Adapt D to the changed weak-record floors; use the appropriate minimum of two counts on precisely the same marked population. This is not a tensor product estimate.

## 2. Deterministic word budget

Use the chart (largest mean coordinate as pivot), virtual corners, chart/finest-cell word and events E^s_{j,b} of G:61–69. The event is that subsequent letters in the same transverse cells of this chart have s(i'_j-i_j)>=-4D n_j/b. Placement charges the selected corner's own sign at b=n_j. E_{j,b} is the union of the two signs. The smaller fee at scale b is billed once per logical ledger, j,b, if it has a selected witness. Write F for these opening fees including the base; P for total weighted placement charge. We prove one deterministic prefix rule with
$$
                  P+L F=\widetilde O(T/M+ M^{2+h}),               \tag{1}
$$
L=O(log(2T)), L>=1. The word length can be any length at most T.

For clarity on what part of G:73–77 changes, give each fee one adversarial coupon that can be attached to any legal witness; inflate by L/tau with uniform tau the reciprocal of twice the number of actions, inverse polylogarithmic at fixed dimension. At a prefix for a prior on decorated words write H for the least conditional expected charged cost of an action and H'=min(H,2/n_*). The excess is bounded by the coupon cost of using the all-n_* shape and a fixed sign: its placement price at most 2/n_* (u^(-k)<=1 there), and the finitely many opening types there cost O(1) each. Prefixes with H'<=8/M contribute O(T/M). At the others let an axis be high if (lambda_j/n_j) times the minimum of its two conditional survival probabilities is at least H'/4. **Declare the lower boundary n_j=n_* high on that axis irrespective of this test** (the discounted price need not force it automatically). If n_j=M then u=1,w_j=1 and the test must be low. Color as in G:75. In a fully labelled simplicial cell choose an all-low vertex and two corresponding neighboring high vertices with fixed prefix tie rules. At the all-low vertex the two cheaper signs jointly produce an action with conditional placement charge <H'/2. It must then have conditional coupon charge >=H'/2. These virtual selections are for the minimax estimate only.

Filter by these choices, chart and signs as in G:77–87. On axis j there are O(n_other) transverse rows. For a coupon of size b use residues modulo S=ceil(C D n_j/b) with fixed sufficiently large C. Different quotient ranks have enough signed separation for the weak tests on both neighboring shapes. Compress equal consecutive ranks and retain full run-head entry information. If the neighboring high witness is genuine, both weak survival probabilities at entry are bounded below by a constant times
$$
              \eta_j= n_j/(M\lambda_j)=u^{k-1} w_j^{-r}\le1.
$$
This follows from H'>8/M, the high test, and comparability of neighboring weights. When the witness is from the automatically colored boundary, n_j<=2 n_*, S>=n_j, and the quotient alphabet is a singleton: both weak probabilities are exactly one after compression. This deals with the only new boundary case. Coupon success at any hit in a run implies a weak success at its head; only one such coupon can occur per run and type: transverse indices, rank, residue and signs determine the exact logical ledger. The weak record inputs therefore bound actual eligible coupon incidences, not independent hypothetical axis events.

Multiplying the row count by the number of residue groups times N^h costs at most C n_other n_j^h S^(1-h) (valid also at S>n_j because h<1). At scale b multiply by eta_j^(1-2q) for a required success and b^r/M^c. Sum over dyadic b<=n_j, using r-1+h>0. The direct coordinate bill is at most, up to constant,
$$
 C_j=n_{other} n_j^{r+h} D_0^{1-h}\eta_j^{1-2q}/M^c.             \tag{2}
$$
Alternatively count all eligible runs on the fine axis f with n_f=m, grouping with S=ceil(CD) there. Its floor is eta_f=u^(k-1). Dropping any success requirement costs eta_f^(-2q). The same coordinate fees, at most a constant times n_j^r/M^c per fine-axis run (sum over b), and the base, can respectively be charged as
$$
 L_f=n_{other(f)}m^h D_0^{1-h}\eta_f^{-2q},\qquad
 C'_j=L_f n_j^r/M^c,\qquad C_{base}=L_f M/D_0^r.                 \tag{3}
$$
Count each type only once. Different row groupings bound the **same** total; take min(C_j,C'_j). No restrictions on joint axis dependence. The factor 16 n_* only changes constants.

Here is the complete shape check. Let a=log u, b=log v, d=log D_0=max(a+b,3a/2−5b/3), w=log w_j in {0,b}; any fixed logarithm base works, including u=1. Set A'=1+3h−2q+2qk=−5/16, t=r(2q−1)−h=3. On division by M^(2+h), the logs of the coordinate minimum and base in (2)–(3), dropping fixed constants, are
$$
 (-A'-c)a-b+(1-h)(d-2a)+\min(ka+(t-c)w,\ a-(1+c)w),\quad
 (-A'+2h)a-b-(h+c)d.                                               \tag{4}
$$
In particular one may not add the two survival powers. These homogeneous forms are piecewise linear on the cones with rays (a,b)=(1,0),(16,3),(2,1),(0,1): the reserve and coarse-axis minimum switch at b=3a/16, and the coarse-axis term ceases to dominate the fine one at b=a/2. Evaluation of [fine,coarse,base] on these four generating rays is respectively
$$
 (-1/4,-1/4,-1/4),\quad(-81/8,-21/8,-21/8),\quad
 (-3/2,-3/2,-3/2),\quad(-3/8,-15/8,-15/8).
$$
The origin gives zero; by linearity no interior point is worse. This proves the per-shape bill. Sum over O(log^2 M) shapes, a bounded number of relative neighbor orientations and chart/sign choices, and restore the coupon multiplier. This bounds the sum of H under every decorated-word prior.

Finally apply the finite prefix mixing and exponential-debt rounding in G:101. For each ledger the hits with surviving placement sign form a suffix of its eligible hits. Its additive log-loss in rounding is thus weighted by lambda_j/n_j; lambda_j<=w_j^c, so the sum is at most the old O(polylog(T) M^2) bound. Choose only retained actions (marginal probability >=tau); an opening realized by such an action can be attached to its one actual witness, and its coupon pays at least L times the fee. The mixed bound holds for every decoration, including one chosen for the final deterministic word. Thus (1) holds pathwise even for a word generated in response to previous completed moves.

## 3. Transfer to exact physical prices

Use the finite catalogue and prior-response argument of G:46–50,103–119. At each step use the conditional mean of an arbitrary prior on pure simultaneous opponent tables, computed before the actual draw. On the fixed finite **physical** dictionary, associate every needed clone with its own distinct nearby simplex point within T^(-3) in 1-norm of its legal virtual price. No label may be merged or selected after seeing that round's outcome. Work internally with virtual balances but separate masks for each physical clone. Scan every used clone of the chart before making a placement; select a correction passing the original G:103 test if any, otherwise feed a new letter to (1) and use the current not-full clone. A past full clone can still preempt any new placement and absorb arbitrary eligible corrections. Shape selection is only for placement. The correction rule does not require the old formula for D_0.

We detail why the unchanged transfer works with these parameters. The tangent-truncated square at axis cap n_j has expected increase <=5 on placement/transverse axes, <=1-2D on the targeted axis, by the displacement and test at G:103–109. Conditional exponential bounds for its centered increments (O(m) on each visit) and union over finitely many potential polynomial-in-T labels give, except with probability T^(-B) for arbitrary fixed B, D R <= C(P + m^2 log(2T)) for each clone's correction and placement counts R,P. Also sum D E R=O(T) by telescoping the nonnegative potentials. Since J<=2Mm<=2M^2, D R/M=O(M log(2T)) on this event. Thus the expected total normalized r-power of the DR/M terms there is polylog times T/M, using (x^r/M^c)<=polylog x whenever x=O(M log(2T)).

G:115–119 gives its final-excursion comparison on uniform high-probability suffix concentration, separately for every virtual coordinate of every physical clone (constants unchanged since D>=16n_* M/n_j). For small z<=2 pay a constant; in a small terminal excursion with a witness at b<n_j pay O(b); otherwise its terminal absolute balance is
$$
 O(1_{+}P'/n_j+1_{P'>0} n_j L+D R/M+M L/D).
$$
Here P' is the stretch placement count, disjoint over clones, with the sign-specific full-threshold event when used in the first term, and an either-sign n_j opening for the second. If any later placement in the same row broke the stretch test it would have been preempted by an eligible correction to that still-available clone, even after its last assigned placement. This is why simply freezing full clones would be invalid. The high-probability inequalities follow from signed drift and predictable-mask concentration under the prior, not worst-case pathwise equalities. The clipping at a zero coordinate and final retrospective start are covered by G:61,115.

Raising the finite sum to r costs a constant; normalize by M^c. Since P'<=J<=2 M^(2-r)m^r,
$$
 (P'/n_j)^r/M^c \le 2^c u^{-k} w_j^c P'/n_j .
$$
The other opening terms, including a small excursion b, raise to the exact fees in (1), times polylog factors. With a single clone they are paid by the one logical opening of each type. **For duplicates**, the sum of all normalized coordinate opening types and base per extra clone is O(m^r/M^c), because b<=n_j<=m, the b^r sum is geometric, and M/D<=m. For any given logical ledger the number of additional opened clones is at most its total placements divided by J, since every earlier clone was filled. Hence all duplicates cost in total
$$
 O\big(T m^r/(M^c J)\big)=O(T/M)
$$
with the ratio understood separately by shape before summing placements. Small z<=2 costs O(M^(-c)) per coordinate; first clones number O(M^2 polylog T), the extra small fees are also absorbed in the duplicate estimate since m>=1. Thus a smaller cap has **not** silently multiplied the original opening bill. Do not charge each clone the undiscounted m.

The pivot residual is minus the sum of the two others; ||B||_1^r<=C sum_j |B_j|^r. Combine (1) and all preceding bounds:
$$
 E\sum_p ||B_p||_1^r \le \widetilde O\big(M^c [T/M+M^{2+h}]\big).
$$
Take B>r+3; the exceptional event costs at most (2T)^r times its probability. The actual forecast and virtual one differ in rooted loss by at most T times their maximum perturbation, by Minkowski. The choice of prior and response is on the fixed physical tree; no continuity in the opponent's reaction across two dictionaries is presumed. Finite minimax on **expected power** over pure policies yields one forecaster for every simultaneous adaptive opponent. Jensen then bounds expected rooted loss. With M comparable to T^(1/(3+h)), its exponent is [1−(2−r)/(3+h)]/r = 46/81, as claimed. Every strictly larger power absorbs the fixed logs, in particular 71/125 (gap 1/10125). No endpoint without logs and no runtime guarantee.

## 4. Limits of this proof

Even setting h=0 in this particular balanced invoice gives 5/9>11/20. Reducing an angle or adding shape knots with the same global T/M+M^(2+h) bill cannot by itself give .55. This is a barrier for the displayed majorant, not for the forecasting game. At r=1 the discounts disappear. This proof improves **no** r=1 result. Exact computation in verify_f3.py checks only finite quantities and homogeneous cone arithmetic, not the analytic martingale/finite-minimax inputs.
