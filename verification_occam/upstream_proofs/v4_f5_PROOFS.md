# Exact-price multiclass calibration and predictable words

## 1. Conventions

Write \(P_k=\{p\in[0,1]^k:\sum_i p_i=1\}\) and \(U_k=\{e_1,\ldots,e_k\}\).
Fix \(T\ge1\) and \(k\ge2\). An allocation \(z_t\) is a finitely supported
probability on \(P_k\). Point play has \(z_t=\delta_{p_t}\). For outcomes
\(Y_t\in U_k\), the cost is
\[
 C(z,Y)=\sum_p\Big\|\sum_t z_t(p)(Y_t-p)\Big\|_1.
\]
Equal prices always merge. The physical point and the outcome are chosen
simultaneously, with independent private randomization and past pairs public.

* \(F_k\) uses deterministic allocations depending on past labels, against the
  worst label string. Each allocation enters the accounts directly.
* \(O_k\) uses a randomized point policy against the worst label string.
  \(B_k\) is the supremum over label-string laws of the optimal expected
  point cost when told the law.
* \(V_k\) uses a randomized point policy against an adaptive opponent.

We suppress \(T\) when fixed. Policies are Borel on finite histories, with
independent tapes. Infima allow arbitrarily small slack. In particular the
fixed-string point game is \(O_k\). Giving its player deterministic labels
in advance would change the game.

### Finite reductions

Let \(P_{k,m}=P_k\cap m^{-1}\mathbb Z^k\). Round by flooring the \(mp_i\)
and giving the missing units to the largest remainders with fixed ties.
The resulting map \(R_m\) is Borel, has finite image, and
\(\|R_mp-p\|_1\le k/m\). Rounding a price consistently throughout a
virtual play raises the score by at most \(kT/m\), pathwise. This follows
by first summing the virtual ledgers in each new bucket and then using
the triangle inequality for the changes to the subtracted prices.
In the adaptive case any opponent of the rounded policy induces a legal
opponent of the virtual policy by applying the map to past reports only.
The same argument works with an additional constraint on every conditional
outcome law if that constraint is convex and fixed. The forecaster may
retain all internal labels.

For finite prices, a prior on the opponent's deterministic tables fixes
the law of the next label at every reached public history independently
of the current draw. To see this, condition on the tables agreeing with
all previously observed labels at the corresponding public histories.
Every agreeing table has the same forecaster likelihood factor, including
on a refinement by private past choices. Use arbitrary laws at impossible
histories. Finite minimax therefore permits a best response that knows this
prior when proving an upper bound. For a prescribed convex polytope of
conditional label laws one uses tables of vertices, with their current
label draws still private. Mixing tables gives the allowed conditional
laws and conversely behavioral mixtures can be sampled in advance.
For oblivious play the columns are strings, or the vertices of the
allowed string-law polytope. For fractional play the rows form a
compact product of simplexes indexed by label prefixes, and the payoff
is convex in the row and linear in the law. One can apply finite minimax
to a finite net of these rows and then average the winning mixture by
convexity. Pass to finer nets by uniform continuity on this fixed finite
dictionary. In particular the fractional value equals the worst known-law
fractional optimum. Uniform price rounding removes the grid in these
statements. This proves \(B_k=O_k\). At each fixed label prefix take
the price marginals of a mixed finite point tree over its original tape.
They define a fractional strategy whose cost on each string is bounded
by the mixed point cost there by Jensen. Pass to the limit in the grid. Hence
\[
 F_k\le B_k=O_k\le V_k .
\]

## 2. A deterministic word problem with a quadratic charge

A request is a point \(x_t\in P_k\) shown **before** the forecast.
The account is
\[
 H(z,x)=\sum_p\left(
 \Big\|\sum_t z_t(p)(x_t-p)\Big\|_1+
 \sqrt{\sum_t z_t(p)^2}\right).                                      \tag{1}
\]
Write \(H_k^F,H_k^O,H_k^V\) for the respective values with deterministic
allocations on worst words, randomized points on fixed words, and points
against requests chosen from past pairs. The last is a perfect-information
game and has the same infimum with deterministic point play.
For finite alphabets this follows by backward induction. For the continuum,
round each incoming request at cost \(kT/m\) and each forecast at the same
cost. The quadratic terms can only decrease on merging by the triangle
inequality in \(\ell_2^T\). Against a restricted request alphabet a
continuum policy can be rounded, with the opponent seeing rounded reports
only. These two comparisons suffice for convergence in both directions
and construct finite-table Borel strategies within arbitrary slack.
Also \(H_k^F\le H_k^O\le H_k^V\) by Jensen and inclusion.

Let \(S_k^G\) be the corresponding calibration value with **\(k+1\)**
classes, legal conditional means restricted to
\[
 A(x)=(x/2,1/2),\qquad x\in P_k.
\]
For \(G=F,O\) use the worst expected cost over presampled label laws
satisfying the constraint given each positive-probability label prefix.
For \(G=V\) the constraint holds given the past pairs. These restrictions
are compatible with finite minimax above. For instance on strings the
probability of the child with last class is half the parent probability,
a linear equality even at a null prefix.

**Theorem 1 (a slice and a word).** Put
\(b_k=1+2\sqrt{k}\) and \(L=1+\lceil\log_2(2T)\rceil\).
There is an explicit \(c_k\), given below, such that for all three games
\[
 G_k\le b_k H_k^G,\qquad
 S_k^G\le b_{k+1} H_k^G,\qquad
 H_k^G\le c_k L S_k^G\le c_k L G_{k+1}.                               \tag{2}
\]
This gives power one of the logarithm for the equivalence with the
slice. It gives no same-dimensional comparison between two different
superscripts by itself.

### Elementary estimates for predictable stakes

Use any finite filtered tree. For nonnegative predictable stakes \(a_t\)
write \(Q_t=(\sum_{s\le t}a_s^2)^{1/2}\). If
\(M_t=\sum_{s\le t}a_s(Y_s-\mathbb E_{s-1}Y_s)\) in \(j\) coordinates,
then
\[
 \mathbb E\|M_T\|_1\le b_j\mathbb E Q_T.                              \tag{3}
\]
Indeed put \(D_t=(Q_t^2+\|M_t\|_2^2)^{1/2}\). When changing \(Q_{t-1}\)
to \(Q_t\) at fixed \(M_{t-1}\) the increase is at most \(Q_t-Q_{t-1}\).
For the remaining update take conditional expectation and use concavity
of the square root. The expected increase is at most
\(a_t^2/(2Q_t)\), since the conditional trace variance of a categorical
vector is at most one. Take zero fractions as zero.
Now \(a_t^2/Q_t\le2(Q_t-Q_{t-1})\). Sum and apply
\(\|M_T\|_1\le\sqrt j D_T\). One may reveal the forecaster's draw just
before the current outcome to make the stakes predictable. The current
outcome law is unchanged by simultaneity.

For a scalar martingale \(N_t\) starting at zero with
\(|\Delta N_t|=a_t/2\), put \(D_t'=\max_{s\le t}|N_s|\) and
\(R_t=Q_t/2\). Then
\[
 \mathbb E Q_T\le8\mathbb E D_T'.                                     \tag{4}
\]
Here is a proof handling random stakes. Set
\(B_t=(R_t^2+(D_{t-1}')^2)^{1/2}\), which is predictable and nondecreasing.
The increments of \((R_t^2+(D_t')^2)^{1/2}\) are at most
\(D_t'-D_{t-1}'+(\Delta N_t)^2/B_t\).
In expectation the numerator of the last term can be replaced by
\(N_t^2-N_{t-1}^2\). Skip initial zero denominators and put
\(1/B_{T+1}=0\). By summation by parts and
\(|N_t|\le\sqrt2 B_t\), the resulting sum is bounded pathwise by
\[
 \sum_t\min\{(D_T')^2,2B_t^2\}(1/B_t-1/B_{t+1})
 \le\int_0^\infty \min\{(D_T')^2,2v^2\}\,v^{-2}\,dv
 =2\sqrt2 D_T'.
\]
This gives (4) since \(2(1+2\sqrt2)<8\).

If \(a_t\le1\), for every \(0<u\le T\) one has
\[
 \mathbb E D_T'\le u+\ln(T/u)\,\mathbb E|N_T|.                        \tag{5}
\]
Stop at the first crossing of level \(v\) by \(|N|\). Conditional Jensen
on each crossing atom gives
\(v\Pr(D_T'\ge v)\le\mathbb E |N_T|\).
Integrate from \(u\) to \(T\), using the trivial bound one below \(u\).
This argument never conditions on a last visit.

### Proof of Theorem 1

For the first two inequalities of (2) fix a prior as in §1. Use its next
mean as the request, or its unique preimage under \(A\) on the slice.
Run the appropriate word policy, sending either the chosen price or
its image under \(A\). The mean part of the accounts is bounded by the
first term of (1), with an extra factor \(1/2\) on the slice. Equation
(3) pays for the centered part. In the oblivious point case the entire
mean word is a function of the label string, independent of the word
policy tape. In the adaptive case the pathwise deterministic policy of
the perfect-information game works for every realized word. In the
fractional case the mean at every label prefix is known to the response.
All responses can use the same finite catalogue fixed before the prior
by the two rounding estimates in §2. Minimax as in §1 removes the prior,
then let the rounding errors tend to zero.

For the reverse bound, round a near-optimal slice policy to denominator
\(m=(k+1)T\). The resulting expected cost \(R\) satisfies
\(R\le S_k^G+1+\varepsilon\) uniformly. Let
\(D=(m+1)^{k+1}\), an upper bound on the number of prices. The first
round already forces \(S_k^G\ge1/2\). Indeed, the last coordinate after
one round has expected absolute ledger sum \(1/2\) for every allocation.
For each such price its future expected signed increment has the sign
of \(1/2-q_{k+1}\), which need not be the sign of the first update.
To justify the claimed lower bound without any monotonicity assumption,
write \(L_q\) for the terminal last coordinate and
\[
 N_{q,t}=\sum_{s\le t}z_s(q)(1_{\{Y_s=e_{k+1}\}}-1/2),\qquad
 L_q=N_{q,T}+(1/2-q_{k+1})\sum_t z_t(q).
\]
The constant sign of the drift implies
\[
 |1/2-q_{k+1}|\,\mathbb E\sum_t z_t(q)
 =|\mathbb E L_q|\le\mathbb E|L_q|,\qquad
 \mathbb E|N_{q,T}|\le2\mathbb E|L_q|.                                \tag{6}
\]
By conditional Jensen,
\(\sum_q\mathbb E|N_{q,T}|\ge\sum_q\mathbb E|N_{q,1}|=1/2\).
Every ledger has coordinate sum zero, so its norm dominates twice its
absolute last coordinate. The proof gives this lower bound on any
finite dictionary. Grid convergence therefore gives \(S_k^G\ge1/2\)
also on the continuum. With \(u=1/D\), (4)–(6) give
\[
 \mathbb E\sum_q\sqrt{\sum_t z_t(q)^2}
 \le 8+8\ln(TD)R.                                                       \tag{7}
\]

Here is how to use this policy on the request word. For each physical
price \(q\), fix a closest point \(A(p(q))\) in the slice in \(\ell_1\).
The table is finite. Run the policy internally, reporting \(p(q)\), and
**after** that choice simulate a fresh categorical outcome of law
\(A(x_t)\). Retain \(q\) internally. Against a fixed word the simulated
labels have an allowed presampled law. Against an adaptive request
strategy, the original opponent can compute the same requests from
past projected reports and draw from \(A(x_t)\) independently of the
current move. For fractional play on each fixed request prefix take
the expected projected allocations over the simulated past. They are
causal, consistent across continuations, and Jensen for both terms of
(1) bounds their cost by the simulation average. No point policy has
been averaged into another point policy.

On a trajectory define \(B_q=\sum_t z_t(q)(A(x_t)-q)\). If
\(n_q=\sum_t z_t(q)>0\), the average
\(\sum_t z_t(q)A(x_t)/n_q\) lies in the slice. Therefore
\(n_q\|q-A(p(q))\|_1\le\|B_q\|_1\). It follows that
\[
 \left\|\sum_t z_t(q)(x_t-p(q))\right\|_1\le4\|B_q\|_1 .
\]
This also holds at \(n_q=0\). Merging projected accounts decreases the
upper estimate. By (3), the expected sum of \(\|B_q\|_1\) is at most \(R\)
plus \(b_{k+1}\) times the left side of (7). Thus
\[
 H_k^G\le4R+(4b_{k+1}+1)(8+8\ln(TD)R).
\]
Take \(\varepsilon\downarrow0\), so \(R\) can be bounded by \(3S_k^G\).
Since \(m+1\le(k+2)T\) and
\(\ln(TD)\le C_k L\) with \(C_k=k+2+(k+1)\lceil\log_2(k+2)\rceil\),
one admissible constant is
\[
 c_k=12+(4b_{k+1}+1)(16+24 C_k).
\]
In the adaptive request game the construction first gives a randomized
policy. On a finite request grid a deterministic policy with at most
that worst expected cost exists by backward induction against adaptive
requests, with the same finite projected prices. Rounding incoming
requests and then taking arbitrarily fine request grids finishes the
proof. \(\square\)


## 3. A shared-innovation word for the full fractional game

A word lives on a finite filtered probability tree. At the entry to
round \(t\) the current history \(\mathcal H_t\) includes a request
\(x_t\in P_k\). A transition discloses a vector \(\xi_t\) with
\[
 \mathbb E_t\xi_t=0,\qquad \sum_i\xi_{t,i}=0,\qquad
 \|\xi_t\|_\infty\le1.                                                     \tag{8}
\]
Here \(\mathbb E_t\) means conditional on the entry. Extra transition
signals are allowed. At the next entry all previous disclosures are
retained, and the last transition ends at \(\mathcal H_{T+1}\).
For every price \(p\in P_k\) choose a terminal vector \(Z_p\in[-1,1]^k\),
Borel in \(p\) on each terminal atom. Write \(Z_{p,t}=\mathbb E_t Z_p\),
\(\rho(z)=(\max_i z_i-\min_i z_i)/2\), and set
\[
 \begin{split}
 a_{p,t}
 &= Z_{p,t}\cdot(x_t-p)+\mathbb E_t[\xi_t\cdot Z_{p,t+1}],\\
 \eta_{p,t}&=\mathbb E_t \rho(Z_{p,t+1}),\qquad
 r_t=\inf_p a_{p,t}.
 \end{split}                                                              \tag{9}
\]
The infimum is a number at each of finitely many histories. No
measurable selection over an uncountable history space is needed.
The *same* vector \(\xi_t\) tests every price. Define
\[
 D_k(T)=\sup\mathbb E\sum_{t\le\tau} r_t ,\qquad 0\le\tau\le T ,
\]
where the decision to emit a letter is known at its entry. This includes
a random initial signal and empty words. One can equivalently take the sum
of positive parts. In fact, retain only
entries satisfying a predictable test, carrying the original entry history
at each retained letter. Reveal the original transition and the intervening
history through the next retained entry or the end. The tower property
preserves (9), since \(\xi_t\) is already known at that next entry.
All skipped decisions are made on the original tree. One may stop after a
predictable count of retained hits, disclosing the remaining latent tree
after the last retained transition if needed. This preserves (9) even at
the last retained hit. We allow the
resulting shorter tree as is. Padding the actual calibration game will be
handled separately.


**Theorem 2 (same dimension, no logarithm).** For every \(k,T\),
\[
 F_k(T)\ \le\ D_k(T)\ \le\ \frac{2k(k+1)}{k-1}\,F_k(T).                   \tag{10}
\]
With the restriction \(\tau=T,\ x_t+\xi_t\in U_k\) and the signed sum
in the definition, the value is exactly \(F_k(T)\). Moreover one may
instead insist on a fixed innovation law
\(\xi_t=k(e_{J_t}-\mathbf 1/k)\) with \(J_t\) uniform given entry,
dropping the bound in (8) on its size. If \(D^{\rm unif}_k\) denotes
this version, both inequalities of (10) hold with the same constants.

**From calibration to the word.** Fix a label prior and a price grid.
The fractionally optimal value is the minimum, over a product of allocation
simplexes, of the maximum over all terminal coordinate signs of the expected
signed account. A terminal sign is indexed by the entire label string and
price. Finite bilinear minimax, or the finite matrix on pure prefix
allocations and full sign tables, interchanges these choices. A mixture
of sign tables is just a table of vectors in the cube. Minimizing at each
prefix independently gives the sum of the expected minima in (9) for
\(x_t=\mathbb E_tY_t\), \(\xi_t=Y_t-x_t\). Extend the sign table to
all prices by \(Z_p=Z_{R_mp}\). The infimum at a prefix decreases by at
most \(k/m\). Take the supremum over priors and let \(m\) grow. Conversely
for a categorical word use any deterministic fractional policy on the
realized label prefixes. Its expected signed cost dominates the expected
sum in (9) and its cost is bounded pathwise by its worst-string guarantee.
This proves the exact restricted assertion, including extra signals.

For uniform innovations start from that same grid and label prior. Given
entry and \(Y_t=e_i\) draw a supplementary index with probabilities
\[
 \Pr(J_t=j\mid Y_t=e_i,\mathcal H_t)
   =\frac{1+1_{\{i=j\}}-x_{t,j}}{k}.
\]
These numbers are nonnegative, sum to one, and make \(J_t\) uniform given
entry. Their conditional mean innovation is \(e_i-x_t\). Use the actual
labels as additional signals and keep the terminal signs dependent only
on the actual labels. The supplemental draws are independent of future
labels given the label prefix through the present outcome. Every entry
price in (9) is preserved. This argument uses a terminal sign table
fixed on the original label tree.

**From the word to calibration.** In both versions put \(v_t=x_t+\xi_t\).
It has coordinate sum one and every coordinate is at least \(-1\).
On each emitted letter generate a physical label from
\[
 y_t^*=(v_t+\mathbf 1)/(k+1).
\]
Conditional on the entire word tree realization, use independent draws.
This defines a presampled label law. After the word ends, pad to \(T\)
by repeating one fresh independent uniform label. For each price, each
negative coordinate of its prefix ledger can only become more negative
if the filler is a different class. The norm is twice the sum of negative
parts. Thus conditional expected terminal cost is at least
\((1-1/k)\) times the cost at the end of the word, for every continuation
of a causal policy. This also handles a hidden random end.

Apply a deterministic fractional policy of worst-case cost at most
\(F_k(T)+\varepsilon\). For each physical price \(q\) it uses, put
\(p'=(k+1)q-\mathbf1\), and fix a closest \(p\in P_k\) to \(p'\) in
\(\ell_1\). Conditional on the word, replace the physical allocations by
their means \(\lambda_t(q)\) over the preceding simulated labels. These
means depend only on the word past. The draw at the current letter is
independent of those allocations given the word. With
\(B_q=\sum_{t\le\tau}\lambda_t(q)(v_t-p')\), conditional Jensen gives
\[
 \mathbb E\sum_q\|B_q\|_1
 \le(k+1)\frac{k}{k-1}(F_k(T)+\varepsilon).
\]
Because the request \(x_t\) lies in the simplex and the allocations are
predictable, \(\mathbb E B_q=\mathbb E\sum_t\lambda_t(q)(x_t-p')\).
Consequently
\[
 \|p-p'\|_1\,\mathbb E\sum_t\lambda_t(q)
 \le\|\mathbb E B_q\|_1\le\mathbb E\|B_q\|_1 .
\]
This uses the normalized *expected* weighted center when the denominator
is positive. A pathwise projection argument with \(v_t\) would be invalid
outside the simplex. Assign \(\lambda_t(q)\) to the projected price \(p\).
The resulting expected norm is at most twice the displayed Jensen
estimate. Its signed cost against \(Z\) dominates \(\mathbb E\sum r_t\).
Take \(\varepsilon\downarrow0\). This proves (10). \(\square\)

A subtlety in this proof is the averaging of allocations. A controller
that samples a single price and uses simulated past draws to decide future
prices cannot generally take this conditional average and still be a
point policy.


## 4. Separate predictable surcharges can be added to the shared test

A price may receive its own nonnegative predictable \(b_{p,t}\), subject
to the conditional suffix constraint
\[
 \mathbb E_t\sum_{s\ge t} b_{p,s}^2\le1
 \quad\text{for every price and reached entry}.                           \tag{11}
\]
Terms after the end are zero. Use the bounded innovations (8). Define
\[
 r_t^+=\left[\inf_p\{a_{p,t}+b_{p,t}\eta_{p,t}\}\right]_+,\qquad
 D_k^+(T)=\sup\mathbb E\sum_{t\le\tau}r_t^+ .
\]
The superscript distinguishes this functional from \(D_k\).
The weight \(\eta\) is essential to the proof. It is the conditional
mean of the oscillation seminorm after the transition. In particular all
constant vectors, which test no direction on a simplex, have weight zero.

**Theorem 3 (relative surcharges).** For \(m\ge kT\), let
\[
 Q=(m+1)^k,\quad
 j=\left\lceil\log_2\big(4(k+3)TQ\big)\right\rceil,\qquad
 A_k(j)=\frac{32k}{3(k-1)}\big(1+k(1+32j)\big).
\]
Even when the infimum is restricted to \(P_{k,m}\) and fields are
supplied only there, one has
\[
 F_k(T)\le D_k^+(T)\le D_{k,m}^+(T)\le 6+A_k(j)F_k(T).                   \tag{12}
\]
Thus with \(m=kT\) this is a second same-dimensional word
characterization, with logarithmic power one. There is no factor for the
number of different surcharges paid on one round.

**Proof.** The first two inequalities follow from (10) and restriction.
Use a finite grid for the last one. Retain only positive hits. The
conditional mean of the next oscillation can increase when one waits for
the next retained entry, by conditional Jensen and the tower property.
At exits with no more retained entries disclose the terminal signals.
Thus at all retained hits the original positive price \(r\) is still a
lower bound for every \(a+b\eta\), and (11) persists. Work on that
shorter tree.

At each transition draw a vector \(\sigma_t\) of independent fair signs,
independent between steps and of the original tree. Let
\[
 U_t=(\sigma_t-\bar\sigma_t\mathbf1)/2 .
\]
For each grid price set \(v=Z_{p,t+1}\) using the original tree. Choose
a coordinate \(i\) maximizing \(|v_i-\bar v|\) with a fixed tie rule.
Set \(\theta_{p,t}=\operatorname{sgn}_+(v_i-\bar v)\sigma_{t,i}\)
with positive ties. Conditional on the original transition,
\[
 \mathbb E_\sigma\theta_{p,t}=0,\qquad
 \mathbb E_\sigma[\theta_{p,t}\,U_t\cdot v]
 =|v_i-\bar v|/2\ge\rho(v)/2.                                             \tag{13}
\]
In particular all prices can use the same noise \(U_t\).

Start each \(W_p\) at one. Until the first exit of any \(W_p\) from
\([1/2,3/2]\), change \(W_p\) by \(b_{p,t}\theta_{p,t}/(8j)\) on the
transition. End the whole word immediately after that transition if an
exit occurs. All weights including the last lie in \([3/8,13/8]\) since
\(b\le1\). The stopped products \(W_p Z_{p,t}/2\) are martingales in
the enlarged filtration, with terminal values in the cube. Indeed,
conditional on the original transition and all preceding auxiliary
signs the weight increment is centered. Whether the step is played was
already decided before the current signs or original transition. Use the
new mean-zero innovation
\[
 \widehat\xi_t=\xi_t+32j\,U_t.
\]
On a played step the new signed price for each grid action is at least
\[
 \tfrac12\left(W_p a_{p,t}+2 b_{p,t}\eta_{p,t}\right)
 \ \ge\ \tfrac14 r .
\]
This follows by expansion, (13) and \(1/2\le W_p\le3/2\) before the
step. In particular negative \(a_{p,t}\) cause no sign error. We will
use the weaker lower bound \(3r/16\).

For completeness fix one price. From (11) a block beginning on entry
has conditional probability at most \(1/2\) to accumulate squared
surcharges at least two. Close it on the first such crossing. Its sum
is at most three. Successive blocks start at the next entry and (11)
holds there by conditioning on its finitely many possible histories.
Thus \(\Pr(\sum b^2>3j)\le 2^{-j}\). Conditional on a full original path
with sum at most \(3j\), the unstopped signed partial sums of \(b\theta\)
are sums of independent fair signs with deterministic multipliers.
Their absolute maximum exceeds \(4j\) with probability at most
\(2\exp(-8j/3)\le2^{-j}\). Indeed \(\cosh u\le\exp(u^2/2)\) by the
power series, so the exponential of a signed partial sum times a positive
parameter minus half the parameter squared times its accumulated squared
multipliers is a nonnegative supermartingale. Stop at the first crossing,
use parameter \(4/3\), and apply the bound to both signs. The conditional
argument only analyzes auxiliary coins. It does not condition a pricing
decision on the end of a block. A union bound over at most \(Q\) prices
loses at most \((k+3)TQ\,2^{1-j}\le1\) in original expected price because
\(r\le k+3\).

Extend the new terminal vectors to the simplex by rounding to the grid.
This loses at most \(kT/m\le1\) in total signed price. The last half of
the proof of Theorem 2 works for any innovations with
\(x_t+\widehat\xi_t\ge-B\mathbf1\), using the physical mean
\((x_t+\widehat\xi_t+B\mathbf1)/(1+kB)\). Here \(B=1+32j\).
We obtain
\[
 \tfrac3{16}\left(\mathbb E\sum r-1\right)-1
 \le \frac{2k(1+kB)}{k-1} F_k(T).
\]
Using \(1/2\) instead of \(1\) in the lost original price, as given by
the definition of \(j\), yields (12) since \(1/2+16/3<6\).
Finally \(F_k(T)\ge2(1-1/k)\ge1\) by repeating a uniformly chosen class
throughout. For this law every update to a given bucket has the same
direction and the first step alone has that expected cost. This absorbs
the absolute constant in asymptotic statements. \(\square\)


## 5. A finite transference inequality for adaptive play

The following bound uses only martingales, finite conditional laws and a
sum over the visits that violate a stated budget. It does not require a
prior-independent small price dictionary.

Fix \(m=kT\). For any prior on adaptive tables over the public price
grid, consider **any** responding point policy on that grid. One can
use a finite behavioral representation by conditioning its tape on the
finite histories. Expose the past pairs as the entry filtration and the
current pair on the transition. The next mean is \(x_t\), and use
\(\xi_t=Y_t-x_t\). Form the actual terminal sign vectors
\[
 Z_{p,i}=\operatorname{sgn}_+
      \left(\sum_{t:P_t=p}(Y_{t,i}-p_i)\right).
\]
Other signs in \([-1,1]\) are allowed on zero coordinates. Set
\[
 v_t=\mathbb E_t[(Y_t-P_t)\cdot Z_{P_t,t+1}],\qquad
 h_{p,t}=(v_t-a_{p,t})_+ .
\]
The terminal sign is indexed by the *actual* price. Thus
\(\mathbb E C=\mathbb E\sum_t v_t\) exactly, and (9) involves a
different expectation, the one for a fixed price under the same history
law. For any predictable nonnegative \(b\) satisfying (11) on the grid,
\[
 \mathbb E C
 \le 6+A_k(j)F_k(T)
       +\mathbb E\sum_t\max_p (h_{p,t}-b_{p,t}\eta_{p,t})_+.              \tag{14}
\]
Indeed \(v_t\) is at most the minimum of \(a+b\eta\) plus the maximum
displayed error. Take a positive part on the minimum and apply Theorem 3.
Taking the supremum over priors of the infimum over these responses,
signs on ties and budgets of the **last term alone** yields an
unconditional additive remainder in (14) for \(V_k(T)\). This follows
from finite minimax and \(V_k\le V_{k,m}\).

There is a multiplicative version. Put \(b^*_{p,t}=h_{p,t}/\eta_{p,t}\)
with \(0/0=0\) and a positive numerator over zero equal to infinity. If,
for each prior, some response and some tie signs give
\[
 \sup_{p,t,\text{reached entries}}
       \mathbb E_t\sum_{s\ge t}(b^*_{p,s})^2\le R^2,\qquad R\ge1,          \tag{15}
\]
then for that horizon
\[
 V_k(T)\le 6+
 \frac{32k}{3(k-1)}
       \big(1+k(1+32jR)\big) F_k(T).                                     \tag{16}
\]
In Theorem 3 use \(b^*/R\) for the bets and \(32jR\) for the additional
innovation amplitude. Retain hits with \(v_t>0\), each at most two,
so the same lost-price bound applies. The other steps are unchanged,
including the price-grid error: the term involving \(p\) in (9) still
has coefficient bounded by one. This proves (16). In particular (15)
with \(R=O_k(L^a)\) would give a degree \(a+1\) transfer simultaneously
to \(F_k,B_k,O_k\). No general bound of this type on (15) is assumed.

### A local obstruction and a distinction about zero accounts

Let \(k=3\), let \(x=(1/3,1/3,1/3)\), and choose two prices
\(p=x,\ q=(1/2,1/4,1/4)\) equiprobably, independently of \(Y\sim x\).
On a transition let the terminal vector at the selected label be
\(2Y-\mathbf 1\) and the vector at the unselected label its negative.
On a one-round account these are legal subgradients, including at the
empty bucket. Then \(v=4/3\) and \(a_p=a_q=0\). More strongly,
the vectors for \(p,q\) are opposites state by state, and their
conditional means both vanish. No common centered innovation, however
large, has strictly positive signed prices for both with these same
fields. This is an obstruction to a literal reuse of the signed field.
It is not an obstruction to choosing other tie signs or different
martingales. In particular it does not prove separation.

The example can be realized at the final round of any horizon using a
distinct price for the preliminary rounds. At a price never used by the
entire policy one may even put the zero sign, giving \(\eta=0\) and
\(h>0\). This explains why (15) is existential over sign extensions. A
bound for arbitrary extensions would be false.


### A second same-dimensional transfer by information

There is an unconditional bound using the entropy of a terminal test
instead of the size of its price dictionary. Take any deterministic
fractional policy with pathwise cost at most \(R\) on a finite dictionary.
Draw a point \(P_t\) from its allocation \(\lambda_t\) at the observed
label prefix, with fresh coins. Against any adaptive opponent take any
finite-valued terminal variable \(S\) specifying a table \(s_p(S)\)
in the cube. It may be randomized after play. For terminal point ledgers
\(L_p\), let
\[
 \delta=\mathbb E\left[C-\sum_p s_p(S)\cdot L_p\right],\qquad
 I_{\rm act}=\sum_t I(S;P_t\mid P_{<t},Y_{\le t})
\]
with natural logarithms. Then
\[
 \mathbb E C\le R+\delta+2\sqrt{2T I_{\rm act}},
 \qquad I_{\rm act}\le H(S).                                              \tag{17}
\]
Indeed, in the signed expansion replace \(1_{\{P_t=p\}}\) by
\(\lambda_t(p)\). The resulting sum is bounded by \(R\) on every path.
Conditional on the past and \(Y_t\), the current price has law
\(\lambda_t\). The absolute difference of expectations for the joint
law of \((S,P_t)\) and the product of its two conditional marginals is
bounded by four times their total variation, since the signed increment
lies in \([-2,2]\). For finite laws \(P,Q\), grouping the set \(P>Q\)
and its complement gives a lower bound for relative entropy by convexity
of \(u\log u\). The resulting binary divergence as a function of the
first probability has zero value and derivative at equality and second
derivative \(1/[u(1-u)]\ge4\). Thus the divergence is at least twice
squared total variation, including endpoints by limits. Cauchy–Schwarz
over histories and time proves (17). Expanding the entropy reductions
in the order \(Y_1,P_1,\ldots,Y_T,P_T\) gives the last inequality:
each reduction is an average relative entropy, and their sum is at most
the starting entropy. These arguments use ordinary finite sums even
when the original opponent has a continuous tape.

For example, if at the end the signs on occupied prices extend to one
of \(M\) prescribed tables, take the first such extension. Then
\(\delta=0\) and \(I_{\rm act}\le\ln M\), regardless of how many
distinct prices occur. If the extension errs only on coordinates of
total expected absolute balance \(b\), the same argument gives
\(\delta\le2b\). These are sufficient conditions, with their quantifiers
over all opponents when used for an upper bound on \(V\).


## 6. Conditional suffix counts and upper powers

This section gives a criterion with **no horizon in its word class**.
It does not presuppose existence of any exponent limit. For the fields
(8)–(9), let
\[
 N_k(u)=\sup \mathbb E\#\{t:r_t\ge u\},\qquad u>0 ,
\]
the supremum now over all finite words of any length and filtration.
Use \(N_k^+(u)\) for the version with (11) and \(r_t^+\).
For a fixed \(g\in(0,1)\) put \(p=1/(1-g)\). Then
\[
 \begin{split}
 \sup_T F_k(T)/T^g<\infty
 &\quad\Longleftrightarrow\quad
 \sup_{u>0} u^p N_k(u)<\infty .                                          \tag{18}
 \end{split}
\]
Writing \(\bar g_F=\limsup_{T\to\infty}\log F_k(T)/\log T\), one has
\[
 \limsup_{u\downarrow0}\frac{\log N_k(u)}{\log(1/u)}
 =\limsup_{u\downarrow0}\frac{\log N_k^+(u)}{\log(1/u)}
 =\frac{1}{1-\bar g_F}.                                                    \tag{19}
\]
In particular the unrestricted counts are finite at every positive
threshold.

**Proof.** The reverse implication in (18) follows by layer integration
of \(\min\{T,C u^{-p}\}\) for the positive prices and (10). The integral
is \(p C^{1/p} T^{1-1/p}/(p-1)\) for \(C>0\).

For the forward implication, fix one finite tree. Condition on a reached
history maximizing the expected number \(m_0\) of counted hits still to
come, including the current hit if eligible. Include the root before
the first entry among candidates. This expected count dominates the
unconditional count. Take the conditional subtree there, suppress
non-hits as in §3 and let \(J\) be the remaining count. Conditional on
any hit, the expected number strictly later is at most \(m_0\).
Consequently
\[
 \mathbb E J^2\le(1+2m_0)m_0 .
\]
This counts chronological pairs by conditioning at the earlier entry.
There is no conditioning on an as yet unknown length. Stop after the
first \(n=\lceil2(1+2m_0)\rceil\) hits. The expected retained count is
at least \(m_0/2\), by bounding \((J-n)_+\le J^2/n\). The original
guarantees at each retained hit persist, so
\[
 um_0/2\le D_k(n)
\]
or \(D_k^+(n)\) for the enhanced version. For \(m_0\ge1\), \(n\le7m_0\).
By (10) a pure upper power \(g\) gives \(m_0\le C_{k,g}u^{-p}\), with
the upper-power constant included in \(C_{k,g}\). Smaller \(m_0\) are
harmless since all prices are bounded by \(k+3\). Take the supremum
over trees. This proves (18).

For reference, a subunit pure upper power follows without external
results. Use the known-mean response rounded to denominator
\(m=\lceil T^{1/(k+1)}\rceil\). There are at most \((m+1)^{k-1}\)
prices since the last coordinate is determined. The drift costs at
most \(kT/m\). Orthogonality of predictable centered updates, followed
by Cauchy–Schwarz over prices and coordinates, bounds the expected
noise by \(\sqrt{k(m+1)^{k-1}T}\). Finite minimax as in §1 gives
\(V_k(T)=O_k(T^{k/(k+1)})\).

For every \(g>\bar g_F\) below one, (12) gives \(D_k^+(T)=O_{k,g}(T^g)\)
by choosing a strictly smaller intermediate power to absorb the logarithm.
The counting argument then bounds both limsups in (19) from above.
For the reverse bound one may use that \(F_k(T)\) grows at least as a
positive constant times \(\sqrt T\). Here is an elementary proof.
Take independent fair labels of classes one and two. For the first
coordinate the drift at each price has constant sign, so the expected
sum of norms dominates half the expected absolute sum of the centered
first-coordinate increments by (6) and the triangle inequality.
The latter sum is \(1/2\) times a sum of \(T\) independent fair signs.
Its unscaled second and fourth moments are \(T\) and \(3T^2-2T\),
respectively. Hölder gives mean absolute size at least \(\sqrt{T/3}\)
before scaling. If the first limsup in (19) were strictly below the
claimed value, a power \(p>1\) strictly between them would give a uniform
bound for \(u^p N_k(u)\) near zero. Finiteness at positive thresholds,
monotonicity and bounded prices extend it to all \(u\). Equation (18)
would then contradict the definition of \(\bar g_F\). Since
\(N_k^+\ge N_k\), (19) follows. \(\square\)


## 7. Exact two-round separation across all class counts

**Theorem 4.** For \(k\ge3\),
\[
 B_k(2)=O_k(2)=\frac{4(k-1)}{k+1},\qquad
 V_k(2)=\frac{4(k^2-1)}{k(k+2)},\qquad
 V_k(2)-O_k(2)=\frac{4(k-1)}{k(k+1)(k+2)}.                              \tag{20}
\]
Moreover \(F_3(2)=2\), whereas \(F_k(2)<O_k(2)\) for **every**
\(k\ge4\). Thus the three potentially different values are all distinct
at two rounds as soon as there are at least four classes.

### 7.1. Oblivious play

Write \(n=k-1\). Given first price \(p\) and first class \(i\), put
\(u_i=1-p_i\). Against a second-label distribution \(b\), a different
price costs at least \(2u_i+2(1-\max_j b_j)\) in expectation. Repeating
\(p\) costs at least
\[
 4u_i-4\sum_{j\ne i} b_j p_j.                                             \tag{21}
\]
For a repeat label the exact score is \(4u_i\). For a different class
\(j\), twice the sum of negative parts at the other coordinates gives
the stated lower bound, with equality when \(p_i,p_j\le1/2\).

Use a uniform first class, then \(b_i=2/(k+1)\), \(b_j=1/(k+1)\)
for all other \(j\). Both options cost at least \(4ku_i/(k+1)\):
the excess of the different-price bound is \(2n p_i/(k+1)\).
Averaging gives the lower bound for \(O\). For the upper bound choose
the midpoint of a uniformly random edge. On the edge repeat it. Off
the edge repeat it with probability
\[
 \lambda=\frac{k(k-3)}{(k-2)(k+1)}
\]
and otherwise report \(e_i\). This is in \([0,1)\). Every action used
attains the lower estimate against the given prior. On an equal string
the expected cost is \(2+2\lambda(k-2)/k=4n/(k+1)\). By symmetry all
unequal strings have the same expected score, and the prior puts positive
mass on them, so that score is also \(4n/(k+1)\).

### 7.2. Adaptive play

For the upper bound start at the uniform point. After \(i\), repeat
with probability \(k/(k+2)\), otherwise report \(e_i\). The conditional
expected score against either possible type of second outcome is
\(4(k^2-1)/(k(k+2))\).

Here is an opponent against the **whole** simplex. Use a uniform first
class. After \(i,p\) set
\[
 \begin{split}
 m_i&=u_i/n,\quad c_i=1+2m_i,\quad
 S_i=\sum_{j\ne i}(p_j-m_i)^2,\quad \alpha=1/(2n+1),\\
 d_i&=(u_i+2\alpha S_i)/c_i,\qquad
 b_i=1-d_i,\quad b_j=d_i/n+\alpha(m_i-p_j)\quad(j\ne i).
 \end{split}                                                              \tag{22}
\]
All choices are Borel functions of the public past. The other probabilities
sum to \(d_i\) and are nonnegative since
\(b_j\ge m_i(1/c_i-\alpha n)\) and \(c_i\le2\). Also
\[
 c_i(b_i-b_j)
 \ge p_i+m_i-\alpha\{2(1+1/n)S_i+c_i m_i\}\ge0.
\]
Indeed \(S_i\le u_i^2(1-1/n)\), so the braces are at most
\(m_i(1+2nu_i)\le(2n+1)m_i\). Thus \(b_i\) is maximal. Since
\(\sum_{j\ne i}b_jp_j=d_i m_i-\alpha S_i\), both lower bounds in
§7.1 give \(2u_i+2d_i\).

To average (22), let \(\delta_i=p_i-1/k\),
\(S=\sum_i\delta_i^2\), \(c_0=1+2/k\). Direct expansion gives
\[
 S_i=S-(1+1/n)\delta_i^2,\qquad
 \frac{kn}{k+2}-\sum_i\frac{u_i}{c_i}
   =\frac{2}{n c_0^2}\sum_i\frac{\delta_i^2}{c_i}.                       \tag{23}
\]
We prove
\[
 \alpha\sum_i\frac{S_i}{c_i}
 \ge\frac{1}{n c_0^2}\sum_i\frac{\delta_i^2}{c_i}.                       \tag{24}
\]
For \(n\ge3\), use \(\sum S_i=(n-1/n)S\) and
\(1\le c_i\le1+2/n\). It suffices that
\[
 \frac{n(n^2-1)}{(2n+1)(n+2)}\ge 1/c_0^2.
\]
For \(n=3\) the left side is \(24/35>4/9\). For \(n\ge4\) it is at
least one, since \(n^3-2n^2-6n-2\) is positive at four and increasing
thereafter.

For \(n=2\) put \(R_0=\sum_i1/(2-p_i)\),
\(a=\sum_{i<j}p_i p_j\), \(b=p_1p_2p_3\). Then
\(\sum_i\delta_i^2/c_i=25R_0/9-5\).
Inequality (24) is equivalent to
\[
 S R_0\ge(12/5)(25R_0/9-5)
 \quad\Longleftrightarrow\quad
 R_0\le 6/(3+a).
\]
Substituting \(R_0=(8+a)/(4+2a-b)\) leaves \(a(1-a)\ge6b\).
This follows from \(a\le1/3\) and \(a\ge9b\), the latter by
\(\sum_i1/p_i\ge9\) in the interior and directly on the boundary.
Thus (24) always holds. Equations (22)–(24) give
\(\sum_i d_i\ge kn/(k+2)\). Averaging \(2u_i+2d_i\) proves (20).
At \(k=3\) the values are \(2\) and \(32/15\).

### 7.3. Fractional play at three classes

Use a uniform first class, repeated with probability \(5/9\), each
other class having probability \(2/9\). Fix a fractional price \(p\)
of initial mass \(w>0\). For first label \(i\), write the new mass at
that price as \(w(t-1)\), \(t\ge1\), and set \(x=p_i\).
The conditional expected score divided by \(2w\) is
\[
 f_i(t)=\frac59 t(1-x)+\frac49(1-tx)_+
          +\frac29\sum_{j\ne i}(t(1-p_j)-1)_+ .
\]
Indeed the half norm is the sum of the positive coordinates, and for
an unequal string only its two displayed classes can have positive
coordinates. Subtract \((4/9)(t-1)\) and multiply by \(9/2\), obtaining
\[
 g_i(t)=2+(3/2-7x/2)t+2(tx-1)_+
                   +\sum_{j\ne i}(1-t(1-p_j))_+ .                     \tag{25}
\]
We show \(\sum_i g_i(t_i)\ge15/2\) for arbitrary \(t_i\ge1\).

For \(x\ge3/7\), drop the sum in (25) and minimize the other terms
at \(t=1/x\). This gives \(g_i\ge(3/2)(1/x-1)\ge9/2-6x\) by the
tangent at \(1/2\). For \(x\le3/7\), replace the sum by
\((2-t(1+x))_+\) and drop \(2(tx-1)_+\). The minimum is at \(1\)
when \(x\le1/9\) and at \(2/(1+x)\) otherwise. The lower bounds are
\(9/2-5x/2\) and \(5(1-x)/(1+x)\), respectively. These are at least
\(9/2-6x\) except possibly for \(1/4<x<1/3\), since the difference
for the second expression is \((1-3x)(1-4x)/(2(1+x))\).

If every coordinate is at most \(3/7\), each is at least \(1/7\), so
convexity of \(5(1-x)/(1+x)\) and Jensen give the required sum. Otherwise,
in the exceptional interval another coordinate \(y\ge3/7\) exists.
Keep only its summand in (25), still dropping \(2(tx-1)_+\). With
\(B=3/2-7x/2>0\) the minimum is at \(1\) or \(1/(1-y)\), of values
\(2+B+y\) and \(2+B/(1-y)\). Both are at least \(9/2-6x\), since
\(y\ge3/7>1-5x/2\) and \(2+7B/4\ge9/2-6x\). The affine bound now
sums to \(15/2\).

At a price used only in round two, the expected half norm is at least
\(4/9\) times its mass. Therefore summing the subtracted linear terms
pays \(4/9\) in expected half norm, and the \(g_i\) terms pay at least
\((2/9)(15/2)/3=5/9\). This gives \(F_3(2)\ge2\).
The reverse inequality follows from §7.1.

### 7.4. Strict fractional improvement at every \(k\ge4\)

For a symmetric allocation table write its two payoffs in order of equal
and unequal strings. Regard any point mixture as an allocation table
by taking marginals. Its two point payoffs are coordinatewise upper
bounds. The two edge policies of §7.1 with off-edge repetition rates
zero and one have the same weighted average \(4n/(k+1)\) under weights
\(2/(k+1),n/(k+1)\). Their equal-string costs are strictly on opposite
sides of that average when \(k\ge4\).

Here is a third, genuinely fractional table. At the first time give
mass \(1/k\) to each of the \(k\) permutations of
\((1/3,2/(3n),\ldots,2/(3n))\). After \(i\), give mass \(2/k\) to
the price with heavy coordinate \(i\), \(1/(2k)\) to each other price,
and \((k-3)/(2k)\) to \(e_i\). These sum to one. Its two payoffs are
\[
 E=3-1/k,\qquad U=\frac{4k-11+5/k}{k-1}.
\]
To check the weighted average directly use the prior of §7.1 and the
half-norm calculation of §7.3 with probabilities \(2/(k+1),1/(k+1)\).
After subtracting \(n(t-1)/(k+1)\), multiply by \(k+1\). The expression
is
\[
 n+(1-kp_i)t+n(tp_i-1)_+
             +\sum_{j\ne i}(1-t(1-p_j))_+.
\]
At the heavy coordinate \(t=3\) it equals two. At a light coordinate
\(t=3/2\) it equals \(n+(k-3)/(2n)\). The fresh vertex achieves
exactly the subtracted linear rate. Thus
\[
 \frac{2E+nU}{k+1}=
 \frac{2}{k+1}\left(n+\frac{2+n^2+(k-3)/2}{k}\right)
 =\frac{4n}{k+1}-\frac{k-3}{k(k+1)}.                                    \tag{26}
\]
The equal payoff follows directly by summing twice the mass times
\(1-p_i\). In particular this third vector lies strictly below the
supporting line of the two edge vectors. Give it a sufficiently small
positive coefficient and adjust the two other coefficients to make
the upper payoff coordinates equal. This is possible by the strict
opposite signs of their differences, or by solving the linear equation
at coefficient zero and using continuity. The common upper payoff is
strictly below \(4n/(k+1)\) by (26). Mixing the three allocation tables
coordinatewise can only lower the resulting costs by convexity. This
proves the strict gap. \(\square\)


## 8. One finite word matrix for all four values

This section supplies a second, exact reduction. It keeps the dimension,
uses no additional class, and removes the opponent's price observations
from the matrix. A row may always specify fractional allocations. All
ingredients of the matrix below are rational.

Choose three positive denominators \(m,N,R\).
Use \(P=P_{k,m}\), \(D=|P|\).
A column is a **presampled table**
\[
 x:\ \bigcup_{s=0}^{T-1}[k]^s\longrightarrow P_{k,N}.
\]
It is indexed only by label prefixes. At entry \(t\), disclose
\(x_t=x(Y_{<t})\), then take an allocation, then draw the label
with probabilities \(x_t\). A pure row is a deterministic table of
allocations in \(\Delta(P)\) of denominator \(R\), indexed by
\((x_{\le t},Y_{<t})\). It knows the disclosed means, never the full
column. There are no sampled prices or hidden action observations in
the evaluation of a row. A mixed row is a lottery drawn at the root.
For \(0\le v\le T\) set
\[
 f(v)=\min\left\{v,\ \min_{0\le j\le\lceil\log_2 T\rceil}
              \frac{2^j+2^{-j}v}{2}\right\},\quad
 A_p=\sum_t z_t(p)(1-z_t(p)),\quad
 J=\sum_{p\in P} f(A_p).                                                  \tag{27}
\]
We have \(f(v)=v\) on \([0,1]\) and
\(\sqrt v\le f(v)\le(5/4)\sqrt v\) above one. For the latter use a
dyadic number between \(\sqrt v\) and \(2\sqrt v\) and the arithmetic
and geometric mean inequality. In particular \(f\) is concave,
nondecreasing and vanishes at zero. For \(\beta\ge0\) the matrix
entry is the column expectation of
\[
                             C(z,Y)+\beta J .                             \tag{28}
\]
Write \(P_\beta,M_\beta\) for its pure-row and mixed-row minimax costs
respectively. The column can be taken pure in either worst-case
evaluation. Put \(c=4+3k\). Superscript \([m]\) on a calibration game
means the forecaster is restricted to \(P\), without a denominator
constraint on allocation weights.

**Theorem 5 (exact common word matrix).** With \(e=kT^2/N\), one has
\[
 \begin{aligned}
 F_k^{[m]}-e &\le M_0\le P_0\le F_k^{[m]}+2DT/R,\\
 O_k^{[m]}-e &\le M_c\le O_k^{[m]}=B_k^{[m]},\\
 V_k^{[m]}-e &\le P_c\le V_k^{[m]} .                                    \tag{29}
 \end{aligned}
\]
For each fixed \(k,m,T\) some finite \(N,R\), and all their respective
multiples, give **equalities of the game and matrix values** in all
three lines. For arbitrary \(m\) the unrounded version incurs at most
\(kT/m\) extra error by §1. In particular letting \(m\to\infty\),
\(N\to\infty\), \(D/R\to0\) gives
\[
 (M_0,P_0,M_c,P_c)\longrightarrow(F_k,F_k,B_k=O_k,V_k).
\]
The coefficient \(c\) can be increased arbitrarily in the last two
lines. Any fixed \(0<\beta\le c\) gives those two limiting comparisons
within the multiplicative factor \(c/\beta\), by comparison of the
nonnegative summands of (28). The exact comparisons have logarithmic
degree zero.

### 8.1. Why the charge in (27) suffices

Fix a deterministic row. On disclosing \(x_t\), independently draw
\(P_t\) from \(z_t\), and draw \(Y_t\) with law \(x_t\) independently
of the price given the past. Allow the next \(x\) to depend arbitrarily
on all earlier realized pairs. Keep the row blind to the sampled prices.
For a fixed \(p\) the discrepancy increment
\[
 B_t=(1_{\{P_t=p\}}-z_t(p))(Y_t-p)
\]
is a martingale difference. For \(a_t=z_t(p)(1-z_t(p))\) its conditional
expected \(\ell_1\) norm is at most \(4a_t\) and its conditional
expected squared Euclidean norm at most \(2a_t\). These statements
hold even after disclosing the current outcome before the price.
Write \(A_t=\sum_{s\le t}a_s\). This quantity is known before the draw.

On \(A_t\le1\) use the first bound and the triangle inequality to pay
at most \(4\mathbb E\min(A_T,1)\) for the sum of these increments.
On \(A_t>1\) retain the whole increment, including the first crossing.
For this latter martingale repeat the proof of (3) with
\(Q_t^2=\sum_{s\le t}a_s1_{\{A_s>1\}}\).
The trace bound now gives an increase at most
\(a_t1_{\{A_t>1\}}/Q_t\) in addition to \(Q_t-Q_{t-1}\).
Thus the expected \(\ell_1\) cost of this part is at most
\(3\sqrt{k}\,\mathbb E[\sqrt{A_T}1_{\{A_T>1\}}]\).
Combining the two parts, summing over prices, and using (27) gives
\[
              \mathbb E C_{\rm point}\le\mathbb E[C(z,Y)+cJ].            \tag{30}
\]
In particular (30) handles a random number of returns to any given
price. Conditional Jensen applied to the simulated point tape would
give the opposite comparison.

### 8.2. Upper comparisons in (29)

For \(P_0\) ignore the requests and use a fractional policy rounded in
the \(D\)-dimensional allocation simplex to denominator \(R\).
At each step the change to the entire vector of ledgers is at most
\(2D/R\) in \(\ell_1\). For \(M_c\) take a mixture of pure point
policies for \(O_k^{[m]}\) ignoring all the requests. A column generates
a string independently of this mixture and \(J=0\).

For \(P_c\), let \(U_s(L)\) be the finite adaptive point-game value
with \(s\) remaining rounds and the array of current ledgers \(L\).
The terminal value is the sum of norms. With \(E_p v\) placing a
vector in just account \(p\), finite simultaneous minimax gives
\[
 U_s(L)=\max_{x\in P_k}\min_{p\in P}
     \sum_{i=1}^k x_i U_{s-1}(L+E_p(e_i-p)).                             \tag{31}
\]
To justify this recursion, after the public pair each player can use
an optimal continuation of its finite game. The current matrix of
continuation values has columns the possible current labels and rows
the grid prices. Applying the finite matrix theorem gives (31).
After disclosure of the actual request \(x\) take a point attaining
the displayed inner minimum, using the ledger computed from earlier
disclosures and labels. This defines a pure row, with fixed ties,
even on unreachable histories. Its expected continuation value never
increases and \(J=0\). This proves the upper bound.

### 8.3. Reverse comparisons and information order

For \(M_0\) and \(M_c\) fix any string prior. Its true conditional
probabilities \(x_t^*\) are functions of label prefixes. First replace
each by its rounding \(x_t=R_N x_t^*\). This defines a single column.
On that column a mixed row at zero charge can be averaged at each
label prefix, since its root coin is independent of the string. Jensen
gives a deterministic fractional response. A mixed row at charge \(c\)
can instead be implemented by fresh price draws as in (30), without
averaging it into a fractional policy. Its cost bound holds after
averaging over its initial row coin. These responses can be executed
under the original prior, using the same rounded means. Couple the
labels until their first discrepancy. On identical past histories the
two conditional laws differ in total variation by at most \(k/(2N)\).
The forecasts can be coupled identically up to that time. The
probability of any disagreement is at most \(kT/(2N)\), and the
actual calibration cost is in \([0,2T]\). This gives the error \(e\).
Taking the worst prior proves the first two lower bounds.

For \(P_c\) fix instead a prior on adaptive opponent tables.
On the finite public histories take the true next-law kernels from
§1 and round them to the request grid. Run the price sampler of §8.1
against these rounded kernels. The law of the *visible* trajectory
\((x_t,Y_t)\) is a mixture of columns for purposes of evaluating the
fixed deterministic row. Indeed, disintegrate on the visible histories.
Given the visible past there is a finite distribution of the next
request, and given that request the label still has precisely its
displayed law. One can sample a table of these request choices at
all visible histories before play. With that table fixed, the previous
disclosures are recursively determined by the label prefix, so it
reduces to a single column. This mixture may depend on the fixed row.
The worst-column bound for that row is valid for this mixture.
Together with (30) this bounds its point cost against the rounded
kernels. Couple back to the true law until the first different label
using the same price coins and rounded means on identical histories.
The same error \(e\) follows. The response is allowed to know the
prior here by finite minimax. This proves the last lower bound.

The dependence of the mixture of columns on the row is why the same
argument with a privately mixed row does not establish \(V\le M_c\).

### 8.4. Exact finite denominators

At fixed price grid the games against strings have optimal rational
priors. For the point game the matrix of pure policies and strings
is finite rational. For the fractional game one may include all
terminal sign vectors as extra columns paired with their strings.
The rows are pure prefix assignment tables and a row mixture supplies
the desired allocations at every prefix. The payoff for a fixed
string and sign table is linear in those marginals, and maximizing
over the signs gives the sum of norms. A rational matrix game has
rational optimal strategies, as seen by solving at vertices of its
linear programs using rational elimination. The marginal string prior
of an optimal column mixture in this last matrix is optimal for the
fractional game: the norm dominates the signed expression and the
upper value is already known. The optimal fractional allocations
are rational as well. The adaptive game on the price grid has a
rational maximizing prior on pure opponent tables by the same argument.
All corresponding conditional kernels at reached histories are
rational. Choose off-path kernels at vertices, \(N\) divisible by all
of these finitely many kernel denominators and \(R\) divisible by the
optimal fractional allocation denominators. In the foregoing comparisons
no rounding is then needed for the optimizing priors and the optimizing
fractional row. This proves exactness. \(\square\)


## 9. A structural break at three classes

Here we use only **public label prefixes** in a categorical word.
There are no auxiliary entry signals. For any label prior write
\[
 x_t=\mathbb E[Y_t\mid Y_{<t}],\quad
 z_{p,t}=\mathbb E[Z_p\mid Y_{<t}],\quad
 a_{p,t}=\mathbb E[Z_p\cdot(Y_t-p)\mid Y_{<t}],
 \qquad \|Z_p\|_\infty\le1 .
\]
The \(Z_p\)'s are terminal tables on label strings.
We distinguish the drift \(z_{p,t}\cdot(x_t-p)\) from the whole
conditional price \(a_{p,t}\).

**Theorem 6 (interior suffix obstruction).** For \(k\ge3\) put
\[
 d=k-1,\quad u=1/k,\quad q=u\mathbf1,\quad
 \epsilon=\frac{1}{k(3d-1)},\quad
 \kappa=\frac{\epsilon}{6d},\quad
 \gamma=\frac{(2d-1)(d-1)\epsilon}{d},\quad
 c_k^*=\frac{\kappa\gamma}{4k}>0.                                        \tag{32}
\]
For any \(T\ge1\) and any \(\delta>0\) there is a presampled
\((T+k+2)\)-label prior and a terminal table with all of the following
properties. A fixed set \(\mathcal J\) of \(k\) times in its last
\(k+2\) rounds works on every realized path.

1. For every \(t\le T\) and every contrast \(v\in\mathbb R^k\) of
   oscillation \(\max v_i-\min v_i=1\),
   \[
   \min_{s\in\mathcal J}v\cdot(x_s-x_t)\le-\kappa,\qquad
   \max_{s\in\mathcal J}v\cdot(x_s-x_t)\ge\kappa.                         \tag{33}
   \]
   The same holds with \(q\) in place of \(x_t\). In particular even
   a direction selected after seeing the path has no weak half-space
   suffix success at an early hit.
2. At every one of the last \(k+2\) times, \(a_{p,s}\ge0\) for **every**
   price \(p\). On the \(k\) designated times the stronger separate drift
   condition \(z_{p,s}\cdot(x_s-p)\ge0\) also holds for every \(p\).
3. The signed prices retain
   \[
           \mathbb E\sum_{t=1}^T\inf_p a_{p,t}
                    \ \ge\ c_k^*\,(F_k(T)-\delta).                      \tag{34}
   \]
   Thus the law forces at least this much actual fractional cost, and
   hence point cost, even if it is disclosed before play.

For \(k=2\), if the designated future means straddle \(q\) strictly on
every path and the separate drift condition holds there just at \(q\),
then **every** earlier \(\inf_p a_{p,t}\le0\) under the same timing.
The positive conclusion (34) is impossible. This is an obstruction to
a particular implication about posterior tests and fixed half-spaces.
It does not compare the two asymptotic exponents.

### 9.1. The public suffix

Sample a uniform class \(I=i\) as the first extra label. For each
\(j\ne i\) in increasing order use one fresh label of conditional law
\[
                A_j=q+\epsilon(e_i-e_j).
\]
Next sample a class \(H=l\) uniformly among the \(d\) classes different
from \(i\), independently of these intermediate labels given \(i\).
For the last label use the law
\[
 C_l=q-\epsilon\sum_{j\ne i}c_j(e_i-e_j),\qquad
 c_l=2d,\quad c_j=1\quad(j\ne i,l).                                    \tag{35}
\]
Thus \(C_{l,i}=0\), \(C_{l,l}=u+2d\epsilon=:w\) and all other
coordinates are \(u+\epsilon\). All are legal. The \(A_j\)'s and the
last step give \(\mathcal J\). In particular the marker \(H\) discloses
the last law **after** all \(A_j\) rounds. Disclosing it at \(I\) would
invalidate the construction.

For a contrast of oscillation one put \(b_j=v_i-v_j\), including
\(b_i=0\). If some \(b_j\le-1/(3d)\) then an \(A_j\) gives projection
at most \(-\epsilon/(3d)\) relative to \(q\). Otherwise a \(b_j\)
exceeds \(1-1/(3d)\), and
\(\sum_{j\ne i}c_j b_j\ge1-(3d-1)/(3d)=1/(3d)\). Then (35) gives
the same conclusion. Apply the argument to \(-v\) as well. Any center
of the form \(q+\kappa(x-q)\), \(x\in P_k\), changes either bound by
at most \(\kappa\). This proves (33) for such centers. Equivalently,
the positive convex weights proportional to \(c_j\) and one put \(q\)
strictly inside the simplex of these \(k\) means. The projection bound
quantifies the margin.

### 9.2. Extending an arbitrary incoming terminal field

For a fixed physical price \(p\) and any vector
\(\zeta\in[-1,1]^k\) on a latent prefix, set
\[
 t_i=\frac{1+\zeta_i}{2}\,1_{\{p_i\le u+\epsilon\}},\qquad
             Z_p'=t_I\big[(w-p_H)e_I+p_I e_H\big].                       \tag{36}
\]
All components lie in \([-1,1]\), even if \(p_H>w\). We first compute
conditional on the latent prefix. Averaging over \(H\) given \(I=i\)
gives
\[
 \mathbb E[Z_p'\mid I=i,\text{latent prefix}]
   =t_i\{\gamma e_i+(p_i/d)\mathbf1\},\qquad
 \gamma=(dw-1)/d.                                                        \tag{37}
\]
Here \(dw-1=(2d-1)(d-1)\epsilon\).
The signed payoff on the first marker, averaged over \(H\), is
\(t_i\gamma(1-p_i)\ge0\). During the \(A_j\) rounds the drift and
whole price both average to \(t_i\gamma(u+\epsilon-p_i)\ge0\).
The marker \(H=l\) itself gives
\(Z_p'\cdot(e_l-p)=t_i p_i(1-w)\ge0\).
At the last step \(Z_p'\cdot(C_l-p)=0\) exactly, because the only
two terms are \((w-p_l)(-p_i)\) and \(p_i(w-p_l)\), times \(t_i\).
Thus both requirements of part 2 hold after removing the conditioning
as well. The suffix uses a fixed law independent of the latent prefix.

For every \(y\) in the smaller simplex
\(D=q+\kappa(P_k-q)\), (37) gives
\[
 \mathbb E_{I,H} Z_p'\cdot(y-p)
   =\frac{\gamma}{k}\sum_i t_i(y_i-p_i)
   \ge\frac{\gamma}{2k}\,\zeta\cdot(y-p).                               \tag{38}
\]
The omitted terms at \(p_i>u+\epsilon\) would be nonpositive because
\(y_i\le u+\kappa\), and the constant-vector contribution vanishes.
This single inequality covers all prices, including the boundary.

### 9.3. Transplanting the early law

Use a categorical prior and terminal sign table \(Z^0_b\) on \(T\)
labels from the first paragraph of the proof of Theorem 2, with value
at least \(F_k(T)-\delta\). This construction uses no auxiliary signals.
Call those original labels \(Y_t^0\). For each \(p\in P_k\) choose a
closest point \(p^*\) in \(D\) and write
\(p^*=q+\kappa(b-q)\). The following explicit choice fixes any
measurability issue. Lift the coordinates below
\(a=(1-\kappa)/k\) to \(a\) and take the resulting deficit out of
coordinates above \(a\) in index order, never going below \(a\).
The sum of all excesses is enough. For \(s_i=+1\) below the floor and
\(s_i=-1\) elsewhere, one has for every \(y\in D\)
\[
 s\cdot(y-p)\ \ge\ 2\sum_i(a-p_i)_+=\|p-p^*\|_1.
\]
This also proves the nearest-point assertion. Use
\(\zeta=(Z^0_b+s)/2\) in (36). For every original outcome
\(Y_t^0\) put \(y_t^*=q+\kappa(Y_t^0-q)\). Pointwise, even with the
dependence of the terminal table on the original future,
\[
 \zeta\cdot(y_t^*-p)
 \ \ge\ (\kappa/2)\, Z^0_b\cdot(Y_t^0-b).                                \tag{39}
\]
Indeed the possible loss from \(Z^0_b\cdot(p^*-p)\) is covered by
the displayed support inequality.

Given the old string generate the first \(T\) physical labels
independently with probabilities \(y_t^*\), then append the public
suffix of §9.1 using fresh coins. Their public prefix means are in
\(D\) by convexity. Take as the actual terminal table the conditional
expectation of (36) given the **physical label string only**. All
operations are finite sums of Borel functions on positive-probability
atoms. Conditional prices and posterior drifts are unchanged by this
last projection. Given the entire old string and the preceding physical
labels, the current physical draw is independent of the suffix and
has mean \(y_t^*\). Apply (38) and (39), then condition down to the
physical prefix. The preceding physical labels give no information
about the old future conditional on the old prefix. Consequently
\[
 a_{p,t}\ \ge\ \frac{\kappa\gamma}{4k}\,
   \mathbb E\left[\inf_{b'}a^0_{b',t}\ \middle|\ Y_{<t}\right],
 \quad t\le T .
\]
The right hand side is independent of \(p\), proving (34). This also
explains the order of the two projections. No conditional mean given
a latent label is being used as though it were a public history mean.

### 9.4. Why the same conclusion is impossible in one dimension

Let \(k=2\) and put \(M_t=z_{q,t,1}-z_{q,t,2}\). At a designated hit
strictly above \(q_1\), the drift condition forces \(M_t\ge0\).
At one strictly below it forces \(M_t\le0\). The first hits of these
two kinds are stopping times for the entry filtration. They both
exist on every positive-probability path. Starting from any entry
through the beginning of the suffix, conditioning on the two stopping
times gives \(M_t\ge0\) and \(M_t\le0\), respectively. The identity
used here follows by summing the mean-zero martingale differences
multiplied by the predictable indicators of not having stopped.
Thus \(M_t=0\) at all such entries. For \(t\le T\),
\(a_{q,t}=\mathbb E_t[(Y_{t,1}-q_1)M_{t+1}]=0\).
This proves the binary assertion. \(\square\)

The obstruction preserves a constant fraction of an arbitrary hard
fractional prior. Counting only unfiltered suffix half-space records
would see at most \(k+2\) surviving positions, even if a different
direction were chosen for each candidate. Since \(F_k(T)\) grows at
least as \(\sqrt T\), bounded rewards at those surviving positions
cannot price the whole word with a polylogarithmic factor. Filtering
to other subwords, changing the word law, or using evolving vector
posteriors remains possible. In particular the theorem does not rule
out a multiclass proof by a different reduction.


### 9.5. Extension for point policies when the original means are interior

For the same \(D\) and suffix, suppose now that a prefix opponent
already has current means in \(D\). It may be adaptive. Append just
the suffix from §9.1. For **every** causal point or fractional policy
one then has
\[
 \mathbb E C_{T+k+2}\ \ge\
                 \frac{\gamma(\epsilon-\kappa)}{2k}\,\mathbb E C_T .     \tag{40}
\]
Here the early means in the adaptive case are given past pairs. The
construction of the appended opponent does not depend on the policy.

To prove this, let \(B_p\) be the realized prefix ledger and
\(n_p=\sum_{t\le T} z_t(p)\). For prices with all \(p_i\le u+\epsilon\),
in (36) take \(t_i=1_{\{B_{p,i}>0\}}\) at the end of the prefix. The
expected signed prefix contribution conditional on the prefix is
\(\gamma\|B_p\|_1/(2k)\) by (37). For prices with at least one larger
coordinate use \(t_i=1_{\{p_i\le u+\epsilon\}}\). The total expected
signed prefix contribution from this latter set is at least
\[
 \frac{\gamma}{k}(\epsilon-\kappa)
            \mathbb E\sum_{p\ {\rm in\ this\ set}} n_p .
\]
Indeed the sum over small coordinates equals minus the sum over large
ones, and at each use the conditional mean on every large coordinate is
at most \(u+\kappa\). This is an inequality for the predictable sum over
uses. It does not require conditioning on a random final list of prices.
Use \(\|B_p\|_1\le2n_p\). For a still unused price choose the same
rules with \(B_p=0\). The four calculations following (37) remain
nonnegative since the coefficients are fixed before the fresh suffix,
are nonnegative, and vanish at \(p_i>u+\epsilon\). An assigned price in
the suffix is predictable after disclosing its private draw, so one can
take expectations of those calculations at its actual uses. Summing the
signed contributions proves (40). Unlike §9.3 this statement does not
compress a point prior to the interior.

### 9.6. A finite obstruction to averaging point simulations

In binary vector notation first forecast \((1/2,1/2)\). Simulate the
first label with law \((3/4,1/4)\), and take the second label to be
\(e_2\). If the first label was \(e_1\), repeat the price. Otherwise
forecast \(e_2\). In the categorical game the score is zero or one,
with expected score \(1/4\). Replacing the first label in the ledger
by its conditional mean, while keeping the simulated history for the
price decisions, gives \(1/2\) on **both** paths. Extra correct vertex
predictions do not change either cost. Thus the conditional averaging
used in the fractional word proof cannot simply be applied to a
single realized price tape.


## 10. The common conditional suffix recursion

The word matrix has a dual description that eliminates the forecaster
from its inner optimization. Use the finite alphabets of §8, now with
arbitrary real allocation weights. Denote the resulting values by
\(P_\beta^*,M_\beta^*\). They are the limits as \(R\to\infty\) at
fixed \(m,N,T\), by uniform continuity on a compact finite product.
In particular the bounds of (29) hold without \(2DT/R\). The exact
denominator statement now only needs the kernel denominator \(N\).

Let \(\mu\) be any law on the columns. It induces a finite word tree with
entries \((x_{\le t},Y_{<t})\), transition labels \(Y_t\), and
disclosures of the next request. The entry expectation of \(Y_t\) is
\(x_t\). Write \(\omega\) for a complete *visible path*. It does not
specify the rest of the column. A parameter table \(\theta\) gives, on
every such path, for every \(p\in P\),
\[
 (\alpha_p,\beta_p)\in
 \{(1,0)\}\cup\{(2^{-j-1},2^{j-1}):0\le j\le\lceil\log_2T\rceil\},
 \qquad b_{p,t}\in[0,1].
\]
Table entries may depend on the complete visible path, including the
future. Define terminal quantities and entry prices
\[
 B_\theta=\sum_p\left(\beta_p+\alpha_p\sum_t b_{p,t}^2\right),\qquad
 h_{p,t}=\mathbb E_t[\alpha_p(1-2b_{p,t})].
\]
These \(b\)'s are tangent parameters, unrelated to the predictable
surcharges of §4.

At each nonterminal entry \(v\) of time \(t\) choose a real \(r_v\).
For each price \(p\), at terminal nodes set \(K_{p,v}=[-1,1]^k\);
recursively, with children \(w\), conditional probabilities
\(\pi_{vw}\) and edge labels \(Y_{vw}\), set
\[
 K_{p,v}=
 \left\{\sum_w\pi_{vw} z_w:\quad z_w\in K_{p,w},\
 \sum_w\pi_{vw}z_w\cdot(Y_{vw}-p)\ge r_v-\beta h_{p,t}(v)\right\}.       \tag{41}
\]
Use only positive-probability children. These are possibly empty compact
convex polytopes. Call \(r\) feasible if these sets are nonempty at each
first entry for every price. Let
\[
 {\cal D}_\beta(\mu,\theta)=
 \beta\,\mathbb E_\mu B_\theta+
 \sup_{r\ {\rm feasible}}\sum_v\Pr_\mu(v)r_v .                          \tag{42}
\]
With \(\beta=0\) the table is irrelevant. This is a vector-valued suffix
test: only the reachable sets from the next entries are needed at an
entry. There is no optimizing forecast in (41).

**Theorem 7 (order of two choices).** Exactly,
\[
 \begin{split}
 P_0^*=M_0^*&=\sup_\mu{\cal D}_0(\mu),\\
 M_c^*&=\sup_\mu\inf_\theta{\cal D}_c(\mu,\theta),\\
 P_c^*&=\inf_\theta\sup_\mu{\cal D}_c(\mu,\theta).                       \tag{43}
 \end{split}
\]
In particular \(F,B=O,V\) have the same suffix recursion with the
three operations on the right of (43), in the grid limit of (29).

**Proof.** For \(0\le z\le1\),
\[
 z(1-z)=\min_{0\le b\le1}\{b^2+(1-2b)z\},
\]
as the slack is \((b-z)^2\). Hence
\(B_\theta+\sum_{p,t}\alpha_p(1-2b_{p,t})z_t(p)\) majorizes \(J\)
pathwise. For every fixed deterministic row one table attains equality
on **all** paths simultaneously: choose \(b=z\) along the path and
take the minimizing line of (27) for each terminal \(A_p\). No path
probabilities are needed. Consequently one may minimize jointly over
the row and \(\theta\) before the column supremum in the pure problem.
For the mixed problem, finite column minimax first gives the supremum
over \(\mu\) of the best deterministic row for that \(\mu\). To see
this for real row weights, take the compact convex hull of the payoff
vectors on the finitely many columns, or pass to allocation grids by
uniform continuity. The best row against a given prior may then choose
its minimizing table. This accounts for the two orders.

For fixed \(\theta\) the upper expression is convex in the row and
linear in the column law. Thus even for the pure problem one may
interchange the row infimum and the supremum over \(\mu\) **after**
fixing the table. The finite-net argument of §1 applies. Finally at
fixed \(\mu,\theta\) introduce the terminal coordinate signs of the
ledgers as in Theorem 2. Interchange row and sign by bilinear minimax.
The upper expression is now affine in the allocation at each entry.
Its minimum at that entry is the least price
\(\mathbb E_t[Z_p\cdot(Y_t-p)]+\beta h_{p,t}\).
For a proposed floor \(r_v\), existence of a table of terminal vectors
paying every floor is equivalent to (41). Necessity is the tower rule.
For sufficiency, choose a root vector in each nonempty set and then its
child witnesses recursively. Each node has only one parent. The choices
for distinct prices are independent, while all prices use the very
same word law and the same \(r\). This proves (42) and (43). \(\square\)

### 10.1. Connection with scalar suffix records

For orientation, replace the edge test at a node by the separate
zero-drift constraint \(z_v\cdot(x_v-p)\ge0\). In one dimension, write
the scalar terminal test in \([-1,1]\). At an entry before a sequence
of future tests, the set of attainable scalar means is exactly
\[
 [-\Pr(\text{no future }x_s>p\mid{\rm entry}),
    \Pr(\text{no future }x_s<p\mid{\rm entry})].
\]
The upper endpoint follows by stopping at the first strictly lower
request, where the mean must be nonpositive. It is attained by the
indicator of no such request, whose posterior vanishes at each forbidden
hit. The other endpoint follows by reversing signs, and convexity fills
the interval. If an equality is to destroy both directions impose
\(z_v=0\) at equality and use strict records. This special calculation
concerns separate drift tests. Formula (41) includes the covariance with
the current outcome as well. Theorem 6 shows why replacing the vector
sets by support in fixed surviving half-spaces loses essential information.


## 11. A second exact test using only two conditional continuations

This formulation replaces the sign tables by a single assignment of
prices to completed words. Again work on the finite visible tree of
§10. An assignment \(g\) gives \(g_t(\omega)\) at every time on each
complete visible path. It need not be predictable. Its range is either
the entire allocation simplex \(\mathcal F=\Delta(P)\) or its vertices
\(\mathcal P=\{\delta_p:p\in P\}\). Evaluate \(C(g,Y)\) by the same
ledger formula. Given a column law \(\mu\) and a realized entry, draw
an independent second completion \(\omega'_t\) from the conditional
law of the **whole visible path** given that entry. Set
\[
 A_\mu(g)=\sum_t\mathbb E_\mu
       \|g_t(\omega)-g_t(\omega'_t)\|_1,\qquad
 L_\mu(g)=\mathbb E_\mu C(g,Y)+4 A_\mu(g).                              \tag{44}
\]
The norm here is over the price coordinates. In the vertex case the
summand is twice the chance that the two continuations choose different
prices for the current letter. It need not be the entropy of a policy
or the number of prices it uses.

**Theorem 8 (two continuations).** The very same values in (43) satisfy
\[
 \begin{split}
 P_0^*=M_0^*
   &=\inf_{g:\mathcal F}\sup_\mu L_\mu(g)
    =\sup_\mu\inf_{g:\mathcal F} L_\mu(g),\\
 M_c^*&=\sup_\mu\inf_{g:\mathcal P} L_\mu(g),\\
 P_c^*&=\inf_{g:\mathcal P}\sup_\mu L_\mu(g).                            \tag{45}
 \end{split}
\]
The notation \(g:\mathcal P\) here means a table taking values in
\(\mathcal P\). The vertex equalities use a finite request alphabet and
hold without taking the grid limit.

**Proof.** First identify the point-only pure and mixed row values on
the finite request alphabet. The mixed one is the worst over \(\mu\)
of its best point row. For each such \(\mu\), (30) converts any
allocation row to a mixture of point rows for that prior by taking a
fresh tape and ignoring previous sampled prices. Thus its best point
value equals its best charged allocation value. This identifies the
mixed optimum with \(M_c^*\).

For the pure point value, allow a controller of the requests to
observe the past prices as well. It moves first, followed by the point
forecaster, then a label of the displayed law. This finite
perfect-information game with chance moves has a deterministic optimal
forecaster by backward induction, and randomization cannot improve its
value. For any such deterministic row, the request controller can
compute past prices from past disclosures and labels. Its worst
response is therefore a column. Conversely a deterministic policy using
its own past actions is a row after recursively reconstructing them.
Hence the pure point value is the perfect-information value. Applying
(30) against that controller and the visible-history disintegration in
§8.3 gives the upper bound \(P_c^*\) for this value. The opposite
inequality uses \(J=0\) on point rows.

A causal row of either range makes \(A_\mu=0\) for all \(\mu\). This
gives one side in every assertion of (45). For the other side fix any
assignment \(g\). Given \(\mu\), the causal allocation
\(b_t=\mathbb E_\mu[g_t\mid x_{\le t},Y_{<t}]\) satisfies
\[
               \mathbb E_\mu\sum_t\|b_t-g_t\|_1\le A_\mu(g)             \tag{46}
\]
by conditional Jensen with the second continuation. Changing allocations
from \(g\) to \(b\) changes the score by at most
\(2\sum_t\|b_t-g_t\|_1\), by summing the norms of the update
differences. For a vertex assignment take instead the vertex of a
largest component of \(b_t\). Its distance to \(g_t\) is at most
\(2\|b_t-g_t\|_1\): on a mismatch the component indexed by \(g_t\)
is at most \(1/2\). This proves the reverse comparison for a fixed
\(\mu\).

When the assignment must work for all laws, minimize over causal
allocations \(b\) the worst expectation of
\(C(g,Y)+4\sum_t\|b_t-g_t\|_1\).
This is convex in \(b\) and linear in the column law. Minimax and (46)
give a single \(b\) with this worst expectation at most
\(\sup_\mu L_\mu(g)\). In the vertex case take the same largest-component
rule. The pathwise distance estimate proves the desired pure upper
bound. This argument never interchanges the extrema in the vertex
problem itself. \(\square\)

For instance a sufficient and necessary test for a pure upper bound
\(U\) on this finite point game is the existence of a single, possibly
hindsight-dependent assignment with \(L_\mu(g)\le U\) for every
column law. The mixed upper bound at that level only requires such an
assignment separately for each law. Formula (45) gives an exact
quantifier distinction, including when many forecast labels are
available. Establishing a polylogarithmic interchange of these two
quantifiers for simplex calibration would answer the point-game
question.


## 12. One exponent on a ternary slice

The slice of §2 with two free classes has a complete exponent
comparison. Here the three-class conditional probabilities have the
form
\[
                  (x/2,(1-x)/2,1/2),\qquad 0\le x\le1.                 \tag{47}
\]
The conditional parameter \(x\) can vary on every round. In adaptive
play it may depend on all earlier forecast samples. The physical
forecaster still has the entire triangle of prices available.

### 12.1. A distinct-letter test

On a finite probability tree emit ordered ranks in \([n]\), with **no
rank used twice on a path**. The current entry includes its rank and all
prior signals. Further signals are permitted. Require at every reached
entry, separately for each direction, conditional probability at least
\(\eta\) that the entire remaining word is strictly on that side. The
empty suffix succeeds both ways. For real \(s\ge1\), put
\[
 M(s)=\sup\{\mathbb E J:\ n\ge1,\ 0<\eta\le1,\ n/\eta\le s,\
                   J\text{ is the length of such a word}\}.
\]
The alphabet and the law are optimized jointly. In particular
\(1\le M(s)\le s\), and \(M\) is nondecreasing.

**Theorem 9.** The number
\[
 \rho=\lim_{s\to\infty}\frac{\log M(s)}{\log s}
     =\sup_{s>1}\frac{\log M(s)}{\log s}
\]
exists. It lies in \([1/2,1]\). For \(T\ge2\) let
\[
 J_T=\max\{j\in\mathbb Z_{\ge0}:M(2^{j+1})\le T\,2^{-2j}\},\quad
 R=2^{-J_T},\quad L_0=3+\lceil\log_2 T\rceil.
\]
Then
\[
 \frac{RT}{1024}\le H_2^F(T)\le H_2^O(T)\le H_2^V(T)
                \le 141 L_0^2 RT.                                       \tag{48}
\]
In consequence the four games on (47) satisfy
\[
 S_2^F\le S_2^B=S_2^O\le S_2^V
 \le 141\cdot1024\, b_3 c_2 L_0^3 S_2^F,                               \tag{49}
\]
where \(c_2\) is from Theorem 1. All three word values and all four
slice values have a limit of their logarithmic ratios to the horizon
with common exponent
\[
                           g_{\rm slice}=\frac{1+\rho}{2+\rho}.          \tag{50}
\]
Thus for the unrestricted ternary game,
\(F_3(T)\gtrsim T^{3/5}/L_0\), and the same lower bound holds for the
other three values. No assertion of (49) for unrestricted conditional
means follows from this comparison.

### 12.2. Products and a simple certificate

Use independent substitution at each hit of an outer word, with a
fresh invocation of an inner word. Emit pairs in lexicographic order
of their ranks. Even an empty invocation advances the outer process.
Expose the latent earlier entries and the two current entries but no
future choices. Distinctness holds within each invocation and across
outer ranks. The directional success of the remaining inner suffix and
the success of the remaining outer suffix suffice. By independence their
conditional probabilities multiply. Expected lengths also multiply by
conditioning on each outer entry. This proves
\(M(st)\ge M(s)M(t)\) by approximation. For fixed \(s>1\), use powers
\(s^n\le t<s^{n+1}\) and monotonicity, then take a supremum over \(s\).
This proves the limit formula, including for nonintegral arguments.

For integer \(n\) start at rank one and advance by one, stopping after
each emission with conditional probability \(1/n\), and always at the
last rank. Each direction has probability at least \(1/n\), one by
monotonicity and the other by immediate termination. The expected
length is \(n(1-(1-1/n)^n)\ge n/2\). Thus \(M(s)\ge\sqrt{s}/4\)
by taking \(n=\lfloor\sqrt{s}\rfloor\), which proves \(\rho\ge1/2\).

### 12.3. Upper bound by charging every opening

Identify \(P_2\) with \([0,1]\). The vector drift norm of an account is
twice the absolute scalar drift. Use dyadic cells of widths \(h\) from
one down to \(2^{-\lceil\log_2T\rceil-2}\), half open except at one.
There are \(L_0\) widths. An abstract request is a finest-cell index.
An option is a containing cell \(I=[l,l+h)\) at any width with one of
two signs. For a positive option call a placement surviving when every
later request at that width has index at least the current index minus
one. For a negative option it must be at most the current index plus
one. Put \(A=2/R\). Charge a fractional request policy
\[
 J_{\rm req}
   =\sum_{\rm surviving} h\lambda
        +A\sum_{I,\sigma}\max_{\rm occurrences}\lambda_{I,\sigma}.    \tag{51}
\]
Each request allocates total mass one among its options, and an empty
maximum is zero. The opening cost is paid regardless of survival.

We first prove for any \(T^{-1/2}\le R\le1\) a worst-word bound
\[
                 J_{\rm req}\le RT+A+16 A L_0 M(2/R).                  \tag{52}
\]
Adjoin to a word of at most \(T\) requests at most one hidden ticket
per signed label, at an occurrence of that label. Maximizing the sum of
the ticketed masses recovers the maxima in (51). This is a finite
bilinear game. For each law on decorated words, given the visible
request prefix, the cheapest expected unit price is
\[
 r=\min_{I,\sigma}
  \{h\Pr(\text{survival}\mid{\rm prefix})
          +A\Pr(\text{ticket now}\mid{\rm prefix})\}.
\]
Every option can be chosen without changing this word law. The sum of
the expected minima is the best response value. Averaging a minimax
mixture of response tables at each prefix gives a deterministic
fractional table for (51) because the ticketed payoff is linear.

Set \(u=\min(1,r)\). The total expected excess over one is at most
\(A\) by a fixed coarsest signed ticket. Entries with \(u<R\) cost
at most \(RT\) after truncation. At the others select the finest
width \(h\) where both survival probabilities are at least \(u/(2h)\).
The coarsest qualifies, and the finest width is at most \(R/4\), so
cannot qualify. At \(h/2\) a predictably chosen failing sign must
have ticket probability at least \(u/(2A)\). All these choices refer
only to the conditional law at the observed prefix.

Fix \(h\). Over all these selected hits in the same cell at most four
of the indicated tickets can be present, two signs on each half.
Consequently the expected sum of their \(u\)'s at this width is at
most \(8A\) times the expected number of different selected cells.
Split cell indices by parity. In each parity keep the first selected
hit of each cell. These decisions are made at the hit. The retained
ranks on the alphabet \(n=1/h\) are distinct, and on a survival event
all later retained ranks are strictly on its required side, since a
distinct index of this parity differs by at least two. The entries
retain their full original visible prefixes. Thus both probabilities
are at least \(Rn/2\) at every such entry. Each parity gives expected
length at most \(M(2/R)\). Summing proves (52). There is no factor
for the number of returns to a previously selected cell.

Choose deterministically a largest fractional mass at each request,
at least \(1/(2L_0)\), and keep the fractional table unchanged internally.
Its pure charge is at most \(2L_0\) times (51), term by term for
survival and once for each maximum.

We implement the pure choices on an arbitrary sequence of actual
requests \(x_t\in[0,1]\). The two signed labels of \(I\) report \(l\)
and \(l+h\), respectively. Track separately the signed scalar balance
\(B=\sigma\sum(x-p)\) of each label, even on price collisions.
Before issuing an abstract request, if an opened label has \(B\ge1\)
and \(\sigma(x_t-p)<0\), use it by fixed priority. This update lies
in \([-1,0)\) and keeps \(B\ge0\). Otherwise issue the finest-cell
request and implement the pure placement. Such an update lies in
\([0,h]\) for the selected label. The policy sees the request before
acting, as required by (1).

The terminal \(B\) is at most one plus the sum of the widths of
surviving placements on the label. For \(B\ge1\), consider its last
crossing from below one, including the crossing placement. While it
remains at least one a later abstract request violating survival
would have been preempted by a correction. Thus each placement from
the crossing onward survives, and corrections can only decrease the
balance. This is a pathwise statement, with no stopping argument
at a last crossing. Labels never opened are never used. For \(N\)
uses of an opened label, \(\sqrt N\le RN+1/R\). Therefore the two
terms of (1), after possible merging, cost at most \(RT\) plus
twice the pure charge, since \(2+1/R\le 2A\). This proves
\[
                H_2^V\le RT+4L_0(RT+A+16 A L_0 M(2/R)).
\]
For the specified \(J_T\), the set is nonempty since \(M(2)\le2\)
and finite since \(M\ge1\). One has \(R\ge T^{-1/2}\) and
\(M(2/R)\le TR^2\). Substitution gives the upper bound in (48).

### 12.4. Lower bound by separated constant blocks

For \(T^{-1/2}\le r\le1\) put \(M=M(2/r)\), choose a word of expected
length at least \(M/2\) with \(n/\eta\le2/r\), and set
\[
                m=\lceil r^{-2}\rceil,\qquad b=\lfloor T/m\rfloor.
\]
Thus \(m\le T,\ b\ge Tr^2/4\). At every reached entry, conditional
expected remaining length is at most \(M\), since the conditional
subtree satisfies the same hypotheses. As in §6 the uncapped length
\(J\) satisfies \(\mathbb E J^2\le(1+2M)\mathbb E J\). Cauchy–Schwarz
and \(J^2/\min(J,b)\le J+J^2/b\) with zero at zero give
\[
 \mathbb E\min(J,b)\ge\frac{b\,\mathbb E J}{b+1+2M}
     \ge\frac18\min(b,M)\ge\frac1{32}\min(Tr^2,M).                       \tag{53}
\]
Keep just the first \(b\) emissions. All conditional directional
guarantees persist. No information about the completed length is used.

At rank \(i\) give \(m\) copies of \(x=1/4+i/(2n)\) as requests.
Fill unused time with copies of an independent fair choice from
\(\{0,1\}\). This is a law on fixed request words. Consider any
deterministic fractional policy. For a price \(p\) write \(B,B'\)
for its scalar drift balance before and after a block, \(e=B'-B\)
and \(d'=\operatorname{sgn}_+(x-p)\). With
\(U=(d'B')_+-(d'B)_+\) one has
\[
                  U\ge0,\qquad 2U=|B'|-|B|+|e|.
\]
Indeed \(e\) is the total mass at the price in this block times
\(x-p\). The block and thus its entire allocation schedule is
determined at the latent entry together with the past. Charge \(U\)
only on directional success for \(d'\) and when the fill agrees with
that sign. The conditional probability is at least \(\eta/2\).
For a fixed price all charged blocks have the same sign, and from
the first such charge on, every subsequent block and the fill have
nonnegative increments in that sign. Telescoping the positive parts
bounds the charged sum by the absolute terminal balance pathwise.
Summing the displayed identity over the nonfill blocks also telescopes
the absolute changes to a nonnegative value. It follows that the
expected sum of absolute terminal scalar drifts is at least
\[
               (\eta/4)\mathbb E
                    \sum_{\text{nonfill }t,p} z_t(p)|x_t-p|.           \tag{54}
\]

Call a price near when \(|x_t-p|<1/(4n)\). Each price is near in
at most one block by distinctness and separation. Its Euclidean
mass term in (1) therefore pays at least its total near mass divided
by \(\sqrt m\), by Cauchy–Schwarz. On far mass, twice (54) pays at
least \(\eta/(8n)\ge r/16\) per unit in expectation. Since
\(1/\sqrt m\ge r/\sqrt2\), every nonfill round earns at least
\(r/16\) in expectation after summing both estimates. Together with
(53) and \(mr\ge1/r\) this gives
\[
         H_2^F(T)\ge \frac1{512r}\min\{Tr^2,M(2/r)\}.                     \tag{55}
\]
Take \(r=R/2\) if it is at least \(T^{-1/2}\). Maximality of \(J_T\)
makes the minimum equal to \(Tr^2\), yielding (48). Otherwise the
Euclidean terms alone sum to at least \(\sqrt T>RT/2\), since the
allocation vectors across prices sum to the vector of \(T\) ones.
This proves (48) in all cases.

### 12.5. Passing to powers

The two adjacent dyadic tests give
\[
                M(2/R)\le TR^2 <4 M(4/R).
\]
As \(T\to\infty\), \(R\to0\) since every fixed dyadic index eventually
passes. Taking logarithms and using the limit for \(M\) gives
\(\log T=(2+\rho+o(1))\log(1/R)\). This proves (50) by (48) and
Theorem 1. The latter gives (49) since \(L\le L_0\).
Finally \(TR^2\ge M(2/R)\ge\sqrt{2/R}/4\) implies
\(RT\gtrsim T^{3/5}\). Equations (48) and (2) give the stated
unrestricted lower bound. \(\square\)


## 13. Quantitative bounds for the slice and an unrestricted lower bound

**Theorem 10.** With the exponent of Theorem 9, let
\[
 a_*=\min_{0<h\le1/2} \frac{h}{\sin^2(\pi h)} .
\]
Then
\[
 \frac1{1+a_*}\le\rho\le\frac45,\qquad
 \frac{6289}{10000}
 <
 \frac{14-3\sqrt2}{24-6\sqrt2}
 \le \frac{2+a_*}{3+2a_*}\le g_{\rm slice}\le\frac9{14}.                 \tag{56}
\]
In particular
\[
 \liminf_{T\to\infty}\frac{\log F_3(T)}{\log T}
 \ \ge\ \frac{2+a_*}{3+2a_*}.                                           \tag{57}
\]
The same lower bound applies to every game in every dimension \(k\ge3\).
Indeed one can restrict outcomes to the first three classes and merge
all other coordinates of each forecast into the third class. The
linear map is contractive in \(\ell_1\), and merging coincident labels
only helps. An adaptive opponent on three classes can be run on the
projected past prices. No projection of the current price is disclosed
early. The bound \(9/14\) in (56) applies to the slice, not to the
unrestricted ternary adversary.

We give both arguments in full. The upper argument uses an excursion
potential on ranks. The lower argument uses a different field, a
positively correlated Gaussian walk. Its conditioning estimate is a
reverse inequality for two separated sets of Gaussian increments.

### 13.1. An upper bound for the unpowered product of strict probabilities

On a word of distinct ranks in \([n]\), let \(p^+,p^-\) be the two
strict conditional probabilities. We show
\[
                 \mathbb E\sum p^+p^-\le C\sqrt n .                     \tag{58}
\]
The auxiliary walk in this proof is independent of the word. For
\(n\ge3\), take \(n-1\) independent variables of density
\(\exp(-|x|)/2\). Denote them by \(X_j\), put
\(S_i=\sum_{j<i}X_j\), and give column \(i\) height \(w+S_i\).
Integrate over a common vertical shift \(w\) with Lebesgue measure,
and take expectation over the walk. Call this operation integration
below. At any interior column the integrated indicator of starting a
run of strictly positive heights is \(\mathbb E(X_j)_+=1/2\). The same
holds for ending a run. A run is complete when it has a nonpositive
neighbor at both ends.

Interior columns may have blocking thresholds \(s\ge0\), initially
infinite. A positive column blocks its run when its height reaches its
finite threshold. Define
\[
 \Phi=(n-2)/2-\int\#\{\text{complete runs without a block}\}.
\]
The integral is finite since every complete run has an interior
start. Initially the difference counts interior starts whose run
reaches the right edge, at most one per shift, possible only over
shifts of length at most \(\max S-\min S\). Thus \(\Phi_0\le C\sqrt n\).
For this last estimate the event of a first crossing of absolute
level \(r\) has probability at most \(2n/r^2\), by conditional Jensen
for the square of the terminal sum and its variance \(2(n-1)\).
Integrating the minimum of one and this bound suffices.

Sign each block, keeping all pluses to the left of all minuses. A plus
receives the integrated indicator that it is the first block in its
run and the run has a left nonpositive neighbor. A minus receives the
analogous payment as the last block with a right nonpositive neighbor.
Total payments are at most \(\Phi\). Indeed cut between the two groups,
count interior starts on the left and interior ends on the right.
The cut is fixed for the given threshold configuration. These resources
integrate to \((n-2)/2\). Each paid indicator uses a distinct resource,
and each complete unblocked run uses at least one unused resource.

At a free interior column \(i\) change variables from \(w\) to its
height \(y>0\). Let \(f(y),g(y)\) be the probabilities of reaching a
nonpositive height to the left and right respectively before a block
or the end of the alphabet. At this height the two events are independent
because they use disjoint increments. Put
\[
 A(s)=\int_s^\infty f(y)\,dy,\quad B(s)=\int_s^\infty g(y)\,dy,\quad
 D(s)=\int_s^\infty f(y)g(y)\,dy .
\]
These tails are continuous, finite by the expected range, and tend to
zero. At zero both \(A,B\) are at least \(1/2\) by the immediate
neighbors. Insertion of a threshold \(s\) gives a prospective payment
\(A(s)\) or \(B(s)\) and increases \(\Phi\) by exactly \(D(s)\).
Deletion never increases \(\Phi\). All integrations follow from
translation in \(w\) and nonnegative integrands.

Increasing \(y\) by \(b\in[0,1]\) and increasing \(X_{i-1}\) by the
same amount preserves every height on the left. The density ratio is
bounded by \(e\), so \(f(y)\le e f(y+b)\). Integration in \(b\)
gives \(f(y)\le e A(s)\) for \(y\ge s\). Consequently
\[
                            D(s)\le e A(s)B(s).                         \tag{59}
\]
The bounded translation ratio is why Laplace increments suffice even
at the product power one.

At a word arrival erase every plus not strictly below its rank and
every minus not strictly above. Write \(d_0\) for the conditional
chance of termination now, \(u=p^+-d_0,\ v=p^--d_0\).
If \(uv>0\), this rank is interior and free. Choose the threshold
by \(A(s)B(s)=\lambda^2uv\) with \(\lambda=1/4\), possible by continuity.
Give the threshold the sign of the next move, discarding it upon
termination. This is bookkeeping in the proof. The threshold is
chosen using the entry alone, and the sign is known at the next entry.
When \(uv=0\) skip insertion. The signs stay ordered.

On a nonempty strict positive success, the newly inserted plus survives
to the end. Every earlier block to its left was plus and remains
unchanged, and no later block is inserted there. Thus its final payment
is \(A(s)\). The reverse argument gives \(B(s)\) for a negative success.
The expected total final payment is therefore at least the expected
sum of \(uA+vB\ge2\lambda uv\). By (59) it is at most
\(\Phi_0+e\lambda^2\mathbb E\sum uv\).
Here \(2\lambda-e\lambda^2>0\). Finally \(p^+p^-\le uv+2d_0\)
and \(\mathbb E\sum d_0\le1\). This proves (58), with \(n\le2\)
immediate by distinctness.

For each word defining \(M(s)\), (58) gives
\[
 \mathbb E J\le \min\{n,C\sqrt n/\eta^2\}
          \le\min\{n,Cs^2 n^{-3/2}\}\le C' s^{4/5}.
\]
Split at \(n=s^{4/5}\). The upper assertion in (56) follows.

### 13.2. A Gaussian walk with controlled dependence across a cut

Fix \(0<h<1/2\), put \(H=1-h\) and \(\nu=H-1/2\in(0,1/2)\).
On any required finite set of consecutive indices take centered real
Gaussian increments \(X_j\) with covariance form
\[
 G(a,b)=\int_{-\pi}^{\pi}\overline{\widehat a(\theta)}
       \widehat b(\theta)|1-e^{i\theta}|^{-2\nu}\frac{d\theta}{2\pi},
 \qquad \widehat a(\theta)=\sum_j a_j e^{ij\theta}.                      \tag{60}
\]
Symmetry makes the form real and the density is integrable. Orthogonality
of the exponentials gives \(G\ge 2^{-2\nu}I\). The distribution is
stationary and invariant under reversal on finite intervals, since
the covariances depend only on the absolute index difference. With
\(S_t=\sum_{j=1}^t X_j,\ S_0=0\),
\[
                       c t^{2H}\le\mathbb E S_t^2\le C t^{2H}.           \tag{61}
\]
The upper bound follows by integrating
\(C\min(t^2,\theta^{-2})\theta^{-2\nu}\) on \((0,\pi)\), split at
\(1/t\). On \(|\theta|\le1/t\) the geometric sum has magnitude at
least \(t\cos(1)\), proving the lower bound. Constants in this Gaussian
argument may depend on \(h\) and on fixed exponent slack.

For coefficients supported strictly on opposite sides of a cut, with
\(a\) on the left,
\[
       |G(a,b)|\le \sigma \sqrt{G(a,a)G(b,b)},\qquad
       \sigma=\sin(\pi\nu)=\cos(\pi h).                                  \tag{62}
\]
Indeed \(\overline{\widehat a}\widehat b\) has only strictly positive
frequencies. Its integral against \((1-e^{i\theta})^{-2\nu}\) is zero.
First replace \(e^{i\theta}\) by \(r e^{i\theta}\), \(r<1\), and use
the absolutely convergent power series. Then take \(r\uparrow1\) by
domination by \(C|\theta|^{-2\nu}\), using
\(|1-r e^{i\theta}|^2=(1-r)^2+r|1-e^{i\theta}|^2\).
The phase \(z\) of this complex power satisfies
\(|\arg z|\le\pi\nu\), whence
\(|1-z\cos(\pi\nu)|\le\sin(\pi\nu)\).
Subtract the vanishing integral times \(\cos(\pi\nu)\) and use weighted
Cauchy–Schwarz. In particular the cross-covariance of the two whitened
Gaussian vectors has operator norm at most \(\sigma\), independently
of both lengths.

### 13.3. Reverse conditional estimate

For events \(A\) of the left increments and \(E\) of the right
increments, and \(0<r,s<1\) with
\((1-r)(1-s)\ge\sigma^2\), one has
\[
                   \Pr(A\cap E)\ge \Pr(A)^{1/r}\Pr(E)^{1/s}.            \tag{63}
\]
Here is a proof. Whiten the two vectors to \(U,V\) with cross matrix
\(R\). For a standard Gaussian \(Z\) in the appropriate dimension let
\(P_a f(x)=\mathbb E f(x+\sqrt a Z)\). Start with smooth bounded
positive functions \(f,g\) bounded away from zero with bounded first
and second derivatives. Put
\[
 u(t,x)=(P_{1-t}f^r(x))^{1/r},\qquad
 v(t,y)=(P_{1-t}g^s(y))^{1/s}.
\]
Gaussian integration by parts gives
\((\partial_t+\Delta/2)u=(1-r)\|\nabla u\|^2/(2u)\), and likewise
for \(v\). Differentiate \(\mathbb E[u(t,\sqrt t U)v(t,\sqrt t V)]\).
The spatial derivatives of \(\sqrt t(U,V)\) give half the covariance
contracted with the Hessian, by writing the vector as a linear map
of a standard Gaussian and integrating against its density. Thus the
derivative is the expectation of
\[
 \frac{1-r}{2}\frac vu\|\nabla u\|^2+
 \frac{1-s}{2}\frac uv\|\nabla v\|^2+
 (\nabla u)^\top R\,\nabla v\ge0.
\]
Bounded derivatives and finite Gaussian moments justify differentiation
on compact subintervals of \((0,1)\) and the Gaussian density removes
boundary terms. Integration to the endpoints gives (63) for functions
in the corresponding form. Approximate an indicator in Gaussian
\(L^1\) by smooth functions in \([0,1]\) plus a positive constant
tending to zero. For example, first restrict to a large ball, then
approximate there by convolution with a smooth compactly supported
approximate identity in Lebesgue \(L^1\); the Gaussian density is
bounded. Marginal \(L^1\) convergence of bounded functions suffices for
the joint products, and \(|a^r-b^r|\le |a-b|^r\) for nonnegative
arguments suffices for the powers. This proves (63) for all Borel events.

Fix \(s<1-\sigma^2=\sin^2(\pi h)\) positive, and choose \(r>0\)
satisfying the preceding constraint. For any \(E\) of positive probability,
outside a set of pasts of probability at most \(1/16\) one has
\[
                 \Pr(E\mid\text{past})\ge 16^{-1/r}\Pr(E)^{1/s}.        \tag{64}
\]
Indeed take \(A\) to be the set where (64) fails. If its probability
were at least \(1/16\), integrating the failure over \(A\) would
contradict (63). With no past the inequality is immediate. The estimate
is for the full observed Gaussian past, not just the location of the
walk.

### 13.4. A one-sided persistence lower bound

For integer \(L\ge2\) let \(p_L(b)=\Pr(S_j>b,\ 1\le j\le L)\).
We prove
\[
                          p_L(1)\ge L^{-h-o(1)}.                        \tag{65}
\]
First \(\mathbb E\max_{j\le L}|S_j|\le C L^H\).
For a proof, extend to the next power of two \(N\). At level \(a\)
there are \(2^a\) aligned dyadic increments of length \(N2^{-a}\).
Their maximum absolute value has expectation at most
\(C(N2^{-a})^H\sqrt{1+a}\) by (61) and the Gaussian exponential
moment: for variances at most \(v\) the expected maximum over both
signs of \(m\) variables is at most
\(\log(2m)/b+bv/2\) for any \(b>0\). Each prefix is the union of
at most one aligned interval per level. Sum over levels, using
\(N<2L\). Also \(\mathbb E\max_{0\le j\le L}S_j\ge\mathbb E(S_L)_+
\ge c L^H\) by (61).

Take a fixed sufficiently large integer \(B\). The expected increase
of the running maximum from \(L\) to \(BL\) is at least \(c' L^H\).
At time \(t\) its increase is at most \(|X_t|\) times the indicator
of a strict record. The record probability is \(p_t(0)\) by reversal
of the increments. For \(L<t\le BL\) this is at most \(p_L(0)\).
By the one-dimensional Gaussian density,
\(\mathbb E[|X_t|1_{\{|X_t|>C_1\sqrt{\log L}\}}]\le L^{-2}\)
for a sufficiently large constant \(C_1\) and large \(L\). Summing gives
\(p_L(0)\ge c L^{-h}/\sqrt{\log L}\).

Increase the first increment by one. Every positive partial sum then
exceeds one. For covariance matrix \(G\) the translated density relative
to the original has \(L^b\) norm
\(\exp((b-1)(G^{-1})_{11}/2)\) for \(b>1\), by completing the square
in the Gaussian density. The diagonal is bounded by \(2^{2\nu}\) by
(60). Hölder gives
\(p_L(0)\le \exp(C b)p_L(1)^{1-1/b}\). Taking
\(b=\sqrt{\log L}\) for large \(L\) proves (65).

### 13.5. Emitting distinct symbols without disclosing future persistence

Use times \(t=0,\ldots,L-1\). Compute with the past through \(t\)
the two conditional probabilities that **all** remaining partial
sums up to \(L\) differ from \(S_t\) by more than one in the specified
direction. By stationarity, reflection and (64), both probabilities
are at least
\(\eta=16^{-1/r}p_L(1)^{1/s}\)
except on a set of pasts of probability at most \(1/8\), at each
fixed \(t\). Also \(|S_t|\le C_2 L^H\) except with probability \(1/8\)
by (61). Let \(V_t\) count earlier times with the same integer part
\(\lfloor S_t\rfloor\). Then
\[
 \mathbb E V_t\le\sum_{j=1}^t\Pr(|S_t-S_{t-j}|<1)
             \le C\sum_{j=1}^t j^{-H}\le C' L^{1-H}.
\]
The density bound uses (61) for an increment of length \(j\).
Choose \(C_3\) so that \(V_t\le C_3 L^{1-H}\) except with probability
\(1/8\).

Emit if all three tests pass, using the lexicographically ordered pair
\((\lfloor S_t\rfloor,V_t)\). In particular at least \(L/2\) emissions
are expected. The prior-visit coordinate counts even suppressed visits,
so no pair can repeat. The alphabet has size at most \(C_4 L\).
On each tested directional event all later emitted symbols are strictly
on the correct side. The construction can be made a **finite** word
law by keeping only the emitted pairs and their times as signals. For
a fixed reached emission and its time, the event specifying that entry
prefix belongs to the Gaussian past through that time. Integrating the
conditional lower bound on that event proves the same inequality for
the finite signal. Nothing about future suppressed visits is disclosed.

By (65), \(n/\eta\le L^{1+h/s+o(1)}\), so
\(\rho\ge1/(1+h/s)\). Let \(s\uparrow\sin^2(\pi h)\), then optimize
\(h\). The quotient diverges at zero and extends continuously to \(1/2\).
This gives the lower comparison of (56). Already \(h=3/8\) gives
\(h/\sin^2(\pi h)=3(2-\sqrt2)/4\). Substitution proves the stated
radical bound. Its strict rational comparison follows by
\(1414213/10^6<\sqrt2<1414214/10^6\), verified by squaring. This
completes Theorem 10. \(\square\)


## 14. Which one-dimensional sets of means have this exponent?

The result does not require a literal class of probability one half.
Let \(D\) be any fixed nondegenerate closed line segment in \(P_k\).
Denote by \(G[D]\) the value with conditional means in \(D\), using
the timing of §2 for its constrained versions. Assume at least three
coordinates are positive somewhere on \(D\). Then
\[
             G[D]\asymp_{D,k,\log} H_2^G,\qquad
             V[D]\le C_{D,k} L_0^3 F[D] .                              \tag{66}
\]
More precisely, \(G[D]\le C_{D,k}H_2^G\) and
\(H_2^G\le C_{D,k}L_0 G[D]\). Hence all four games on every such
segment have exactly the same limit (50). The segment can be oblique,
and the point policy may forecast anywhere in the full simplex.

A more general transfer explains this. Let \(D\) be a fixed convex
polytope in \(P_k\) of affine dimension \(j-1\ge1\). Let \(I\) be
the set of coordinates positive somewhere on \(D\). If \(|I|\ge j+1\),
then for all three superscripts
\[
                 G[D]\le C_D H_j^G,\qquad
                 H_j^G\le C_D L_0 G[D].                                 \tag{67}
\]
Constants here may depend on \(k\). For the segment case take \(j=2\).
Convexity ensures the restricted known-law minimax reductions in §1.
On strings, constraints on conditional means are linear inequalities
on child probabilities after multiplication by the probability of the
prefix. The polytopes of kernels and laws are compact.

**Upper bound.** In the affine hull enclose \(D\) in a nondegenerate
simplex, an affine image \(A(P_j)\). Such a simplex is obtained in affine
coordinates by containing \(D\) in a box and then using the lower bounds
of that box and a sufficiently large upper bound on the sum. Its vertices
need not belong to the physical simplex. At a known conditional mean
use its barycentric coordinates as the request. Map each word price
by \(A\) and then project it to a closest point of \(D\) in \(\ell_1\).
Only a finite price catalogue is needed by the rounding argument in
§2. In every bucket the average of the physical means with the actual
allocation weights belongs to \(D\) when the mass is positive. Thus
projection costs at most a factor two in drift, by the same triangle
inequality as in §2. The linear part of \(A\) has bounded norm.
The centered part is bounded by (3), and merging is harmless. Apply
minimax exactly as for the first two inequalities of (2).

**Lower bound.** Choose a nondegenerate inner simplex \(B(P_j)\subset D\)
on which all coordinates from \(I\) are bounded below by a positive
constant. For example take a sufficiently small homothetic copy of
a spanning simplex about a relative interior point. Such a point is
positive on \(I\), since an active nonnegative affine coordinate cannot
vanish at a relative interior point. The restrictions to \(I\) of
vectors parallel to the affine hull span a space of dimension \(j-1\)
orthogonal to the constant vector. There is a vector \(v\) nonconstant
on \(I\), zero outside \(I\), orthogonal to this space. Normalize so
\(\|v\|_\infty=1\). Then \(v\cdot x=a\) throughout \(D\), and there is
\(\sigma_0>0\) such that
\(\operatorname{Var}_{Y\sim x}(v\cdot Y)\ge\sigma_0^2\)
throughout the inner simplex by compactness and strict positivity.

Simulate labels of mean \(B(x_t)\) after each word forecast. As in
§2, first round the original policy to a fixed grid of denominator
\(kT\). For stakes \(z_t(p)\) at a given grid price define
\[
 M_t=\sum_{s\le t} z_s(p)(v\cdot Y_s-a),\quad
 Q_t^2=\sum_{s\le t}z_s(p)^2,\quad A_t=\max_{s\le t}|M_s|.
\]
Here \(|\Delta M_t|\le2z_t(p)\) and the conditional second moment is
at least \(\sigma_0^2 z_t(p)^2\) after revealing the stake. With
\(D_t'=(Q_t^2+A_{t-1}^2)^{1/2}\), the argument of (4) yields
\[
 \begin{split}
 \mathbb E Q_T
 &\le\mathbb E A_T+\mathbb E\sum_t z_t(p)^2/D_t'\\
 &\le\mathbb E A_T+\sigma_0^{-2}
                   \mathbb E\sum_t (M_t^2-M_{t-1}^2)/D_t'
 \le(1+2\sqrt5/\sigma_0^2)\mathbb E A_T .
 \end{split}
\]
Indeed \(|M_t|\le A_{t-1}+2z_t(p)\le\sqrt5 D_t'\), so the
summation-by-parts integral is at most \(2\sqrt5 A_T\).
The drift \((a-v\cdot p)\sum_t z_t(p)\) has fixed sign, giving
\(\mathbb E|M_T|\le2\mathbb E\|L_p\|_1\) as in (6).
The maximum estimate (5) now uses \(2T\) instead of \(T\).
Summing over the polynomial grid gives
\(\mathbb E\sum_p Q_T(p)\le C_D(1+L_0(G[D]+1))\)
up to arbitrarily small slack. To absorb the additive constant, fix
one interior law in the inner simplex on every round. Conditional Jensen
on each martingale gives a total expected absolute terminal centered
contrast at least \(\mathbb E|v\cdot Y_1-a|>0\) from round one, just
as after (6). This bounds \(G[D]\) below by a positive constant,
first on any grid and then by convergence. Finally project to the inner
simplex and apply the bounded inverse of the linear part of \(B\) on
its image. The same mean-drift inequality, conditional averaging for
fractional play, and deterministic purification for adaptive requests
as in §2 complete (67). \(\square\)

A nondegenerate segment supported on only two classes is different.
Coordinate merging reduces it to a binary subinterval without changing
its values, with the reverse inclusion by forecasting on the edge.
The variance of a nonconstant transverse contrast is missing in this
case.

