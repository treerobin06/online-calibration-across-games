# A strict binary word bound from a nonlinear change of Gaussian heights

For a finite probability tree emitting letters in an ordered alphabet
of size \(n\), condition at every entry \(v\) on its full entry
history including the letter. The entry may carry extra information.
Write \(r_v\) for its reach probability and \(a_v,b_v\) for the
conditional probabilities that every subsequent letter is strictly
higher, respectively strictly lower. Both events include the empty
suffix. Define the word quantity and the binary exponent by
\[
 M_q(n)=\sup_{\text{finite trees}}\sum_v r_v(a_vb_v)^q,\quad
 s_*=\inf\{s\ge0:\ M_{1+s/2}(n)\le n^s\text{ for every }n\ge1\},
 \qquad g_*=\frac{1+s_*}{2+s_*}.
\]
Equivalently, only the implication from an all-size word bound to
the corresponding upper bound on \(g_*\) in the binary word
criterion is needed. The theorem proved here is the all-size word
bound itself.

**Main result.** Put \(s_{26}=9802023574641397/22173500000000000\).
Then
\[
 M_{1+s_{26}/2}(n)\le n^{s_{26}}\quad(n\ge1),\qquad
 g_*\le\frac{31975523574641397}{54149023574641397}
 \le .590509698306284843278298 < .5905097 < g_G.
\]
Here \(g_G=(1+s_G)/(2+s_G)\) with
\(\cos(\pi s_G)=s_G/(2+s_G)\).
The root is unique in \((0,1/2)\) by monotonicity and the endpoint
signs. Its enclosure \(.44206031590141<s_G<.44206031590142\)
follows by the alternating cosine series at the endpoints with
the bounds for \(\pi\) in Section 18.1.

The process in (42) subtracts a small integral of tents with
coefficients depending on three heights each. The coefficients
are chosen so that a balanced drop on logarithmically many scales
costs extra joint entropy. For a cut, the tents lying wholly on
one side can be removed by separate changes of variables. This
leaves only order \(\log n\) total measure of intervals to analyze.
A deficit in the Gaussian entropy inequality controls displacements
outside the low-frequency band. Within that band the extra cost is
certified by a two-variable inequality, (68). A window in the entry
probabilities converts this gain on rare events into a word bound.

**Reading guide.** For the explicit bound use the run definitions
of Section 1, the tree argument and Gaussian comparison in Section 7,
the kernel in Section 12.2, the elementary entropy and concentration
facts in Section 12.5, the integration argument in Section 12.6 and
Sections 13–21. Sections 18–21 are part of the arithmetic proof.
Section 12 also gives an independent qualitative improvement with a
different rule for eligibility. The other results are independent of
the proof of the explicit bound. Sections 1–6 treat arbitrary Gaussian
arrays tested only on integrated hard crossings. Sections 8 and 11
treat adaptive thresholds and common random scales. Sections 9–10
give finite Bellman bounds.

## 1. The question and the quantifiers

Take a centered Gaussian path on ordered sites \(0,\ldots,n-1\). Allow
arbitrary dependence, unequal increment variances and a singular covariance.
Subtracting the starting height makes no difference. Realize it as
\(S_i=\langle G,P_i\rangle\) for a standard Gaussian vector in a Euclidean
space. Write
\[
 d(i,j)=\|P_i-P_j\|,\qquad D=\max_{i,j}d(i,j),\qquad
 \sigma=\min_{j<n-1} d(j,j+1).
\]
Assume \(\sigma>0\). At a free interior site \(i\) and starting height
\(y>0\), the height at \(j\) is \(y+S_j-S_i\). On each arm walk outward
until reaching a nonpositive height, leaving the array, or encountering
a positive height at or above a fixed barrier \(t_j\in[0,\infty]\).
Only the first outcome is success. In particular, a nonpositive height
at a barrier succeeds. Endpoints have no barrier. Put
\[
 f(y)=\Pr(E_L(y)),\quad h(y)=\Pr(E_R(y)),\quad
 j(y)=\Pr(E_L(y)\cap E_R(y)),\qquad
 (A,B,J)(t)=\int_t^\infty(f,h,j)(y)\,dy.
\]
All these integrals are finite by a union bound on finitely many
Gaussian drops. Consider the condition
\[
                  J(t)\le C_n (A(t) B(t))^p.                    \tag{I}
\]
It must hold at every free site, for every deterministic array of
the old barriers, and for every \(t\ge0\). The finite constant may even
depend arbitrarily on the path law and the size. We only need both
marginal integrals tending to zero in the tests. We never test arbitrary
events of the Gaussian halves.

**Theorem 1.** Let \(4231/5000\le p\le1\) and put
\[
       \rho=1/p-1,\qquad H(p)=\arccos(\rho)/\pi.
\]
For every \(0<h_0<H(p)\) there is an \(n_0(p,h_0)\) such that every
array of size \(n\ge n_0\) satisfying (I) has
\[
                           D/\sigma> n^{h_0}.                  \tag{1}
\]
In particular the lower exponent is sharp at the binary Gaussian
benchmark, even for this restricted comparison. No common infinite
process, regular variation or stationarity of the finite arrays is
assumed. The argument gives an asymptotic exponent. It gives no
effective estimate on \(n_0\).

For the usual linear excursion account, the left or right resource of
edge \(k\) is \(c_k=d(k,k+1)/\sqrt{2\pi}\), the expected positive
increment. If the budget is \(\sum c_k-\min c_k\) less the mass of
unblocked completed positive runs, its initial value is
\[
             P_0=\mathbb E\max_i S_i-\min c_k.
\]
Indeed with no barriers, starts after the first site minus completed
runs count the runs starting after the first site and reaching the
last site. The length in the vertical shift for this event is
\(S_{n-1}-\min S_i\). Take expectations and use sign symmetry. For a
pair at distance \(D\), the expected larger height is \(D/\sqrt{2\pi}\).
Consequently \(1+P_0/\lambda\ge D/\sigma\) if
\(0<\lambda\le\min c_k\). This is the normalization in the usual
threshold rule. For \(q>1\), the required limiting power in that rule is
\(p=q/(2q-1)\), giving \(H(p)=\arccos(1-1/q)/\pi\).
At \(q=1+s_G/2\), where \(\cos(\pi s_G)=s_G/(2+s_G)\), the power is
strictly above \(4231/5000\). The theorem also applies throughout a
neighborhood of this value, and to limiting powers by testing a fixed
slightly smaller power on tails with \(AB<1\).

## 2. A geometric test using two bounded arms

Work first in one finite array. For indices \(l<i<r\), write
\[
 M_L=\max_{l\le j<i}d(i,j),\qquad M_R=\max_{i<j\le r}d(i,j).
\]
Put a zero barrier at \(l,r\) when interior, with no other old
barriers. Success on an arm is exactly that one of the drops there
reaches \(y\). If a vector \(w\) satisfies
\[
 \langle P_i-P_l,w\rangle\ge1,\qquad
 \langle P_i-P_r,w\rangle\ge1,
\]
then
\[
                    p(M_L^{-2}+M_R^{-2})\le\|w\|^2.            \tag{2}
\]
In fact the two upper bounds on the marginal integrals have logarithms
at most \(-t^2/(2M_L^2)+o(t^2)\) and \(-t^2/(2M_R^2)+o(t^2)\)
by integrating the union bound using \((t+z)^2\ge t^2+z^2\).
For any fixed \(\eta>0\), the unit ball centered at
\(t(1+\eta)w\) gives both exits throughout \([t,t+1]\) for large \(t\).
Its log probability is at least
\(-t^2(1+\eta)^2\|w\|^2/2+o(t^2)\) by the Gaussian density in the
finite ambient space. Apply (I), then send \(t\to\infty\) and
\(\eta\downarrow0\). No inverse covariance is used.

We will use this elementary calculation. For two unit directions of
inner product \(c\ge0\) and targets \(1/L,1\), \(0<L\le1\), the minimum
squared norm achieving the two lower bounds is
\[
 B(L,c)=
 \begin{cases}
 (L^{-2}+1-2c/L)/(1-c^2),&c<L,\\
 L^{-2},&c\ge L .
 \end{cases}                                                   \tag{3}
\]
In the first case the solution with both equalities is a nonnegative
linear combination of the directions, so any feasible increment has
nonnegative inner product with the solution. In the second case use
the first direction divided by \(L\). This is nonincreasing in \(c\), since
in the first case the derivative has the sign of
\(-(L-c)(1/L-c)\).

Normalize the diameter of any nontrivial consecutive segment to 1
and write its indices as \([s,t]\). The scaling in (2) cancels.
For a diametral pair \(a<b\), every point before \(a\) in the segment
is within
\[
                           r_0=516/1000
\]
of \(P_a\), strictly. Otherwise take an earlier farthest point \(l\)
at distance \(L\ge r_0\). In (2) at \(a\) use \(l,b\) as the two ends.
The two unit directions have inner product at least \(L/2\), since
\(d(l,b)\le1\). Thus
\[
 p\le \frac{B(L,L/2)}{L^{-2}+1}
   =\frac1{(1+L^2)(1-L^2/4)}
   \le\frac1{(1+r_0^2)(1-r_0^2/4)}<4231/5000.                 \tag{4}
\]
The denominator increases on \([0,1]\). Reflection gives the analogous
strict bound after \(b\).

Two consequences will let us use the geometry at an arbitrary scale.

**Bounded turning.** Every subsegment has diameter at most 1000
times the distance between its ends. Otherwise, in the normalization
above, \(d(s,t)\le1/1000\). By the triangle inequality, after reflection
if necessary, \(x=d(s,a)\ge999/2000\), and \(d(s,b)\le517/1000\)
by (4) on the right (also valid when \(b=t\)). Thus \(s<a\),
\(x<r_0\) and
\(x^2+d(s,b)^2<1\). The vector \((P_a-P_s)/x^2\) meets both targets
in (2) at \(a\) with ends \(s,b\), by the cosine law. This forces
\[
              p\le (999/2000)^{-2}/(r_0^{-2}+1)<4231/5000,
\]
which is impossible.

**Packing.** For every fixed \(K<\infty\), a segment of diameter at
most \(K\) contains at most \(N_K<\infty\) sites in any ordered
subsequence with consecutive distances at least one, uniformly in
the dimension and array. To prove this, first normalize the diameter
to 1. For any pair \(a<b\) at distance \(b_0\ge999/1000\), every
point preceding \(a\) is within \(r_1=54/100\) of \(P_a\).
Otherwise let \(L\ge r_1\) be the largest such distance, attained at
\(l\). The cosine in (2) is at least
\[
 \frac{L^2+b_0^2-1}{2L b_0}\ge(495/1000)L .
\]
The right arm radius is at most one. Scale the vector for the two
unit direction targets \(1/L,1\) by \(1000/999\). From (2) and (3),
\[
 p\le (1000/999)^2
       \frac{1+L^2-2(495/1000)L^2}
            {(1+L^2)(1-(495/1000)^2 L^2)}
 \le \frac{(1000/999)^2 (101/100)}
            {(1+r_1^2)(1-r_1^2/4)} <4231/5000.                \tag{5}
\]

There cannot be three pairs \(a_1<b_1<a_2<b_2<a_3<b_3\) each at
distance at least \(999/1000\). Indeed both \(P_{a_2},P_{a_3}\)
are within \(r_1\) of both ends of the first pair, so by the
parallelogram identity each is within
\(\sqrt{r_1^2-(999/2000)^2}\) of its midpoint. But then
\[
 d(a_2,b_2)\le d(a_2,a_3)+d(a_3,b_2)
 \le 2\sqrt{r_1^2-(999/2000)^2}+r_1<999/1000 .
\]
Partition greedily into maximal consecutive pieces of diameter
strictly below \(999/1000\) of the parent diameter. The union of
each two consecutive pieces contains a pair at least that far apart.
Hence there are at most five pieces, by using pieces 1–2, 3–4,
5–6 if six existed. Iterate a fixed number of times until each
diameter is below one in the original units. Singletons need no
subdivision. Each remaining piece contains at most one member of
the ordered subsequence. This proves the assertion.

## 3. Selecting a scale without a regularity assumption

Suppose (1) fails along arrays of unbounded sizes. Normalize
\(\sigma=1\) and choose
\[
                       h_0<h<h'<H(p)\le1/2 .
\]
For \(s>0\) start at the first site and repeatedly select the first
subsequent site at distance at least \(s\) from the latest selected
site, stopping when there is none. Let \(N(s)\) count the moves.
Choose \(s\) with \(s^{1/h} N(s)\) at least half its supremum over
positive scales. The supremum is positive and finite. Write \(m=N(s)\).
Since \(N(1)=n-1\) and \(s\le D\le n^{h_0}\),
\[
 m\ge(n-1)n^{-h_0/h}/2\longrightarrow\infty,\qquad
 N(us)\le 2m u^{-1/h}\quad(u>0).                              \tag{6}
\]
Keep the selected sites \(0,\ldots,m\) in their order and divide all
distances by \(s\). We call these the sampled sites. All points between
them remain available for exits in the original tests.

Root the sampled distances at a uniform index in
\(\{0,\ldots,m-1\}\). Extend by the respective endpoints outside the
sampled range. For each integer \(k\ge1\) we have
\[
 \Pr(d(0,k)\ge y)\le\min(1,2k(2/y)^{1/h}) \quad (y>0).          \tag{7}
\]
Here and below \(d\) denotes the rescaled distance in these coordinates.
In fact any pair meeting the test must contain a new selection at
scale \(ys/2\) in its original half-open span (exclude its first
endpoint). If there were none, both ends would be strictly within
\(ys/2\) of the same preceding selection. Each new selection is counted
in at most \(k\) such spans. Now use (6). The same count works with
any fixed shift of the two indices, also with the endpoint extension.
Integrating the tail of the square gives
\(\mathbb E d(0,k)^2\le C_h k^{2h}\) since \(1/h>2\).

Pass to a subsequential law of the whole doubly infinite distance
array. Here are details of the compactness step. Compactify each
nonnegative distance by \(x\mapsto x/(1+x)\) with value 1 at infinity.
The countable product of the resulting closed intervals is compact
metrizable by a summably weighted product metric. Probability measures
there have a weakly convergent subsequence, for example by diagonalizing
integrals of a countable uniformly dense set of continuous functions and
using representation of a positive linear functional on a compact
metric space. The second moment bound passes by continuous truncation,
so no coordinate is infinite almost surely. Shifting the root by one
changes averages of any bounded function by at most twice its bound
divided by \(m\). The limit law is shift invariant. It has
\[
           d(j,j+1)\ge1,\qquad \mathbb E d(0,k)^2\le C_h k^{2h}.
                                                                  \tag{8}
\]
Almost every limit array can be approximated on every finite window
by the sampled arrays rooted arbitrarily far in index from both ends. For a point of the support (the space is second countable),
each open neighborhood has positive limiting lower probability,
and bounded margins have probability tending to zero. Use a diagonal
sequence of such approximations.

To realize a limit array in Hilbert space with \(P_0=0\), observe that
the entries \((d(0,i)^2+d(0,j)^2-d(i,j)^2)/2\) give a positive
semidefinite Gram matrix on every finite set by passage to the limit.
Take the completion of the span modulo zero length vectors.
Furthermore
\[
                     d(0,j)\longrightarrow\infty
                         \quad (|j|\to\infty) .                  \tag{9}
\]
If a finite window has \(d(0,j)\le K\), the approximating original
segment in sampled units has diameter at most \(1000(K+1)\) by
bounded turning. It contains \(|j|+1\) sampled sites at consecutive
distances at least one. Packing bounds \(|j|\) in terms of \(K\)
alone. This also explains why a limit made of bounded recurrent
configurations cannot invalidate the argument.

## 4. Remote exits in a stationary law of distance arrays

For almost every limit array, the vectors \(w\) with
\[
       \sup_{j>0}\langle-P_j,w\rangle=\infty,\qquad
       \sup_{j<0}\langle-P_j,w\rangle=\infty                     \tag{10}
\]
form a dense set. We give the needed finite-target version directly.

On the positive arm let \(K_N\) be the closed convex hull of
\(P_j/\|P_j\|\), \(j\ge N\), and \(e_N\) its point nearest zero.
Existence and uniqueness follow from the parallelogram identity
on a minimizing sequence. The projection inequality
\(\langle e_N,v-e_N\rangle\ge0\) for \(v\in K_N\) follows by taking
a short step towards \(v\). Thus \(\|e_N\|\) increases to a limit
at most one, and for \(M\ge N\)
\[
             \|e_M-e_N\|^2\le\|e_M\|^2-\|e_N\|^2 .
\]
Write \(e=\lim e_N\). This vector, considered in the space of
differences, is independent of the choice of root. Indeed shifting
the root translates all the points by a fixed vector and deletes
or adds finitely many initial indices in a tail. By (9) the normalized
directions change by uniformly vanishing errors in the tail. The
intersection of the nested closed hulls is therefore the same, and
\(e\) is its unique minimum norm point. All scalar products here are
measurable functions of the distance array. For example, approximate
\(e_N\) by the first rational finite convex combination in a fixed
enumeration whose squared norm is within \(1/k\) of the countable
infimum. The projection inequality implies norm convergence as
\(k\to\infty\). This argument requires no common ambient space for
different realizations.

If \(\|e\|>0\), then \(T_j=\langle P_j,e\rangle\to+\infty\) on
the positive arm by (9) and the projection inequality applied to a
sufficiently large \(N\). The scalar sequence has stationary increments.
Put
\[
                  b_i=(\inf_{j>i}(T_j-T_i))_+ .
\]
These are stationary nonnegative variables. If \(T_j\to+\infty\),
the last index of the minimum over \(j\ge0\) has \(b_i>0\).
On the other hand the intervals \((T_i,T_i+b_i)\) of positive length
for \(0\le i<k\) are disjoint and lie in the range of
\(T_0,\ldots,T_k\). Hence
\[
 k\mathbb E b_0\le 2\mathbb E\max_{0\le j\le k}d(0,j)
 \le 2\left(\sum_{j=1}^k\mathbb E d(0,j)^2\right)^{1/2}
 =O(k^{h+1/2})=o(k).
\]
So \(b_i=0\) at all indices almost surely, and \(e=0\). Apply the
same argument with the order reversed on the other arm.

Consequently zero belongs to the closed convex hull of either tail
of normalized directions. For any target \(Y\), any arm, any lower
cutoff on distance in index and any ball about \(w\) of radius
\(\delta>0\), choose an index sufficiently far that
\(\|P_j\|>4(|Y|+1)/\delta\) and
\(\langle P_j/\|P_j\|,w\rangle<\delta/4\). Subtracting
\((\delta/2)P_j/\|P_j\|\) from \(w\) achieves a drop strictly above
\(Y\). The set achieving this on some site is open and dense. Intersect
two such sets by taking a smaller ball inside the first. This is all
that is needed below. Intersecting countably many open dense sets by
the nested closed balls argument also gives (10).

## 5. Positive linear tests forced by actual crossings

Fix a limit array as above. For nonnegative weights summing to one
on each side, supported on the first \(m_0\) sites on that side, put
\[
 U_j=P_0-P_{-j},\quad V_j=P_0-P_j,\quad
 L=\sum\lambda_j U_j,\quad R=\sum\mu_j V_j,\qquad
 v_1=\|L\|^2,\ v_2=\|R\|^2,\ b=\langle L,R\rangle .
\]
We claim
\[
                         2 b\le \rho(v_1+v_2).                 \tag{11}
\]
It suffices to treat \(b>0\), hence both variances are positive. Put
\(W=L+R\). Give each contact (a sampled site with positive weight)
the required drop \(d_j^*=\langle U_j,W\rangle\) or its right
counterpart. The weighted sums are \(v_1+b,v_2+b\).

In approximating finite paths *every* drop up to the last contact
on either side has norm at most a fixed \(M<\infty\), including
all original sites skipped by sampling. Indeed apply bounded turning
between the two extreme sampled indices of this finite window, whose
distance converges. Take \(Y>0\) larger than all contact drops, with
\[
                 Y/M>1+\max_{a=1,2}(v_a+b)/\sqrt{v_a}.
\]
For arbitrarily small \(\delta>0\), Section 4 provides a finite
linear combination \(W'\) of the points arbitrarily close to \(W\)
having drops strictly above \(Y\) at one farther sampled site on each
arm and strictly above \(d_j^*-\delta\) at every contact. This uses
density of finite combinations and the openness of these finitely
many strict inequalities. Transport that combination to the finite
approximants using the same coefficients. The strict tests persist
because they only involve a fixed finite Gram matrix.

For each sufficiently good approximant, rescaled as in Section 3,
test (I) at \(t=T Y\), with old barriers
\(T(Y-d_j^*+\delta)\) at the contacts and no others. Rescaling the
whole path only changes the finite multiplicative constant in (I).
At \(y=TY+z\), \(z\ge0\), either a successful arm exits by the last
contact, or it satisfies every contact inequality. The first case
costs a union of tails with variances at most \(M^2\). In the second
case its weighted drop is at least
\(T(v_a+b-\delta)+z\) by positivity of the weights. If \(v_{a,n}\)
is its actual weighted variance in the approximant, the corresponding
marginal integral has log at most
\[
        -\tfrac12 T^2 (v_a+b-\delta)^2/v_{a,n}+o(T^2).
\]
The strict choice of \(Y/M\) makes the early exits harmless.
Conversely, the unit ball about \(T W'_n\) ensures both successes
throughout \([TY,TY+1]\) for large \(T\), as in (2). An earlier
nonpositive height only helps. First send \(T\to\infty\) with this
finite array fixed. Then take the approximating limit and finally
\(\delta\downarrow0\) with \(W'\to W\). We get
\[
 \|W\|^2\ge p\left(\frac{(v_1+b)^2}{v_1}
                      +\frac{(v_2+b)^2}{v_2}\right)
       \ge p\frac{\|W\|^4}{v_1+v_2}.
\]
This is (11). In particular no nonlinear event probability was
averaged over the random choice of root, and (I) was never assumed
for subsampled paths.

## 6. The spectral contradiction

Average (11) over the limiting distance arrays. The increments
\(X_i=P_{i+1}-P_i\) have mean Gram coefficients
\(c_j=\mathbb E\langle X_0,X_j\rangle\), depending only on the lag
by stationarity. This is a positive semidefinite Toeplitz form, with
\(1\le c_0<\infty\) by (8). For completeness its spectral measure
\(\nu\) can be obtained by taking a weakly convergent subsequence of
the nonnegative measures on the unit circle with densities
\[
                 N^{-1}\mathbb E\left\|\sum_{j=0}^{N-1}z^j X_j\right\|^2
\]
against normalized angle measure, using complexification. Their mass
is \(c_0\), and the \(k\)-th Fourier coefficient tends to \(c_k\)
by counting pairs. Hence squared norms and scalar products in the
averaged form are the polynomial integrals against \(\nu\).

By (8),
\[
     \int |1+z+\cdots+z^{k-1}|^2\,d\nu\le C_h k^{2h}.
\]
For \(z=e^{i\theta}\), \(|\theta|\le1/k\), the real part of that
polynomial is at least \(k\cos(1)\). Thus
\(\nu\{|\theta|\le1/k\}=O(k^{-2+2h})\), and summing over dyadic annuli
gives \(\int |1-z|^{-2+2h'}d\nu<\infty\) since \(h'>h\). In particular
there is no atom at 1.

For \(0<r<1\) take the first \(M\) coefficients of
\[
            F_r(z)=(1-rz)^{h'-1}=\sum_{j\ge1} a_j z^{j-1}.
\]
Here \(a_1=1\), \(a_{j+1}=r(1-h'/j)a_j\), so the coefficients decrease
positively. Use \(\lambda_j=\mu_j=a_j-a_{j+1}\) for \(j<M\) and
\(\lambda_M=\mu_M=a_M\). The weighted drops are
\(\sum a_j X_{-j}\) and \(-\sum a_j X_{j-1}\), respectively, truncated
at \(M\). Therefore sending \(M\to\infty\) at fixed \(r\), the averaged
(11) gives
\[
                 -\int\Re(z F_r^2)\,d\nu
                      \le\rho\int |F_r|^2\,d\nu .              \tag{12}
\]
The factor \(z\) is from the adjacent edges. The inequality
\(|1-rz|^2\ge r|1-z|^2\) and the integrability just proved permit
dominated convergence as \(r\uparrow1\). On \(0<|\theta|\le\pi\),
\[
  \frac{-\Re[z(1-z)^{2h'-2}]}{|1-z|^{2h'-2}}
       =\cos\big(h'(\pi-|\theta|)\big)\ge\cos(\pi h')>\rho .
\]
This contradicts (12), since \(\nu\) has positive mass. The proof of
Theorem 1 is complete.

## 7. Matching exponent and the role of the accounting rule

Here are the facts giving sharpness of the exponent and connecting it
to the word bound. They also fix the scope of the obstruction.

For \(0<H<1/2\), let \(\epsilon=1/2-H\), and give the increments
spectral density \(w(\theta)=|1-e^{i\theta}|^{2\epsilon}\) relative
to normalized angle. The covariance of two coefficient vectors is
the integral of the conjugated first polynomial times the second,
weighted by \(w\). This is positive definite in finite dimensions.
The geometric-sum bound \(C\min(k,|\theta|^{-1})\), integrated after
squaring, gives \(d(i,i+k)\le C_H k^H\), with constant positive edge
length. A union bound on the two signs of all heights, integrated
beyond \(C_H n^H\sqrt{\log(2n)}\), bounds the expected range by
\(O_H(n^H\sqrt{\log(2n)})\).

For comparison of any two sides at a cut, the product of the
conjugated left polynomial with the right has only strictly positive
frequencies. Its integral against \((1-z)^{2\epsilon}\) vanishes, by
first replacing \(z\) by \(rz\) in the latter weight and then taking
\(r\uparrow1\). The quotient of this weight by \(w\) is unit complex
with argument in \([-\pi\epsilon,\pi\epsilon]\). Subtract the zero
integral times \(\cos(\pi\epsilon)\) and use
\(|1-\cos(\pi\epsilon)e^{it}|\le\sin(\pi\epsilon)\) on this arc.
Cauchy–Schwarz gives cross correlation at most
\(\rho_H=\sin(\pi\epsilon)=\cos(\pi H)\) after whitening.

For clarity, this gives the following event comparison. With
\(r=1+\rho_H\), for positive smooth bounded test functions \(g,k\)
bounded away from zero with bounded derivatives, put
\(u(t,x)=(P_{1-t}g^r(x))^{1/r}\) and analogously \(v\) from \(k\).
Here \(P_s\) is convolution with a Gaussian of covariance \(sI\).
Differentiate the expectation of \(u v\) at a joint Gaussian of
covariance \(t\) times the whitened covariance. Differentiation of
the density gives one half the covariance contracted against the
Hessian by two integrations by parts. The two backward heat equations
for \(u^r,v^r\) reduce the derivative to the expectation of a quantity
bounded above by
\[
 -\tfrac{\rho_H}2((v/u)|\nabla u|^2+(u/v)|\nabla v|^2)
          +\rho_H |\nabla u||\nabla v|\le0.
\]
Compare \(t=0,1\), then heat-smooth the two event indicators and add
vanishing positive constants. Their boundaries are contained in
finitely many Gaussian-null hyperplanes. Thus
\(j(y)\le[f(y)h(y)]^{p_0}\), \(p_0=1/(1+\rho_H)\).

In either arm, changing the nearest increment by at most one in the
drop direction has squared Gaussian shift norm at most
\(K=\int w^{-1}d\theta/(2\pi)<\infty\). This follows by bounding a
Fourier coefficient using weighted Cauchy–Schwarz and duality of
finite quadratic forms. Such a shift by \(b\) compensates exactly
for raising the starting height by \(b\). Hölder on the Gaussian
likelihood ratio gives
\[
 f(y)\le e^{(1/\delta-1)K/2} f(y+b)^{1-\delta}
       \quad(0\le b\le1,\ 0<\delta<1).
\]
Indeed the likelihood ratio for shift of squared norm \(K'\) has
\(L^a\) norm \(e^{(a-1)K'/2}\). Raise to power \(1/(1-\delta)\)
and integrate in \(b\). For \(y\ge t\), \(f(y)\le C A(t)^{1-\delta}\)
and the reflected bound holds. Split
\((fh)^{p_0}=(fh)^{p_0-1/2}\sqrt{fh}\) and integrate, using
Cauchy–Schwarz on the square root. This proves (I) with uniform
constant at every power strictly between \(1/2\) and \(p_0\).
Taking \(H\downarrow H(p)\) from above proves sharpness in the sense
of infimal range exponents for \(p<1\) in Theorem 1. At the limiting
bilinear benchmark \(p=1\), the exponent \(1/2\) is also attained
as a limit of powers tending to one. No claim about endpoint
constants for Gaussian shifts is needed.

To see the role of these estimates, a word tree on \([n]\) has
conditional probabilities \(d,u,v\) of immediate termination, a
nonempty suffix strictly above the current letter and a nonempty
suffix strictly below it. Its entry contributes \(((d+u)(d+v))^q\)
times its reach probability. Write \(M_q(n)\) for the supremum of
their sum on finite trees. Put \(x=uv\). Since \(d+u+v\le1\),
\((d+u)(d+v)\le d+x\) and the entry reward is at most \(qd+x^q\).

Translate the height path vertically using Lebesgue measure. A
completed positive run is bounded by nonpositive neighbors on both
sides in the alphabet. A block at a site forbids positive heights
at or above its threshold. Inserting a block at a free site increases
the budget of Section 1 by exactly \(J(t)\), since precisely the
formerly unblocked completed runs crossing that column above the
threshold disappear. Erasing a block never increases it. Order plus
blocks to the left of minus blocks. A plus bills the integrated mass
of runs on which it is the first block and there is a nonpositive
neighbor before the run. A minus bills the corresponding last block
with a nonpositive neighbor after the run. At a cut separating the
signs, count starts after the first site on the left and ends before
the last site on the right. Each bill uses one distinct resource.
Each unblocked completed run also uses at least one, disjoint from
the bills. The integrated count of resources is \(\sum c_k-c_{\rm cut}\).
Hence the budget dominates the bills. Translation to the height at
the insertion site shows its plus and minus bills are \(A(t),B(t)\).

Follow a path of the word tree. Erase every earlier plus at or above
the new letter and every earlier minus at or below it. If \(x>0\)
the site is free and interior. Given (I) with a uniform constant
\(C\), put \(Q=p/(2p-1)\), and take
\(0<\lambda\le\min c_k\) so small that \(C\lambda^{2p-1}\le1\).
Choose the threshold by
\[
           \sqrt{A(t)B(t)}=\lambda x^{1/[2(2p-1)]}.
\]
The tails are continuous and vanish at infinity, and immediate exits
give \(A(0),B(0)\ge\min c_k\). Insert at cost at most
\(\lambda x^Q\), label plus or minus according to the next strict
move, and discard on termination or equality. Skip entries with
\(x=0\). The signs stay ordered. While a plus survives, every earlier
block on its left stays fixed and no new block can be added there, so
the bill is frozen. The analogous fact holds for minus. The conditional
expected terminal bill is \(uA+vB\ge2\lambda x^Q\). Summation gives
\(\lambda\mathbb E\sum x^Q\le P_0\). Thus \(M_q(n)\le q+P_0/\lambda\)
for \(q\ge Q\), using \(\mathbb E\sum d\le1\).

Constants and logarithmic losses disappear for an actual word
upper bound by lexicographic substitution. Replace every reached
letter in one tree by an independent fresh copy of a second tree,
advancing the first tree even on empty emissions and revealing
histories only at entry. For each combined letter, strict success
both in the remaining inner copy and in the outer suffix suffices,
and the two conditional probabilities multiply by independence.
Summing over pairs of entries gives at least the product of the two
scores. Iterating a fixed tree \(k\) times on \(n^k\) letters and
taking \(k\)-th roots gives \(M_q(n)\le n^H\) whenever the preceding
bound is \(O(n^H\sqrt{\log(2n)})\) for all sizes. Taking the limit
in \(H\) at fixed \(q>1\) yields the benchmark \(H_G(q)\).
At \(q=1\) take the limit from above on each fixed finite tree
before taking the supremum. For one or two letters each entry
product is at most its conditional termination probability, so the
supremum is one. Theorem 1 bounds the *budget returned by the uniform comparison
route*. It does not lower-bound optimal word scores.

## 8. An adaptive obstruction for a fixed symmetric family

The next theorem addresses a different quantifier. At a single
insertion, choose the threshold freely after seeing the whole old
array and the two probabilities. Even allow a measurable fraction of
the insertions at each height. For equal \(u=v\), the largest possible
linear surplus in this larger class is
\[
               \mathcal G(u)=\int_0^\infty
                           [u(f(y)+h(y))-j(y)]_+\,dy .           \tag{13}
\]
Indeed a selector in \([0,1]\) multiplies the integrand before
integration. This only enlarges the choice for the **new** block.
Old blocks in the following counterexamples are hard.

**Theorem 2.** Fix \(0<H<1/2\), \(\rho=\cos(\pi H)\), and
\(1\le q<1/(1-\rho)\). For either

* increments with spectral density \(|1-e^{i\theta}|^{1-2H}\), or
* ordinary fractional Gaussian noise, with stationary increments
  and \(\operatorname{Var}(S_j-S_i)=|j-i|^{2H}\),

there is a **fixed finite size** at which, over old hard barriers
and \(0<u\le1/2\), the infimum of \(\mathcal G(u)/u^{2q}\) is zero.
This remains true if \(j\) in (13) is multiplied by any fixed positive
constant. In particular, changing only the threshold as a function of
the probabilities or the old state cannot give a uniform positive
linear surplus of order \((uv)^q\) on all states. The same result
applies to reachable states of the continuous rules specified below.

### 8.1 Covariance and contact estimates

We give the details because a fixed-height tail does not suffice for
(13). Use \(U_j,V_j\) for the two Gaussian drops at distance \(j\)
from the middle, \(s_j\) for their common standard deviation.
For both models \(s_j\asymp j^H\), \(s_j^2\) increases, and the
stationary increment covariances at nonzero lags are negative.
For \(j^{2H}\) this follows from strict concavity. Its increment
spectral density is a positive constant times
\[
        |1-e^{i\theta}|^2
        \sum_{k\in\mathbb Z}|\theta+2\pi k|^{-1-2H}.
\]
Indeed the variance of a sum of \(j\) increments is then proportional
to \(\int_{\mathbb R}(1-\cos(jx))|x|^{-1-2H}\,dx\), finite and
equal by dilation to \(j^{2H}\) times its value for \(j=1\).
This determines all covariances by polarization. For the first law,
if \(e=1/2-H\) and \(r_d\) are the Fourier coefficients of
\(|1-z|^{2e}\), then
\(r_d/r_{d-1}=(d-1-e)/(d+e)\), \(d\ge1\).
To check it, integrate the derivative of
\(\sin(\theta/2)^{1+2e}\cos((d-1/2)\theta)\) from zero to \(2\pi\)
and expand products of sines and cosines. Thus \(r_d<0\) for
\(d\ge1\). The increments of \(s_j^2\) are strictly decreasing,
so cannot be nonpositive anywhere without making a later variance
negative. The upper variance bound was given in Section 7. Restrict
the same integral to \(|\theta|\le1/j\) for the reverse bound.

All finite increment vectors have full support, since the densities
are positive almost everywhere. For \(j\le k\), same-arm covariances
lie between \(s_j^2/2\) and \(s_j^2\) by the polarization formula
\((s_j^2+s_k^2-s_{k-j}^2)/2\) and negative nonzero-lag covariances.
Opposite-arm covariances lie between zero and \(s_j^2/2\) by the
formula \((s_j^2+s_k^2-s_{k+j}^2)/2\).

Set \(a_1=1,\ a_{j+1}=(1-H/j)a_j,\ \lambda_j=a_j-a_{j+1}\).
In particular \(a_j\le C j^{-H}\), \(0<\lambda_j\le Cj^{-1-H}\).
Use \(m\) contacts per side. For \(1\le k\le m+1\) write
\[
 L_k=\sum_{j=k}^m\lambda_j U_j,\qquad
 R_k=\sum_{j=k}^m\lambda_j V_j,\qquad
 v_k=\mathbb E L_k^2,\quad b_k=\mathbb E L_k R_k,\quad
 \ell_k=\log((m+1)/k).
\]
These symbols are local to this section. There exists \(c>0\)
depending on the law such that, uniformly in \(k,m\),
\[
               v_k=c\ell_k+O(1),\qquad b_k=\rho c\ell_k+O(1).
                                                                  \tag{14}
\]

Here is a proof. For the full sum first add \(a_{m+1}U_m\) and its
reflection to obtain the increment coefficients \(a_1,\ldots,a_m\).
This changes the covariances by \(O(1)\) since
\(a_{m+1}^2s_m^2=O(1)\) and
\(a_{m+1}\sum_{j\le m}\lambda_j s_j^2=O(1)\).
With \(F_m=\sum_{j=1}^m a_j z^{j-1}\), integrate \(|F_m|^2\) and
\(-\Re(zF_m^2)\) against the spectral density. Near zero either
density equals \(c_0|\theta|^{1-2H}(1+O(|\theta|))\), \(c_0>0\).
The part below \(1/m\) is \(O(1)\) by \(|F_m|\le C m^{1-H}\).
Elsewhere the binomial series
\(F_\infty=(1-z)^{H-1}\) has tail at most
\(C m^{-H}/|\theta|\) by summation by parts (the identity follows
by radial limits). The integral error from replacing \(F_m\) by
\(F_\infty\) in either quadratic expression is bounded by
\[
 C\int_{1/m}^\pi
       (m^{-H}\theta^{-1-H}+m^{-2H}\theta^{-1-2H})\,d\theta=O(1).
\]
The first integrand with the weight is \(c_0/|\theta|+O(1)\).
The ratio of the second to the first is
\(\cos(H(\pi-|\theta|))=\rho+O(|\theta|)\). This proves (14)
for \(k=1\). Subtract the full-sum formula through \(k-1\).
Cross terms between \(j<k\) and \(j'\ge k\) are uniformly bounded
by \(C\sum_{j<k}\lambda_j s_j^2\sum_{j'\ge k}\lambda_{j'}=O(1)\),
proving (14) in full.

### 8.2 One set of old barriers, simultaneous bounds for all heights

Put \(N=m^2\) sites on each arm, so \(n=2N+1\), and take
\[
 d_j=\mathbb E[U_j(L_1+R_1)],\quad Y=m^{3H/2},\qquad
             t_{i\pm j}=T(Y-d_j),\quad 1\le j\le m.
\]
All other barriers are infinite. Take \(m\) sufficiently large first,
then \(T\to\infty\). The covariance estimates give, uniformly in
\(j\le m\),
\[
 0\le d_j-\mathbb E[U_j(L_k+R_k)]
        \le C_* (k-1)^H,                                      \tag{15}
\]
since the omitted sum is bounded by
\(C\sum_{a<k}\lambda_a s_a^2\). This holds on the other arm too.
In particular \(d_j\le C_*m^H<Y/2\).

For **every** \(y=T(Y-z)\) in \((0,TY]\), choose
\[
             k=1+\min(m,\lfloor(z/C_*)^{1/H}\rfloor).
\]
The loss in (15) is at most \(z\), and
\(z\sum_{j=k}^m\lambda_j=O(1)\) (zero for \(k=m+1\)).
Write
\[
          a_*=(1+\rho)^2c/2,\qquad b_*=(1-\rho^2)c/2 .
\]
Constants independent of \(m,k\) suffice in the bounds
\[
 \begin{split}
 \log f(y)=\log h(y)&\le -T^2(a_*\ell_k-O(1))+O_m(1),\\
 \log j(y)&\ge -T^2((a_*+b_*)\ell_k+O(1))-O_m(T+1),\\
 \log A(TY)=\log B(TY)&\le -T^2(a_*\log(m+1)-O(1))+O_m(1).
 \end{split}                                                    \tag{16}
\]
To see the first, the empty suffix of contacts \(k=m+1\) requires
only \(f\le1\). Otherwise \(y\ge TY/2\). Early exits through distance
\(m\) cost at most \(m\exp(-T^2Y^2/(8s_m^2))\), with rate growing
like \(m^H\). Without an early exit all contacts are passed, so
\[
 L_k>T\left(\sum_{j=k}^m\lambda_j d_j-z\sum_{j=k}^m\lambda_j\right)
         \ge T(v_k+b_k-O(1)).
\]
The normal tail with variance \(v_k\) and (14) give the stated
exponent for large \(\ell_k\), and increasing the absolute constant
handles bounded \(\ell_k\). At \(TY+x\), \(x\ge0\), use the same
argument with \(k=1,z=0\), adding \(x\sum_{j=1}^m\lambda_j\) to the
linear constraint and \(x\) to the early-exit threshold. The Gaussian
tails integrate with at most a factor depending on \(m\). This proves
the third inequality.

For the joint bound use the vector represented by the Gaussian form
\[
              W_k=L_k+R_k+(2Y/s_N^2)(U_N+V_N).
\]
Its scalar product with every contact drop exceeds \(d_j-z\)
strictly by (15) and the positive same-arm terminal covariance.
The terminal drops have scalar products at least \(2Y\). The ball
of radius one about \(T W_k\) in the standard Gaussian space thus
ensures both successes for sufficiently large \(T\), simultaneously
over the heights assigned to \(k\). The extra term has norm at most
\(4Y/s_N=O(m^{-H/2})\), so
\[
       \tfrac12\mathbb E W_k^2\le v_k+b_k+O(1)
                 =(1+\rho)c\ell_k+O(1).
\]
The Gaussian density on the ball proves the second inequality since
\(a_*+b_*=(1+\rho)c\). Only finitely many \(k\)'s occur at fixed
\(m\), so the \(O_m\) errors are uniform over the continuum of heights.

### 8.3 Optimization and reachability

The condition on \(q\) is exactly \((2q-1)b_*<a_*\). Fix a small
\(\eta>0\) such that \((2q-1)(b_*+\eta)<a_*\), and take
\[
                  u=\exp[-T^2(b_*+\eta)\log(m+1)] .
\]
For large enough fixed \(m\), (16) gives
\(j(y)>2u f(y)\) throughout \(0<y\le TY\) for sufficiently large
\(T\). Indeed \(\ell_k\le\log(m+1)\) and the uniform \(O(1)\) rate
error is absorbed by \(\eta\log(m+1)\). The same reasoning works
with any fixed positive multiple of \(j\). Above \(TY\) the gain is
bounded by \(2u A(TY)=o(u^{2q})\) by the strict choice of \(\eta\)
and sufficiently large fixed \(m\). This proves Theorem 2 including
the supremum over height selectors.

**Polynomial probabilities.** For arbitrary old barriers the obstruction
also holds at any prescribed scale \(u=v=n^{-\beta}\), \(\beta>0\).
In fact there is a \(\gamma>0\) with
\(\mathcal G(n^{-\beta})/n^{-2q\beta}\le n^{-\gamma}\) for all
sufficiently large \(n\) in suitable states. Keep the chosen \(m\)
and the corresponding \(N=m^2\) fixed, and embed that central window
inside the longer array with at least \(N\) sites per arm. Place no
additional old barriers. All upper estimates in (16) still apply
separately to both marginals because late exits must still pass all the fixed
contacts. The joint lower bound uses only the original finite window,
because success within it suffices. No growing-dimensional Gaussian
ball is being estimated. Take
\[
          T^2=\beta\log n/[(b_*+\eta)\log(m+1)].
\]
The strict rate gaps in Section 8.3 give the stated polynomial saving,
even if the selector and the fixed positive coefficient of \(j\) in
the cost are allowed to depend on \(n\), with the coefficient bounded
below by \(n^{-o(1)}\). This statement uses arbitrary old states. It
does not prescribe a polynomial lower bound on the reach probability
of a history that creates such a state.

### 8.4 Online reachability at fixed size

Here is an online interpretation with precise restrictions. Suppose
an online hard-threshold rule at an entry uses the observed prefix,
past thresholds, current letter and the local triple \((d,u,v)\),
without further dependence on the yet unbuilt continuation.
For fixed such past, suppose the threshold is a finite continuous
function of balanced probabilities \((0,w,w)\), \(0<w\le1/4\).
Assume the rule guarantees
\[
                  w(A(t)+B(t))-J(t)\ge c_n w^{2q}               \tag{17}
\]
at every reachable interior balanced entry, with \(c_n>0\). Then,
on the size in Theorem 2, we get a contradiction **even on reachable
states**.

For fixed old thresholds, the new threshold must go to infinity as
\(w\downarrow0\). Otherwise \(J\) is bounded below on a bounded
subsequence by the strictly positive integrated joint immediate-exit
tail, by full support, while the bills at zero are bounded. At
\(w=1/4\) the threshold is bounded above independently of past
thresholds by (17) and the empty-barrier marginal integrals, which
decrease to zero. There are only finitely many sites. Thus every
sufficiently large prescribed height can be attained by continuity.
The product-equality rule in Section 7 has this same property directly,
since for full support its two tails are positive, continuous, strictly
decreasing and vanish at infinity, and removing barriers increases
the tails. The same is true of a continuous bounded-above threshold
scale in that equation whenever the equation is well defined and the
right hand side at \(w=1/4\) has a positive past-independent lower
bound.

Visit in order
\[
              i-m,\ldots,i-1,\quad i+m,\ldots,i+1,\quad i .
\]
The first group receives plus signs and the second minus signs, and
no old sign is erased. All prescribed old heights can be made larger
than the common bound by increasing \(T\). Choose the balanced
probability at each of these earlier sites to realize its target,
then choose the central \(u\) just used. These local probabilities
really can be realized together. Work backwards. Assign a small
positive conditional mass \(\theta<w\) to the already constructed
next subtree. Its two strict probabilities relative to this letter
are \(a,b\) with \(a+b\le1\). Assign masses \(w-\theta a\) and
\(w-\theta b\) to higher and lower one-letter terminal successors,
and the remaining mass to an equal terminal successor. The remainder
is nonnegative since \(2w+\theta\le3/4\). At the final specified site
use the same construction with \(\theta=0\). The desired prefix has
positive reach and the triples are unchanged. If the rule also
records earlier branch masses, they can be fixed forwards using
\(\theta=w/2\) on the distinguished branch, with the other masses
filled backwards, provided its inputs exclude the other unobserved
branch masses. This proves the claimed contradiction.

This argument does not cover a rule that deliberately allows local
deficits and pays for them across histories, a discontinuous restriction
on earlier heights, or a construction with a different kind of old
barrier. In particular (17) is a proposed local accounting rule, not
a necessary property of an optimal word dual.

## 9. A finite Bellman calculation independent of the Gaussian model

**Theorem 3.** For every
\(61/50\le q\le1221031/1000000\), write
\(\phi(x)=[x(1-x)]^q\). The exact unrestricted four-letter pressure is
\[
        M_q(4)=1+S,\qquad
        S=\max_{0\le a,t\le1}\{\phi(a)t^q+(1-a)\phi(t)\}.         \tag{18}
\]
The rational checks accompanying the proof also give narrow numerical
enclosures. A finite value by itself gives no improved upper exponent.

### 9.1 Reducing arbitrary trees to oriented binary trees

We record the reduction for all finite alphabets and \(q\ge1\).
At a node with immediate termination probability \(d\), separate the
terminal choice into an entry signal and reveal it at this entry.
To see that the score cannot decrease, suppose \(d<1\) and take \(u,v\) as in
Section 7. Then
\[
 (d+u)(d+v)\le d+uv\le d+(1-d)\frac{uv}{(1-d)^2}.
\]
Use convexity of the power. Strict probabilities at earlier entries
are unchanged. The deterministic terminal case needs no splitting.
We may discard empty trees at the start and take the best initial
entry. Continuing entries now have \(d=0\) and each nonempty path pays
one terminal unit. A zero-bonus continuing entry can be bypassed
by revealing its history as extra information at its successors.
This only relaxes strict comparisons at ancestors. If this happens
at a root mixture, take a best component.

At a continuing node, hold conditional laws within the group of
equal-letter successors and within the group of unequal ones fixed,
and vary the total probability of the latter. The current bonus is
a constant times that probability to power \(2q\). Descendant scores
are linear. At any earlier ancestor the paths through the current
letter can change at most one of its two strict probabilities, because
that letter is already present. Thus the ancestor contribution is
convex in the mixing parameter. One endpoint does at least as well.
The all-equal endpoint can be bypassed. Similarly, holding sign
probabilities fixed, mixing successors of **one** strict sign varies
at most one current probability, so a single successor of that sign
suffices by convexity. These operations terminate on finite trees because after the initial stop splitting each genuine reduction deletes
positive-probability entries, and redundant initial choices can
always be resolved. Entry information retained by a surviving
branch can be encoded in its history. Hence for upper bounds we
may assume every nonterminal has two children, one lower and one
higher, with positive bonus. Arbitrary such trees are legitimate for
lower bounds.

On four letters, only 2 and 3 can continue. An outward choice (from
2 to 1 or from 3 to 4) is terminal. An inward choice is either
terminal or the other continuing pivot. If the current outward
probability is \(a\), and that of the next continuing pivot is
\(t\), the only way the whole inward suffix stays on the required
side is for the next pivot to choose outward. An inward terminal
child corresponds to \(t=1\) and zero continuation. The bonus is
\(\phi(a)t^q\). With
\[
 w(a)=a^q(1-a)^{q-1},\qquad
 G(w)=\max_t[\phi(t)+wt^q],\qquad
 F_2(a)=(1-a)G(w(a)),
\]
two continuing pivots achieve \(F_2(a)\) above the terminal unit.
Thus \(S=\max_a F_2(a)\) is attainable. It remains to rule out
longer alternating chains.

### 9.2 Supersolution

The following terminating decimals in the proof are exact rationals.
Set \(l=.44, b=.625, d=.965\) (the letter \(d\) in this subsection
denotes a breakpoint). Define
\[
 U(a)=
 \begin{cases}
 S,&0\le a<l,\\
 F_2(a),&l\le a\le d,\\
 .49(1-a),&d<a\le1.
 \end{cases}
\]
We prove \(U\le S,\ U(1)=0\) and
\[
           (1-a)U(t)+\phi(a)t^q\le U(a)\quad(0\le a,t\le1).    \tag{19}
\]
The numerical inequalities used below are listed with a rational
verification method in Section 9.3.

First, \(S>.20357\), \(\phi\le .185\), \(\max w<.541\), and
\(\phi(t)\le .453(1-t^q)\). Therefore \(G(w)=w\) for \(w\ge .453\).
On \([b,d]\), \(w(a)\ge .453\), so \(F_2(a)=\phi(a)\).
Also \(w(a)\ge .31\) throughout \([l,d]\), and \(w(a)\le .46\)
on \([d,1]\). The bound \(U\le S\) follows immediately.

For \(a<l\) consider four ranges of \(t\).

* For \(t<l\) use \(\phi(a)\le .541 a\) by reflection of \(w\) and
  \(.541 l^q<S\).
* For \(l\le t\le b\), the verified bound
  \(\max_{a,t}[(1-a)F_2(t)+\phi(a)t^q]<.20357\) on this strip
  suffices.
* For \(b\le t\le d\), use \(U(t)=\phi(t)\) and (18).
* For \(t>d\), use \(.185+.49(1-d)<.20357\).

For \(w\ge .31\) we claim
\[
                       U(t)+wt^q\le G(w)\quad(0\le t\le1).
                                                                  \tag{20}
\]
For \(t\le b\) use the following comparison at \(w=.31\) with the value at \(.70\)
\[
 \max\left(S+.31 l^q,\ \max_{l\le t\le b}[F_2(t)+.31t^q]\right)
             <\phi(.70)+.31(.70)^q .
\]
The right side has greater slope when \(.31\) is replaced by \(w\).
For \(b\le t\le d\) use \(U(t)=\phi(t)\). For \(t>d\),
\(.49(1-t)\le .41(1-t^q)\), so \(w\ge .41\) works by testing 1.
For \(.31\le w\le .41\), the left side is at most \(.41\) at
\(.41\), whereas \(\phi(.8)+.41(.8)^q>.41\). Decreasing \(w\)
only improves the comparison against \(.8\), since \(t>.8\).
This proves (20). It yields (19) for \(l\le a\le d\), by taking
\(w=w(a)\). For \(a>d\) use (20) at \(.46\) and
\(G(.46)=.46<.49\). Induction now bounds every finite chain by
\(S\), proving (18).

### 9.3 Finite rational verification of the estimates

The function \(w\) is unimodal with maximum at \(q/(2q-1)\)
and decreases pointwise in \(q\). This gives the endpoint bounds above
by evaluating at the two extremes of the stated \(q\) interval.
For \(c=.22\), concavity and the second derivative of \(t^c\) give
\[
  1-t^q\ge (1-t)D(t),\qquad
  D(t)=1+ct+c(1-c)t(1-t)/2 .
\]
Indeed use \(t^q\le t^{1+c}\) and Taylor expansion of \(t^c\) about
one with second derivative at most \(-c(1-c)\). The polynomial
\(D\) is increasing. On the 100 equal subintervals of \([0,1]\),
the maximum of \(w\) at \(q=1.22\) divided by \(D\) at the left
endpoint is less than \(.453\). Also \(.41D(d)>.49\).
This certifies both estimates involving \(1-t^q\).

For the strip tests use \(q=1.22\) on the upper side of every comparison
and \(q=1.221031\) for the lower side, since all the nonconstant
powers involved decrease with \(q\). The latter gives \(S>.20357\)
by testing \((a,t)=(.3468,.658)\). For the upper estimates put
\(B(a,t)=\phi(a)t^q+(1-a)\phi(t)\).
On the open unit interval \(\phi''\ge-2q\) by direct differentiation.
A continuous function with second derivative at least \(-2q\) lies
below the chord between its endpoint values plus \(q\Delta^2/4\)
on an interval of length \(\Delta\), by convexity after adding
\(q x^2\). The same separate curvature bound applies in each variable
of \(B(a,t)\), \(B(t,r)+.31t^q\), and
\((1-a)B(t,r)+\phi(a)t^q\). Maximize these on the grid of step
\(1/200\) with \(l\le t\le b\) for the last two tests. Add one
\(q/(4\cdot200^2)\) per variable. Maximization in \(r\) can be done
first. The same two-variable method bounds \(S\) above for the
comparison with \(.70\). For narrow enclosures of (18), bisect
rectangles, using the corner maximum plus the sum of the two chord
errors to prune them.

For rational \(0\le x\le1,\ 0<c<1\), the verifier encloses \(x^c\)
by computing successive square roots and multiplying those selected
by the first binary digits of \(c\). If \(k\) digits have been used,
the omitted exponent lies in \([0,2^{-k}]\), so an additional copy of
the last root is a lower correction factor, and 1 is an upper one.
Integer square roots with outward rounding bound every root. The
case \(x=0\) is evaluated directly. These checks use no floating
point approximation to an irrational power.

## 10. A sparse eight-letter Fenchel certificate

This section proves, in particular,
\[
 \begin{array}{c|cc}
 q&\text{lower bound on }M_q(8)&\text{upper bound on }M_q(8)\\\hline
 1.22&1.42991617195902&1.437681854\\
 1.22103&1.42914744854616&1.437681854
 \end{array}
\]
The upper bound holds for every \(q\ge61/50\). The construction is
independent of any Gaussian comparison. We include the derivation to
distinguish an actual supersolution with a controlled error from
floating point value iteration.

### 10.1 A finite set of planes

Use the binary reduction of Section 9.1. The upper certificate uses
\(q=61/50\) by monotonicity. Exclude the final unit from the scores.
For a subtree rooted at interior pivot \(i\), add to its score a
terminal reward for each old bill. A bill at \(k<i\) pays its face
value if every letter of the subtree exceeds \(k\). A bill at
\(k>i\) pays if every letter is less than \(k\). The reward is
taken in expectation. The grid of face values in increasing order is
\[
                 0,.025,.09,.185,.31,.445,.54 .
\]
Only the six interior letters can have bills. There is none at the
present pivot. Each certified state has an upper price \(P\) and two
masks selecting subsets of this grid. We specify the small additive
error to charge separately below. At a leaf the price must cover
the sum of all current bills.

For a lower child, choose a new face value \(w\) allowed by the left
mask at \(i\). Compute \(L(w)\) as the largest child price over all
lower pivots, keeping exactly the old bills compatible with that
pivot, and putting the new bill at \(i\). In particular a jump from
\(i\) to \(j\) removes all old bills in the closed span between
them. For the endpoint child the price is just the surviving sum
including \(w\). Define \(R(w)\) by reflection with the right mask.
Every referenced state has to be present. The masks include zero.
The verifier checks
\[
                       P\ge L(0),R(0).
\]
If the lower child word is wholly lower with probability \(y\),
the child score including inherited rewards **without** the new
bill is bounded, apart from the separately carried error, by
\[
              l(y)=\min_{w\ \mathrm{allowed}}(L(w)-wy).
\]
This follows by testing every allowable new bill on the same subtree.
Similarly the other child has bound \(r(x)\) for conditional probability
\(x\) of staying wholly higher. With branch probabilities \(a,1-a\)
we check
\[
      a l(y)+(1-a)r(x)+[a(1-a)xy]^{61/50}
                    \le P+10^{-8}\quad (a,x,y\in[0,1]).          \tag{21}
\]
On each linear segment in one of \(x,y\), the left side is convex
in that variable separately. Thus only the vertices of the two lower
envelopes and the endpoints are needed. The zero endpoints follow
from free erasure. For the others, form the lower convex hull of the
points \((w,L(w))\) in increasing \(w\), removing the intermediate
point when consecutive slopes fail to increase. Its slopes in
\((0,1)\) plus 1 give all needed nonzero tests. The same computation
applies on the right.

### 10.2 Exact continuous branch test and total error

In units of \(10^{-9}\), round each evaluated continuation value
**up** to an integer. Fix a pair of tested vertices. Let \(A\) be the
parent price less the larger rounded continuation plus 10 units, and
\(d\) their absolute difference, also in integer units. It suffices
to check, for \(0\le t\le1/2\),
\[
                 [xy t(1-t)]^{61/50}\le(A+dt)/10^9,
\]
by putting the smaller weight on the smaller continuation. The tests
using \(.185\) and \(.541\) follow from the bounds on \(\phi,w\)
in Section 9.3 and \((xy)^q\le xy\). In particular
\(A+dt\ge (A+d)t\). Otherwise minimize
\((A+dt)/[t(1-t)]^{61/50}\). Its derivative has the sign of
\[
             72d t^2+(122 A-11d)t-61 A .
\]
Here \(A>0\) by free erasure. The minimum is at its unique positive
root (at \(1/2\) for \(d=0\)). Bound the root by adjacent multiples
of \(2^{-40}\) via integer square root, take the upper endpoint on
the increasing left side and the lower on the right, and raise both
sides to power 50. These tests are integer inequalities.

Free erasure alone bounds the error also by the current bonus
\((uv)^q\), where \(u=(1-a)x\), \(v=ay\).
Write \(\delta=10^{-8}\). The local error is consequently at most
\[
 \min(\delta,(uv)^q)\le\delta^{36/61}\sqrt{uv}
                  \le .000019(u+v)/2 .
\]
Summing after multiplying by reach probabilities is valid by
induction on the actual finite tree, since the error allowance is
independent of the bill state. On each nonempty path at most seven
nonterminal entries can be strict suffix records of either direction, since their ranks are all distinct and distinct from the terminal rank.
Thus \(\mathbb E\sum(u+v)\le7\). The root price is at most
\(.437615354\). Adding the terminal unit and
\(7\cdot .000019/2\) proves the upper bound. In particular the
uniform error in (21) was not multiplied by an assumed depth limit.

### 10.3 Encoding

In `dual8.cert` the four integers per line are the key, price in
units of \(10^{-9}\), left mask and right mask. Number the interior
pivots from 0 through 5. Omit the pivot from the six bill digits
and read the remaining five in increasing letter order, least
significant first, as a base-seven integer \(z\). The key is
\(7^5 i+z\). Reflect the entire state first if \(i\ge3\), including
interchanging the two directions. Bit \(k\) of a mask selects the
zero-based grid entry \(k\). Reflection is valid because the two
strict sides enter the product symmetrically. The table has 36,049
states and gives 545,813 pairs of positive envelope vertices.
The exploration used floating point iteration to propose prices.
Only (21), free erasure, terminal domination and closure on the
referenced keys are used in the proof.

In `primal8.cert` each row gives a letter in \([8]\), two zero-based
child indices in postorder, and the first branch probability in units
of \(10^{-8}\). A leaf has both indices equal to \(-1\). The verifier
checks the tree and propagates the probabilities of staying strictly
above and below each rank. Mix the two child vectors with their
specified probabilities and score the current product to power \(q\)
before clipping the vectors by the present letter. Add the conditional
mean child score. Leaves score one. The verifier uses lower endpoints
of the power enclosures of Section 9.3.

## 11. Independent common scales, including fractional Student laws

Here we address a class of continuous processes outside the Gaussian
setting. An independent common scale is applied once to the entire
path, while the height shift still uses Lebesgue measure. No moment
above the first is required for the hard-threshold results.

**Theorem 4(a).** For every array with a positive definite Gaussian
increment covariance, let \(R\ge0\) be independent of the path,
\(0<\mathbb E R<\infty\), and multiply the path by \(R\).
If the new path satisfies (I) with any finite constant, the conclusion
of Theorem 1 still holds for the original \(D/\sigma\) at the same
power. The direct budget-to-edge ratio is unchanged by the scaling.
The law of \(R\) may vary with the array.

To prove this, only the two large-height tests of Sections 2 and 5
need to be transferred. In either test, fix the finite underlying
array and take the entire barrier configuration, including the
insertion height, proportional to a scale \(T>0\). Use subscripts
1 and 2 on the two unscaled Gaussian marginal integrals. The tests
proved estimates
\[
   \log A_i(T)\le-a_i T^2+o(T^2),\qquad
   \log J(T)\ge-b T^2+o(T^2)
\]
with \(a_i>0\), \(b>0\) (use a fixed strict vector in the ball
lower bound). Necessarily \(b\ge\max(a_1,a_2)\) because
\(J\le A_i\). On bounded \(T\), \(A_i\) are bounded by the integrated
empty-barrier tails at zero, and \(J\) is bounded away from zero by
the joint immediate exits by positive definiteness. Thus for any
\(b'>b\) and all \(T\ge0\),
\[
                        J(T)\ge c A_i(T)^{b'/a_i}
                    \quad(i=1,2).                             \tag{22}
\]
The mixed integrals equal \(\mathbb E R\) times the averages of
the same Gaussian integrals at \(T/R\), under the probability measure
\(R\,d\Pr/\mathbb E R\). This follows by the substitution in the
height integral for each \(R>0\), with zero contribution from a zero radius.
All three tend to zero by dominated convergence. Jensen's inequality
transfers (22) with a changed constant since \(b'/a_i\ge1\).
For the mixed integrals it follows that
\(A_1 A_2\le C J^{(a_1+a_2)/b'}\).
Combining with (I) and letting \(T\to\infty\) forces
\(p(a_1+a_2)\le b'\), then let \(b'\downarrow b\). This is exactly
the rate comparison used twice in Theorem 1. The rest of its proof
uses only the underlying Gram matrices. The expected maximum
and each positive edge resource scale by the same \(\mathbb E R\),
which proves the budget assertion.

**Theorem 4(b).** Take either model of Theorem 2, with
\(0<\rho=\cos(\pi H)<1\). Suppose \(q\ge1\) and
\[
         \max\left(\tfrac12,\frac{1-\rho}{1+\rho}\right)
                         < \frac1{2q-1}.                       \tag{23}
\]
For the same independent common scale, at some fixed finite size
the infimum over old hard barriers and \(0<u\le1/2\) of
\[
             \sup_{t\ge0}\frac{2u A(t)-J(t)}{u^{2q}}
\]
is zero on symmetric configurations. This holds for every finite
positive mean of the scale. At that size the same reachability
argument as in Section 8.4 applies under its hypotheses. In particular
a fractional Student process obtained by dividing a Gaussian path
by the square root of an independent chi-square divided by its degrees
of freedom is covered for every number of degrees of freedom above
one, since integrability at zero for the inverse square root
requires precisely that the gamma shape exceed \(1/2\).

Here is the proof. Normalize the mixed integrals by \(\mathbb E R\)
and let \(\mathbb E_*\) denote the size-biased expectation in part (a).
In the following estimates use the construction of Sections 8.1–8.2.
Choose
\[
 \max(3/2,1+b_*/a_*)<r<1+1/(2q-1),
 \qquad
 \frac{1+\xi}{2+\xi}<r-1\quad(\xi>0).
\]
Fix also \(r-1<\lambda<1/(2q-1)\). These choices are possible by (23).
For the unscaled Gaussian law write \(A_z(s),J_z(s)\) for the
integrals from \(s(Y-z)\) with all old barriers scaled by \(s\),
\(0\le z\le Y\). Let \(k\) correspond to \(z\) as in Section 8.2.
Uniformly in \(z\) and \(s\ge0\), for constants \(C\) independent of
\(m\) and \(C_m\) allowed to depend on it, we have
\[
 A_z(s)\le C_m \exp[-(a_*\ell_k-C)s^2],\qquad
 J_z(s)\ge C_m^{-1}\exp[-((a_*+b_*)\ell_k+C)s^2].              \tag{24}
\]
For the first inequality, in the proof of (16) integrate over the
additional height \(x\ge0\). Then the required weighted drop increases
by \(x\sum_{j=k}^m\lambda_j\), and the early-exit threshold increases
by \(x\). For bounded \(\ell_k\) simply use the empty-barrier maximum
bound. For the second, the same strict test ball works on a unit
interval of additional heights when \(s\) is sufficiently large for
the fixed \(m\), uniformly over \(z\) by the strict terminal increment
in the tilt. Absorb the linear error \(C_m s\) into \(s^2+C_m^2/4\).
For the bounded range of \(s\), use immediate exits as in part (a).

There is also a global Gaussian bound
\[
                         J_z(s)\ge c_{m,\xi} A_z(s)^{2+\xi}.      \tag{25}
\]
Indeed the two point events are increasing functions of the two
drop vectors. Interpolating the cross-covariance from zero to its
value shows \(j(y)\ge f(y)^2\), since for smooth increasing functions the
derivative of the expectation of their product is the sum of the
nonnegative cross-covariances times expectations of products of
nonnegative first derivatives. This follows by differentiating the
Gaussian density and integrating by parts twice as in Section 7.
Smooth by adding independent Gaussian noise, then take a limit at
the null boundaries. Also \(f(y)\le C_m e^{-c_m y^2}\) by the finite
union bound. Set \(a=1/(2+\xi)\) and apply Hölder to
\(f=(f^2)^a f^{1-2a}\) on the integration tail. The integral of
\(f^{(1-2a)/(1-a)}\) is bounded independently of all barriers. This
proves (25).

Write bars for averages of the quantities in (24) at \(s=T/R\)
under \(\mathbb E_*\). Choose \(L\) large enough that
\[
       (a_*+b_*)\ell+C\le r(a_*\ell-C)\quad(\ell\ge L).
\]
For \(\ell_k\ge L\), (24) and Jensen give
\(\overline J_z\ge c_m\overline A_z^r\).
Take \(m\) sufficiently large that
\(D_0=a_*\log(m+1)-C>(a_*+b_*)L+C>0\). Put
\[
                   W=\mathbb E_* e^{-D_0(T/R)^2}.
\]
Then \(0<W\le1\), \(W\to0\) as \(T\to\infty\), and
\(\overline A_0\le C_m W\). By monotonicity in the insertion
threshold and the test at \(k=1\), for all \(z\)
\[
 \overline J_z\ge\overline J_0\ge C_m^{-1}\mathbb E_*
                e^{-rD_0(T/R)^2}\ge C_m^{-1} W^r.
\]
Thus when \(\ell_k\ge L\), split at \(\overline A_z=W\) to get
\(\overline J_z/\overline A_z\ge c_m W^{r-1}\). For
\(\ell_k<L\), (24) instead gives \(\overline J_z\ge c_m W\).
Combine with (25) transferred by Jensen, splitting now at
\(\overline A_z=W^{1/(2+\xi)}\), to obtain the same ratio bound by
the choice of \(\xi\).

Take \(u=W^\lambda\). For large \(T\), all thresholds up to \(TY\)
have nonpositive gain. Above \(TY\) the gain is bounded above by
\(2u\,\mathbb E R\, C_m W=o(u^{2q})\), as required. The supremum
is nonnegative since both tails vanish at infinity. For the online
interpretation, the joint immediate-exit integrals on bounded
thresholds remain strictly positive, and the empty-barrier tails still
tend to zero by the finite first moment. These are the only properties
in Section 8.4 beyond the failed local estimate.

The quantifier here is every **hard new threshold**, including
randomization among such thresholds. Part (b) does not extend its
claim to a selector supported on arbitrary disjoint height bands.
Nor does either part cover a different random radius at each site or
each scale.

## 12. A strict gain from interval-dependent eligibility

This part gives an alternative accounting argument. It uses the word-tree
definition and the deterministic budget and substitution arguments of
Section 7. It is independent of the obstruction and Bellman theorems.
The word criterion here is the one in the question, namely a bound
\(M_{1+s/2}(n)\le n^s\) at all sizes gives \(g_*\le(1+s)/(2+s)\).

**Theorem 5.** At \(H=s_G,\ q=1+H/2\) there is a constant
\(\xi>0\) such that
\[
                         M_q(n)\le n^{H-\xi}\qquad(n\ge1).
\]
Consequently \(g_*<g_G\). The version here is qualitative. In
particular, strictness alone would not justify rounding down the
benchmark to seven digits.

Write \(T=\log n,\ \rho=\cos(\pi H)=1-1/q,\ p=1/(1+\rho)\).
We will use \(0.442<H<0.443,\ 0.18<\rho<0.182,\ .846<p<.847\).
These follow by alternating Taylor bounds as in the arithmetic checks.
The auxiliary path is the centered Gaussian with stationary increments
of variance \(\mathbb E(S_b-S_a)^2=|b-a|^{2H}\), on integer sites
from \(-2n\) to \(3n\). Section 8.1 gives an elementary construction.
The actual alphabet is \(0,\ldots,n-1\). No run is counted beyond it.

### 12.1 Shared interval tests

Fix a nonnegative function
\[
 \psi(x,y)=(\min(x,y)-b)_+^2+(\min(-x,-y)-b)_+^2,\qquad b=100 .
\]
Its square root is 1-Lipschitz for Euclidean distance, as the maximum
of zero and the two signed minima less \(b\). At each integer interval
\([j-l,j+l]\) meeting the alphabet, \(1\le l\le n\), form
\[
 Y_{j,l}=l^{-H}(S_j-S_{j-l},S_j-S_{j+l}).
\]
Use independent mean-one exponential marks, independent of the path.
The interval passes if its mark is at least
\(\beta\psi(Y_{j,l})/(2l^2)\), for a small fixed \(\beta>0\).
A site may block only when **every** interval containing it passes.
The tests are fixed for the entire accounting argument. A selected
site blocks on the usual positive heights at or above its threshold
and subject to this eligibility requirement.

The resource count, erasure monotonicity and constancy of each
surviving bill in Section 7 hold sample by sample for this rule.
In particular the initial budget is unchanged. At a free site \(i\),
condition for insertion on all intervals containing \(i\) passing.
Every test needed for an earlier block strictly to its left is now
either settled or contained strictly in the left half. The analogous
statement holds on the right. Thus at height \(y\), on the event of
eligibility, the two incoming successes are represented by a left event
\(E\) and a right event \(F\). Their auxiliary marks are disjoint,
and the only Gaussian inputs needed on each side are the drops from
\(i\) on that side. Define
\[
 P=\sum_{l=1}^n\sum_{a=-l}^l \frac{\psi(Y_{i+a,l})}{2l^2},
 \qquad (f,h,j)=\mathbb E_G e^{-\beta P}
                  ({\bf1}_E,{\bf1}_F,{\bf1}_{E\cap F}).          \tag{26}
\]
Here \(G\) includes the Gaussian law and the two independent sets of
remaining marks. All probabilities include eligibility, without
normalizing by its mass. Integration over \(y\ge t\) gives the two
new bills \(A,B\) and the insertion cost \(J\), exactly as before.
In particular, when a plus survives, later insertions on its right
cannot change any of the tests determining its left bill.

We first establish the strict inequality
\[
 -\log(fh)\ge .30T \quad\Longrightarrow\quad
                   j\le e^{-\eta T}(fh)^p                       \tag{27}
\]
for some fixed \(\beta,\eta>0\) and all sufficiently large \(n\).
It holds for arbitrary events of their respective halves in (26),
uniformly in \(i\). Unlike the unrestricted comparison, these are
integrals against a different subprobability measure at each cut.

### 12.2 The log-distance kernel

Divide the drops to either side at integer distance \(r\) by \(r^H\).
In the coordinate \(t=\log r\) the same-side and opposite-side
covariance kernels, evaluated at differences, are
\[
 K(t)=\cosh(Ht)-\tfrac12|2\sinh(t/2)|^{2H},\qquad
 L(t)=\cosh(Ht)-\tfrac12(2\cosh(t/2))^{2H}.
\]
With \(\widehat K(\omega)=\int K(t)e^{-i\omega t}dt\), we have
\[
  K(t)=\tfrac12 e^{-H|t|}
     +\tfrac12\sum_{k\ge1} c_k e^{-(k-H)|t|},
 \quad c_k=(-1)^{k+1}{2H\choose k}>0,\quad \sum c_k=1,
 \quad
 \widehat L/\widehat K=R(\omega)=\rho/\cosh(\pi\omega).          \tag{28}
\]
Indeed the first identity follows by expanding \(1-(1-x)^{2H}\).
In the strip \(|\Im t|<\pi\) the power in \(L\) is analytic using
the right half-plane, with continuous boundary values. The two
values at \(t\pm i\pi\) average to \(\rho K(t)\). The leading
exponentials cancel as \(|\Re t|\to\infty\), leaving uniform
\(O(e^{-H|\Re t|})\) on the closed strip by the binomial expansion.
Integrate along shifted horizontal lines and take their boundary
limits to obtain (28). In particular
\[
  \widehat K(\omega)\ge H/(H^2+\omega^2),\qquad
  3.8<1/H+2H/(1-H)\le K_0:=\widehat K(0)\le 2/H .
\]
The Fourier transform is integrable by the positive mixture formula.

Represent each whitened side in the real Hilbert space of complex
functions with conjugate symmetry and measure
\(d\mu=\widehat K(\omega)d\omega/(2\pi)\). The vector of each
normalized drop at \(r\) is \(e_{\log r}(\omega)=e^{i\omega\log r}\).
Inner products on a side are the ordinary ones, and cross inner
products insert the multiplication operator \(R\). Thus after
orthonormal changes of basis the two sets of Gaussian coordinates
are independent pairs \((U_k,V_k)\) of standard normals with
correlations \(r_k\in[0,\rho]\), together with possible unpaired
independent normals. This uses the ordinary singular value
decomposition of the finite cross matrix. Denote the corresponding
orthonormal vectors on the two sides by \(u_k,v_k\).

Call a pair close if \(r_k>\rho-e\), with \(0<e<\rho/2\).
For a vector \(z=(z_k)\) on the close indices use
\(u=\sum z_k u_k,\ v=\sum z_k v_k\).
Since \(\langle u,Rv\rangle\ge(\rho-e)\|z\|^2\), the identity
\[
 \langle u,(\rho-R)u\rangle+\langle v,(\rho-R)v\rangle+
                 \langle u-v,R(u-v)\rangle\le2e\|z\|^2
\]
implies that both vectors have squared norm \(o(1)\|z\|^2\)
outside \(|\omega|\le e^{1/4}\) and
\(\|u-v\|=o(1)\|z\|\). Here and in the next two subsections
\(o(1)\) tends to zero as \(e\downarrow0\), uniformly in \(n,i,z\)
unless another limit is specified. The first implication uses
\(\rho-R(\omega)\ge c\min(\omega^2,1)\).

Write \(m_u(t)=\langle e_t,u\rangle\) and \(m(t)=m_{\tilde u}(t)\)
where \(\tilde u\) keeps just the indicated band. Plancherel and
Cauchy–Schwarz give
\[
 \int_{\mathbb R}m_u^2=(K_0+o(1))\|z\|^2,\quad
 \|m_u-m\|_2+\|m'\|_2=o(1)\|z\|,\quad
 \|m\|_\infty+\|m_u\|_\infty=o(1)\|z\|.                        \tag{29}
\]
For example the band has \(\mu\)-mass tending to zero and on its
complement the vector norm tends to zero.

The integral in (29) can be restricted to \([0,T]\) at a cost of
\(o(1)\|z\|^2\). Here is a uniform boundary argument. The vector \(u\)
is a linear combination \(\sum a_s e_s\) with \(s\in[0,T+\log 4]\).
At distance \(d\ge2\) outside this latter interval, multiply
\(K(t-x)\), as a function of \(x\), by a cutoff equal to one on the
interval and decreasing linearly to zero within one of each end.
The function and its derivative have combined \(L^2\) norm
\(O(e^{-Hd})\) by the series in (28). Its pairing with
\(\sum a_s\delta_s\) is \(m_u(t)\), bounded by
\(C e^{-Hd}\|u\|\) by Fourier Cauchy–Schwarz and the lower bound
on \(\widehat K\). Indeed the dual integral of the squared Fourier
transform divided by \(\widehat K\) is bounded by the squared
function and derivative norms times a constant. The argument
applies to the piecewise smooth cutoff by approximation, or by
absolute Fourier inversion from the same bound. Integrate the
exponential tails beyond a fixed large distance, then use the
uniform supremum estimate in (29) in the remaining margins.
Consequently, if \(d_e\) is the number of close pairs,
\[
                            d_e=o(1)\,T .                        \tag{30}
\]
In fact, sum the lower integral bounds for the members \(u_k\) of
a close frame. At each point the sum of squared evaluations is the
squared norm of the evaluation functional on the frame span, which
is \(o(1)\) by (29).

### 12.3 Detector norms and slow shifts

Use the squared norm
\(\|Y\|_*^2=\sum_{l,a}|Y_{i+a,l}|^2/(2l^2)\)
for detector outputs. The operator from jointly whitened Gaussian
inputs to outputs has bounded norm independent of \(n,i\), and its
squared Hilbert–Schmidt norm is \(O(T+1)\). To prove this, for
any Hilbert vector \(w\) on one side use
\[
                     \sum_{r\ge1}|m_w(\log r)|^2/r\le C\|w\|^2 . \tag{31}
\]
The Gram matrix of the evaluations has kernel \(K(\log(r/s))\)
in counting measure weighted by \(1/s\), with uniformly bounded
row sums by \(K(t)\le e^{-H|t|}\). The norm bound follows by
\(2|xy|\le x^2+y^2\) and duality. A drop from \(i\) at distance
\(r>0\) contributes with factor \((r/l)^H\) to only a bounded number
of outputs at each \(l\ge r/2\), and
\(\sum_{l\ge r/2}(r/l)^{2H}/l^2\le C/r\).
This proves the operator estimate, since projecting jointly
whitened inputs to either whitened arm has norm one.
Each detector component has variance one, proving the trace
estimate. The same norm bounds apply to the conditional Gaussian
prediction from either side, by orthogonal projection.

With close coordinate shifts \(r z_k\) and \(s z_k\) on left and
right, \(|r|,|s|\le 1\), and zero shifts elsewhere, the deterministic
output shift equals, up to an error of norm \(o(1)\|z\|\),
\[
 m(\log l)Q_{r,s}(a/l),\qquad
 Q_{r,s}(v)=\big(r(1-v)^H-k,\ s(1+v)^H-k\big),
 \quad k=|v|^H\begin{cases}r&v<0,\\s&v\ge0.\end{cases}            \tag{32}
\]
Indeed (31) allows replacing both arm profiles by \(m\).
The squared error of then replacing \(m(\log r')\) by \(m(\log l)\)
at the positive integer distances \(r'\le2l\) is bounded by
\(C\|m'\|_2^2\). For detail, put
\(2^{-j-1}<r'/l\le2^{-j}\), \(j\ge-1\).
For fixed \(l,j\) there are at most \(2^{-j}l\) choices.
The squared difference is bounded by
\(C(2+j)\int_{\log l-C(2+j)}^{\log l+C(2+j)}|m'|^2\).
At each integration point the sum of \(1/l\) over the allowed
\(l\)'s is at most \(C'(2+j)\). Thus the coefficient of the
derivative norm is bounded by a constant times
\(\sum_{j\ge-1}2^{-j(1+2H)}(2+j)^2\).
The zero-distance term vanishes. Also
\[
               \sum_{l\le n} m(\log l)^2/l
                       =(K_0+o(1))\|z\|^2.                     \tag{33}
\]
Compare with the integral on \([0,T]\), using
\(\sum_l(1/l-\log(1+1/l))<\infty\),
\(\int |(m^2)'|\le2\|m\|_2\|m'\|_2\) and (29).

### 12.4 A two-dimensional estimate

Let \(Y=(Y_1,Y_2)\) have the centered detector law. Both variances
are one and the correlation is \(1-2^{2H-1}\).
Define
\[
 F_{r,s}(m)=\frac12\int_{-1}^1\mathbb E\psi(Y+mQ_{r,s}(v))\,dv .
\]
There is a fixed \(c>0\) such that for every real \(m\),
\[
  F_{1,1}(m)-2p F_{1,\rho}(m)\ \ge\ c(m^2-0.8).                 \tag{34}
\]
Here is a direct estimate keeping the constants deliberately small.
By symmetry let \(m\ge0\). The independent normals
\(S=(Y_1+Y_2)/2,\ D=(Y_1-Y_2)/2\) have variances
\(a^2\in(.53,.55)\) and \(1-a^2\), respectively.
Use \(c=\exp(-99.54^2/(2a^2))\). For one-sided means the absolute
value of their average is at most \(0.60m\). For \(v\ge0\) the
sum of the unscaled coordinates is at most \(1+\rho\) by
\((1+v)^H\le1+v^H\), and at least \(-2\rho\).
For \(v<0\) the same upper bound follows with \(-v\) in place
of \(v\), and the lower bound is \(-1\).
Bounding either signed minimum by its signed average gives, for
\(0\le m\le125\),
\[
 F_{1,\rho}(m)\le 2\exp(-(100-.60m)^2/(2a^2)).
\]
This uses \(\mathbb E(Z-x)_+^2\le \sigma^2 e^{-x^2/(2\sigma^2)}\)
for a centered normal of variance \(\sigma^2\) and \(x\ge0\),
by translating the integral. For \(0\le m\le.7\), \(2p\)
times this upper bound is less than \(.01c\). This suffices there.

For \(|v|\le.001\) the smaller balanced coefficient is at least
\(.95\). Put \(x=(100-.95m)_+\).
Restrict to \(|D|\le.005,\ x+.010\le S\le x+.015\).
The excess is at least \(.005\), so
\[
 F_{1,1}(m)\ge 10^{-13}\exp(-(x+.015)^2/(2a^2)).
\]
Indeed the respective densities on these intervals are bounded
below by \(.4\) and \(.4\) times the exponential, and the mass in
\(v\) is \(.001\). On \([.7,125]\) the difference
\((100-.60m)^2-(x+.015)^2\) exceeds \(45\). This follows by
concavity up to \(100/.95\), then monotonicity.
Hence \(2pF_{1,\rho}\) is less than half the displayed lower bound.
Half that bound is at least \(cm^2\) on \([.7,1]\) by substituting
\(x\le99.335\), and on \([1,125]\) by using \(x\le99.05\).
The exponential comparisons follow for example from \(e>2.7\).

For larger \(m\) write \(t=100/m\). In \(Q_{1,\rho}\) at least
one coordinate is nonnegative and the smaller coordinate is
at most \(\rho\). On \(v<0\) it is at most
\(\rho-(1-\rho)|v|^H\), nonpositive for \(|v|\ge .04\).
Thus the fraction where the smaller coordinate can be positive
is at most \(.52\). For \(.22\le t\le .8\) the preceding normal
tail estimate on individual coordinates gives
\(F_{1,\rho}\le 2e^{-(.038m)^2/2}\).
In the balanced integral, Jensen gives the lower bound
\(.001 m^2(.95-t-1/m)^2\), since the mean of the minimum loses
at most \(\mathbb E|Y_1-Y_2|/2\le1\).
This proves (34) in this range. For \(0\le t\le.22\),
\(m>450\), the balanced bound is at least
\(.1m^2(.59-t-1/450)^2\) by restricting to \(|v|\le .1\).
The one-sided upper bound, divided by \(m^2\), is
\[
       .52(.182-t)_+^2+.364/450+2/450^2 .
\]
To get it, bound positive excess by the positive excess of the
smaller mean plus the absolute noise of that coordinate. The
negative excess uses a coordinate of nonnegative mean.
The balanced lower bound divided by \(m^2\) exceeds \(2p\) times
this last upper bound by more than \(.001\) on both subintervals
split at \(.182\). On the first subinterval the difference is concave, so test
both endpoints. On the second it is decreasing. This proves (34).

### 12.5 Entropy comparison and stability

For a probability law \(\nu\) absolutely continuous with respect
to \(G\), write \(h_0=\int \log(d\nu/dG)\,d\nu\) and similarly
\(h_L,h_R\) for the marginal entropies relative to their own
reference laws. We consider finite entropy. Recall the following
elementary facts. For any measurable test \(f\) with finite
exponential integral, \(\mathbb E_\nu f\le h_0+\log\mathbb E_G e^f\),
by Jensen or nonnegativity of entropy relative to the tilted law.
The supremum of the difference over bounded \(f\) equals \(h_0\)
by truncating the log density. The chain rule follows by factoring
the density. Replacing conditional laws by their mixtures reduces
average entropy by convexity of \(x\log x\).

The heat argument in Section 7 gives
\[
                 \mathcal D=h_0-p(h_L+h_R)\ge0.                  \tag{35}
\]
Indeed apply its functional form to the exponentials of \(p\)
times bounded marginal tests, then use the variational formula.
Bounded measurable tests follow by Gaussian convolution and
approximation in Gaussian \(L^1\), extending first from continuous
compactly supported functions by truncation and regularity of finite
Borel measures. Independent auxiliary variables on the two sides
may be integrated out by Jensen before the functional inequality.
For a subset of pairs with \(r_k\le\rho-e\), (35) holds with
\(1/(1+\rho-e)\).

Put \(P_L=\mathbb E_G[P\mid\text{left}]\), and define \(P_R\)
in the same manner. For \(n\ge3\) we have the uniform bounds
\[
\begin{split}
 \mathbb E_\nu(P+P_L+P_R)&\le C(h_0+T),\\
 h_0\ge .24T,\quad \mathcal D\le\delta_0 h_0
   &\ \Longrightarrow\
 \mathbb E_\nu[P-p(P_L+P_R)]\ge c_0 h_0                         \tag{36}
\end{split}
\]
for some fixed \(C<\infty,\delta_0,c_0>0\), and all sufficiently
large \(n\).

Here are the analytic details. Each of \(\sqrt P,\sqrt{P_L},\sqrt{P_R}\)
is uniformly Lipschitz in jointly whitened Gaussian inputs. This
follows from Section 12.3 and the triangle inequality for a weighted
\(L^2\) norm. For a conditional expectation use that norm also over
the independent residual Gaussian in the conditional law, translating
only its predicted mean. The second moments of these square roots
under \(G\) are \(O(T)\) by the trace bound.
For a Lipschitz function \(W\) of constant \(C_1\) on a standard
Gaussian space, one has
\[
 \mathbb E_\nu[(W-\mathbb E_G W)^2]\le C_2(h_0+1) .
\]
For completeness, let \(A,B\) be independent standard Gaussians.
Write \(W(B)-W(A)\) as the integral of the derivative of
\(W(A\cos t+B\sin t)\) on \([0,\pi/2]\). At fixed \(t\) the
velocity is standard Gaussian independent of the input point.
Jensen in \(B\) and in the integration variable bounds the centered
exponential moment at argument \(z\) by
\(\exp(\pi^2 C_1^2 z^2/8)\). Smooth approximation preserves the
bound. Chernoff's inequality on both signs then gives a bounded
exponential moment of a fixed positive multiple of the squared
deviation, by integration of the tail. Apply the entropy variational
bound, also valid conditionally. This proves the first line of (36).

To prove the second line suppose it fails along a sequence
\(n\to\infty\) with \(h_0\ge.24T\) and \(\mathcal D/h_0\to0\).
Use \(e\to0\) so slowly that \(\mathcal D/(e h_0)\to0\).
All subsequent small errors refer to this sequence.
Let \(h_*\) be the entropy on the close pairs, \(h'=h_0-h_*\)
the average conditional entropy on the remaining coordinates
and marks. By chain rule, convexity under mixing, and (35) on
the remaining coordinates given **both** close sides,
\[
 h_L+h_R\le h_{*,L}+h_{*,R}+(1+\rho-e)h',
 \quad h'\le\mathcal D/(pe)=o(h_0).
\]
On the close pairs introduce independent standard reference variables
\[
    Z_k=(U_k+V_k)/\sqrt{2(1+r_k)},\qquad
    W_k=(U_k-V_k)/\sqrt{2(1-r_k)} .
\]
Since \(d_e=o(T)\), applying the entropy test to
\(t(\|Z\|^2+\|W\|^2)\) for fixed \(t<1/2\) and then letting
\(t\uparrow1/2\) gives
\(\mathbb E_\nu(\|Z\|^2+\|W\|^2)\le(2+o(1))h_0\).
On the other hand, nonnegative mutual information for the two
close sides implies
\[
 h_{*,L}+h_{*,R}\le h_*+
 \sum_{\rm close}\left[-\tfrac12\log(1-r_k^2)
             +\tfrac{r_k}{2}\mathbb E_\nu(Z_k^2-W_k^2)\right].
\]
This is the log density ratio of the reference pair law to the
product of its marginals. As the left side is at least
\((1+\rho-o(1))h_0\), it follows that
\[
 \mathbb E_\nu\|Z\|^2=(2+o(1))h_0,\quad
 \mathbb E_\nu\|W\|^2=o(h_0),\quad
 z_k=\sqrt{(1+r_k)/2}\,Z_k,\quad
 \mathbb E_\nu\|z\|^2=(1+\rho+o(1))h_0 .                        \tag{37}
\]

For expectation of any of the three penalties we may now replace
the inputs by the deterministic shifts \(z,z\) on the close sides
plus an independent **full** reference Gaussian, averaging also
over \(z\) from (37), at cost \(o(h_0)\).
First, given the close variables replace the remaining inputs
by their reference law. The conditional concentration estimate
above, applied to the square root, bounds the mean squared deviation
from its reference conditional mean by \(O(h'+1)\) after averaging,
and under the replacement by \(O(1)\). Couple independently
conditionally and use the triangle inequality. Next drop the
\(W\) component of the shift and add fresh reference close
coordinates. This changes a square root by mean square
\(O(\mathbb E_\nu\|W\|^2+d_e)=o(h_0)\). Cauchy–Schwarz on the
difference of squares gives the claimed error since the original
second moments are \(O(h_0)\). Whitenings in this argument have
bounded norms because \(\rho<1\).

For \(P\) the resulting shifts are exactly \(z,z\).
For \(P_L\) conditional Gaussian prediction gives \(z,(r_k z_k)_k\)
as shifts of the two sides, with the original Gaussian covariance
restored by the independent residual. The second shift can be replaced
by \(\rho z\) at squared input cost \(O(e^2\|z\|^2)\).
For \(P_R\) interchange the sides. Equations (32) and (37) and
the same Lipschitz argument now replace the output shifts by their
slow profiles. Averaging over \(a\) can be replaced by integration
in \(v\), with total error \(o(h_0)\). To see this, at fixed \(l\)
the function of \(v\) inside \(F_{r,s}\) has bound and Hölder
constant of order \(1+m(\log l)^2\) for exponent \(H\).
This follows from the Hölder continuity of \(Q\) and the Lipschitz
square root. The weighted Riemann error is
\(O(l^{-1-H}(1+m(\log l)^2))\), including the extra endpoint.
Use (29) and (37). By reflection \(F_{\rho,1}=F_{1,\rho}\).
Combining (33), (34) and (37) gives
\[
 \mathbb E_\nu[P-p(P_L+P_R)]
   \ge c\{K_0(1+\rho)h_0-.8T\}+o(h_0).
\]
Since \(K_0>3.8,\ 1+\rho>1.18,\ h_0\ge.24T\), the lower limit of
this expression divided by \(h_0\) exceeds \(c\).
This proves (36), for example with \(c_0=c/2\), by contradiction.

### 12.6 From entropy to the word bound

If \(j>0\), let \(d\nu=e^{-\beta P}{\bf1}_E{\bf1}_F\,dG/j\).
Its entropy is finite. With \(a=-\log f,\ b'=-\log h,\ c'=-\log j\)
we have
\[
 c'=h_0+\beta\mathbb E_\nu P,\qquad
 a\le h_L+\beta\mathbb E_\nu P_L,\quad
 b'\le h_R+\beta\mathbb E_\nu P_R .
\]
For example, on the left integrate the exponential over the
conditional right law using Jensen, then use the entropy inequality
on \(\nu_L\), which is supported on \(E\).
If \(a+b'\ge .30T\), then \(h_0\ge .24T\) for sufficiently small
fixed \(\beta\), by (35) and the first line of (36).
Thus
\[
 c'-p(a+b')\ge \mathcal D+\beta\mathbb E_\nu[P-p(P_L+P_R)] .
\]
This is at least \(.24\beta c_0T\) if
\(\mathcal D\le\delta_0 h_0\), and at least \(.12\delta_0T\)
otherwise after making \(\beta\) smaller if necessary, by (36).
This proves (27). The case \(j=0\) is immediate.

Here are details ensuring that (27) survives integration and that
the power gained can be used. For either one-sided event in (26)
we have
\[
 f(y)\le C_\tau f(y+x)^{1-\tau}\qquad
                     (0\le x\le1,\ 0<\tau<1) .                 \tag{38}
\]
Change one nearest increment so that all drops on that side increase
by \(x\). This restores all other heights of that arm and leaves
every nonshared test on the arm unchanged. Its squared shift norm
is bounded by Section 7's Fourier argument, since the density of
Section 8.1 has integrable reciprocal. The square root of \(P\)
changes by at most a constant by Section 12.3.
For precision, let \(Q\) denote \(P\) before this translation and
\(Q'\) its value afterwards. In the integral of the \(r\)-th power
of the translated density relative to \(e^{-\beta P}dG\), where
\(r=1/\tau\), the extra factor after changing back to the initial
variables is \(e^{\beta[-rQ+(r-1)Q']}\). It is bounded since
\(\sqrt{Q'}\le\sqrt Q+C\). The remaining Gaussian likelihood
moment is bounded by the shift norm, proving (38) by Hölder.
The same holds on the right. In particular
\(fh\le C_\tau^2(AB)^{1-\tau}\) for \(y\ge t\), by integrating
over \(x\) after raising to power \(1/(1-\tau)\).
Also \(A(0),B(0)\ge c_1 e^{-C_3\beta T}\) by requiring the immediate
drop to exceed one, integrating \(0<y<1\), and applying Jensen to
the conditional mark acceptance probability. That drop has a
fixed positive chance and \(\mathbb E_G P=O(T)\).
Take \(\beta\) sufficiently small for \(C_3\beta<.1\).

Write \(\alpha=-H_G'(q)=1/(\pi q\sqrt{2q-1})\), so
\(.216<\alpha<.218\). In the accounting of Section 7 only insert at
entries with \(x=uv\) in the window
\[
                  .214\le -\log x/T\le .220 .
\]
Other entries still cause the usual erasures. Set \(\lambda=n^\xi\),
choosing \(\xi>0\) small, and choose the threshold by
\(AB=\lambda^2 x^{2q-1}\). This is possible by the preceding bound,
continuity and vanishing at infinity. For small fixed \(\xi,\tau\)
the product \(fh\) is at most \(e^{-.30T}\) on \(y\ge t\) for all
large \(n\), since \(.214(2q-1)>.308\). Now integrate (27), as
in Section 7, to get
\[
 J\le C'_\tau n^{-\eta}(AB)^{p-\tau(p-1/2)}
                    \le \lambda x^q .
\]
The last inequality uses \((2q-1)p=q\) and holds if
\((2p-1)\xi+.220(2q-1)\tau(p-1/2)<\eta\), for large enough \(n\).
The surviving bill income is at least \(2\lambda x^q\)
in conditional expectation. The initial budget is
\(O(n^H\sqrt{\log(2n)})\). This bounds the window contribution
by \(O(n^{H-\xi}\sqrt{\log(2n)})\).

For the two excluded ranges use Section 7 at \(q+t\) and \(q-t\),
respectively, for fixed sufficiently small \(t>0\).
The exponents for \(\mathbb E\sum x^q\) there are bounded by
\(H_G(q+t)+.214t\) and \(H_G(q-t)-.220t\), both strictly below \(H\)
by the derivative formula. Decrease \(\xi\) if necessary, include
the bounded contribution from termination, and apply lexicographic
substitution. This proves Theorem 5. Finally, Hölder at each tree
and the benchmark at \(q=1\) give
\(M_{1+\theta(q-1)}(n)\le n^{\theta(H-\xi)+(1-\theta)/2}\).
Taking \(\theta=1/(1+2\xi)\) makes the exponent \(\theta H\),
so \(s=\theta H<H\) is admissible, proving strictness.

## 13. A quantitative non-Gaussian path

The rest of the proof gives an explicit bound. This is a separate
construction from Section 12. It uses the ordinary hard barriers of
Section 7 at every previously charged site. The change is to the law
of the auxiliary heights themselves.

Treating every terminating decimal as a rational, fix
\[
 H=.44206031590142,\quad q=1.221030157951,\quad
 \rho=\cos(\pi H),\quad p=(1+\rho)^{-1},\quad
 \epsilon=4\cdot10^{-6},\quad T=\log n .
\]
**Theorem 6.** For every finite alphabet and every finite probability
tree in Section 7 the following word bound holds, with the displayed
exponents interpreted exactly.
\[
 s_{26}=\frac{9802023574641397}{22173500000000000},\qquad
 M_{1+s_{26}/2}(n)\le n^{s_{26}},\qquad
 g_*\le \frac{31975523574641397}{54149023574641397}<.5905097 .   \tag{39}
\]
Here and throughout the conversion to \(g_*\) uses the binary word
criterion. We give the proof directly for the word quantity.

We have \(p\ge q/(2q-1)\). We will prove that for the new
path, if \(f,h,j\) denote the two probabilities and the joint
probability at a cut, then for all sufficiently large \(n\),
\[
 -\log(fh)\ge .3126T \quad\Longrightarrow\quad
                  j\le e^{-2.95\cdot10^{-8}T}(fh)^p .           \tag{40}
\]
The estimate is needed only for hard first crossings, though the
pointwise argument also works for more general events of the ordered
heights. There is no claim of an improvement of the unrestricted
Gaussian inequality.

### 13.1 Gaussian notation and a smooth function on the plane

A Gaussian linear variable with coefficient \(c\) means
\(\langle c,X\rangle\) in independent standard Gaussian coordinates.
Use finite projections for a countable orthonormal basis, with
convergence in mean square. Deterministic shifts are vectors with
finite squared Euclidean norm in these coordinates. Equivalently,
given linear observations, a shift of their means has squared norm
equal to the minimum squared norm of a vector realizing it. This is
the squared norm of the associated linear functional on the closed
span of the observations, by orthogonal projection. We use these
descriptions interchangeably. We write \(\|\cdot\|_{\rm HS}\) for
the square root of the sum of squares of the entries of a matrix.

For \(x=(y,d)\) and \(z=y+id\), put
\[
 u(x)=\frac{\Re(z^3)}{4|z|^2},\qquad
 U_\Sigma(x)=\mathbb E\,u(x+N(0,\Sigma)),\qquad
 U=U_{I/20}.
\]
Take \(u(0)=0\). In polar coordinates \(u=r\cos(3\theta)/4\), so
its Lipschitz constant is \(3/4\). For isotropic covariance \(vI\),
\[
 U_{vI}=u(x)H_3(s),\quad s=|x|^2/(2v),\quad
 H_3(s)=\int_0^1 s(1-t)^2 e^{-ts}\,dt
      =1-2/s+2(1-e^{-s})/s^2 .                                 \tag{41}
\]
For example use \(|z|^{-2}=\int_0^\infty e^{-t|z|^2}dt\) in the
Gaussian integral. Completing the square, the mean of the cubic
under the new isotropic Gaussian is the cubic of the new mean.
Change variable to \(2vt/(1+2vt)\). All absolute integrals are
bounded by the first moment of the radius divided by four.
In particular \(|U_{vI}|\le |x|/4\).
For any \(\Sigma\ge vI\) the Hessian norm of \(U_\Sigma\) is at most
\((3/4)\sqrt{2/(\pi v)}\), by differentiating the Gaussian convolution
of a directional derivative once. Hence \(\|D^2 U\|\le 2.68\).

### 13.2 The transformation

Take a centered Gaussian path \(S\) on the real line, modulo an
additive constant, with stationary increments of variance
\(|x-y|^{2H}\). Its Fourier realization has the functions
\(e^{ix\xi}-1\) as vectors in the real space with conjugate symmetry
and measure \(c_H|\xi|^{-1-2H}d\xi/(2\pi)\), where
\(c_H=\pi/(2I(2H))\) and
\(I(b)=\int_0^\infty(1-\cos t)t^{-1-b}dt\). The variance follows by
scaling. Only square-integrable fields and their integrals are used.
One can take the limits of finite Gaussian series in the product
of probability and each finite parameter measure below. Joint
measurability follows by taking a subsequence, and values at any
specified finite set of sites are the ordinary Gaussian variables.

Let \(\varphi(x)=(1-|x|)_+\), \(s=1-2^{2H-2}\), and
\(\kappa=\sqrt{s/(1-s)}\). Use intervals \([j-l,j+l]\) with
real \(1\le l\le n\) meeting the alphabet segment \([0,n-1]\)
and the measure \(d\lambda=dj\,dl/(2l^2)\). Form
\[
 Y_{j,l}=l^{-H}\left(S_j-\frac{S_{j-l}+S_{j+l}}2,\
                   \kappa\,\frac{S_{j+l}-S_{j-l}}2\right).
\]
Both coordinates have variance \(s\) and they are independent by
stationarity and reflection. The new path is
\[
 S'_x=S_x-\epsilon\int l^H\varphi((x-j)/l)\,U(Y_{j,l})\,d\lambda .
                                                                    \tag{42}
\]
We use its values at integer letters. The law is symmetric by
oddness. To enforce a constant mean positive increment in Section 7,
one can use the full line of centers instead of the displayed
restriction. At every letter all additional terms are zero. Thus the
increments at the letters are stationary in law.

The linear analysis sending a Gaussian shift to the shifts of \(Y\)
has operator norm at most \(2.31\) into \(L^2(\lambda)\).
The synthesis sending a scalar function in this space to the
corresponding integral of the scaled tents has shift-norm operator
bound \(\sqrt{1.39}\). The squared shift norm of any one scaled tent
is at most \(1.89\). Here are details with the Fourier convention of
Section 12. The squared norm for a function \(f\) with integrable
Fourier transform is bounded by
\(\int|\widehat f(\xi)|^2|\xi|^{1+2H}d\xi/(2\pi c_H)\) whenever
finite, by Fourier inversion modulo constants. Plancherel in the
center and then dilation bound the squared operator norms respectively by
\[
 \frac{c_H}2\int_0^\infty
  \frac{(1-\cos t)^2+\kappa^2\sin^2t}{t^{2+2H}}\,dt ,
 \qquad
 \frac1{2c_H}\int_0^\infty t^{2H}|\widehat\varphi(t)|^2\,dt .
\]
For the second, apply the analysis calculation to the adjoint in
the shift metric. Extending the ranges to all positive lengths
and all centers only increases the bounds.
Use \(\widehat\varphi(t)=2(1-\cos t)/t^2\).
The three numerical checks, including the single-tent norm, thus
reduce to
\[
 \frac{c_H}2[2+(\kappa^2-1)2^{2H}]I(1+2H),\qquad
 \frac{2}{c_H}(2-2^{2-2H})I(3-2H),\qquad
 \frac4{\pi c_H}(2-2^{1-2H})I(2-2H).
\]
Here \(\int (1-\cos t)^2 t^{-1-b}dt=(2-2^{b-1})I(b)\)
also holds for \(2<b<4\) with
\(I(b)=-I(b-2)/(b(b-1))\), by two integrations by parts.
The arithmetic appendix gives direct bounds for these quantities.

The nonlinear integral as a map \(V\) on Gaussian inputs has
derivative operator norm at most \(2.1\), by factorization through
the two operators above. On changing the input by a vector \(v\),
the derivative changes in Hilbert–Schmidt norm by at most
\(1.18\sqrt{s}\,2.68\cdot2.31\|v\|\). Indeed the analysis rows
are orthogonal with squared norm \(s\), so the squared norm of a
linear combination of the two rows is \(s\) times the squared norm
of its two coefficients. Integrate before applying synthesis. These
bounds also hold for finite orthogonal projections of both input and
output (using inequalities in place of the exact row covariances).
The Gaussian concentration argument in Section 12.5 for a Lipschitz
function gives the expected range bound \(O(n^H\sqrt{\log(2n)})\)
by the union bound, since an increment of length \(k\) in (42) has
Lipschitz constant at most \((1+2.1\epsilon)k^H\). Its difference
from the original increment is centered and has Lipschitz constant
at most \(2.1\epsilon k^H\). Thus the common expected positive
increment at length one is bounded below by a fixed positive
constant, by the same concentration estimate.

### 13.3 Two change-of-variables facts

We give the facts used for likelihood estimates. All formulas are
first in finite independent Gaussian coordinates, with law \(\gamma\).
Write
\(\mathcal L V(x)=\langle x,V(x)\rangle-\operatorname{tr}DV(x)\).
If \(\|DV\|_{\rm op}\le K\), then \(I+tV\) is invertible for
\(|t|K<1\) by contraction, with positive determinant. Moreover
\[
 |\log\det(I+tDV)-t\operatorname{tr}DV|
   \le \frac{t^2\|DV\|_{\rm HS}^2}{2(1-|t|K)} .                  \tag{43}
\]
Use the trace series and bound each trace of power \(k\ge2\) by
\(\|DV\|_{\rm HS}^2 K^{k-2}\). Changing variables by \(I\pm tV\)
in the integral of the standard Gaussian density, then using the
entropy test of Section 12.5, gives for \(t>0,\ tK<1\)
\[
 |\mathbb E_\nu \mathcal L V|
 \le h_\nu/t+\frac{t}{2(1-tK)}
           \mathbb E_\nu(\|V\|^2+\|DV\|_{\rm HS}^2) .            \tag{44}
\]
The same proof holds conditionally on other coordinates, using only
the derivative, trace and output in the chosen subspace. Integrating
uses the conditional entropy in the chain rule.

For translation estimates take an output shift of norm \(b\) in
Gaussian coordinates and conjugate it by \(I-\epsilon V\) for
the map in (42). The resulting input map has the form \(I+W\)
with \(\|W\|\le2b\) and \(\|DW\|_{\rm HS}\le C\epsilon b\) pointwise,
by subtracting the two equations, differentiating, and applying
the derivative difference bound above. Its likelihood relative to
\(\gamma\) has bounded \(r\)-th moment for any fixed \(r>1\) if
\(b\) is small enough depending on \(r\). In fact after changing
variables, the moment is the integral under \(\gamma\) of
\[
 \exp((r-1)[\langle x,W\rangle+\|W\|^2/2-\log\det(I+DW)]) .
\]
Apply (43) and the Gaussian change of variables by
\(I-(r-1)W\). All remaining exponents are uniformly bounded.
The constants are independent of dimension and \(n\).

A smooth function supported within \(1/2\) of the new site \(i\),
equal to one there, has bounded shift norm independently of \(i,n\)
by the Fourier formula. Include its representing shift and the
letter evaluation differences in the finite projections. This
proves (38) with arbitrarily small fixed \(\tau>0\) and some fixed
positive translation width in place of one, for the original hard
barriers on (42). To justify passage to the limit, first note that
each transformed difference of distinct heights has a continuous
law. Along the unit Gaussian direction representing its original
difference the slope is at least \(1-2.1\epsilon\) times the
original standard deviation. This yields a uniform interval mass
bound by length divided by that slope and by \(\sqrt{2\pi}\),
also valid in the limit by convergence in mean square. Thus
threshold probabilities converge by the null boundaries, and the
translation estimate passes to the limit.

### 13.4 A coupling that measures the entropy loss

Let \(P_L,P_R\) be orthogonal projections onto the two Gaussian
observation spaces in independent coordinates. An additional
orthogonal space observed by neither is permitted. Suppose
\(M=I-p(P_L+P_R)\ge0\). For a density of finite entropy \(h_0\)
and the marginal entropies \(h_L,h_R\) there exists a coupling of
\(X\sim\nu\) and \(G\sim\gamma\) such that, writing \(e=X-G\),
\[
 \tfrac12\mathbb E\|e\|^2\le h_0,\qquad
 \tfrac12\mathbb E\langle e,Me\rangle
       \le\mathcal D:=h_0-p(h_L+h_R).                           \tag{45}
\]
In particular this also proves the entropy inequality in our
Gaussian applications.

For a proof, first assume the density is smooth, bounded above
and below by positive constants with bounded first two derivatives.
Write a standard Gaussian as the endpoint of \(N\) independent
steps \(g_j/\sqrt N\) with \(g_j\) standard, and weight the walk by
this density of the endpoint. Given the past, write \(v_j\) for
the conditional mean of \(g_j\). The expected conditional entropy
of \(g_j\) equals \(\mathbb E\|v_j\|^2/2+O(N^{-2})\).
Indeed the conditional density relative to \(\gamma\) is
proportional to \(f(x+g/\sqrt N)\) for a Gaussian average \(f\)
of the terminal density. Expanding at \(x\) shows that this
normalized density differs from
\(\exp(a\cdot g-\|a\|^2/2)\), \(a=\nabla\log f(x)/\sqrt N\),
by at most \(C(1+\|g\|^2)e^{C\|g\|/\sqrt N}/N\).
Its relative entropy to that shifted Gaussian is \(O(N^{-2})\)
by \(\log y\le y-1\) and integration. Centering at the exact
mean can only reduce the error. This also works for a projected
walk since its weight is the marginal density of its endpoint.
Its conditional means are the projections of \(v_j\) averaged
given the projected past. By Jensen and the entropy chain rule,
\[
 \sum_j\mathbb E\|v_j\|^2=2h_0+o(1),\qquad
 \sum_j\mathbb E\langle v_j,Mv_j\rangle\le2\mathcal D+o(1).
\]
The residual steps \(g_j-v_j\) have joint relative entropy
\(O(1/N)\) to independent standard Gaussians, by the triangular
change and the same conditional estimate. Their normalized sum
converges in law to a standard Gaussian by the entropy variational
inequality on bounded tests (use small positive and negative
multiples). The difference of the two endpoints is
\(\sum v_j/\sqrt N\). Cauchy–Schwarz followed by a weakly convergent
subsequence gives (45), since the nonnegative quadratic costs are
lower semicontinuous.

For general densities, truncate above and below and normalize.
These operations converge in \(L^1\) and in entropy by integrability
of the positive part of density times log density. At fixed
truncations smooth by convolution, keeping uniform bounds before
renormalization. Marginal entropies are lower semicontinuous by
the variational formula. Tightness and passage to the limit
therefore prove (45). The argument also gives the conditional
version with averaged conditional entropies, by keeping the
conditioning variable fixed during the walk. In detail one may
approximate that variable by finite measurable partitions increasing
to its Borel field, couple on each cell and pass to a subsequence
of joint laws. The conditional and projected conditional entropies
converge by the variational formula on the increasing fields, or by
approximating bounded test functions there. The reference Gaussian
remains independent of the conditioning variable in the limit.

If the observation projections preserve a decomposition into
orthogonal groups of coordinates, the full \(\mathcal D\) is at
least the sum of the averaged conditional deficits of the successive
groups in any fixed order. This follows by the chain rule as in
Section 12.5, conditioning on both preceding sides in each marginal
bound. For an individual group in which the maximal correlation
is \(r\le\rho\), its averaged conditional entropy is at most its
deficit divided by \(p(\rho-r)\) when \(r<\rho\), by (35) with
that group's correlation.

## 14. Periodic coordinates at a cut

Hereafter the cut is fixed. All errors are uniform in the cut.
The original path (42) and the positions tested by the word tree
are unchanged. The periodic coordinates are used only to estimate
probabilities.

### 14.1 A small change of Gaussian law

Use the two normalized drops from \(i\) at distances \(e^t\).
Their kernels \(K,L\) and transforms are given by (28), valid also
at real distances. Set
\[
       P=T+112,\qquad I_0=[-24,T+2].
\]
In this part \(P\) denotes a period. On the circle of length \(P\)
periodize both kernels by summing their translates by multiples of
\(P\). Their Fourier multipliers are the same transforms at
\(\omega=2\pi k/P\), by integration of the translates. They are
positive definite in the two-component sense by (28). The real
orthonormal convention uses one constant and a cosine and a sine
of each positive frequency in Lebesgue \(L^2\). A complex multiplier
with conjugate symmetry acts by the corresponding real matrix.
The variance per unit length of an orthogonal band is its number
of real modes divided by \(P\).

On \(I_0\), the relative trace norm of the covariance change is
less than \(10^{-13}\), uniformly for every finite observation.
Here relative means after whitening by the original covariance.
Indeed pass to normalized sum and difference of the two arms.
The two kernels are mixtures of exponentials with rates
\(H,k-H\), and the coefficients in each mixture are nonnegative
and sum to at most two. This follows by also expanding
\(1-(1+x)^{2H}\) in \(L\).
For a term \(e^{-\lambda|t|}\), the aliases on \(I_0\) are two
rank-one terms using \(e^{-\lambda(t-\inf I_0)}\) and
\(e^{-\lambda(\sup I_0-t)}\), with coefficient
\(e^{-86\lambda}/(1-e^{-P\lambda})\).
Each function, extended by reflection at its maximum, has squared
shift norm at most
\[
             (\lambda+H^2/\lambda)/((1-\rho)H)
\]
by (28), Cauchy–Schwarz and Plancherel. This estimate is valid for
restriction to any observation set, since restriction decreases the
minimum norm. Multiply by twice the alias coefficient, which gives
a bound maximal at \(\lambda=H\). Summation over both components
gives the stated estimate.

Use the periodic law for the window. Outside it keep the original
conditional law given this window, using independent Gaussian
residual coordinates. Concretely split every original observation
into its projection on the closed window span and its residual,
replace only the window variables and keep the same regression
coefficients by mean-square limits. The preceding norm comparison
ensures convergence and changes every squared analysis norm by
a relative factor at most \(1+10^{-13}\).
In both directions the likelihood on finite observations has uniformly bounded
\(10^{11}\)-th moment. For a finite observation diagonalize the
whitened covariance. For an eigenvalue \(1+x\) the moment of
order \(r\) is
\[
 (1+x)^{-r/2}\{1-rx/(1+x)\}^{-1/2}.
\]
The product is bounded by the sum bound on \(|x|\) and
\(r|x|\le .02\), also with the ratios reversed. Thus for any event
whose negative log probabilities are \(a,\tilde a\) in the two laws,
\[
 (1-10^{-11})\tilde a-O(1)\le a\le
                 (\tilde a+O(1))/(1-10^{-11}).                  \tag{46}
\]
The inequalities extend from finite-dimensional cylinder events to
their sigma field by approximation in the sum of the two probability
measures. A countable dense set of times suffices by mean-square
continuity. Keeping the same conditional law outside the window
preserves the inequalities, by Hölder or by retaining the independent
residuals in each finite observation.

### 14.2 Lifting the transformation

In the new law realize all observations using the independent
standard Gaussian modes on the circle and the residual coordinates.
They give the actual Gaussian path modulo its value at the cut.
We work in coordinates of the drops, so that subtraction of a tent
in (42) subtracts the corresponding shift of the drops. We need to
realize the correct transformed drops only in the window. At
distance at least \(e^{-24}\) and at most \(e^{T+2}\) these include
all the positive integer distances required for the insertion.

Separate the intervals intersecting \([i-e^{-24},i+e^{-24}]\)
from the rest. Call the former crossing intervals, including a
small padding on both sides. For all other intervals lift the
synthesis to the circle by the minimum-norm extension of its window
values. This is a linear operation by orthogonal projection. Its
operator norm from \(L^2(\lambda)\) is at most \(1.18\) by the
global estimate and Section 14.1. The two output arms of the resulting
nonlinear map depend on their own arm alone **on the window**.
To make them do so on the entire circle we are free to extend each
arm by the minimum-norm extension for its *one-arm* covariance
separately. In this case use the slightly larger synthesis bound
\[
         1.18\sqrt{(1+\rho)/(1-\rho)}<1.42 .                    \tag{47}
\]
Indeed on both arms the sum of the separate squared norms is at most
\(1+\rho\) times the joint squared norm, and the joint norm of two
extensions is at most \(1/(1-\rho)\) times their summed squared
norms, by the block comparison. Use this separate extension. Denote
this part of the nonlinear vector field by \(V_0\).

For the crossing part write \(t=\log l,\ z=(j-i)/l\), so the measure
is \(dt\,dz/2\). For \(|z|\le1\) let \(g_{t,z}\) be the periodization
of the normalized drop shift of one tent on the full line of
log distances. Its components at \(t+u\), before periodization, are
\[
 e^{-Hu}\big(\varphi(-z)-\varphi(-z-e^u),\
             \varphi(-z)-\varphi(-z+e^u)\big).                  \tag{48}
\]
Correct the periodization to give exactly the desired values on
\(I_0\) by subtracting all aliases there, multiplied by a cutoff
equal to one on \(I_0\) and decreasing linearly to zero within one
of each end. This correction has shift norm less than \(10^{-12}\)
per tent and synthesis operator norm less than \(10^{-12}\)
uniformly in \(T\). To see this, both (48) and its first weak
derivative are bounded in each component by
\(4e^{-H|u|}\) by the Lipschitz property of the tent.
At the two extended ends the distances to the first aliases are at
least \(87+t\) and \(109+T-t\), with exponential decay farther into
the window and a geometric sum factor below two. The squared
periodic shift norm is bounded by the sum of the squared function
and derivative norms divided by \((1-\rho)H\) by (28). Integrating
these exponential bounds in the window and in \(0\le t\le T\)
even gives the asserted operator bound by Hilbert–Schmidt norm.
For the padding \(|z|>1\) simply use joint minimum-norm extension
from the window. Its total measure is at most \(e^{-24}\).
Designate the crossing nonlinear field including the corrections
and padding by \(V\). The synthesis norm for this part is less than
\(1.20\), as verified below.

Let \(F=I-\epsilon(V_0+V)\), \(F_0=I-\epsilon V_0\).
On the required observations \(F\) implements (42) exactly, and
\(F_0\) preserves separate measurability on the two arms. The choices
outside the window do not change these facts. Consequently the two
events read from the transformed path can be regarded as functions
of the separate Gaussian arms in the law of
\[
                             F_0^{-1} F(X).                      \tag{49}
\]
We will use changes of variables only in finite-coordinate
projections. In (47) separate extensions are taken on the two
whitened arms with the same frequency cutoff, so the side
measurability is exact there as well.

### 14.3 The frequency multipliers

Write \(K_\omega=\widehat K(\omega)\),
\(r_\omega=\rho/\cosh(\pi\omega)\),
\(a_\omega=\sqrt{K_\omega(1+r_\omega)/2}\),
\(b_\omega=\sqrt{K_\omega(1-r_\omega)/2}\).
From independent modes \(Z,W\) the two fields have multipliers
\((a_\omega,b_\omega)\) and \((a_\omega,-b_\omega)\).
After whitening a side these rows are divided by \(\sqrt{K_\omega}\).
Projection onto that row is denoted by \(P_L\) or \(P_R\).
On this pair the two eigenvalues of \(M=I-p(P_L+P_R)\) are
\[
            \chi_\pm(\omega)=p(\rho\mp r_\omega).
\]
On residual coordinates the eigenvalue is one.
In addition to the two analyses \(Y\), use \(B\), the Gaussian
linear functional with vector \(g_{t,z}\) in shift coordinates.
The ideal periodic analyses use the circle drops at all three
distances, regardless of whether they are on the window.
They coincide with the actual \(Y\) except where at least one
distance is below \(e^{-24}\), a set of measure at most \(3e^{-24}\).
In the leading term of the density calculation we can use
\(|z|\le1,\ 0\le t\le T\), these ideal analyses and uncorrected
\(g_{t,z}\), with the error estimated in Section 15.

Here are explicit \(3\)-by-\(2\) matrices \(F_j(z,\omega)\) of the
three analyses. The index \(j=0,L,R\) indicates use of the whole
Gaussian input, its projection onto the left, or onto the right.
For \(h=H+i\omega\), write
\[
 u=(1-z)^h,\quad v=(1+z)^h,\quad d_\pm=(\pm z)_+^h,\qquad
 A=\frac{(1-z)^{1-\bar h}-2(-z)_+^{1-\bar h}}
             {\bar h(1-\bar h)},\quad
 B'=\frac{(1+z)^{1-\bar h}-2z_+^{1-\bar h}}
             {\bar h(1-\bar h)} .
\]
A complex power at zero with positive real exponent is zero.
In this display and the following matrix definitions abbreviate
\(a_\omega,b_\omega,K_\omega,r_\omega\) by \(a,b,k,r\).
Let \(U=(u/2-d_-,\kappa u/2)\) and
\(V'=(v/2-d_+,-\kappa v/2)\) be columns. Then
\[
 F_0=\begin{pmatrix}a(U+V')&b(U-V')\\
           (A+B')/(2a)&(A-B')/(2b)\end{pmatrix},\quad
 F_L=\binom{U+rV'}{A/k}(a,b),\qquad
 F_R=\binom{V'+rU}{B'/k}(a,-b).                                \tag{50}
\]
Subscripts on \(F_j(z,\omega)\) in multiplier formulas distinguish
them from the maps of Section 14.2. The first two rows follow by
the three log-distance translations. In the last row the Fourier
pairing uses the integral of (48) times \(e^{i\omega u}\).
Splitting the piecewise linear tents at the knots and integrating
gives \(A,B'\) (equivalently integrate the ramps
\(\min(x,c)x^{-1-\bar h}\), giving
\(c^{1-\bar h}/(\bar h(1-\bar h))\)).
Duality with the two arm multipliers gives the last row in (50).

The first-row squared operator norm is at most \(.351\), the
last-row squared norm at most \(1.39\), on the full circle with
spatial measure \(dt\,dz/2\). One way to see both bounds is to work
first on the entire line of log distances. The same-arm span there
is the whole spectral space, by Fourier uniqueness and positivity
of the spectral weight. Both arms together span the original
Gaussian coordinates generated by the drops on the real line.
The first-row analysis and the adjoint to the tent synthesis are
restrictions to the intervals containing the cut of the full
physical operators of Section 13.2. For the first row omit the
\(\kappa^2\) term in that calculation. Thus their norms have the
claimed bounds. By Plancherel the bounds apply to the multipliers
at almost every frequency, hence everywhere by continuity.
Sampling the frequencies preserves them on the circle. This also
proves the synthesis estimate used in Section 14.2 after adding
the negligible corrections and padding.

At any fixed \(z\), the limiting one-point covariance of the
unprojected triple as \(T\) grows is the real-line covariance. Its
upper block is \(sI\), its last diagonal entry at most \(1.89\),
and the two covariances with the last entry are \(1,0\), by
evaluation on the tent. Convergence is uniform in \(z\). For the
upper block use the periodized covariance directly. When a log
distance is unboundedly negative the corresponding coefficient
tends uniformly to zero, and otherwise the alias estimates apply.
For the last entry, the summands are bounded by
\(C(1+\omega^2)^{-1}\) by (28) and (50), giving uniform tails
and uniform convergence of the Riemann sums on compact frequency
intervals. The mixed covariances follow by Cauchy–Schwarz on
tails or by evaluating (48).

### 14.4 Finite-dimensional passage

All entropy comparisons below can be made in finite-dimensional
projections. Keep equal finite frequency cutoffs on both circle
components, and a finite initial segment of an orthonormal basis on
the residual coordinates. Project both the inputs and the outputs
of the nonlinear fields. On each fixed window the linear analyses
converge in mean square, also when integrated on the finite parameter
space. The Lipschitz bound and synthesis bounds give convergence in
mean square of the shifts of the required observations. The Galerkin
maps \(F_0\) preserve separate arm measurability, since the projection
commutes with the two arm projections. Their inverses exist by the
derivative bounds below. The actual new height differences have no
atoms under the changed law by (46) and Section 13.3. Thus cylinder
threshold event probabilities of the original transformation are
limits of the finite ones before applying (49). Only those probabilities
are used. At fixed size, every limiting nonzero probability can be
approximated to arbitrary relative accuracy before taking \(n\to\infty\).
Events of zero joint probability already satisfy the upper estimate.

More formally, if the desired estimate fails along any sequence
with \(n\to\infty\), take these projections sufficiently large
separately for each member that all three log probabilities have
error less than one and all traces used below have errors tending
to zero after normalization. The fixed-\(n\) trace convergences
follow from convergence of the defining Gaussian linear variables
and dominated convergence on the finite integration space. Norm
bounds hold even before passage to the limit. Consequently all
asymptotic arguments below take place on finite Euclidean spaces.
There is no infinite-dimensional determinant in the argument.

## 15. The first-order term in the entropy calculation

Use \(x\) for independent Gaussian coordinates, and \(\gamma\)
for their law. Define the negative log density ratio \(\Phi\) of
(49) relative to \(\gamma\). With \(D\) now denoting differentiation,
write
\[
 F^{-1}F_0(x)=x+g(x),\quad g=\epsilon V+R_1,\qquad
 \Phi=x\cdot g+\|g\|^2/2-\log\det(I+Dg).
\]
Here \(V\) is precisely the crossing part, independent of the
complexity of the separate changes of coordinates. If \(E,F'\)
are the separate events in (49), let
\[
 (\tilde f,\tilde h,\tilde j)=\mathbb E_\gamma e^{-\Phi}
            ({\bf1}_E,{\bf1}_{F'},{\bf1}_{E\cap F'}).
\]
Take \(\nu\) proportional to \(e^{-\Phi}{\bf1}_{E\cap F'}d\gamma\).
Denote by \(\nu_L^+,\nu_R^+\) the completions of its marginal laws
by the original conditional Gaussian law on the orthogonal
complement. All entropies are finite since the finite transformations
are Lipschitz with Lipschitz inverses and bounded derivatives and
inverse derivatives. Just as in Section 12.6, for the three negative
logs \(\tilde a,\tilde b,\tilde c\) we have
\[
 \tilde c=h_0+\mathbb E_\nu\Phi,\qquad
 \tilde a\le h_L+\mathbb E_{\nu_L^+}\Phi,\qquad
 \tilde b\le h_R+\mathbb E_{\nu_R^+}\Phi.                         \tag{51}
\]
These marginal bounds also follow by testing the likelihood on
a probability law supported on the desired event.

Set \(N=\max(T,h_0/.264)\), \(d=\mathcal D/N\).
We will take \(L^2\) norms over a probability measure and the
applicable integration variables, divided by \(\sqrt N\) when
specified as normalized. All three laws have entropy at most
\(.264N\). The following estimates are valid for any of them.
Small terms tend to zero along the sequence of Section 14.4.
Write
\[
             W=\int_{0}^{T}\int_{-1}^1
                      \{B U(Y)-\partial_1 U(Y)\}\,\frac{dz\,dt}{2}
                                                                    \tag{52}
\]
with the ideal circular analyses of Section 14.3 (here \(W\)
denotes a functional, not a Fourier coordinate). Then
\[
 \frac1N|\mathbb E(\Phi-\epsilon W)|
 \le 12\epsilon^2+20\epsilon\,h_{\rm hi}/N +o(1),\qquad
           |\mathbb E W|/N\le2.4+o(1).                         \tag{53}
\]
The entropy \(h_{\rm hi}\) is the average conditional entropy in
frequencies above \(.20\) and all residual variables, given the
rest, for the law under consideration.

Here are the error details. A linear output of operator norm \(K\)
and squared Hilbert–Schmidt norm \(vN\) has normalized root mean
square at most \(\sqrt v+K\sqrt{.528}\) by (45).
For the crossing \(Y\) this is at most \(2.73+o(1)\), and for
the tent pairing at most \(2.26+o(1)\), by the physical estimates
and Section 14.2. For the ideal \(Y\) one can use the same analysis
bound by the restriction and sampling argument of Section 14.3.
This proves the second bound of (53) using (41).

Let \(D_0=V_0+V\). Its derivative norm is below \(4.56\) and
\[
 \|DD_0(x+w)-DD_0(x)\|_{\rm HS}\le 12\|w\|.
\]
Indeed the two synthesis norms sum to at most \(2.62\), the analysis
norm is at most \(2.31\), the row pair norm is below \(.735\),
and the Hessian bound is \(2.68\). The very small covariance change
in Section 14.1 is included in these outward bounds. In particular
the contractions needed above are valid.
The normalized root mean squares of \(V,DV\) (using Hilbert–Schmidt
norm for derivatives) are at most \(.82,.67\), up to \(o(1)\).
Since
\[
 g=\epsilon V+\epsilon(D_0(x+g)-D_0(x)),
\]
we get normalized root mean square bounds \(.83\epsilon\) on \(g\)
and \(3.8\epsilon^2\) on \(R_1\). Differentiating the equation gives
\[
 \|DR_1\|_{\rm HS}
    \le\epsilon(4.56\|Dg\|_{\rm HS}+12\|g\|),\qquad
 \|DR_1\|_{\rm op}\le\epsilon(4.56\|Dg\|_{\rm op}+9.12).
\]
Thus the normalized root mean squares of \(Dg,DR_1\) are bounded
by \(.68\epsilon,14\epsilon^2\), and the operator norms are below
\(15\epsilon,10\epsilon\) (use \(\|DV\|_{\rm op}\le 1.20\cdot
.75\cdot2.31\)). These bounds suffice in (43).
In \(\mathcal L R_1\) the frequencies up to \(.20\) have normalized
dimension at most \(.128+o(1)\) and normalized coordinate root
mean square at most \(\sqrt{.128}+\sqrt{.528}+o(1)\).
Cauchy–Schwarz bounds the expected normalized contribution in
absolute value by
\[
 ((\sqrt{.128}+\sqrt{.528})\cdot3.8+\sqrt{.128}\cdot14)
                  \epsilon^2+o(1).
\]
For the remaining coordinates use (44) with \(t=1/(20\epsilon)\).
The quadratic error in that estimate is at most
\((3.8^2+14^2)\epsilon^3/20\).

Finally \(\mathcal L V\) can be replaced by (52).
The trace integrand is the derivative of \(U\) applied to the two
linear rows paired against the tent shift vector. For ideal analyses
the two pairings converge uniformly to \(1,0\) by Section 14.3.
The alias correction changes the analysis of tent pairings by
Hilbert–Schmidt norm and operator norm less than \(10^{-12}\)
and the trace integrand by at most \(10^{-12}\) up to vanishing
projection error. On padding and off-window exceptions of measure
at most \(4 e^{-24}\), each analysis restricted to the exception has
operator norm bounded by its Hilbert–Schmidt norm, at most
\(\sqrt{2\cdot4e^{-24}}\) for each of the vector and scalar analyses.
Use (45) on that set and Cauchy–Schwarz on the product there.
The total normalized expectation error in this replacement is less
than \(10^{-8}+o(1)\). Combining the bounds proves (53).

In particular (46), (51) and (53), with \(h_{\rm hi}\le h_0\),
show that \(-\log(fh)\ge.3126T\) implies \(h_0\ge.264T\)
for all sufficiently large \(n\). Otherwise \(N=T\), and
\(p(\tilde a+\tilde b)\le .264T+2p(2.4\epsilon+12\epsilon^2+
20\epsilon\cdot.264)T+o(T)\), contradicting (46).
Hence we may use \(N=h_0/.264\) from now on.
Define
\[
  \mathcal W=\frac1N(\mathbb E_\nu W
        -p\mathbb E_{\nu_L^+} W-p\mathbb E_{\nu_R^+} W).
\]
By (45) and the chain rule the high entropy of the joint law
is at most \(\mathcal D/.0259\). This uses
\(\chi_+(.20)>.0259\). The high entropy of either completion is
at most the same, by projection and mixing. Therefore
\[
 \frac{\tilde c-p(\tilde a+\tilde b)}N
              \ge .991 d+\epsilon\mathcal W-33\epsilon^2-o(1).  \tag{54}
\]
If \(d\ge .00004\) this alone suffices by (53). We may assume
\(0\le d\le .00004\). Also all three log probabilities are
\(O(N)\) with \(\tilde c\le.265N+o(N)\), by (51) and (53).
Thus (46) loses less than \(10^{-10}N+o(N)\) on return to the
original probabilities.

## 16. Separating the frequency bands

Use low frequencies \(|\omega|\le a=.04\), middle
\(a<|\omega|\le b=.20\), and high frequencies above \(b\)
including the auxiliary residuals. Let \(d_1,d_2\) be respectively
the middle and high averaged conditional deficits divided by \(N\),
in this order of revelation. In particular \(d_1+d_2\le d\).
We use the following two spatial norms. Index \(J\) means use the
whole input and average over \(dz/2\) on \([-1,1]\). Index \(S\)
means additionally average over the two side projections \(L,R\).
For example, if the cost on the projected sides is \(g_L,g_R\),
their average contributes with coefficient \(-2p\) to the comparison.
For random fields norms also include probability, and time integration
is \(dt/N\) over the indicated part of the period. The interval of
integration for the cost is \([0,T]\), and using the whole period
for an upper bound on a squared norm is permitted. Numerical
inequalities on these norms below allow \(o(1)\) from the limiting
frequency integrals. The arithmetic details for the tables and the
only nonlinear scalar comparison are given after the proof.

### 16.1 Operator bounds and averaging

Let \(Y_j,B_j\) denote application of the top two rows, respectively
the last row, of (50) to the actual coordinates. For each index \(j\)
and cutoff \(c\) put
\[
 \begin{pmatrix}C_j(c)&h_j(c)\\h_j(c)^t&v_j(c)\end{pmatrix}
        =\int_{-c}^c F_j(z,\omega)F_j(z,\omega)^*
                                                    \frac{d\omega}{2\pi}.
                                                                    \tag{55}
\]
The finite sum uses \(1/P\) times the sum over these frequencies.
The limiting formula is uniform in \(z\) on the closed interval by
continuity (all powers vanish at the corresponding zero endpoints).
Conditioned on modes up to \(c\), completing higher modes with
independent Gaussian coordinates replaces the integrand in (52)
for index \(j\) by
\[
 G_{c,j}(x,y)=y\,U_{\Sigma_j}(x)-h_j(c)\cdot\nabla U_{\Sigma_j}(x),
 \quad \Sigma_j=(s+.05)I-C_j(c),                                \tag{56}
\]
where \(x=Y_{j,\le c}\) and \(y=B_{j,\le c}\) are the projected
low inputs, a two-vector and a scalar. In the side cases first
complete orthogonal to the side row on all modes. Indeed the
unprojected remaining covariance with the last input is
\((1,0)^t-h_j\), so Gaussian integration by parts gives (56).
The finite covariance formulas have uniform \(o(1)\) errors as
explained in Section 14.3. The positive smoothing \(.05I\), the
Lipschitz bound and normalized second moments show that replacing
them by the limiting formulas costs \(o(1)\) in normalized expectations.
We use the same notation for finite and limiting cutoffs.

For a coupling error \(e\) in a band furnished by (45), the bounds
on the analyses of that error are
\[
 \|\Delta Y\|_i\le A_i\sqrt{2d_l/g_l},\qquad
 \|\Delta B\|_i\le B_i^*\sqrt{2d_l/g_l},\qquad
 \begin{array}{c|cc}
 i&A_i&B_i^*\\\hline
 J&.78&1.18\\
 S&.84&.91
 \end{array},\qquad (g_1,g_2)=(.00120,.0259).                 \tag{57}
\]
The band index \(l\) is 1 or 2. To see this, consider the symmetric
and antisymmetric columns of (50). In spatially averaged squared
norms the mixed entry vanishes by reflection for either \(J\) or
\(S\). The first and last rows have the norm bounds of Section 14.3.
The middle row for \(J\) has squared column norms
\[
 \frac{\kappa^2K_\omega(1\pm r_\omega)}4
 \left(\frac{2^{2H}}{1+2H}\mp
 \int_0^1(1-z^2)^H\cos\left(\omega\log\frac{1+z}{1-z}\right)dz\right)
                        \ \le\ .248,\ 1.68
\]
respectively, by the arithmetic bounds below. Thus the first two
rows together have squared norms at most \(.599,2.031\).
For side averaging the two squared norms \(v_+,v_-\) become
\(((1\pm r_\omega)^2v_\pm+(1-r_\omega^2)v_\mp)/4\).
The \(\chi_+\) eigenvalue is at least \(g_l\) in the indicated band
and \(\chi_-\ge .153\). These facts prove (57) by Plancherel.
The squared norm of the top two rows on just one projected side is
also at most \(1.32\), by taking the norm on the unit side row.

For \(c=a,b\) the arithmetic bounds on (55) include
\[
\begin{array}{c|cc|cc}
 &\|C(a)\|_{\rm op}&\|C(b)\|_{\rm op}&
             \|h(a)\|_2&\|h(b)\|_2\\\hline
 J&.032&.1515&.025&.125\\
 S&.032&.1515&.017&.084
\end{array}                                                       \tag{58}
\]
where the matrix-norm estimates are pointwise and the last two
columns are spatial root mean squares. Pointwise \(|h_j(a)|\le.053\)
on every row.

### 16.2 Low coordinate estimates

Denote the real orthogonal coordinate fields up to \(a\) by \(Z,W_-\),
in the sum and difference directions. Define
\[
       m(t)=a_0 Z(t),\qquad w(t)=b_0 W_-(t).
\]
These use the *zero*-frequency factors. Everywhere below \(X=\sqrt d\)
in scalar error bounds. Normalized space-time norms for these fields
are over the full circle unless specified. We have
\[
\begin{array}{ll}
 \|m\|\le1.172,\qquad \|w\|\le W_*=.143+3.26X,&
 \|(|w|-.4)_+\|\le S_*=.0045+3.26X,\\
 \|m'\|\le M'=.00396+2.49X,&
 \|w'\|\le W'=.00331+.14X.
\end{array}                                                       \tag{59}
\]
Indeed the entropy exponential test on \(.486\) times the squared
sum coordinates up to cutoff \(c\) gives the bound
\((.264-c\log(.028)/(2\pi))/.486\) for their normalized
mean squared norm. This is below \(.591\) at \(a\) and \(.778\)
at \(b\). The comparison covariance on sum and difference
coordinates has losses \(\chi_\pm\). On \([0,a]\) they are at
least \(.75\omega^2\) and \(.305\), respectively, and on
\([0,b]\) the second is at least \(.280\).
For the quadratic bound note that \((1-\operatorname{sech}x)/x^2\)
is decreasing for positive \(x\), by
\(x\tanh x\le x^2\le2(\cosh x-1)\).
Use (45) on the full law. The reference variance for the low
coordinate field at a point is \(a/\pi+o(1)\), and for its derivative
\(a^3/(3\pi)+o(1)\). The normalized mean square is at most this
variance up to \(o(1)\). These facts give (59), including the
excess bound by the 1-Lipschitz property of the absolute excess
and the ordinary scalar Gaussian tail integral with variance
\(b_0^2 a/\pi\). Similarly the normalized mean squared norm of the
difference coordinates through \(b\) is at most
\((\sqrt{b/\pi}+\sqrt{2d/.280})^2<.073\).
Consequently for the cutoff \(b\)
\[
   \|B_{J,\le b}\|\le1.10,\qquad \|B_{S,\le b}\|\le.85.         \tag{60}
\]
Use \(1.39\) as a squared multiplier for each column on the whole
input and \(.83,.70\) for the two columns on averaged sides.

For a lower estimate on \(\|m\|\), let \(H'\) be the conditional
entropy off the low modes. Then \(H'/N\le d/.00120\). The mutual
information identity of Section 12.5 on the low pairs gives
\[
 \frac{\mathbb E\|Z\|_{\rm coord}^2}{N}
 \ \ge\ .528-1680d-.00242\,T/N
        +.99\{.04 T/(\pi N)-2\sqrt{.04/\pi}\,2.6X\}-o(1).     \tag{61}
\]
Here the numerator uses the unnormalized Euclidean coordinate norm,
equal to the unnormalized integrated squared field by Parseval.
In detail the loss from \(H'\) is at most \(2d/.00120\), and the loss from the deficit in the two marginal entropies is
\(2d/(p\rho)\). The determinant term is at most
\(-\log(1-\rho^2)\,aT/(\rho\pi N)+o(1)\). Each low difference
coordinate enters positively with factor at least
\(r_a/\rho>.99\). Its total normalized energy is bounded below
by that of the reference difference field minus twice the product
of the reference root mean square with the displacement bound from
(45). This gives the brace in (61).

We only need this lower bound over \(0\le t\le T\), which loses at
most \(112\cdot 2.75 X+o(1)\) from the normalized squared norm
of \(m\) itself. In fact the reference part in the coupling
of (45) on the missing interval of length 112 has normalized
squared norm \(o(1)\). For a periodic real function \(f\),
\(\sup f^2\le P^{-1}\int f^2+(\int f^2\int (f')^2)^{1/2}\),
since total variation is at least twice the oscillation.
Apply this to the displacement in the sum field and take expectations.
After multiplication by \(a_0^2\) the product term divided by \(N\)
is at most \(a_0^2\sqrt{.528\cdot 2d/.75}\).
These arguments keep the volume factor \(T/N\) in any positive
lower bound coming from the count of modes.

### 16.3 Removing high frequencies

Compare the actual expectation of each of the three terms in
\(\mathcal W\) to its version with high frequencies completed by
independent reference Gaussians above \(b\).
Split the divergence (52) according to low-through-\(b\) and high
coordinates. The absolute normalized expectation of the high
divergence is at most
\[
       D_i\sqrt{2d_2/g_2}+1.4\,d_2/g_2 ,
\quad
 D_J=\sqrt{1.39(.54\cdot .75^2+2.08^2/16)},\quad
 D_S=.77\sqrt{1.39(.54\cdot .75^2+1.91^2/16)} .                \tag{62}
\]
Indeed use (44) with the high conditional entropy. Optimizing that
inequality gives \(\sqrt{2hV_2}+Kh\) when \(V_2\) is the expected
sum of squared vector and derivative norms. The derivative operator
norm on the full crossing field of the ideal model is at most
\(1.18\cdot .75\sqrt{2.032}<1.4\). Its square Hilbert–Schmidt
bound uses the common row variance at most \(.54\) up to a
vanishing error. The root mean square of the unprojected analysis
is at most \(\sqrt{1.08}+\sqrt{2.032\cdot .528}<2.08\).
For the two side completions it is at most
\(\sqrt{1.08}+\sqrt{1.32\cdot .528}<1.91\), using (45) on the
marginal law and the independent Gaussian completion.
The high conditional entropy for the whole law is at most
\(Nd_2/g_2\). For the two side completions its average is at most
\((1+r_b)/2\) times this upper bound by (35) in that band and
mixing after conditioning on both preceding sides.
The square root of this factor is below \(.77\).
The high divergence has mean zero on replacement by reference
high coordinates. Finite projection versions of (52) differ from
the divergence only by the vanishing trace errors already described.

The remaining divergence has integrand
\(B_{\le b}U(Y)-h(b)\cdot\nabla U(Y)\) before completing the high
modes. In a side completion, first condition on the side information
through \(b\), averaging over the orthogonal completion.
For precision, the low divergence in this case can be split along
the projected side and its orthogonal complement, since the side
projection commutes with the bands. The latter divergence integrates
to zero. The displayed \(B_{\le b},h(b)\) are therefore the
projected ones in the side case. Couple the high coordinates
conditionally by (45) and use the same orthogonal completion on
each side before and after the replacement. By (57), (58), (60)
and the Lipschitz bounds of Section 13.1, the additional normalized
error is at most
\[
  A_i(.75\,b_i+2.69\,h_i)\sqrt{2d_2/g_2},
  \qquad (b_J,b_S)=(1.10,.85),\quad (h_J,h_S)=(.125,.084).
\]
Define \(L_2\) to be the sum of \(D_i+A_i(.75 b_i+2.69h_i)\)
with weights \(1,2p\), divided by \(\sqrt{g_2}\).
The entire replacement thus costs at most
\(L_2\sqrt{2d_2}+(1+2p)1.4\,d_2/g_2+o(1)\).

### 16.4 The middle band

To explain the next estimates put \(\mu=(m,w)^t\) and
\[
 D_j(z,\omega)=F_j(z,\omega)\operatorname{diag}(a_0^{-1},b_0^{-1}),
 \qquad P_j=D_j(z,0),\quad Q_j=\partial_\omega D_j(z,0)/i .
\]
These are real matrices at order zero and order one. Matrix norm
tables below use the same averaging as (57). The root mean square
errors of replacing the low-mode \(Y,B\) by \(P_j\mu\) are bounded
respectively by \(e_i,f_i\), where
\[
\begin{array}{c|cc}
 &e_i^2 & f_i^2\\\hline
 J&.70(M')^2+(W')^2&1.50(M')^2+3.60(W')^2\\
 S&.4225((M')^2+(W')^2)&1.1025((M')^2+(W')^2).
\end{array}                                                       \tag{63}
\]
Use Plancherel, the squared column bounds on
\((D_j-P_j)/\omega\) of the arithmetic appendix, and reflection
to cancel mixed entries.

Define \(R_*=\|(|m|-1.5)_+\|_{[0,T]}\), in particular
\(0\le R_*\le 1.172\). In this step replace \(\mu\) by its clipping
\(\bar\mu\) at \(\pm1.5,\pm .4\), respectively. The total errors
on the low \(Y,B\) then have bounds \(E_i,F_i^*\) given by
\[
\begin{array}{c|cc}
 &(E_i-e_i)^2 &(F_i^*-f_i)^2\\\hline
 J&.244R_*^2+1.254 S_*^2&.57R_*^2+.80 S_*^2\\
 S&.30(R_*^2+S_*^2)&.34(R_*^2+S_*^2).
\end{array}                                                       \tag{64}
\]
Use positive square roots and the table for \(P_j\). These errors
depend only on the low coordinates.

After Section 16.3 the cost is (56) with \(c=b\). Couple the
conditional middle law to the reference (given all low coordinates)
by (45). Denote the reference middle analyses plus \(P_j\bar\mu\)
by \(Y_*,B_*\). The actual lower and middle inputs to (56) are
then
\[
          Y_*+e+\Delta Y,\qquad B_*+f+\Delta B,
\]
where \(e,f\) have bounds (64) and the deltas have bounds (57).
We compare with the same expression without the deltas.
The latter precisely averages to (56) at cutoff \(a\) and at the
actual low inputs, by completion of independent modes.

For this comparison write \(\Sigma=\Sigma_j(b)\) and
\(v=\lambda_{\min}(\Sigma)\ge.437\),
\(\delta=\operatorname{tr}(\Sigma-vI)\).
The estimates on (41) below imply
\[
\begin{split}
 \|\nabla U_\Sigma(x)\|&\le \min\{.75,\ C\sqrt{|x|^2+\delta}\},
        \qquad C=.237/\sqrt{2v},\\
 |U_\Sigma(x)|&\le .079(|x|^2+\delta)/\sqrt{2v},\qquad
 \|D^2U_\Sigma(x)\|\le .66.                                  \tag{65}
\end{split}
\]
Indeed apply the isotropic estimates and average the extra noise
of covariance \(\Sigma-vI\). The moment bounds in the appendix give
\[
\begin{array}{c|cccc}
 &\|C B_*\sqrt{|Y_*|^2+\delta}\|&
   \|.079(|Y_*|^2+\delta)/\sqrt{2v}\|&
  C(\mathbb E[B_*^2\mid\text{low}])^{1/2}&
  .75\|(|B_*|-5)_+\|\\\hline
 J&.268&.069&.79&.003\\
 S&.189&.066&.61&.003
\end{array}                                                       \tag{66}
\]
The third column is pointwise in all the conditionally fixed data.

For clarity consider \(B_*[U_\Sigma(Y_*+e+\Delta Y)-
U_\Sigma(Y_*+e)]\). Along the segment, apply (65) with triangle
inequality to the gradient. Its initial bound multiplied by
\(|B_*|\) is the first column of (66), plus the third column
times \(E_i\) by conditioning. In the additional term at segment
parameter \(t\) cap \(|B_*|\) by five, paying the fourth column
times \(\|\Delta Y\|\) via the global gradient bound. This adds
at most \((5C/2)\|\Delta Y\|^2\le .68\|\Delta Y\|^2\)
after integration. The corresponding term multiplied by \(f\)
uses just \(.75 F_i^*\). The product with \(\Delta B\) uses the
second column at \(Y_*\), plus \(.75(E_i+\|\Delta Y\|)\).
Finally the change in the \(h_j(b)\) term is bounded by
\(.66 h_i\|\Delta Y\|\) by (58). Thus set
\[
\begin{split}
 u_J &=.268+.75 F_J^*+.79 E_J+.003+.66\cdot.125,&
 v_J &=.069+.75 E_J,\\
 u_S &=.189+.75 F_S^*+.61 E_S+.003+.66\cdot.084,&
 v_S &=.066+.75 E_S,\\
 L_1&=\sum_{i=J,S}\tau_i(A_i u_i+B_i^* v_i)/\sqrt{g_1},&
 K_1&=\frac2{g_1}\sum_{i=J,S}\tau_i(.75 A_iB_i^*+.68 A_i^2),
\end{split}                                                       \tag{67}
\]
where \(\tau_J=1,\tau_S=2p\).
The normalized middle-band comparison therefore costs at most
\(L_1\sqrt{2d_1}+K_1 d_1+o(1)\).

## 17. The remaining low-mode functional

For real \(\mu=(m,w)^t\) let \(\mathcal J(\mu)\) be the spatial
integral of \(G_{a,j}(P_j\mu)\) with weights \(1,-p,-p\)
on \(0,L,R\), respectively. For its companion vector
\(\mathcal C(\mu)\) replace that integrand by
\(Q_j^t\nabla G_{a,j}(P_j\mu)\), where the gradient includes all
three variables. The main finite calculation below establishes
\[
 \mathcal J(\mu)-\|\mathcal C(\mu)\|^2/40
 \ \ge\ .021m^2-.01195-.035w^2-.70(|w|-.4)_+^2
                            +.05(|m|-1.5)_+^2 .                 \tag{68}
\]
Both sides are even in each variable by reflection and overall
sign reversal. This comparison is for every pair of real amplitudes.

Here is the error in using (68) for frequency-dependent low inputs.
For clarity suppress the index \(j\). At \(P_j\mu=(x,y)\) with
two-vector \(x\), scalar \(y\), put \(k_j(z)\) equal to the smallest
constant in \(|y|\le k_j(z)|x|\) for all \(\mu\).
It is finite for almost every \(z\). The exact formula and integrated
bounds are in the arithmetic appendix.
The gradient of (56) at \(P_j\mu\), in normalized norms on the
spatial and time variables, has bounds
\[
  (\|\nabla_x G\|,\|\partial_y G\|)\le
               (.72,.16)\ (J),\qquad (.55,.17)\ (S).           \tag{69}
\]
For the first entry use \(.75\|y\|+.66\|h(a)\|\).
For the second use
\(\frac14(\|x\|^2+.032)^{1/2}\), by (41) and the extra covariance,
whose trace is at most \(.032\). In both use the \(P_j\) bounds
of (64) with \(1.172,W_*\) in place of \(R_*,S_*\).

For a change by \((e,f)\), the absolute remainder after the linear
term in (56) is bounded by
\[
       1.9\, k_j(z)|e|^2+.75|e||f|+.06|e|^2.                    \tag{70}
\]
To verify this, the isotropic estimate in the appendix is
\(|x|\|D^2 U_{vI}(x)\|\le2.08\).
After the extra Gaussian average, \(|x|\|D^2U_{\Sigma}(x)\|\)
is at most \(2.08+.66\sqrt{.032}<2.20\).
When \(t|e|\le .4|x|\), integrate the Hessian along the segment
to get
\(|x|\,|\nabla U_\Sigma(x+te)-\nabla U_\Sigma(x)|
 \le (2.20/.60)t|e|\).
Otherwise the difference of gradients is bounded by \(1.5\),
giving the same estimate with coefficient \(3.75\).
Integrate in \(0\le t\le1\) and use \(|y|\le k_j|x|\).
The mixed term uses the Lipschitz bound. For the last term,
differentiating Gaussian convolution twice on a directional
derivative gives the trilinear norm bound
\(.75\sqrt2/(s+.05-.032)<2\) by Cauchy–Schwarz on the centered
quadratic in the Gaussian. Use \(|h(a)|\le.053\).

By Plancherel and the weighted bounds in the appendix, the normalized
error from (70), summed with absolute weights, is at most
\[
\begin{split}
 E_2={}&1.9\{1.7(M')^2+2.4(W')^2+2p\cdot.8((M')^2+(W')^2)\}\\
       &+.75(e_J f_J+2p e_S f_S)+.06(e_J^2+2p e_S^2).
\end{split}
\]
The low-mode change from \(P_j\mu\) has leading term
\(Q_j\mu'\). The norms of the remaining two-vector and scalar errors
are bounded, respectively, by
\[
\begin{array}{c|cc}
 &(\eta_i/.04)^2&(\zeta_i/.04)^2\\\hline
 J&1.1(M')^2+5.4(W')^2&1.9(M')^2+5.3(W')^2\\
 S&1.32(M')^2+.5(W')^2&2(M')^2+.87(W')^2 .
\end{array}
\]
Use \(|\omega|^2\le.04|\omega|\) and the second remainder matrix
table. Their contribution in the linear term by (69) is at most
\(E_1=.72\eta_J+.16\zeta_J+2p(.55\eta_S+.17\zeta_S)\).
The retained term is precisely \(\mathcal C\cdot\mu'\). Use
\(\mathcal C\cdot\mu'\ge-\|\mathcal C\|^2/40-10|\mu'|^2\)
pointwise.

Combining (59), (61), (68) and the missing-period estimate gives
the following lower bound for the remaining normalized low
functional up to \(o(1)\)
\[
\begin{split}
 M_{\min}&=2.295\{.528-1680d-.00242+
                         .99(.01273-.588X)\}-112\cdot2.75X,\\
 L_0&=.021 M_{\min}-.01195-.035 W_*^2-.70 S_*^2+.05 R_*^2
                        -10((M')^2+(W')^2)-E_1-E_2 .            \tag{71}
\end{split}
\]
Indeed \(a_0^2>2.295\), the expression in braces before the
missing-period subtraction is positive on the stated range, and
the net coefficient of \(T/N\) in the payoff is negative after
including \(-.01195T/N\). Therefore replacing \(T/N\) by one
there is a lower bound. The middle and high errors combine by
Cauchy–Schwarz. In summary (54) yields
\[
 \frac{\tilde c-p(\tilde a+\tilde b)}N
 \ge \big(.991-\epsilon\max(K_1,(1+2p)1.4/g_2)\big)d
  +\epsilon\{L_0-\sqrt{2d(L_1^2+L_2^2)}\}
                           -33\epsilon^2-o(1).                  \tag{72}
\]
All the quantities on the right are functions just of
\(X=\sqrt d\in[0,\sqrt{.00004}]\) and \(R_*\in[0,1.172]\).

The right side of (72), before the vanishing error, is greater than
\(3\cdot10^{-8}\) throughout that rectangle. Section 21 includes
the interval calculation. The large-deficit case following (54)
has more room. On applying (46) the loss is at most
\(10^{-10}+o(1)\) in these units. Since \(N\ge T\), this proves
(40) with the stated margin along every sequence. In particular a
failure at arbitrarily large sizes, with arbitrary choices of cut,
barriers and height depending on the size, contradicts this proof.

### 17.1 Passing to the binary exponent

Use the path in (42) and the bookkeeping in Section 7. At a reached
letter with \(x=uv>0\) insert only if
\[
     l=.21685\le -\log x/T\le r=.21735 .
\]
Erase at **all** reached letters as before. Take
\(\xi=.000000042,\ \lambda=n^\xi,\ \tau=10^{-10}\) and
\(\eta=.0000000295\). Set the threshold by
\[
                       AB=\lambda^2 x^{2q-1}.
\]
This product is at most \(n^{-l(2q-1)+2\xi}\), tending to zero.
Immediate exits and Section 13.2 give a uniform positive lower bound
at threshold zero. Thus the threshold is available. If there are
several choices use the least one. The translation argument of
Section 13.3 gives \(fh\le C(AB)^{1-\tau}\) on the whole tail.
The window and \((l(2q-1)-2\xi)(1-\tau)>.3126\) ensure the
hypothesis of (40) for all large sizes. Integrating as in Section 7
yields
\[
 J\le C' n^{-\eta}(AB)^{p-\tau(p-1/2)}\le\lambda x^q .
\]
Here \((2q-1)p\ge q\), and the remaining exponent comparison is
\((2p-1)\xi+r(2q-1)\tau(p-1/2)<\eta\). The constants do not
depend on the old barriers. The expected contribution of this
insertion to surviving bills is at least \(2\lambda x^q\).
The cut bound therefore controls the window sum of \(x^q\) by
\(O(n^{H-\xi}\sqrt{\log(2n)})\) in expectation.

Put \(A_0'=H-\xi\) and \(d_0=.0005\). For the ranges below and
above the window in the variable \(-\log x/T\), use respectively
\(x^q\le n^{l d_0}x^{q+d_0}\) and
\(x^q\le n^{-r d_0}x^{q-d_0}\). The strict comparisons
\[
 H_G(q+d_0)<A_0'-l d_0,\qquad H_G(q-d_0)<A_0'+r d_0
\]
follow by applying the decreasing cosine on the relevant interval.
Thus Section 7 controls both outside sums and the immediate
termination contribution is bounded. Lexicographic substitution
now gives \(M_q(n)\le n^{A_0'}\) for every \(n\).

For \(0\le z\le d_0\), Hölder at each tree between these estimates
at \(q\) and \(q-d_0\) yields
\[
                         M_{q-z}(n)\le n^{A_0'+rz}.
\]
Taking \(z=(2(q-1)-A_0')/(2+r)=2100029/110867500000000\)
makes \(2(q-z-1)=A_0'+rz\). This is \(s_{26}\) and gives (39).
This use of a window is important. No multiplicative improvement
of the event inequality is required on large-probability events,
and there is no requirement that \(\lambda\) be bounded as \(n\)
grows when the target product goes to zero.

## 18. Rational checks for the operators and moments

The remaining sections give the arithmetic proof, including analytic
bounds for the approximations used in it. The implementation is in
`transport_arithmetic.py`, `proof_constants.py`, `heat_integral.py`
and `large_sector.py`. The verifier calls them and recomputes all
sums. Numbers in the checks are integers or fractions. In particular
the intervals in `Dy` store integer multiples of \(2^{-172}\).
Lower endpoints round down and upper endpoints up after every
operation, including square roots by integer square root. A decimal
in an inequality is an exact rational. For the two largest sums
we give a separate absolute error calculation for faster fixed-point
arithmetic in Sections 19 and 20.

### 18.1 Elementary functions and cubature rules

For \(\pi\) use
\(16\arctan(1/5)-4\arctan(1/239)\), by the tangent addition
formula and the quadrant, and the alternating arctangent series.
For \(\exp,\sin,\cos\) reduce the absolute argument by powers of
two to at most \(1/2\), use Taylor through degrees \(36,37,36\)
and then doubling. Before doubling the errors are bounded by
\(2/(2^{37}37!)\), less than one unit at the working precision.
In trig interval evaluation one can also take the midpoint and
add the radius by the Lipschitz bound. For a logarithm separate a
power of two and use
\(2\sum_{j\ge0} y^{2j+1}/(2j+1)\) at
\(y=(x-1)/(x+1)\in[0,1/3]\), including for \(x=2\).
Through degree 111 the tail is at most \(3/(113\cdot3^{113})\).

The cosine integral of Section 13.2 for \(0<b<2\) equals
\[
 I(b)=\frac{\pi}{2\Gamma(1+b)\sin(\pi b/2)}.
\]
Insert the gamma integral for \(t^{-1-b}\) and use Tonelli to get
\(\int_0^\infty u^{b-1}/(1+u^2)\,du\) divided by
\(\Gamma(1+b)\). The numerator after \(v=u^2\) is half the
integral of \(v^{b/2-1}/(1+v)\). Integrating around the slit at
the positive real axis with argument in \((0,2\pi)\), the two banks
contribute the integral times \(1-e^{i\pi b}\). The residue
at \(-1\) is \(e^{i\pi(b/2-1)}\), and the small and large arcs
vanish. This proves the formula. For \(1\le x\le3\) the gamma
integral up to 60 is
\[
 e^{-60}60^x\sum_{j\ge0}\frac{60^j}{x(x+1)\cdots(x+j)} .
\]
Expand \(e^{60-t}\) and integrate the powers by parts. The omitted
terms after \(j=189\) sum to less than the last term, by the ratio
bound. The outside integral is at most
\((60^2+120+2)e^{-60}\).
The computed upper bounds for the full analysis, first row alone,
synthesis and individual tent, all squared, are respectively
\(5.229,.350,1.384,1.879\). In particular there is room for the
relative covariance changes in the proof.

For the kernel (28), sum the first term and the terms \(k<96\)
directly. For \(k\ge96\) take real parts of
\(c_k/(k-\lambda)\), \(\lambda=H+i\omega\). Expand the
reciprocal in the successive denominators
\((k+1)\cdots(k+j)\) with coefficients
\((1+\lambda)\cdots(j-1+\lambda)\), for \(1\le j\le48\).
The remainder is the product of \((i+\lambda)/(k+i)\) for
\(1\le i\le48\), divided by \(k-\lambda\). After summation
its absolute value is at most
\(\prod_{i=1}^{48}(i+2)/(96+i)\) divided by 95 for
\(|\omega|\le1\). To sum each term use
\[
 b_{k,j}=c_k/[(k+1)\cdots(k+j)],\qquad
 b_{k,j-1}-b_{k+1,j-1}=(j+2H)b_{k,j},
\]
by the binomial recurrence. In particular
\(3.89398<K_0<3.89401\), \(.53858<s<.53860\),
\(2.2994<a_0^2<2.2995\), and \(1.5945<b_0^2<1.5946\).

The positive symmetric quadratures in `legendre.cert` use triples
\((n,x,w)\) for the paired nodes \(\pm x/2^{220}\) on \([-1,1]\)
with weight \(w/2^{220}\) each for normalized measure. Transfer
affinely to the desired interval. No accuracy of a node generator
is assumed. The program checks the moments of the Chebyshev
polynomials \(T_k(\cos t)=\cos kt\) to absolute error below
\(2^{-175}\) through \(2n-1\). For even \(k\) the exact moment
is \(1/(1-k^2)\) by elementary integration and odd moments vanish.
Use integer recurrence on \(T_{2j}\) via \(T_2\).

If after affine substitution the integrand is analytic on and
inside the ellipse \((u+u^{-1})/2,\ |u|=r>1\), with modulus
at most \(M\), the error in the normalized integral is bounded by
\[
             (5r^{-2n}+2^{-173})Mr/(r-1).                      \tag{73}
\]
Indeed Cauchy's coefficient bound on the Laurent expansion in
\(u\) gives Chebyshev coefficients bounded by \(2Mr^{-k}\).
On the real interval each polynomial has modulus at most one.
For the tail use the sum of the masses of the two rules, below
\(2+2^{-175}\), and for the initial terms use the moment errors.
Factors such as interval length are incorporated into \(M\).

### 18.2 Frequency estimates

In the middle-row integral of Section 16.1 substitute
\(z=\tanh u\). The kernel is
\(\cosh(u)^{-2-2H}\cos(2\omega u)\) on the positive half-line.
At zero its integral lies in \([.803,.804]\), and the integral
without the cosine but with factor \(2u^2\) is below \(.795\).
For these two computations truncate at 10. The tails are below
\(10^{-8}\) using \(8e^{-2.8u}\) times \(1+2u^2\).
Use (73) at \(n=64,r=1.25,M=4000\) on \([0,10]\).
On this ellipse \(|\Im u|\le1.125\).
For \(|\Re u|\le2\) use \(|\cosh u|\ge\cos(1.125)\),
and elsewhere use \(|\cosh u|\ge1\) and \(|u|\le10.13\).
Thus at general frequency the integral lies between
\(\max(-.804,.803-.795\omega^2)\) and \(.804\).
For \(0\le\omega\le2\) use cells of length \(.001\).
Upper-bound \(K_\omega\) by its first two terms at the left
endpoint plus the remaining mass at frequency zero, and enclose
\(r_\omega\) by its endpoint values. Beyond 2 use the same
kernel bound at 2, \(0\le r_\omega\le r_2\) and the absolute
integral bound. The two squared-column results are below
\(.240,1.660\), respectively. The projected plus column bound in
(57) uses that
\(.599(1+r)^2+2.031(1-r^2)\) increases on \([0,.182]\).
For the minus column bound both factors by one. The smallest
losses above the two cuts exceed \(.00120,.0259\). For the
antisymmetric column the loss is always at least \(.153\),
so its larger raw norm also satisfies (57).

For (55) average the two opposite frequencies to get a real
integrand on \([0,c]\). Its analytic extension uses products
of rows at \(\omega,-\omega\), replacing every \(\bar h\)
in (50) by \(H-i\omega\). At \(c=.04\) use \(n=10,r=10\),
and at \(c=.20\) use \(n=16,r=3\). The ellipses have
\(|\Re\omega|\le.27,\ |\Im\omega|\le.14\).
In the mixture (28) each term has positive real part. The first
alone gives \(\Re K_\omega>.9\) by bounding numerator below
and denominator above. Also
\[
 |K_\omega|\le K_0/(1-(.14/H)^2)<4.4,\quad
 |r_\omega|\le \rho/\cos(.14\pi)<.21 .
\]
The factors \(a,b\) have analytic square roots in the sense of
their definitions, with moduli between \(.59\) and \(1.64\).
All powers in (50) have positive real exponent. The moduli of
\(A,B'\) are below 30 since the denominator has modulus at least
\((H-.14)(1-H-.14)\). These bounds give row norms below 100
in (50). Thus \(M=10000\) suffices including \(c/\pi\), giving two entry errors below \(10^{-12},10^{-9}\).
Section 19 also uses the first rule with \(n=16\), with the
actual smaller bound (73).


### 18.3 Matrix enclosures near zero frequency

For \(|\omega|\le.04\), the type `Jet` stores
\[
             x_0+i\omega x_1+\omega^2(x_2+i\omega x_3),
\]
with real intervals for every coefficient. Addition and multiplication
are polynomial operations, collecting all occurrences of \(\omega^2\)
in the last two coefficients using \([0,.0016]\). For an even
expression \(x_0+\omega^2 x_2\), the remainder coefficient of its
reciprocal is \(-x_2/[x_0(x_0+\omega^2x_2)]\). Use the difference
of squares identity for square roots. The divided difference of
\(K_\omega\) in \(\omega^2\) is increasing by (28). At zero
sum the derivatives through \(k=96\) allowing \(.000002\)
for the remaining absolute sum by \((97-H)^{-3}\).
For \(\cosh(\pi\omega)\) use the increasing divided difference
from its positive series. In the factor
\(1/[(H-i\omega)(1-H+i\omega)]\) multiply by the conjugate of
the denominator and apply the same rules. Thus, writing
\(j=H(1-H),\ g=H^2+(1-H)^2+\omega^2\) and
\(v=j^2+\omega^2g\), the last two coefficients are
\((1-g/j)/v\) and \(-(1-2H)g/(j^2v)\).

For the powers with base \(x\), expand the trigonometric factors
at \(y=\omega\log x\). For \(y\ge0\),
\[
 1-y^2/2\le\cos y\le1-y^2/2+y^4/24,\qquad
 y-y^3/6\le\sin y\le y-y^3/6+y^5/120 .
\]
These follow by successive integrations from \(\cos y\le1\)
and suffice also for negative \(y\) by symmetry. At a zero
endpoint with \(x\le10^{-24}\), each
\(x^e|\log x|^j\), \(e=H,1-H,\ j\le5\), is increasing.
Use the bounds \(3\cdot10^{-11},5\cdot10^{-14}\) for the
two powers at the right endpoint and 56 for the magnitude of the
logarithm **there**, with
\(|\cos y-1|\le y^2/2,\ |\sin y-y|\le|y|^3/6\).
The interval evaluation for the actual endpoint uses further
elementary bounds with strict slack, so the outward endpoint
rounding at precision 172 bits is harmless.

The spatial integration for these tables uses reflection to
\([0,1]\), splitting \([0,1/2]\) at
\(10^{-24},10^{-23},\ldots,10^{-10}\) and
\(i^3/(2\cdot560^3), 1\le i\le560\), then reflecting the
partition about \(1/2\). Every cell uses its full closed interval
times its exact length. Under reflection of \(z\), the side rows
interchange, \(w\) changes sign and the second component of \(Y\)
changes sign. This explains both the cancellation of mixed entries
in squared multiplier norms and the two side weights of one half.

For \(k_j\) in (70) write the columns of \(P_j\) as
\((x_1,y_1),(x_2,y_2)\) with two-vectors \(x_i\) and scalars
\(y_i\). On the joint row use
\[
     k_0=|y_1x_2-y_2x_1|/|\det(x_1,x_2)|,\qquad
     |\det(x_1,x_2)|=\kappa(1-z)^H((1+z)^H-z^H).
\]
These follow by matrix inversion and (50) for \(z\ge0\).
On either projected side the columns coincide up to sign, so use
\(|y_1|/|x_1|\). For the terminal joint cell of length
\(\Delta=10^{-24}\), use the mean bound
\(50\Delta^{-H}/(1-H)<10^{13}\) for \(k_0\), multiplying
by the supremum of the other factor. Indeed
\((1+z)^H-z^H\ge2^H-1>.35\), and the column norm and amplitude
bounds below give \(|y_1x_2-y_2x_1|<10\).

Here is the table of upper bounds used for (63), (64), (69) and
(70). Each tuple lists integrated squared norms in order
\(Y_m,B_m,Y_w,B_w\). The coefficient intervals above are uniform,
so this bounds the multipliers at every frequency in the band.
\[
\begin{array}{c|cc}
 & J&S\\\hline
 P_j&(.244,.57,1.254,.80)&(.30,.34,.30,.34)\\
 (D_j-P_j)/\omega&(.70,1.50,1,3.60)&(.4225,1.1025,.4225,1.1025)\\
 (D_j-P_j-i\omega Q_j)/\omega^2&
          (1.1,1.9,5.4,5.3)&(1.32,2,.50,.87)
\end{array}
\]
Weighting only the two top-vector columns of the middle line by
\(k_j\) gives upper bounds \((1.7,2.4)\) and \((.8,.8)\).
The integrals of \(k_j\) are at most \(2.3,1.2\).
All individual entries of \(P_j\) have absolute value below 6,
and \(\|Q_j\|_{\rm HS}<10\) pointwise. Additional pointwise
bounds, in the preceding column notation, are
\[
\begin{array}{c|cccc}
 &|x_1|&|x_2|&1.5|y_1|+.4|y_2|&v_j(b)-v_j(a)\\\hline
 J&1.02&1.18&2.68&.38\\
 S&.82&.82&2&.24
\end{array}
\]
In (58) use the larger eigenvalue
\((C_{11}+C_{22}+\sqrt{(C_{11}-C_{22})^2+4C_{12}^2})/2\),
and integrate squared norms of the indicated columns. The check
of all these tables is `matrixcheck`.

### 18.4 Gaussian moments and derivatives

For (66), put
\(x=x_1\bar m+x_2\bar w,\ y=y_1\bar m+y_2\bar w\).
Let the middle covariance, the difference of (55) at \(b,a\),
have upper block \(D\), last column \((t,v')\).
Conditionally on the low data the starred variables are this
Gaussian shifted by \((x,y)\). For
\(L=|x|^2+\delta+\operatorname{tr}D\), direct expansion gives
\[
\begin{split}
 \mathbb E[B_*^2(|Y_*|^2+\delta)]&=(y^2+v')L+4y\,x\cdot t+2|t|^2,\\
 \mathbb E[(|Y_*|^2+\delta)^2]&=L^2+4x^tDx+2\operatorname{tr}(D^2).
\end{split}
\]
The identities use the three pairings of four centered Gaussian
factors, immediate from their exponential moment. Divide both
polynomials by \(2v\) for \(v\) as in (65). Upon integration in
\(z\), the odd terms cancel. The six coefficients in order
\(1,\bar m^2,\bar w^2,\bar m^4,\bar w^4,\bar m^2\bar w^2\)
are positive after integration, checked explicitly. Thus insert
the upper moments \(1,1.374,.027,3.092,.00432,.061\), respectively,
by (59), clipping and \(T/N\le1\). Multiply the square roots by
\(.237,.079\), giving bounds \(.26467,.06762\) on the whole
input and \(.18392,.06441\) on averaged sides. The third column
of (66) is checked directly on each cell. For the last column
both signs have standardized distance at least
\(z=(5-2.68)/\sqrt{.38}\) from the excess. For a standard
normal of density \(\phi\), the one-sided excess second moment
at \(z>0\) is at most \(2\phi(z)/z^3\), by dropping
\(e^{-u^2/2}\) in the translated integral for \(u\ge0\).
This gives the stated bound. In (59), for a standard normal use
the exact excess second moment
\((1+z^2)\Pr(G>z)-z\phi(z)\), by two integrations by parts.
Integrate the series for \(e^{-u^2/2}\) from zero through the term
of index 33, giving a lower bound for that integral by the sign
of the Taylor remainder.

For (41) abbreviate
\[
 h=H_3(q'),\qquad j=q'H_3'(q'),\qquad k=(q')^2H_3''(q'),
 \qquad q'=r^2/(2v),\quad r=|x|.
\]
We have \(0\le j\le h\le1\) from the integral, using also
\(h=1-2\int_0^1(1-t)e^{-tq'}dt\).
The polar components of the gradient are
\(((h+2j)\cos3\theta,-3h\sin3\theta)/4\).
In the radial and angular orthonormal frame the Hessian is
\[
 \frac1{4r}
 \begin{pmatrix}
 (6j+4k)\cos3\theta & -6j\sin3\theta\\
 -6j\sin3\theta &(2j-8h)\cos3\theta
 \end{pmatrix}.
\]
Its squared Hilbert–Schmidt norm times \(16r^2\) is at most
\(G=\max((6j+4k)^2+(2j-8h)^2,72j^2)\).
The calculation `isotropic_bounds` checks
\[
   h^2/q'\le.315^2,\qquad G\le69.2224,\qquad G/q'\le5.908 .
\]
Consequently \(r\|D^2U_{vI}\|\le2.08\) and
\(\|D^2U_{vI}\|\le.65\) for \(v\ge.437\), as needed for
(65). With fixed \(v=.573\) and scale \(t>0\), now taking
\(q'=r^2/(2vt^2)\), differentiation gives the additional bounds
\[
\begin{split}
 r|\partial_{tt}U_{vt^2 I}|&\le(vq'/2)|6j+4k|\le1.3,\\
 r\|\partial_t\nabla U_{vt^2 I}\|&\le
       \sqrt{2v q'}\max(|6j+4k|,|6j|)/4\le.95 .
\end{split}
\]
For \(0\le q'\le3\) use 3000 equal cells and remove a common
factor \(q'\) from \(h,j,k\). In the series for \(h\) the
coefficient of \((q')^i\) is \(2(-1)^{i-1}/(i+2)!\) for
\(i\ge1\). Keeping 30 terms incurs error below \(10^{-13}\)
also after differentiation as above and division by \(q'\), by
the first omitted term. For \(q'\ge3\) put \(x=1/q'\) and
use 6000 equal cells in \([0,1/3]\). With \(e=e^{-1/x}\),
\[
 h=1-2x+2(1-e)x^2,\quad j/x=2+2e-4(1-e)x,\quad
 (6j+4k)/x=-4-8e/x-20e+24(1-e)x .
\]
On the first 280 cells use \(e/x\le64e^{-64}\), by monotonicity.
This also handles the limit at zero. All endpoint derivative
bounds refer to continuous limits when a formula has a removable
singularity.


## 19. The bounded rectangle in (68)

This section verifies (68) on \(|m|\le4,\ |w|\le 5/2\).
We enclose each of \(\mathcal J,\mathcal C_m,\mathcal C_w\)
uniformly by a polynomial with error at most \(10^{-4}\), then
use exact Bernstein coefficients. The construction and bounds for
these three functions are given here so the node values need not
be trusted.

### 19.1 Evaluating the smoothed cubic

For one row let \(v=s+.05, C=C_j(a), h=h_j(a)\) and
\((x,y)=P_j\mu\). Put \(\lambda=t/v, D=I-\lambda C, W=D^{-1}\)
for \(0\le t\le1\). With \(z'=(Wx)_1+i(Wx)_2\) and
\(q'=-(CW)_{11}+(CW)_{22}-2i(CW)_{12}\), write
\[
 R=\Re((z')^3+3z'q'),\quad
 T'=(y+\lambda h^tWx)R-R_h .
\]
Here \(R_h\) is a directional derivative in \(x\). The row
integral for (56) at the low cutoff is
\[
 \int_0^1\frac{(1-t)^2}{8v\sqrt{\det D}}\,
         e^{-\lambda x^tWx/2} T'\,dt .                          \tag{74}
\]
For a column \((l,d)\) of \(Q_j\) the corresponding component
of the integrand of \(\mathcal C\) uses instead the polynomial
factor
\[
 (d+\lambda h^tWl)R+(y+\lambda h^tWx)R_l
                        -R_{hl}-\lambda(l^tWx)T'.
\]
To derive (74) use the Laplace integral of Section 13.1 at
covariance \(vI-C\), now changing the old Laplace variable to
\(t/(2v(1-t))\). Completing the square leaves mean
\((1-t)Wx\) and covariance \((1-t)vI-(1-t)^2 CW\).
The cubic expectation is \((1-t)^3R\) by expansion, since the
isotropic part drops out. This yields (74) on taking
\(y-h^t\nabla_x\) of the convolution. All derivatives are
justified either by the Gaussian kernel or by the resulting smooth
integral on the closed interval.

In (74) use (73) with \(n=32,r=3,M=10^{18}\).
On the ellipse \(|t|\le1.334,\ \Re t\ge-1/3\), so
\(\|W\|\le1.08\) and \(\Re(tW)\ge-.44 I\), by
\(\|C\|\le.032\). The determinant root has its branch from
zero on this disk. Real inputs satisfy
\(|x|\le4\cdot1.02+2.5\cdot1.18<7.1\) and
\(|y|\le 6.25\cdot 2.68<17\). Thus the exponential has
modulus below \(e^{19}\). Continue the real polynomial \(R\)
by its real coefficients. To see the size bound, use
\(\sqrt2\|Wx\|<11,\ \sqrt2\|Wh\|<.082,\
\sqrt2\|Wl\|<16,\ 4\|CW\|<.14\). The four polynomials
\(R,R_h,R_l,R_{hl}\) then have respective bounds
\(1400,35,6000,100\) by expansion. The final polynomial factors
have moduli below \(6\cdot10^6\) and the prefactor before the
exponential has modulus below 1. This proves the claimed \(M\)
with slack and the entry error is below \(3\cdot10^{-12}\).

### 19.2 Integrating the position of the tent

Average the values at \(z,-z\) for \(z>0\), interchanging the
sides and reversing \(w\) in the second evaluation. Reverse also
the sign of its \(w\)-derivative component. Use
\[
 z=(1+e^{-2u})^{-1},\qquad dz=2z(1-z)\,du,
 \qquad u=j/16,\quad -224\le j\le224
\]
in the trapezoidal rule. The analytic estimates in this subsection
apply to the true integral (74), before the scalar quadrature.

Here is a useful absolute bound for complex Gaussian convolution.
Write its covariance as \(A+iD'\) with real symmetric parts,
\(A\ge cI>0\), and its mean as \(x_0+i y_0\). The absolute value
of the complex density is a real Gaussian density of covariance
\(V=A+D'A^{-1}D'\) and mean \(x_0+D'A^{-1}y_0\), times
\[
   \sqrt{\det V/|\det(A+iD')|}
              \exp(y_0^tA^{-1}y_0/2).
\]
Complete the square, for example after reducing \(A\) to the
identity and diagonalizing the imaginary part.
The inverse covariance has operator norm at most \(1/c\).
In two dimensions the determinant factor is at most
\(\|V\|/c\). Integration against the real function \(u(x)\)
of Section 13.1 defines the analytic extension on this domain,
taking the determinant root continuous from positive real matrices.
For the first derivatives use the bounded weak gradient of \(u\)
under the density. For a second derivative multiply by a component
of the score, of norm at most the distance to the complex mean
divided by \(c\). These bounds follow by integration by parts,
or smooth approximation, and justify local analyticity by
domination on every compact subdomain.

On \(|\Im u|\le.5\), the moduli of \(z,1-z\) are at most one,
their sum is at most \(\sec(.5)<1.14\), and \(\Re z\ge0\).
The arguments of \(z,1-z,1+z\) have magnitude at most 1.
Use the principal logarithms. For the covariance (55) the
analytic continuations in \(z\) again pair opposite frequencies.
For the first two rows, before the arm multipliers, the sum of
squared absolute values is bounded by
\[
 1.041^2\big((1+\kappa^2)/4+(1+1.36/2)^2+
                                 (1.36\kappa/2)^2\big).
\]
Indeed the phase factors have modulus at most \(e^{.04}<1.041\),
and \(2^H<1.36\). Multiplying by \(K_0(1+\rho)<4.61\)
and by \(.04/\pi\) bounds \(\|C\|\) by \(.26\) also after
projection. From (50) the unprojected bottom row has norm below
14 there, by \(a_\omega,b_\omega>1.20\) in this frequency
band and the bounds on the powers with exponent \(1-H\).
It follows that \(\|h\|<2\).

The imaginary parts of \(z^H,(1-z)^H\) are bounded by \(.24\).
For example the derivative in \(u\) of the first has modulus
at most
\(2H\,1.14^{1+H}H^H/(1+H)^{1+H}\), by maximizing
\(|z|^H|1-z|\). Multiply by the half width. For \((1+z)^H\)
use \(|1+z|\ge1\) and \(|z(1-z)|\le1.14^2/4\) to get
a bound of \(.15\). In \(P_j\mu\) the two arm coefficients
are \(m+w,m-w\), or one of these and \(\rho\) times it in the
appropriate order. Their absolute sum is at most 8, and each is
bounded by 6.5. The two imaginary coordinates of \(x\) are
therefore bounded by \(.12\cdot8+.24\cdot6.5\) and
\(.12\kappa\cdot8\). Thus \(|\Im x|\le2.8\).
Directly from (50) also \(|x|\le20,\ |y|\le60\) and
\(\|Q_j\|_{\rm HS}\le100\). For the last bound the powers
differentiated in frequency acquire a log, bounded in the product
using \(t^e|\log t|\le1/(e\exp(1))\) for \(0<t\le1\),
plus the argument contribution.

Apply the density bound with \(c=v-.27>.318\).
The envelope covariance has norm below 1.10, the center shift
is below 2.4, and the total mass is below \(9\cdot10^5\).
Consequently the absolute integral of \(|u|\) is at most
\(10^7\), and gradient and Hessian norms are bounded by
\(10^6,2\cdot10^7\) using the score estimate above. The
three signed sums defining \(\mathcal J,\mathcal C_m,\mathcal C_w\)
before the Jacobian are thus each bounded by \(10^{13}\)
on the strip. On the real line use 1000 by (41), (58), (65) and
the real matrix bounds of Section 18.3.

For completeness, an analytic integrand \(f\) after including
the Jacobian is exponentially decreasing at both ends of this
strip. The infinite trapezoidal sum at mesh \(1/16\) equals
\(\sum_{k\in\mathbb Z}\widehat f(32\pi k)\) in the Fourier
convention (28). Periodize by this mesh and integrate to find the
Fourier coefficients. Shifting the contours to the two edges
makes the series absolutely convergent, proving the identity at
zero. On those edges \(|2z(1-z)|\) is bounded by \(1.14^2\)
times the real Jacobian at the same real argument. Thus the error
from nonzero coefficients is below
\[
       2\cdot1.14^2\cdot10^{13}/(e^{16\pi}-1)<4\cdot10^{-9}.
\]
The two real tails omitted after \(|j|=224\) cost at most
\(4000e^{-28}/(16(e^{1/8}-1))<2\cdot10^{-9}\).
The real sum of the Jacobian weights is less than two by the
same argument on the constant function, so the errors from (74)
total below \(10^{-10}\) for each signed sum.

### 19.3 Fixed-point sums

The integer scale in `heat_reduce` is \(D_*=2^{100}\).
For every coefficient of the forms passed to it, and for each
Chebyshev abscissa used there, the initial interval has width
less than \(2^{-86}\), checked in `center`. Its rounded midpoint
has absolute error below \(2^{-85}\). The interval includes the
covariance quadrature errors. It suffices here to use a uniform
absolute rounding allowance \(10^{-8}\) per final value at a
node. We detail a bound to separate this from quadrature errors.

Each scaled product or division rounded to an integer costs at
most \(2^{-100}\) in real units. Coefficients are below 100 in
modulus and the two inputs below 4 in modulus up to this rounding.
The five initial linear forms in the inner loop have error below
\(10^{-23}\) each by the product inequality
\[
       |\delta(xy)|\le |x||\delta y|+|y||\delta x|
                                      +|\delta x||\delta y|.
\]
Their true magnitudes are bounded respectively by \(8,8,18,7,7\)
using (74). The exponent divided by 2048 has magnitude below
\(1/32\) and error below \(10^{-24}\).
The degree 13 Taylor remainder is below
\(2/(32^{14}14!)<10^{-31}\). Each Horner step adds at most
two rounding units, with propagation factor at most \(1/32\).
After allowing the argument error, the absolute error before
squaring is below \(2\cdot10^{-24}\). Since the intended exponent
is nonpositive, the 11 squarings have error below \(10^{-20}\)
by the recurrence \(e\mapsto 2.01e+2^{-100}\).
The weight including the exponential has error below \(10^{-22}\)
because the prefactor including quadrature weights has modulus
below \(.005\), checked before rounding.

For detail on the remaining products, the two squares and the
mixed product have errors below \(2\cdot10^{-22}\).
The real cubic and its two first derivative coefficients
(`cubic,h1,h2`) have errors below \(10^{-19}\) and absolute
values below \(2100,400,400\). Here the two complex correction
components and the components of \(Wh\) have modulus below one.
Applying the same product inequality, the value factor has
error below \(10^{-16}\) and modulus below 40000, the derivative
forms `d1,d2` have errors below \(10^{-16}\) and moduli below
80000, and `c1,c2` have errors below \(10^{-19}\) and moduli
below 1600. These imply errors below \(10^{-12}\) in each of
the three polynomial factors and moduli below \(10^8\).
The final products of scaled integers and all additions are
exact in units of \(D_*^{-2}\). Thus the total rounding error
is at most
\[
 449\cdot32\cdot6\,(10^{-22}\cdot10^8+.006\cdot10^{-12})
                                                   <10^{-8}.
\]

### 19.4 Interpolation and the polynomial inequality

Use the tensor grid of roots of \(T_{60}(m/4),T_{50}(w/2.5)\).
Evenness of \(\mathcal J\) in each variable and oddness of
each component of \(\mathcal C\) in its own variable, evenness
in the other, follow by reflection and simultaneous sign reversal.
This permits the use of just the positive quadrant.
The one-coordinate interpolant at the roots of \(T_n\) maps
a higher Chebyshev polynomial to zero or a signed single
polynomial of degree below \(n\), by reducing the angle index
modulo \(2n\). Thus a function bounded by \(M\) in the ellipse
of parameter two has interpolation error at most \(8M2^{-n}\)
by the coefficient proof of (73). On arbitrary data the norm
of this interpolation is at most \(\sqrt{2n}\). Indeed the
functions \(1,\sqrt 2 T_j\), \(1\le j<n\), are orthonormal
for the uniform measure on these roots by summing geometric series.
Use Cauchy–Schwarz on the coefficients and evaluate.

When varying only \(m\) on that ellipse with \(w\) real, the
bounds are \(|m|\le5, |\Im m|\le3\), so \(|\Im x|\le3.06\).
When varying \(w\) alone use \(|w|\le3.125\) and
\(|\Im x|\le1.875\cdot1.18\).
The real covariance has least eigenvalue above \(.556\). Its
envelope mass in Section 19.2 is respectively below 5000 and
100. In either case \(|x|\le9, |y|\le22\). Per unit envelope
mass, bounds for the convolution, gradient and Hessian are
\(3,.75,6\) using the same density argument. With (58) and
\(\|Q_j\|_{\rm HS}<10\) this permits \(M=10^8,10^6\)
respectively for each of the three signed functions after spatial
integration. The tensor interpolation error at exact nodes is
therefore at most
\(8\cdot10^8/2^{60}+11\cdot8\cdot10^6/2^{50}<10^{-7}\).

Errors at nodes are amplified by less than 110. The discrete cosine
coefficient sums are integer products using cosines within
\(2^{-85}\), the values of modulus below 1000 being checked.
Averaging the products of the two cosine factors, including the
normalizations at most two each, costs less than
\(3000\cdot1000\cdot 12\cdot 2^{-85}<10^{-9}\)
in the entire polynomial. `trim` removes coefficients with checked
total absolute sum at most \(10^{-9}\). All these errors combined
with Sections 19.1–19.3 lie within \(10^{-4}\) per polynomial.

On the positive quadrant use \(X=m/4, Y=w/2.5\).
Convert the polynomials to Bernstein coefficients on \([0,1]^2\)
using the Chebyshev recurrence and the degree-\(n\) coefficients
\(\binom{j}{k}/\binom{n}{k}\) of \(X^k\), from the binomial
theorem. Insert \(.01195-.021m^2+.035w^2\) in the first
polynomial exactly. Its smallest Bernstein coefficient minus the
error is a lower bound because the Bernstein basis is nonnegative
and sums to one. Bound each component of \(\mathcal C\) by
its largest absolute coefficient plus the error, and subtract
the sum of their squares divided by 40. On a subrectangle subtract
\(.05(m_{\max}-1.5)_+^2\) and add
\(.70(w_{\min}-.4)_+^2\). When the result is not positive bisect the
longer physical side. The two coefficient arrays after bisection
are the first and last diagonals of successive adjacent averages,
by expanding the Bernstein polynomials after the affine substitutions.
All these operations use integers with common denominators.
The procedure `bern_check` visits 57 rectangles including internal
vertices. Each accepted lower bound exceeds \(.0004443\).
This proves (68) in the rectangle.

## 20. The two unbounded regions in (68)

Use the positive quadrant as before. For \(m\ge4\) or
\(w\ge 2.5\), let
\[
 d=\max(m,w),\quad t=1/d,\quad (M,W)=(m/d,w/d),
 \qquad r=\sqrt{M^2+W^2}.
\]
One coordinate is one, the other is in \([0,1]\), and \(t\le.4\).
For each matrix let \((x,y)=P_j(M,W)^t\), where the superscript
on the pair means transpose. Write \(Q_A,Q_B\) for the top two
and bottom rows of \(Q_j\). In this section \(A'\) and \(B'\)
denote the top vector and bottom scalar of the column of \(P_j\)
for the varying coordinate.

### 20.1 Reduction to the isotropic function

By homogeneity, the scaled functions \(\mathcal J/d^2,\mathcal C/d\)
are weighted sums of the following quantities, with
\(U_*=U_{t^2\Sigma_j(a)}\) and \(h=h_j(a)\)
\[
 yU_*(x)-t^2 h^t\nabla U_*(x),\qquad
 Q_B^t U_*(x)+Q_A^t(y\nabla U_*(x)-t^2D^2 U_*(x)h).
\]
Use the same expressions with \(h\) omitted and \(U_*=U_{.573t^2I}\)
for the calculation. Call the resulting signed sums \(J_0,C_0\).
Their absolute errors, using Euclidean norm for the vector, are at
most
\[
       .023rt+.041t^2,\qquad .070r+.10t .                       \tag{75}
\]
Indeed \(\|\Sigma_j(a)-.573I\|\le.0165\) and the square
roots differ in Hilbert–Schmidt norm by less than \(.0157\) by
diagonalization. Coupling by the same standard Gaussian gives
function error below \(.012t\). To compare gradients, interpolate
the covariance linearly. Differentiation in the covariance direction
gives one half its contraction with the Hessian, by differentiating
the density and integrating by parts. As in (70), the third
derivative bound is \(.75\sqrt2/(.556t^2)\). Consequently the
gradient error is bounded by \(.75\sqrt2\cdot.0165/.556<.032\)
using the two eigenvalues of the covariance difference. Use also
\(\|D^2U_*\|\le.66/t\). For clarity, the spatial estimates from
Section 18.3 used to sum these bounds are
\[
\begin{array}{c|cc}
 & J&S\\\hline
 \|y\|_2/r,\ \|B'\|_2 & .90 &.584\\
 \sup|A'| &1.18&.82\\
 \|Q_A\|_2,\ \|Q_B\|_2 &1.304,2.26&.92,1.49\\
 \int k_j,\ \int k_j\|Q_A\|_{\rm HS}^2 &2.3,4.1&1.2,1.6
\end{array}
\]
The matrix norms in square means use the Hilbert–Schmidt norm.
Use reflection for the mixed entry in \(\|y\|_2\). For each term
sum the two bounds with weights \(1,1.694\). Thus, writing \(L\)
for the first row of this table and \(h_0\) for the spatial
root mean square bound on \(h\), the four coefficients in (75)
can be obtained by summing
\[
 .012 L,\quad .75h_0,\quad .032 L\|Q_A\|_2,\quad
             .012\|Q_B\|_2+.66 h_0\|Q_A\|_2
\]
respectively.

Let \(u\) be the varying coordinate among \(M,W\). The second
derivatives of \(J_0\) in \(u,t\) have bounds 13 and 6, and
the first derivative norms of \(C_0\) have bounds 17 and 10.
Here are integrable upper bounds for the four computations,
where \(Q_A,Q_B\) in absolute values stand for their
Hilbert–Schmidt norms
\[
\begin{array}{ll}
 1.5|B'||A'|+2.08k_j|A'|^2, & 1.3 k_j,\\
 .75(|Q_B||A'|+|Q_A||B'|)+2.08 k_j |Q_A||A'|,&
                  .81|Q_B|+.95 k_j |Q_A| .
\end{array}
\]
These follow by differentiating, using Section 18.4,
\(|y|\le k_j |x|\) and
\(|\partial_t U_{.573t^2I}|\le.75\sqrt{1.146}<.81\)
by coupling. Integrate by the table and Cauchy–Schwarz, using
\(\int k_j|Q_A|\le(\int k_j\int k_j|Q_A|^2)^{1/2}\).
The numerical bounds are checked in `proof_constants.sector`.
At \(x=0\) also \(y=0\) for almost every position, and the
terms involving \(y\nabla U_*\) extend continuously by zero.
The interpolation estimates using these derivatives hold up to
\(t=0\) by continuity from \(t>0\).

### 20.2 Position mesh and fixed-point evaluation

Use 2048 cells of equal length in the positive half of the
position interval \([-1,1]\). At their midpoints compute both
signs by reflection. To enclose the integration error, let
\(x,y,Q_A,Q_B\) now refer to a whole cell, subscript zero to its
midpoint, and \(\Delta\) to the differences from the midpoint.
The errors per cell before multiplication by its length and
absolute row weight have the bounds
\[
\begin{split}
 &(|\Delta y||x|+3|y_0||\Delta x|)/4,\\
 &(|\Delta Q_B||x|+3|Q_{B0}||\Delta x|+
   3|\Delta y||Q_A|+3|y_0||\Delta Q_A|
                     +15|Q_{A0}|k_{j0}|\Delta x|)/4 .
\end{split}
\]
Use the radial bound for the function, its Lipschitz constant,
and \(|x_0|\,|\Delta\nabla U_*|\le3.75|\Delta x|\) by the
argument of (70). The maximum over \(|M|,|W|\le1\) for a linear
form is bounded by the sum of absolute values, also applied
componentwise. For the outer cells containing zero powers, enclose
\(x^e\) and \(x^e\log x\) from the nonzero endpoint by monotonicity
of their absolute values there. Only the value and the first-order
coefficient from Section 18.3 are needed. The sum of the bounds in
`variation` is below \(.0061,.045\), respectively. The vector
bound is a norm bound.

The midpoint computation uses \(D_*=2^{100}\) as above. At each
argument \(x=(x_1,x_2)\), write \(r_0^2=x_1^2+x_2^2\) and
\(a+ib=(x_1+i x_2)^3\). For \(q'=r_0^2/(1.146t^2)\)
put \(H'=H_3(q'), L=H'+2q'H_3'(q')\), setting both to one
at \(t=0\) away from zero. The formulas used are
\[
 U_{.573t^2I}=H'a/(4r_0^2),\quad
 \nabla U_{.573t^2I}
    =\frac{(x_1aL+3x_2bH',\ x_2aL-3x_1bH')}{4r_0^4}.
\]
We give details on the \(10^{-5}\) total rounding allowance
in `sector_check`.

* At a mesh point, entries of \(P,Q\) are within \(2^{-85}\)
  of their true values. The scaled forms for \(x,y\) have absolute
  errors below \(10^{-23}\) componentwise as in Section 19.3.
  If the rounded squared radius is below \(2^{-36}\), the code
  checks separately that both components and \(|y|\) are below
  \(2^{-36}\) in the rounded data. Even dropping these terms
  costs below \(10^{-8}\) per row for both outputs, by
  \(|U|\le r_0/4,\ |\nabla U|\le.75,\ |Q|<10\).
* Otherwise view the rounded coordinates first as exact. Their
  radius is at least \(2^{-18}\). Transferring back to the true
  coordinates costs less than \(10^{-12}\) per row by
  \(r_0\|D^2U\|\le2.08\), using radius at least \(2^{-19}\)
  along the segment, \(|y|<12\), and the bounds on \(Q\).
  The rounded sum of the two squares differs in relative value
  by at most \(2^{-63}\). If \(t>0\) then
  \(1.146t^2\ge1.146/48^2>2^{-12}\), and its absolute rounding
  error is at most \(2^{-100}\). The subsequent division, also
  rounded within \(2^{-100}\), thus has relative error below
  \(2^{-61}\).
* For the scalar factors the derivatives in \(\log q'\) have
  moduli at most 1 and \(4.16\), by the bounds on \(j,6j+4k\).
  For rounded \(q'<1/16\) use the 12-term series from Section
  18.4, multiplying terms by \(2i+1\) for \(L\). The omitted
  terms are bounded by the first omitted term below \(10^{-25}\)
  and the rounded recursion adds less than \(10^{-27}\).
  Else use \(v'=1/q'\), \(e=e^{-q'}\), and
  \(L=1+2v'+4ev'-6(1-e)(v')^2\). At \(q'\ge64\) using zero
  for \(e\) costs below \(2\cdot10^{-28}\). Below 64 use
  the degree 12 exponential series at \(-q'/2048\) and eleven
  squarings. The Taylor error there is below \(10^{-28}\)
  and the total exponential error below \(10^{-24}\) by the
  same recurrence as in Section 19.3. Since \(v'\le16\),
  the two scalar errors including the argument perturbation are
  below \(10^{-15}\).
* The rounded real and imaginary cubics differ from their values
  at the rounded coordinates by at most
  \((4r_0+1)2^{-100}\), using the errors of the squared terms.
  Dividing this by \(r_0^3\) gives less than \(10^{-13}\)
  at \(r_0\ge 2^{-18}\). The formulas for the two output
  quantities above use integer numerators and denominators
  from these values with just one final division per component,
  hence with \(|a|,|b|\le r_0^3, |H'|\le1, |L|\le3\)
  and \(r_0<12\) their absolute errors are below \(10^{-11}\).
  Multiplying by the matrices and by \(y\) and summing with
  the absolute row weights, including the rounded \(p\), is
  covered by the stated allowance. The position and sign sums
  are normalized averages.

### 20.3 Checking the inequality on rectangles

Partition the varying coordinate and \(t\) by steps of \(1/48\)
with \(0\le t\le20/48\). On \(M=1\), \(W<5/8\) and
\(t>1/4\) imply \(m<4,w<2.5\), so those open cells need no
check. All other cells are included. In each, bilinear interpolation
of \(J_0\) loses at most \(19/(8\cdot48^2)\) by the two
curvature bounds. For \(C_0\) the nearest corner loses at most
\(27/(2\cdot48)\) in norm. Apply these errors, the position
errors and (75) to the minimum value and maximum vector norm at
the four corners. Subtract the squared upper norm divided by 40
and subtract the interval upper bound of
\[
 .021M^2-.01195t^2-.035W^2-.70(W-.4t)_+^2+.05(M-1.5t)_+^2 .
\]
The resulting lower bounds on 1680 cells all exceed \(.00657\).
This completes the verification of (68) for every amplitude.

## 21. Final arithmetic and scope of verification

The routines `wc`, `bands`, `integration`, `sector` and
`conclusion` in `proof_constants.py` check the scalar margins
in Sections 13–20 with the elementary functions of Section 18.
For (72) use the larger weight \(p=.847\) in every subtracted
cost and take \([0,.00633]\times[0,1.172]\) for
\((\sqrt d,R_*)\). Evaluate the entire lower bound with
interval operations and bisect until each lower endpoint exceeds
\(3\cdot10^{-8}\). Choose the first coordinate for bisection
if 2000 times its width is at least the second width. This uses
1005 nodes, including internal nodes, and gives a lower bound
greater than \(.0000000300012\). The endpoint cosines for the word bound are computed by the direct trigonometric intervals of
Section 18.1.

The two files of integer sums are included for reproducibility.
The first lists the three signed values of Section 19 in order
of the positive roots for the first and second variables, from
largest to smallest, scaled by \(2^{200}\). The second starts
with the two position error bounds in units of \(2^{-172}\)
and lists the triples of Section 20 in order of branch, varying
coordinate and scale, including zero placeholders in the omitted
region. Its triples have denominator \(4096\cdot2^{200}\).
The program independently recomputes the integer arrays from
the rules and checks equality before applying the rectangle tests.
The workers, if used, communicate integer sums via anonymous pipes.
No random seed or host floating point calculation enters the
certificate. These checks verify the finite inequalities. The
probability arguments and the limiting steps are proved above
as mathematical arguments.
