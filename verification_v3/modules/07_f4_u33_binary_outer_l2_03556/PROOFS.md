# U33: exact binary outer calibration by single-band Poisson valleys

## 1. The statement, data, and scope

A finite probability tree emits a word in an ordered alphabet of size \(n\). At an entry \(v\) the current letter and full entry history (including all currently available signals) are known. Let \(r_v\) be its reach probability, and \(a_v,b_v\) the conditional probabilities that all later letters are strictly greater, respectively strictly smaller. The empty suffix satisfies both. Empty words and repeated letters are allowed. Set \(M_q(n)=\sup\sum_v r_v(a_v b_v)^q\).

**Word theorem.** For every row below and every integer \(n\ge1\), \(M_q(n)\le n^s\), where \(s=H+\delta,\ q=1+s/(2r),\ p=q/(2q-1)\). In particular **\(q=p/(2p-1)\) exactly**, even in the height-smoothing step (§8). There is no fitted or improved angle: \(\rho=\cos(\pi H)\) throughout.

**Calibration theorem.** The simultaneous binary point-forecast game (the adaptive opponent does not see the current draw) has expected rooted exact-price cost \(V_{T,r}\le\widetilde O_r(T^{u})\) and expected power cost \(V^P_{T,r}\le\widetilde O_r(T^{r u})\), for every integer horizon \(T\ge1\), with \(u=(r+s)/[r(r+1+s)]\). Here \(B_x=\sum_{t:p_t=x}(y_t-x)\), \(C_{T,r}=(\sum_x|B_x|^r)^{1/r}\) and \(P_{T,r}=C_{T,r}^r\); no normalization by bucket count. Binary outcomes are \(y_t\in\{0,1\}\). For the pure exponents \(U\) in the table the bound is \(O_r(T^U)\) **without logarithms**. We do not remove logs at \(u\) itself. No lower bound, optimality, or claim about the fractional game.

| \(r\) | \(s\) | \(q\) | \(p\) | \(m\) | \(u\) (tilde) | \(U\) (pure) |
|---|---|---|---|---|---|---|
|2|46349/100000|446349/400000|446349/492698|11|246349/692698|355637/1000000|
|3/2|11351/25000|86351/75000|86351/97702|9|97702/221553|44099/100000|
|3|47449/100000|647449/600000|647449/694898|15|347449/1342347|6471/25000|

In every row \(\delta=1/25000,\ \eta=1/200000,\ \tau=10^{-9},\ e_0=1-p\). The short profile parameters are \((d,a,b)\), the long profile \((L,A,B)\); equality of these letters with unrelated later bills/powers denotes no identification. The last column \(b_0\) is a rational upper bound for \(c\sqrt{2D}\). All finite decimals are exact rationals.

|r|H|short|long|\(\kappa\)|\(D\)|\(c\)|\(C\)|\(\gamma\)|\(K_{\max}\)|\(b_0\)|
|---|---|---|---|---|---|---|---|---|---|---|
|2|.46345|(3.8,.641,1.031)|(32,.503,.959)|.3215|46|.083|.13|.0825|3.918|.80|
|3/2|.454|(4,.67,1.043)|(33.5,.505,.948)|.3619|48|.08|.15|.102|3.907|.79|
|3|.47445|(3.55,.608,1.018)|(34.5,.502,.972)|.2702|48|.0535|.107|.0845|3.937|.525|

Sections 2–10 reproduce the single-band analytic argument with these parameters; Section 11 supplies the word-to-game reduction and Section 12 the independent peer-review ledger. In Sections 2–10 only, \(T=\log n\), not the game horizon. Constants may depend on the specified row but not on the tree, column, old thresholds or \(n\).

## 2. The path and its one-sided comparisons

Give the letters consecutive integer positions. Start with a centered
Gaussian process \(S\) modulo additive constants with
\(\mathbb E(S_x-S_y)^2=|x-y|^{2H}\) for real positions. To construct
its finite-dimensional distributions use the vectors
\(e^{ix\xi}-1\) with inner product given by integration against a positive
constant times \(|\xi|^{-1-2H}d\xi\) in the real space with conjugate
symmetry. The unit-distance squared norm is finite and positive.
Normalizing it to one and changing scale gives the formula. Distinct
integer increments on a finite segment have nonsingular covariance
by independence of the corresponding trigonometric polynomials.

Independently use a Poisson process of intervals \([x,x+l]\) with
intensity
\[
       \eta\,dx\,dl/l^2,\qquad 1\le l\le e^{40}n.
\]
We need only its restriction to a bounded set of centers containing all
intervals used below. Equivalently, on every finite region draw a
Poisson count with the indicated mean, then draw the points independently
from normalized intensity. The multinomial expansion gives independence
on disjoint regions. The new path is
\[
       S'_j=S_j- T^2 \sum_{[x,x+l]\ni j} l^H.                  \tag{2}
\]
It has centered stationary increments. The jump contribution to an
increment is compound Poisson with a nonzero jump measure. It has
positive fourth cumulant, as is seen by expanding the log moment
generating function \(\int (e^{tz}-1)d\Lambda(z)\) of its jumps.
In particular the increment law is non-Gaussian. The mean positive
part \(c_n\) of a unit increment is at least the Gaussian one by
independence and convexity. The expected range on the alphabet is
\(O(n^H(1+T)^3)\). Indeed each coverage count has mean
\(\eta(T+40)\) and exponential moment at one equal to
\(\exp((\exp(1)-1)\eta(T+40))\). Summing these moments bounds the
expected maximum count by \(O(1+T)\) using Jensen's inequality.
The Gaussian range is \(O(n^H\sqrt{1+T})\) by the same argument
applied to both signs with the Gaussian moment formula.

Fix a free interior column \(i\), a starting height \(y>0\), and
arbitrary old thresholds \(t_j\in[0,\infty]\) off the column, with
infinite thresholds at the endpoints. Write the heights as
\(y+S'_j-S'_i\). An arm succeeds if, walking outward, it reaches
a nonpositive height before exiting the alphabet or encountering
a positive height at or above its threshold. Let \(f,h\) be the
respective probabilities, \(j\) the joint one. Their integrals
over \(y\ge t\) are \(A,B,J\).

Delete from the construction all Poisson intervals containing \(i\).
Denote probabilities and integrals for this comparison by a subscript
\(0\). An interval containing \(i\) can only reduce each outward drop
\(S'_i-S'_k\). Success is increasing in the vector of these drops.
Indeed, up to null boundary events, it is the union over possible
exit indices \(k\) of
\[
   S'_i-S'_k\ge y,\qquad S'_i-S'_b\ge y-t_b
                  \quad(b\text{ strictly between }i\text{ and }k).   \tag{3}
\]
An earlier nonpositive height already succeeds. Null ties follow by
conditioning on the Poisson process. The chance of no deleted interval
is \(e^{-\eta(T+40)}\). Thus
\[
     j\le j_0,\qquad f\ge e^{-\eta(T+40)}f_0,\qquad
     h\ge e^{-\eta(T+40)}h_0.                                    \tag{4}
\]
In the comparison law the remaining Poisson points on the two sides
are independent. We will prove, uniformly in the old thresholds and the cut,
with the probabilities averaging over the private Poisson points,
\[
          j_0(y)\le e^{10^{-7}T}(f_0(y)h_0(y))^p + e^{-T^2/2}.
                                                                    \tag{5}
\]

## 3. A centered entropy estimate for two Gaussian arms

We give details of the Gaussian inequalities needed for (5).
For a density relative to a reference probability, entropy means
\(\int f\log f\). It is nonnegative by Jensen. Conditioning on a
set of probability \(j_*\) costs \(-\log j_*\). Any law supported on
that set has entropy at least this much by changing the reference to
the conditional law. Entropies add by the conditional chain rule,
obtained by factoring densities. Relative to a standard Gaussian the
entropy of a law with mean \(m\) is \(\|m\|^2/2\) plus the entropy
of its centered translate, by the Gaussian density formula. In
particular translating by \(v\) changes the entropy by
\(m\cdot v+\|v\|^2/2\).

Take two finite Gaussian observation spaces in a common standard
Gaussian, with orthogonal projections \(P_1,P_2\) and angle bound
\(\|P_1P_2\|\le\rho<1\). In orthonormal coordinates write the
observations as \(X,Y\) with marginal covariances identity and
cross covariance \(R\). Condition on a product of two convex
polyhedra of positive probability, one in each observation. Write
\(d_0,d_1,d_2\) for the joint and marginal entropies, \(m\) for the
joint mean in independent Gaussian coordinates, and put
\[
    M=\tfrac12\|m\|^2,\quad E=\tfrac12(\|P_1m\|^2+\|P_2m\|^2),
    \qquad r_*=d_0-M .
\]
Then
\[
                      d_1+d_2\le E+(1+\rho^2) r_* .             \tag{6}
\]
Unused independent Gaussian coordinates make no difference.

**Variance bound.** For a standard Gaussian restricted to a convex
polyhedron the variance of a smooth function is at most the mean
squared gradient. For covariance \(V>0\) the gradient uses the
quadratic form \(V\), by a linear change. Here is a proof. Smoothly
approximate the indicator by positive log-concave weights bounded by
one, for instance a product of \((1+\exp(-kL))^{-1}\) over the
defining affine inequalities \(L\ge0\). Each fixed weight \(b\)
has bounded derivatives of its logarithm of all positive orders.
Let \(P_t\) denote convolution with \(N(0,tI)\). The function
\(b_s=P_{1-s}b\) is log-concave. To recall the integration argument,
if positive integrable functions satisfy
\(h((1-\theta)x+\theta y)\ge f(x)^{1-\theta}g(y)^\theta\),
then \(\int h\ge(\int f)^{1-\theta}(\int g)^\theta\).
In one dimension match quantiles by the increasing map \(y=U(x)\)
of the normalized densities and integrate with derivative
\(1-\theta+\theta U'\ge(U')^\theta\). The density identity for
\(U'\) gives the claim. Apply this successively in coordinates.
The positive continuous functions with Gaussian decay used for the
convolution meet these hypotheses. Apply the claim to the joint
log-concave integrand of the convolution.

For smooth bounded \(F\) with bounded derivatives set
\(u_s=P_{1-s}(bF)/b_s\). Write \(\mathcal A_s\) for
\(\partial_s+\Delta/2+\nabla\log b_s\cdot\nabla\).
Then \(\mathcal A_s u_s=0\). Differentiation of
\(P_s(b_s G_s)(0)\) gives \(P_s(b_s\mathcal A_sG_s)(0)\).
The images of \(u_s^2\) and \(|\nabla u_s|^2\) under \(\mathcal A_s\)
are \(|\nabla u_s|^2\) and
\[
   \|\nabla^2 u_s\|_{\rm HS}^2
   -2\nabla u_s^T(\nabla^2\log b_s)\nabla u_s\ge0.
\]
Integrating the first identity and bounding its integrand by the
endpoint using the second proves the variance bound after normalizing.
All differentiations follow from Gaussian convolution and the bounded
derivative ratios at fixed \(k\). Dominated convergence gives the
indicator case. Truncation extends it to linear functions.

**Maximal correlation after conditioning.** For bounded \(F(X)\)
let \(U(y)=\mathbb E[F(X)\mid Y=y]\) under the conditioned law.
Given \(y\), the conditional Gaussian has pre-restriction mean
\(Ry\) and covariance \(V=I-RR^T\). The left restriction is fixed.
Differentiating the normalized integral gives
\[
 \nabla U=R^TV^{-1}\operatorname{Cov}(X,F\mid y),\qquad
 |\nabla U|^2\le\frac{\rho^2}{1-\rho^2}\operatorname{Var}(F\mid y).
\]
The last step follows from the variance bound for linear functions
of the conditional Gaussian and Cauchy–Schwarz. Apply the joint
variance bound to \(U(Y)\), which only uses the identity marginal
covariance in the gradient. Smooth truncations on large balls justify
the application since \(U\) and its first derivative are bounded.
Thus \(\operatorname{Var}(U)\le\rho^2\operatorname{Var}(F)\) by
total variance. By truncation and Cauchy–Schwarz the absolute
correlation of any two square-integrable one-arm tests is at most
\(\rho\). This also holds with no conditioning. It is unchanged
by translations and holds for independent products of pairs with
this bound. To see the latter, split the centered test spaces into
constant in the first pair, constant in the second, and centered
in both variables. Conditional expectation on the opposite
observations acts on these orthogonal pieces with norms at most
\(\rho,\rho,\rho^2\), respectively, by iterating the one-pair bound.

**Entropy integration.** Center the conditioned law and smooth it by
the map \(Z\mapsto e^{-t}Z+\sqrt{1-e^{-2t}}G\) with an independent
standard Gaussian \(G\). The two projections still have maximal
correlation at most \(\rho\) by the product property. Let \(f_t\)
be the density relative to the standard Gaussian and let
\(W=\nabla\log f_t\). It has mean zero by integration by parts
and centering. The corresponding two marginal scores are
\(W_i=\mathbb E[P_iW\mid P_i Z_t]\), by differentiating the
marginal integral. In particular,
\[
 |\mathbb E\langle W_1,W_2\rangle|
 \le \rho^2(\mathbb E\|W_1\|^2\mathbb E\|W_2\|^2)^{1/2}.
\]
Indeed use bases diagonalizing the cross matrix, a factor \(\rho\)
from its singular values and a second from scalar test correlations.
For \(I_i=\mathbb E\|W_i\|^2\), conditioning and Cauchy–Schwarz give
\[
 I_1+I_2=\mathbb E\langle W,W_1+W_2\rangle
      \le (\mathbb E\|W\|^2)^{1/2}\sqrt{(1+\rho^2)(I_1+I_2)} .
\]
For this smoothing, the derivative of the entropy is
\(-\mathbb E\|W\|^2\) since
\(\partial_t f_t=\Delta f_t-x\cdot\nabla f_t\), by direct
Gaussian convolution and integration by parts. This applies also
to each projection. For detail on limits, the initial centered
density is bounded by \(A e^{B|x|}\) in each fixed dimension.
This bound with enlarged constants holds for all the smoothed
densities and their marginals. On compact positive time intervals
the convolution also gives a lower bound \(a e^{-b|x|^2}\) by
integrating on a bounded set of positive mass. The first two
derivatives are bounded by an exponential in \(|x|\) times a
polynomial by differentiating the Gaussian kernel. These estimates
allow differentiation and integration by parts on growing balls
with vanishing boundary terms. The Fisher integral is finite also
by writing the score as the conditional expectation of the Gaussian
noise score plus the smoothed input. Dominated convergence gives
the initial entropies as \(t\downarrow0\) and zero as
\(t\to\infty\), using the convolution formula for the densities
relative to the invariant Gaussian. Integrating the last inequality
and restoring the means proves (6).

We need the following consequence of the proof. For a centered
input law with the same exponential bound on the relative density,
the centered entropy inequality used above only needs the angle
bound for the reference projections and the maximal correlation
bound for the two projected inputs. In particular one may first
enlarge the Gaussian arms by independent private coordinates,
condition on a product of convex polyhedra, center, then retain
only a subspace of each arm. Test correlations cannot increase
on passing to subspaces. The density bound holds on projecting
by integrating the exponential bound over the orthogonal complement.
Thus the sum of the two retained centered entropies is at most
\(1+\rho^2\) times the joint centered entropy of the retained
coordinates. This uses the entropy integration on the joint span
of those coordinates.

## 4. Normal directions on the logarithmic axis

Divide a Gaussian outward drop at distance \(r\) from the cut by
\(r^H\) and index it by \(t=\log r\). For two observations whose
log distances differ by \(x\), the same-arm and opposite-arm
covariances are
\[
 K(x)=\cosh(Hx)-\tfrac12|2\sinh(x/2)|^{2H},\qquad
 L(x)=\cosh(Hx)-\tfrac12(2\cosh(x/2))^{2H}.
\]
Write \(\widehat F(\omega)=\int F(x)e^{-i\omega x}dx\). Put
\(k=\widehat K\), \(\rho=\cos(\pi H)\) and
\(R(\omega)=\rho/\cosh(\pi\omega)\). We have
\[
 \widehat L=kR,\qquad
 \frac{B}{A^2+\omega^2}\le k\le K_{\max},\qquad
 k(1-R/\kappa)\ge\frac{b}{a^2+\omega^2}.                  \tag{7}
\]
Indeed
\[
 K(x)=\tfrac12e^{-H|x|}+\tfrac12\sum_{j\ge1}c_j e^{-(j-H)|x|},
 \quad c_j=(-1)^{j+1}{2H\choose j}>0,\quad \sum c_j=1.
\]
This follows by the binomial series and monotone convergence at
the endpoint. For the first identity in (7), extend \(L\) analytically
to \(|\Im x|<\pi\) using the right half-plane for \(2\cosh(x/2)\).
The boundary values at \(x\pm i\pi\) average to \(\rho K(x)\).
The leading exponentials cancel at both infinities, giving uniform
exponential decay in the closed strip by the binomial expansion.
Integrating on shifted lines and taking the two boundary limits gives
the identity. For the one-arm lower bound on \(k\), retain the first
two exponentials in \(K\) and use convexity of
\(u\mapsto1/(u+\omega^2)\) with weights \(H,2H(1-H)\) on
\(H^2,(1-H)^2\). For the upper bound on \(k(0)\) use the terms
through \(j=16\) and the remaining coefficient mass. For the last
bound in (7) retain terms through \(j=16\) and check the resulting
one-variable inequality as in Section 10. The expansion into
integrable nonnegative transforms also proves Fourier inversion here.

The Gaussian arm space may be identified with functions of \(\omega\)
having conjugate symmetry and measure \(k\,d\omega/(2\pi)\), using
the real inner product. The observation at \(t\) has vector
\(e_t(\omega)=e^{-i\omega t}\). The cross inner products insert
the multiplier \(R\). This follows from (7). It constructs both
spaces jointly, since \(0\le R\le\rho<1\). All the finite collections
considered below therefore obey (6), including when we enlarge either
arm by further vectors in its own space.

Use the two even profile triples of the current row in §1; write \(d'=L,\ a'=A,\ b'=B\). For a generic triple put
\[
 B_d=d-2\tanh(ad/2)/a,\qquad
 \phi_{d,a,b}(x)=\sqrt{\frac{b}{a^2B_d}}
       \left(1-\frac{\cosh(ax)}{\cosh(ad/2)}\right)_+.
\]
Denote the first profile by \(Z\), the second by \(W\). Write
\(z=\widehat Z,\ w=\widehat W\). These letters for profiles and
transforms are distinct from the scores in Section 3. Integration
by parts on the support yields
\[
 \int \frac{(\phi')^2+a^2\phi^2}{b}\,dx=1 .
\]
Thus any sum of translates on consecutive disjoint intervals of
length \(d\) has squared norm in this integral equal to the sum of
the squared coefficients. Here and below the functions vanish at
the endpoints of their supports.

Two consequences will be used.

* On one arm, a shift of the observation means by a translate
  \(W(t-u)\) is represented by the vector
  \(v_u=e_u w/k\). For any translates whose supports have disjoint
  interiors, \(\|\sum_j a_jv_{u_j}\|^2\le\sum_j a_j^2\)
  by (7) and Plancherel.
* In the joint observation array we can split off independent
  standard normals, one per translate of \(Z\) in a tiling on
  each side. Each normal adds only the specified translate to
  its own arm. Moreover the remainder can be realized on two arm
  spaces with angle bound \(\kappa\).

  To see this, start by taking as private covariance on each arm
  the kernel with multiplier \(k(1-R/\kappa)\), independently
  on the two arms. The remaining joint multiplier has diagonal
  \(kR/\kappa\) and off-diagonal \(kR\), hence has angle at most
  \(\kappa\). For the private part the vectors
  \(e_u z/[k(1-R/\kappa)]\) have the same disjoint-support norm
  bound as above by (7). Thus by duality the sum of their profile
  outer products on a tiling is dominated by the private
  covariance. Split these profiles off with independent normal
  coefficients and realize the leftover positive semidefinite
  form separately on each side. Adjoining the leftovers to the
  remaining arms preserves their angle bound.

  All these statements apply also on finite extensions of the
  observation lists by further vectors in the original arm spaces.
  Indeed the multipliers describing the private and remaining
  forms are dominated by a constant times \(k\). The norm bound
  for the profile functionals holds for all input vectors.
  It suffices to split off the finite list of short normals
  whose supports meet the constrained observations. The remaining
  short profiles have zero evaluations at the constraints.

## 5. The cost of a Gaussian orthant

Take any finite lists of log distances on both arms. Condition on
the event \(\mathcal E\) that specified individual observations
are above their respective finite constants. Remove vacuous constraints
and merge repeats. Assume the probability is positive. In this section
\(d_0=-\log\Pr(\mathcal E)\), and \(M,E,r_*\) are from (6).
The mean in independent coordinates is a combination of the
constrained observation vectors. Denote its real coefficients by
finite signed atomic measures \(\alpha_1,\alpha_2\) on the two
log axes. The representation follows by independence of the orthogonal
complement. It is unchanged when unused directions are added.

For \(j=1,2\), define two real functions
\[
   U_j(u)=\int Z(t-u)\,d\alpha_j(t),\qquad
   \widehat V_j=w(\widehat\alpha_j+R\widehat\alpha_{3-j}).
                                                                    \tag{8}
\]
The second is precisely \(\langle m,v_u\rangle\) on arm \(j\),
including the contribution of the other arm, by Fourier inversion.
In particular for a tiling by the long blocks,
\(\sum V_j(u)^2\le \|P_j m\|^2\) by the norm bound in Section 4.
All functions in (8) are square integrable.

Let \(N\) be a standard normal, \(Q(t)=\Pr(N\ge t)\),
\(\varphi(t)=e^{-t^2/2}/\sqrt{2\pi}\), \(x(t)=\varphi(t)/Q(t)\).
This is the conditional mean above \(t\). Define
\[
 h(x(t))=-\log Q(t),\quad h(0)=0,\qquad
                  k_*(x)=h(x)-x^2/2\quad(x\ge0).
\]
The function \(x(t)\) increases from zero to infinity.
Indeed \(x'=x(x-t)>0\) and the conditional variance is
\(1-x'>0\). Hence \(h'(x)=1/(x-t)\) increases and \(h\) is convex.
Also \(k_*\ge0\) by the entropy decomposition.

Fix finite arm spaces containing the observations and the
projections of \(m\) onto the two full original arms. They can
also contain any finite list of further directions, as needed
below. Let \(d_j\) denote the entropy on each such original
arm under the conditioning. We claim
\[
       d_0-p(d_1+d_2)\ \ge\ M-pE+
          \frac{e_0}{d}\sum_{j=1}^2\int k_*(U_j(u))\,du .         \tag{9}
\]
In particular the mean energies here refer to the original arms.

Use the independent splitting of Section 4 for any short tiling.
The original observations and extensions are linear images of
the enlarged arm observations, preserving the inner products of
their representing vectors. The joint entropy and the joint mean
energy are unchanged upon passing to the enlarged realization.
Indeed the extra coordinates orthogonal to the span of the
constrained vectors keep their reference distribution independently.

Center the enlarged conditional law. Write its entropy
\(r_*=r_{\rm rem}+r_{\rm pr}\) by conditioning first on the
remainder of the splitting. Thus \(r_{\rm rem}\) is the centered
entropy of the joint remainder and \(r_{\rm pr}\) the average
conditional entropy of the short normals, centered using their
**unconditional means under the event**. By Section 3 applied with
angle \(\kappa\), the sum of centered entropies of the two marginal
remainders is at most \((1+\kappa^2)r_{\rm rem}\). The enlargement
has angle at most \(\kappa\) and the original constraints are still
a product of convex polyhedra in the two enlarged arms, so the
consequence at the end of that section applies. The conditional
entropy terms for the short normals on the two enlarged marginal
arms sum to at most \(r_{\rm pr}\), by convexity under mixing
conditional laws and the chain rule with a product reference.
Projecting back onto the original arms can only reduce the
centered entropies. Consequently
\[
 d_1+d_2-E\le (1+\kappa^2) r_{\rm rem}+r_{\rm pr}.
\]
Since \(p(1+\kappa^2)\le1\), this leaves \((1-p)r_{\rm pr}\)
in the lower bound on \(d_0-p(d_1+d_2)-(M-pE)\).

To bound \(r_{\rm pr}\), return to uncentered normal coordinates
and condition on the remainder. Each short normal under
\(\mathcal E\) is a standard normal truncated below at some value,
possibly \(-\infty\). The constraints factor because the supports
are disjoint in their interiors and the profiles are nonnegative.
The unconditional mean under \(\mathcal E\) of the corresponding
short normal is \(U_j(u)\) by the linear representation of \(m\).
In particular \(U_j(u)\ge0\). By Jensen the average uncentered
conditional entropy for that normal is at least \(h(U_j(u))\).
Centering by its unconditional mean reduces this average by
\(U_j(u)^2/2\). We have therefore bounded \(r_{\rm pr}\)
below by the sum of \(k_*(U_j(u))\) on the tiling. Average the
resulting inequality over the tiling origin in \([0,d]\).
The original entropy difference and mean energies stay fixed,
proving (9).

We need two scalar inequalities. Their proofs by rational enclosures
are in Section 10. For \(x\ge0,\ v\in\mathbb R\),
\[
 e_0 k_*(x)+p\frac d{d'}(v^2/2-D)_+
           \ge\tfrac12\{\gamma x^2-C(x-cv)^2\}.                 \tag{10}
\]
At every real frequency, for both choices \(b_\pm=1\pm R\),
\[
 d k b_\pm(1-p b_\pm)+\gamma z^2-C(z-c w b_\pm)^2\ge0.        \tag{11}
\]
To see how they enter, the quadratic forms \(M,E\) are integrals
with respect to \(d\omega/(2\pi)\), with symbols
\(k\mathcal B/2, k\mathcal B^2/2\) on the vector of transforms
of \(\alpha_1,\alpha_2\). Here \(\mathcal B\) has diagonal one and
off diagonal \(R\). This follows from the joint inner products and
projection onto either full arm. In the finite-dimensional application
we may include the projections of \(m\) as extra vectors of the arms,
so these forms are exact. Diagonalizing into the sum and difference,
then using Plancherel in (8), (11) gives
\[
 M-pE+\frac{1}{2d}\sum_j\int
       [\gamma U_j^2-C(U_j-cV_j)^2]\,du\ge0.
\]
Combining (9) and (10) now gives
\[
 d_0 \ge p\left(d_1+d_2
              -\frac1{d'}\sum_{j=1}^2\int(V_j^2/2-D)_+\,du\right).
                                                                    \tag{12}
\]
This inequality isolates the part of the cost to be supplied by
the Poisson intervals.

## 6. How one interval removes a large displacement

Return to the comparison law in (4). Fix both private Poisson
configurations, denoted by \(\omega_1,\omega_2\) in this section.
Let \(F_j(\omega_j)\) denote the true one-arm success probability
over the Gaussian part at height \(y\). We first replace (3) by
a short union of orthants, allowing arbitrary values of the private
valleys.

Partition \([0,T]\) into bins of length at most \(T^{-10}\) using
\(O(1+T^{11})\) bins. For each nonempty bin of observations, choose
the first log distance as a representative. Except on a Gaussian
event of probability at most \(e^{-T^3}\), on both sides all
normalized Gaussian observations differ from their representative
by at most \(1/T\). Indeed their difference variance is bounded by
a constant times \(T^{-20H}\), by the increment variance formula and
the change of normalization. A Gaussian tail estimate and a union
bound over at most \(2n\) observations suffice.

In a particular bin retain exactly the earlier-bin lower constraints
from (3), normalized by the respective distances to power \(H\) and
with the private drops subtracted. Within the bin, for each possible
exit form the maximum of its normalized required exit value and all
its normalized preceding threshold constraints within that bin.
Let \(b\) be the minimum of these maxima. Require only the
representative to be at least \(b-1/T\) in this bin. These
orthants cover success outside the exceptional event. Conversely
the same orthant with \(b+1/T\) suffices outside that event,
by choosing a minimizing exit. This argument does not approximate
the thresholds or Poisson drops by continuous functions.

Choose a bin on each side and let \(\mathcal E\) be the intersection
of the two covering orthants. Discard contributions with
\(\Pr(\mathcal E)<e^{-T^2}\). For the others use Section 5, so
\(\|m\|\le\sqrt2 T\). Fix any tiling by the long intervals with
centers \(u\). Write \([a,a+L]\) for one of these log blocks.
If it meets \([0,T]\), associate to it, on the corresponding arm,
the following region in the space of Poisson intervals. In outward
coordinates the nearer endpoint is at distance \(z_0\in(0,e^{a-.01})\)
and the interval length lies in \([e^{a+L+.01},e^{a+L+3+.01}]\).
These lengths are admissible since \(-L\le a\le T,\ L\le36\). All such
intervals are private and cover the physical distances of the
enlarged block \([a-.01,a+L+.01]\) in log coordinates. In particular
they cover every point of any bin whose representative belongs to
the block, once \(T^{-10}<.01\). Their count has mean
\[
             \lambda=\eta e^{-(L+.02)}(1-e^{-3}).                     \tag{13}
\]
These regions are disjoint for distinct blocks of a tiling and for
the two arms.

Select the blocks where \(V_j(u)^2/2>D\). There are only finitely
many since the squared values sum to at most \(2T^2\) on each arm.
For each selected block meeting \([0,T]\), add **one further point**
in its region, even if a point was there already. For selected blocks
outside \([0,T]\) there is nothing to add. The following bound holds
for every choice of the new points. Let \(d_j\) be the marginal
entropy in (9) using arm spaces enlarged by the selected \(v_u\)
and the projections of \(m\). Translate the conditioned marginal on
arm \(j\) by
\[
                           -\sum_{u\ \mathrm{selected}} V_j(u)v_u .
\]
Its entropy is now at most \(d_j-\frac12\sum_{\rm selected} V_j(u)^2\)
by the translation identity and the norm bound. At any observation in
a selected block the normalized Gaussian displacement has absolute
value at most \(\sqrt2 T\|W\|_\infty\), whereas the added downward
valley increases the normalized drop by at least \(T^2\), since its
length is at least the distance. Outside the selected supports the
translation has zero effect. All extra Poisson drops are favorable.
For the bin constraint at a representative in a selected block,
every individual required value in its minimum of maxima goes down
by at least \(T^2\), because the enlarged block covers the entire bin
and the length dominates every distance there. Thus the same
compensation holds for this constraint. This use of the enlargement
does not require a continuity assumption on the Poisson part.

Finally translate by \(2/T\) times the unit Gaussian vector of the
bin representative on that arm. This increases its value by \(2/T\)
and cannot lower any other observation, by \(K\ge0\). The additional
entropy is bounded by an absolute constant, since the current mean
norm is \(O(T)\). Consequently the translated law is supported on
the sufficient orthant for the augmented configuration. Its Gaussian
reference probability is at least the exponential of minus the
resulting entropy. Removing the exceptional event of probability
\(e^{-T^3}\) costs at most a fixed factor for large \(T\), since
\(d_j\le d_0\le T^2\) by the chain rule. Thus
\[
 F_j(\omega_j+\text{new points})
   \ge \exp\left(-d_j+\tfrac12\sum_{\rm selected} V_j(u)^2-O(1)\right).
                                                                    \tag{14}
\]
All the enlarged spaces above are finite dimensional for each
application. The exterior log blocks cause no difficulty since
their shifts vanish at the original observations.

## 7. Averaging the private intervals

For fixed tiling phase \(\theta\in[0,L)\), on one arm write
\(\mathcal I\) for the finite list of long blocks meeting \([0,T]\).
For \(B\subset\mathcal I\) let \(\xi_B\) contain one fresh point
drawn independently from normalized intensity in each of its regions.
Define the positive quantity
\[
   U_{j,\theta}(\omega_j)=
       \sum_{B\subset\mathcal I} e^{-pD|B|}
               \mathbb E_{\xi_B}F_j(\omega_j+\xi_B)^p .          \tag{15}
\]
For fixed private configurations, (14) applied to the selected
subset gives
\[
 \log U_{j,\theta}\ge -p d_j+
             p\sum_{u\ \mathrm{in\ tiling}}(V_j(u)^2/2-D)_+-O(1).
\]
For exterior blocks the saving has only been reduced by including
the charge \(D\). Sum over the two arms, use (12) for the
extension chosen at this phase, and then average in \(\theta\).
Only the sums of the savings still depend on the phase on the
right, since the integrals in (12) are independent of the
extension. The mean of the sum over centers is exactly
\(1/L\) times the integral. Hence we obtain
\[
   \Pr(\mathcal E)=e^{-d_0}
       \le e^{O(1)}\,\mathbb E_{\theta}
                        [U_{1,\theta}(\omega_1)U_{2,\theta}(\omega_2)]
                                                                    \tag{16}
\]
by Jensen's inequality. This order of averaging allows the profitable
blocks to depend on the event.

If \(N_B\) denotes the original count in the region for a *single*
block \(B\), adding one independent point gives the count-size-biased
law, of density \(N_B/\lambda\) relative to the original law. This
follows by dividing successive Poisson count probabilities, since
given the count all the points are independent with the same
distribution. Thus the expectation of (15) over the private
configuration equals
\[
   \mathbb E\left[F_j(\omega_j)^p
       \prod_{B\in\mathcal I}(1+e^{-pD}N_B/\lambda)\right].
\]
By Hölder this is at most
\[
    (\mathbb E F_j)^p
    \left(\mathbb E(1+N e^{-pD}/\lambda)^m\right)^{(1-p)|\mathcal I|},
             \quad N\sim\operatorname{Poisson}(\lambda),\quad
                 m=\left\lceil\frac{1}{1-p}\right\rceil.          \tag{17}
\]
The exact Hölder conjugate is \(1/(1-p)\), not \(m\): all factors are at least one, hence raising the raw product to the larger integer power inside the expectation gives an upper bound with the original outside exponent. Independence yields the product over blocks. To evaluate the raw integer moments write \(N^k=\sum_j S(k,j)(N)_j\), where \(S(0,0)=1,\ S(k,j)=S(k-1,j-1)+jS(k-1,j)\), with zero off support. The identity follows by multiplying by \(N\) and using \(N(N)_j=(N)_{j+1}+j(N)_j\); shifting the Poisson sum gives \(\mathbb E(N)_j=\lambda^j\). The Bell sum \(B_m=\sum_jS(m,j)\) is also computed independently by \(B_{k+1}=\sum_{i=0}^k\binom{k}{i}B_i\) (select companions of the distinguished element). Thus the **exact** excess of the moment in (17) over one is
\[
 E_m=\sum_{k=1}^m {m\choose k} e^{-pkD}
              \sum_{j=1}^k S(k,j)\lambda^{j-k}.
\]
There are at most \(T/L+2\) relevant blocks on either arm. Independent interval arithmetic (§10) certifies \(2(1-p)E_m/L<10^{-7}\) strictly in each row, with \(B_m=678570,21147,1382958545\), respectively. Using \(\log(1+E_m)\le E_m\) supplies the two-arm exponential cost. The two arms are
independent for the Poisson average. Combining (16) and (17) for
every pair of bins costs a polynomial in \(1+T\) times
\(e^{[2(1-p)E_m/L]T+O(1)}\). The discarded probabilities and the
oscillation exception sum to at most \(e^{-T^2/2}\) for large
\(T\). Absorbing the polynomial proves (5).

## 8. From point probabilities to integrated bills

Under the comparison law, adding a constant \(b\in[0,1]\) to
every unnormalized Gaussian drop on one arm has bounded squared
shift norm independent of \(n,i\). For example, on the log axis
use the mean profile \(b e^{-H|t|}\). It equals \(b r^{-H}\)
at the observed distances \(r\ge1\), and its squared shift norm
is bounded by the integral of squared derivative plus \(A^2\)
times squared function, divided by \(B\), by (7). For a Gaussian
translation with norm \(z\), the likelihood ratio has \(L^a\)
norm \(\exp((a-1)z^2/2)\), by completing the square. Thus for
any \(0<\tau<1\), Hölder with \(a=1/\tau\) gives
\[
            f_0(y)\le C_\tau f_0(y+b)^{1-\tau}\qquad(0\le b\le1).
\]
Indeed the translation compensates the increase of the starting
height and leaves the private Poisson law unchanged. Raising to
\(1/(1-\tau)\) and averaging over \(b\) gives
\(f_0(y)\le C_\tau A_0(t)^{1-\tau}\) for \(y\ge t\), and similarly
on the other arm. For the displayed row put
\[
       p_\tau=\tfrac12+(1-\tau)(p-\tfrac12),\qquad
       0<\tau=10^{-9}<1 .
\]
Here \(p_\tau<p=q/(2q-1)\); the small discrepancy is paid on the active entries in §9 rather than pretending that the constant-height shift has a uniform \(L^\infty\) likelihood ratio.

Integrate (5) up to \(n^2\), using (4). Split
\((f_0 h_0)^p=(f_0 h_0)^{p-1/2}\sqrt{f_0 h_0}\).
The first factor uses the last bounds and the second uses
Cauchy–Schwarz. The integral of any one-arm probability beyond
\(n^2\) is \(O(n^{-100})\). For example the maximum drop is
bounded by the Gaussian range plus twice \(T^2(e^{40}n)^H\)
times the maximum coverage count. The latter maximum has every
fixed positive integer moment of order \(O((1+T)^k)\) for moment
order \(k\), by integrating the exponential tail in Section 2.
The Gaussian maximum has the analogous bound with scale
\(n^H\sqrt{1+T}\). Applying the moment bound at order 100 suffices.
These facts and (4), with fixed constants absorbed into an arbitrarily
small extra exponent, give for large \(n\)
\[
           J(t)\le n^{2p_\tau\eta+10^{-6}}(A(t)B(t))^{p_\tau}
                         +n^{-50}.                               \tag{18}
\]
The estimate is uniform even when the effective contact conditions
on one arm are very unbalanced.

## 9. Word accounting and removal of constants

For each path use Lebesgue measure in a vertical shift \(w\), so
the height at column \(j\) is \(w+S'_j\). A positive run is a
maximal nonempty contiguous segment of positive heights. It is
completed if there is a nonpositive neighbor on both sides within
the alphabet. Only interior columns can block. A finite threshold
blocks a positive height at or above it. With \(C_0\) the integrated
expected number of unblocked completed runs, put
\(P=(n-2)c_n-C_0\). Erasure never increases \(P\). With all
thresholds infinite the initial \(P\) is at most the expected range.
Indeed the interior starts have total mass \((n-2)c_n\), by
translation and stationarity, and those not accounted for by
completed runs consist of at most one start reaching the last
column. It requires heights of both signs up to null ties. The
integrated expected end count at each interior column is also
\(c_n\) by centering.

Give thresholds signs with all pluses strictly left of all minuses.
A plus bills the mass of runs with a preceding nonpositive neighbor
where it is the first block. A minus bills the mass of runs with a
following nonpositive neighbor where it is the last block. The total
bill is at most \(P\). Cut between columns separating the two signs,
counting interior starts to the left and interior ends to the right.
Each bill uses its own resource, plus using a start and minus an
end. Every completed unblocked run also uses at least one, disjoint
from all bills. This includes either empty side. The integrated
expected resource count is \((n-2)c_n\).

At a free column, translate \(w\) to the starting height \(y\).
The new bills for the two possible signs at threshold \(t\) are
\(A(t),B(t)\) and the increase in \(P\) is exactly \(J(t)\).
Indeed the unblocked completed runs lost on insertion are precisely
those with both arm successes and \(y\ge t\). These identities use
only nonnegative integrals. The bills are continuous in \(t\),
vanish at infinity, and each is at least \(c_n\) at zero by the
immediate neighbor.

Along a word-tree path erase earlier pluses unless strictly smaller
than the current letter and earlier minuses unless strictly larger.
At an entry let \(d_v\) be the immediate stop probability and
\(u,v'\) the chances of a nonempty wholly higher or wholly lower
suffix. Put \(x=uv'\). Since \(d_v+u+v'\le1\),
\((d_v+u)(d_v+v')\le d_v+x\). The contribution before multiplying
by reach is at most \(q d_v+x^q\), using the derivative bound on
\([0,1]\). The expected sum of \(d_v\)'s is at most one. Skip
insertions with \(x<n^{-10}\). Their expected \(x^q\) sum is at
most \(n^{1-10(q-1)}\), since \(x\le u\) and there are at most
\(n\) strict suffix minima on any realized path.

For each remaining entry, the letter is interior and free. Set
\(b_n=n^{-\delta}\) and choose the threshold by
\[
                AB=b_n^2 x^{2q-1}.
\]
Existence follows by continuity and the lower bound at zero.
By (18) the increase in \(P\) is at most \(b_n x^q\) for large
\(n\), because the ratio of the leading term to \(b_n x^q\) is at most \(n^{-b_{\rm ins}}\) where
\[
 b_{\rm ins}=(2p_\tau-1)\delta-2p_\tau\eta-10^{-6}
                 -10[q-(2q-1)p_\tau]>0 .
\]
Indeed \(x\ge n^{-10}\) and \((2q-1)p=q\). Also \(50>\delta+10q\), so that the additive remainder costs \(o(b_nx^q)\). Label plus if the next letter is higher,
minus if lower, discarding on equality or termination. This is
bookkeeping only. The threshold and both quoted bills were chosen
at entry. The sign order persists. While a plus at \(i\) survives,
all later letters exceed \(i\), so that all earlier thresholds on
its left persist and no new threshold can be added there. Its bill
remains fixed. The same holds for a surviving minus with right and
left interchanged. The entry's expected terminal payment conditional
on its history is therefore
\[
                 uA+v'B\ge2\sqrt{xAB}=2b_n x^q.
\]
The terminal cut bound and the pathwise bound by the initial
potential plus all insertion costs now give, after taking expectations,
\[
             M_q(n)\le q+n^{1-10(q-1)}
                       +O(n^{H+\delta}(1+\log n)^3).
\]

Finally substitute an independent fresh copy of a tree at each
reached letter of another, in lexicographic order on the product
alphabet. Keep full entry histories, revealing information only
as the corresponding entries are reached, and advance the outer
tree even for empty copies. At a combined entry, strict success
through the rest of the inner tree and strict success of the
outer suffix suffice together in either direction. Their conditional
probabilities multiply by independence. Thus iterating any fixed
score \(Z\) on \(n\ge2\) letters gives at least \(Z^k\) on
\(n^k\) letters. Taking \(k\)-th roots in the last bound proves
\(Z\le n^{H+\delta}\). At \(n=1\) only the terminal event can
pay and the bound holds as well. The discarded-small-entry exponent satisfies \(1-10(q-1)\le s\) in every row; the bound follows without a prefactor after tensorization. Specifically at \(n=1\) the summands are dominated by the reach-weighted terminal probability since \((a_v b_v)^q=d_v^{2q}\le d_v\).

## 10. Exact certificate and completeness of the real-line checks

All arithmetic in the supplied verifier is integer or rational interval arithmetic, not floating-point sampling. Square roots use integer square roots after rescaling to a grid of \(10^{-32}\), with outward rounding. Machin's \(\pi=16\arctan(1/5)-4\arctan(1/239)\) follows from the addition formula and first-quadrant check; bracket the arctangents by 20 alternating terms and their first omitted term. Compute exponentials on \([0,1]\) through order 25, bounding the remainder by twice the next term; halve and square or invert elsewhere. Compute sine and cosine on \([-1,1]\) with Taylor order 25, absolute error \(|x|^{26}/26!\), and use angle doubling. Logs on \([1,2]\) use \(2\sum_{j=0}^{23}z^{2j+1}/(2j+1)\), \(z=(x-1)/(x+1)\), with upper remainder \(2z^{49}/(49(1-z^2))\); reduce other arguments by powers of two. All operations enclose the exact endpoints; the \(1\)-Lipschitz cosine error propagates the uncertainty in \(\pi H\).

**Scalar (10).** Write \(h_1=pd/L\), and use the tabulated \(b_0\ge c\sqrt{2D}\). After doubling, it suffices to bound \(2e_0 k_*(x)+C(x-cv)^2+h_1(v^2-2D)_+\) below by \(\gamma x^2\). Reflect negative \(v\) to \(|v|\), which can only reduce the cost. If \(0\le x\le5\), the last two terms are at least \(C(x-b_0)_+^2\): for \(v\ge\sqrt{2D}\) their derivative is nonnegative because \(h_1\sqrt{2D}\ge5Cc\), and the other range is immediate. If \(x\ge5\), \((v^2-2D)_+\ge(v-\sqrt{2D})_+^2\); minimization of two squares gives a lower bound \(Ch_1(x-b_0)_+^2/(h_1+Cc^2)>\gamma x^2\) using the certified inequality at \(x=5\).

For the bounded range, \(h(x)\ge G(x)=[(e_0+\gamma)x^2-C(x-b_0)_+^2]/(2e_0)\) suffices. \(G\) is convex and increasing as \(e_0+\gamma>C\). For \(t=-r\le-2\), integration by parts gives \(Q(r)\ge r\varphi(r)/(1+r^2)\); \(r\varphi(r)\le2\varphi(2)<.12,\ Q(-r)>.9\). Hence \(h(x)\ge Q(r)\ge\varphi(r)/(2r)\ge3x^2\ge G(x)\). For \(-2\le t\le5\) use the 280 adjacent intervals with knots \(j/40\); the last standardized truncated mean exceeds 5. On each interval the tangent at the left truncated mean bounds \(h\) below; its difference from \(G\) is concave, so testing both endpoints suffices. If \(x(t)\in[a,b]\) and \(x(t+1/40)\in[a',b']\), the rigorous lower gaps are \(h_{\rm lo}-G(b)\) and \(h_{\rm lo}+(a'-b)/(b-t)-G(b')\). Enclose \(Q(t)\) by integrating the order-95 Taylor polynomial of \(\exp(-u^2/2)\) in powers of \(-u^2/2\), with pre-normalization error \(|t|^{193}/(2^{96}96!\,193)\). This covers the whole continuum.

**Spectral minorants (7).** In the binomial expansion of §4 the masses for the first two terms of the transform are \(H,2H(1-H)\) with rates \(H,1-H\). Their total dominates \(B\) and their weighted mean squared rate is at most \(A^2\); Jensen gives the one-arm lower bound. Use terms through \(j=16\) and remaining mass divided by \(17-H\) for the upper \(k(0)\le K_{\max}\). For a term of positive mass \(a_v\) and rate \(v\) lower-bound \(a_v(a^2+\omega^2)/(v^2+\omega^2)\) by the lesser endpoint on a frequency interval (or its limit at infinity). Multiply their summed lower bounds by \(1-\rho/(\kappa\cosh(\pi\omega_{\rm left}))>0\), subtract \(b\). The verifier covers \([4,\infty)\) at once and adaptively bisects \([0,4]\) until every subinterval has positive slack. It rejects if the depth cap is reached. It checks \(p(1+\kappa^2)\le1\).

**Frequency (11).** With \(s_0=\sqrt{b/(a^2 B_d)}\), the even profile has mass \(s_0 B_d\), height \(h=s_0(1-1/\cosh(ad/2))\), and transform
\[
 z(\omega)={2s_0\over a^2+\omega^2}
  [a^2\sin(d\omega/2)/\omega-a\tanh(ad/2)\cos(d\omega/2)] .
\]
The value at zero is the mass. Integration by parts gives \(|\omega z|\le2h\). Apply the same to the long profile. On \(\omega\ge1\) let \(r_1=\rho/\cosh(\pi)\), \(D_z=2\|Z\|_\infty,\ D_w=2c(1+r_1)\|W\|_\infty\). Test \(dB(1-p(1+r_1))(1-r_1)/(1+A^2)>(C-\gamma)D_z^2+C(2D_zD_w+D_w^2)\), which lower-bounds the difference in (11) after multiplying by \(\omega^2\). On each interval \([u,v]\subset[0,1]\) evaluate at midpoint \(x\), radius \(h_2\), padding the transform by \(s_0 B_d(d/2)h_2\min(1,(x+h_2)d/2)\) using the derivative of the cosine integral. Bound \(R\) by monotonicity and use
\[
 B/(A^2+v^2)\le k\le K_{\max}-u^2[1/(H(H^2+u^2))+2H/((1-H)((1-H)^2+u^2))].
\]
The upper bound subtracts only the first two terms' decrease. Bisect until the lower endpoint of (11) is positive for both signs; evenness covers negative frequencies. Exactly as in the scalar check, no sample point is extrapolated without an interval bound.

**Integer loss.** (17) is evaluated exactly as a polynomial in \(w=e^{-pD},\lambda,\lambda^{-1}\): for the upper excess use rational upper enclosure for \(w\) and rational lower enclosure for \(\lambda>0\), since \(j\le k\). No fractional Poisson moment or Poisson small-mean approximation is substituted. Thus the finite checks establish all numeric hypotheses of §§2–9; the analytic arguments, not an experiment over sample trees, prove the all-\(n\) result.

## 11.1. Strict board, with the moment left free

1. A strict board sees a word in an ordered alphabet of n cells. On each letter place a sign. A sign costs A (plus) or B (minus) if its entire later suffix is strictly on its side. For a word prior, condition on an observable entry v. Writing $u_v,w_v$ for its strict side probabilities, the smaller conditional charge is at most $\sqrt{AB}(u_v w_v)^{1/2}$. Choices do not affect a presampled word. If its length is at most m, reach weights sum to at most m. Hölder with power $2q$ bounds the expected sum by
$$\sqrt{AB}\ m^{1-1/(2q)} M_q(n)^{1/(2q)}\le \sqrt{AB}\ m^g n^\rho,\quad g=1-1/(2q),\quad\rho=s/(2q).$$
2. The word and prefix spaces at budget m are finite. Minimax over word columns gives a mixed prefix table working for every word. Take its unconditional sign marginals at each prefix (a fixed input word is independent of the table). The fractional costs are linear. Deterministically take a more probable sign at every prefix: each actual charge is at most twice the fractional charge on the same word. This also covers adaptively generated input paths because the resulting guarantee is pathwise. Unknown write count v is handled by consecutive board epochs of capacities $1,2,4,\ldots$: full survival implies survival in the containing epoch, and the capacities begun by write v are at most v. Summing their g-powers costs a constant factor.
3. The signed-or-descend board on a request word charges $\ell$ per weakly surviving sign and Q once per cell/direction if a descent there weakly survives in that direction. Suppose $0<\ell\le Q$. Its pathwise total is $\widetilde O(n^\rho\ell^g Q^{1-g}v^g)$. To prove it, compress equal consecutive cells into heads. Tag each head by the floored binary logs of its two ages since the most recent strictly smaller/larger head, using time 0 if absent. Except the first head, one age is one; thus there are $O(\log(2v))$ tags. Process every request in its head's tag subsequence. If equal heads at i and j of that tag have no intervening smaller head, their lower ages differ by j-i and share a bin $[2^k,2^{k+1})$, hence $j-i<2^k$. An intervening larger head has lower age at most j-i, so is absent from this tag. Thus between them the filtered subsequence stays equal. Reflect to get the other side. As a consequence, a global weak survivor cannot have any equal later filtered head in a *different filtered run*.
4. Number hits within each filtered run starting at one. At ranks below $M=\lceil Q/\ell\rceil$ use a strict sign board indexed by serial time modulo M within the tag; each run uses each such board at most once. A charged sign strictly survives on that board by step 3. The sign fees are both $\ell$. The sum over at most M boards is at most a constant times $n^\rho\ell M^{1-g}(v')^g$ for tag length $v'$ by concavity. At ranks in each band $[k,2k)$, $k=M2^j$, write once per run on two boards with fees $(k\ell,Q)$ and $(Q,k\ell)$. Keep the band action: plus if the first says plus, else minus if the second says minus, else descend. A charged sign's at most k hits are paid once on its board. A charged minus-direction descent uses the first board's minus; a plus-direction descent uses the second's plus. Pick one witnessing band per cell and direction. Each board sees at most $v'/k$ writes; total at this band is $O(n^\rho\sqrt{k\ell Q}(v'/k)^g)$. Sum over bands: geometric for $g>1/2$, at most a logarithm for equality. Since $Q/\ell\le M\le2Q/\ell$, both parts have the stated order. Sum over tags, paying only logarithms. Quantities are zero for an empty word. For fixed-factor rounding of fees the same estimate holds.

## 11.2. From words to rooted point cost

Use dyadic widths $1/\tau\le h\le H\le1/8$, with $\tau H^2=O(1)$ and $\tau=O(\sqrt T)$. Assign a distinct physical price to each candidate of every signed list, including its reserve; windows of positive length contain finitely many required distinct prices, even at endpoints as specified below. Preassign $T$ mains per list. There are polynomially many candidates, chosen before any opponent prior. Against a prior on pure adaptive opponent policies on this finite dictionary, the next bit has a known conditional mean e given public history. A deterministic response to each such prior suffices by finite minimax on complete policies, not by granting a deployed forecaster oracle access.

1. Use the following list rule. Positive interior list for cell $[l,l+h]$: mains within $h/8$ of $l-h$ with balances $b=\sum(y-p)$; reserve within $h/8$ of $l+2h$ with $c=\sum(p-y)$. Reflect for the opposite sign. For low $e\le l-2h$ reuse a main maximum above one or the reserve if $c<-1$. For high $e\ge l+3h$ reuse the reserve with $c>1$ in preference to a main minimum below minus one. Any eligible reuse globally takes priority over placements, ties fixed consistently with local priority. Initialize a counter at $h^{-2}$ and reset it at each negative main reuse. A placement uses the reserve, decrementing, while the counter is positive; otherwise use a main minimum, opening a new main if no main exists or the minimum exceeds $D_h=\tau h$. The high and low reuse signs move the respective balance toward zero in *expectation*; an actual single step cannot cross zero from outside $[-1,1]$. Placement drift in the signed account is between $h/2$ and $3h$.
2. When no reuse is eligible request the cell of e at every width, in time order, sorting indices by residue mod eight. Advance all corresponding descent boards (even if a coarser sign ends the actual descent). At each scale set $\ell_h=\tau^{r-1}h^r$, $Q_h=h^{-r}$. Assume $\ell_h\le O(Q_h)$; this suffices by increasing Q by a fixed factor. Traverse from H, placing at the first selected sign; at the finest level force a sign if needed. Coarsest $H$ and finest $1/\tau$ are rounded within constant factors in the legal order. Log factors can absorb a finite number of small horizons.
3. The following estimates hold simultaneously outside probability $T^{-A}$ for any fixed A. Prescribe all deterministic intervals and the per-price and per-list masks for placements, positive reuses and negative reuses, and their needed unions. Conditional on past, mask and orientation are known. On a mask, signed centered noise is a bounded range-one martingale difference. For either sign, the conditional exponential moment at rate $\eta=h/16$ is at most $\exp(\eta^2/8)$ by Hoeffding's inequality. Multiplication, Markov and union over polynomially many masks/intervals give noise at most $(h/128)v+C_A\log(2T)/h$ on v selected dates. A placement has drift between $h/2$ and $3h$, a reuse has drift of magnitude at least $h/2$ toward zero. Therefore placements plus negative reuses have signed sum at least $-A_h$; positive reuses have sum at most $A_h$; placements plus positive reuses have sum at most $4h n'+A_h$ on any interval with $n'$ placements. Here $A_h=C'_A\log(2T)/h$. These estimates also apply to the main-list aggregate masks.
4. A last stretch below minus one in any main or reserve starts by a placement (or crosses from a balance in $[-1,1]$), with starting overshoot at most one. Positive reuse cannot occur within the stretch, so its magnitude is $O(1+A_h)$. During the reserve's terminal stretch above one, priority forbids a negative-main reuse, hence no reset, and at most $h^{-2}$ reserve placements after the crossing are possible. Step 3 bounds this positive magnitude by $O(1+A_h)$. For a main's positive magnitude use the last placement at or below $D_h$ before its current high stretch, then the bound on positive reuses; more explicitly on its final stretch above $D_h+1$ no placement is possible, and only positive reuses can touch it. It follows that its maximum is $O(D_h+1+A_h)=O(1+A_h)$ because $\tau h^2=O(1)$. At most one main is negative: only a minimum can receive a placement, a new main opens only with positive old balances, and reuse cannot cross zero.
5. Between main placements each group of negative-main reuses acts on a single negative price and raises its balance by at most $O(1+A_h)$ net (the price cannot cross zero, and positive reuses never touch that negative price). If two such groups occur they are separated by at least $h^{-2}$ reserve placements, since the counter is reset. On an arbitrary interval group count is thus $O(1+h^2 n')$. With step 3 the aggregate main increase is $\widetilde O(h n'+1/h)$. Just before last opening of u mains, the preceding $u-1$ mains exceed $D_h$, hence $u\le1+\widetilde O(n/\tau+1/(\tau h^2))$ for n total label placements. If a main opened, at least $h^{-2}$ reserve placements were made beforehand, absorbing the last term. If none opened, u=0.
6. Let $n_s$ count label placements with no later global low placement request. Let I indicate some label placement with no later global low or no later global high request. A terminal absolute balance above one crossed by a placement and all subsequent opposite-region requests would have been preempted by some reuse. Thus any such balance requires I=1. During the final uninterrupted stretch with some main above one there is no later low request. Just before it all mains are at most one. Adding the aggregate increase on this stretch and the one possible negative terminal balance gives positive mass $W\le u+\widetilde O(h n_s+1/h)$. If no such stretch exists $W\le u$.
7. The sorted middle mains (exclude one maximum and one minimum) have diameter at most one and are at most $D_h+1$. For diameter, an updated extreme moves by at most one: if newly interior it is within one of the former adjacent extreme interior value, on the side facing the other middle entries or no farther than the prior extreme interior value. More formally a new middle minimum below the old middle minimum can only be the old middle minimum itself or the previous maximum moved down by at most one; in the latter case it is at least the old middle maximum minus one. The reflected argument bounds a new middle maximum. Only one extreme is updated at a step. For the upper bound keep the stronger invariant: if at least two mains exist, *every nonmaximum* is at most $D_h+1$ (exclude just one maximum). A minimum placement starts at most at $D_h$, a negative reuse ends below zero, and an updated maximum can become a nonmaximum only at or below some old nonmaximum. On opening all old nonmaxima are therefore within $(D_h,D_h+1]$, and the new balance is within one, hence is a new minimum because $D_h\ge1$. If there was just one old main it remains the excluded maximum. These facts also establish the base cases with zero, one and two mains. This proves both middle claims by induction.
8. If $u\ge4$ and $hn_s\le u+1/h$, each positive middle is at most $1+W/(u-2)$ (all middles nonnegative by step 4). Thus their total r-power is $\widetilde O_r(u+h^{-r})$, using $u^{1-r}\le1$. Otherwise $u\ge4$ and $hn_s>u+1/h$: $W=\widetilde O(hn_s)$, so middles cost at most $(D_h+1)^{r-1}W=\widetilde O_r(\tau^{r-1}h^r n_s)$. When $u\le3$ there are only boundedly many extremes/middles. If $I=0$ each balance is at most one in magnitude; otherwise reserve and extremes cost $\widetilde O_r(h^{-r})$. Combine with step 5 to get the per-label budget
$$\sum_{p\text{ in label}} |B_p|^r\ \le\ \widetilde O_r(1+n/\tau+h^{-r}I+\tau^{r-1}h^r n_s).$$
9. Boundary labels follow the same estimates with these explicit changes. If $l\le h$ the low region is empty (on the grid $l=0,h$). Use mains near $l+2h$ in the opposite orientation, no reserve/reuse, so their placement drift remains positive, $n_s=n$ and $I=1$ if used. If $l+2h\ge1$, high is empty; use mains near $l-h$ in the positive orientation and allow only low positive-maximum reuse. The same aggregate bound holds directly from step 3 without negative reuse groups. In either case the extra opening term $1/(\tau h^2)$ is at most $h^{-r}$ since $\tau h\ge1,h\le1,r\ge1$; for a used label it is paid by I. The signs for weak survival refer to the regions (not the flipped bookkeeping orientation). The reflected list is obtained by $p\mapsto1-p,y\mapsto1-y$; at $H\le1/8$ the two boundary cases cannot coincide. Distinct physical prices are needed so that list powers add, without creating artificial collisions.
10. A placement charged in $n_s$ weakly survives in its residue word: a strictly smaller same-residue index is at least eight cells away and lies in the low region. Reflection handles the other sign. A finer I is charged to a descent at the containing parent's residue on a hit witnessing I. A strict adverse parent at least eight parent cells away would have been in the adverse region of that fine cell. At most two children and two signs per coarse cell/direction are paid at cost ratio $2^r$. This counts indicators once, not per return. Coarsest indicators therefore cost $O(H^{-r-1})$, summed constants $O(\tau)$, summed $n/\tau$ at most $T/\tau$. Forced finest signs cost at most $\ell_{1/\tau}T=T/\tau$. By §11.1 each other width has cost at most
$$\widetilde O_r((1/h)^\rho\ell_h^g Q_h^{1-g}T^g)
 =\widetilde O_r(T^g\tau^{(r-1)g}h^z),\quad z=r(2g-1)-\rho.$$
Eight colors cost only a constant. With at most logarithmically many levels, take the larger endpoint. On a bad run $P_{T,r}\le T^r$ by the triangle inequality. Taking $A>r+1$ and then applying minimax to the expected **power** proves
$$V^P_{T,r}\le\widetilde O_r\big(H^{-(r+1)}+\tau+T/\tau+T^g\tau^{(r-1)g}\max(H^z,\tau^{-z})\big). \tag{1}$$
Jensen converts this to an upper on $V_{T,r}$ after the r-th root. This is an all-horizon theorem (enlarge the constant for small T). It does not assert a pathwise identity between the two minimax values.

## 11.3 Balancing, comparator and pure powers

Now \(T\) is the integer game horizon. Put \(G=ru,\ \alpha=1/(r+1+s),\ \kappa_{\rm out}=G/(r+1)\), choose \(\tau\asymp T^\alpha,\ H_{\rm out}\asymp T^{-\kappa_{\rm out}}\) with dyadic rounding. The pressure \(\rho\) in the board calculation is \(s/(2q)\), **not** the spectral angle of §4. Since \(2r(q-1)=s\), \(z=r(2g-1)-s/(2q)=0\) and \(g[1+(r-1)\alpha]=G=1-\alpha\). The floor term gives \((r+1)\kappa_{\rm out}=G\), and \(\alpha\le G\). The legality inequalities \(\kappa_{\rm out}\le\alpha\le2\kappa_{\rm out},\ \alpha<1/2,\ (r-1)\alpha\le2r\kappa_{\rm out}\) are checked separately for each row; rounding alters only constants. Thus all terms have exponent at most \(G\). Applying Jensen **after** the expected-power upper bound gives the displayed rooted estimate. For any fixed \(U>u\), \((\log(2T))^k=O_{U-u,k}(T^{U-u})\); enlarging constants handles small horizons.

For the Gaussian reference only, the switch \(s_G\) is the unique solution of \(\cos(\pi s_G)=s_G/(2r+s_G)\) in \((0,1/2)\), by strict opposing monotonicities and endpoint signs. The rational lower witnesses \(s_G>466681/10^6,\ 45773/10^5,\ 47655/10^5\) respectively follow from a strictly positive interval-certified difference at each endpoint. Since \(u'(s)=1/[r(r+1+s)^2]>0\), each pure \(U\) displayed in §1 is already below its own Gaussian rooted exponent. No generic scalar-norm upper bound is used.

## 12. Peer-review ledger and limits

* §§2–4: deletion costs the full cut-cover probability on each arm, not a putative reduction of the cross angle. The joint/marginal entropy inequality is for convex product conditioning; first-crossing events themselves are not convex. The per-bin covering orthants and actual successes have different roles in §6. Conditional and reference projections use the correct centered means; adding private Gaussian directions does not change the entropy of an event in its original span.
* §5: both symmetric and antisymmetric symbols and all real frequencies are covered. Private-short coefficients use disjoint supports on each tiling. A one-arm translation norm bound alone would not justify the private splitting; (7) checks the stronger minorant with \(1-R/\kappa\).
* §6: the exceptional-event estimate uses \(20H-2>3\); discarded orthant probabilities are \(<e^{-T^2}\). The far block extension is \(L+.01\), and \(L+3+.01<40\), so the stipulated Poisson length range suffices, including at both endpoints. Actual private added points, not synthetic Gaussian shifts on both arms, give (14).
* §7: (16) follows after summing the entropy bounds at a fixed phase, applying (12) to the phase-specific extensions to eliminate their marginal entropies, and *then* averaging. Counts on different regions are independent at fixed phase. Reusing \(m=7\) would fail in all three rows: \(m=11,9,15\) respectively. The rare-event terms through order \(m\) are retained.
* §§8–9: the old proof's strict \(p_\star<p\) need not hold at equality. The \(p_\tau\) loss is paid only where \(x\ge n^{-10}\); the formulas above prove positivity of the remaining power, not a uniform endpoint interpolation assertion. Immediate-stop probabilities and tiny entries are budgeted separately. Product-tree substitution removes fixed constants in the **word** bound only.
* §§10–11: the checker verifies only finite numerical inequalities, not formalized analysis. Literal distinct prices, both list signs, weak-to-strict survival, two width endpoints and the power-vs-root Jensen direction are required. This is an upper bound, not a matching minimax exponent. Values \(0.3555\) and \(0.3553\) are not attained by this certificate; numerical parameter exploration does not prove a barrier there.

The unchanged analytic arguments in §§2–9 and the list/board construction in §11 are reproduced and specialized from the authorized P2 manuscript and outer-norm manuscript, respectively. The new contributions here are the row parameters, exact critical moment accounting at equality, row-specific Bell certificates, and three strict rooted separations. Source identity is recorded in REPORT.md.
