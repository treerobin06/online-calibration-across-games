# A binary word bound from Poisson valleys and the entropy of hard crossings

## 1. Result

A finite probability tree emits a word on the ordered alphabet of size
\(n\). At an entry \(v\), the letter and its full entry history, including
any signals available by that time, are known. Write \(r_v\) for its
reach probability. Let \(a_v,b_v\) be the conditional probabilities that
every later letter is strictly greater, respectively strictly smaller.
Both events include the empty suffix. Repetitions and empty words are
allowed. Define
\[
 M_q(n)=\sup \sum_v r_v (a_v b_v)^q,\qquad
 s_*=\inf\{s\ge0: M_{1+s/2}(n)\le n^s\text{ for all }n\ge1\},
 \qquad g_*=\frac{1+s_*}{2+s_*}.
\]

**Theorem.** With \(s=21817/50000\), for every positive integer \(n\),
\[
 M_{24363/20000}(n)\le n^s,\qquad M_{1+s/2}(n)\le n^s,\qquad
 \boxed{g_*\le 71817/121817 < 59/100.}                         \tag{1}
\]

All terminating decimals in the proof denote exact rationals. We use
\[
\begin{array}{lll}
 H=.4363,& q=1+H/2=1.21815,& p=.84812,\\
 \eta=.000015,& D=50,& \delta=1/25000,\\
 \kappa=.423,& e_0=1-p=.15188,& \gamma=.223,\\
 C=.275,& c=.045 &
\end{array}
\]
Here \(s=H+\delta\). Write \(T=\log n\) and take \(n\) sufficiently large
until the final substitution argument. All constants are independent
of the tree, the thresholds and the column.

The proof uses the translated excursion accounting of the fractional
Gaussian word bound. We give that argument below. The new auxiliary
process has downward jumps on random intervals at every length scale.
At a cut, one such interval confined to either arm can remove the
entropy cost of a large local displacement of the Gaussian part.
Smaller displacements cost extra entropy because the constraints are
hard lower bounds on individual drops. We compare both effects on
the logarithmic distance axis. This proof uses the actual first-crossing
events.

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
 \frac{.928}{.508^2+\omega^2}\le k\le3.892,\qquad
 k(1-R/\kappa)\ge\frac{1.096}{.73^2+\omega^2}.                  \tag{7}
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

Use two even profiles defined by the triples
\[
   (d,a,b)=(3.5,.73,1.096),\qquad (d',a',b')=(36,.508,.928).
\]
For a generic triple put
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
centers \(u\). Write \([a,a+36]\) for one of these log blocks.
If it meets \([0,T]\), associate to it, on the corresponding arm,
the following region in the space of Poisson intervals. In outward
coordinates the nearer endpoint is at distance \(z_0\in(0,e^{a-.01})\)
and the interval length lies in \([e^{a+36+.01},e^{a+39+.01}]\).
These lengths are admissible since \(-36\le a\le T\). All such
intervals are private and cover the physical distances of the
enlarged block \([a-.01,a+36+.01]\) in log coordinates. In particular
they cover every point of any bin whose representative belongs to
the block, once \(T^{-10}<.01\). Their count has mean
\[
             \lambda=\eta e^{-36.02}(1-e^{-3}).                     \tag{13}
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

For fixed tiling phase \(\theta\in[0,36)\), on one arm write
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
\(1/36\) times the integral. Hence we obtain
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
    \left(\mathbb E(1+N e^{-pD}/\lambda)^7\right)^{(1-p)|\mathcal I|},
                  \qquad N\sim\mathrm{Poisson}(\lambda),          \tag{17}
\]
since \(1/(1-p)\le7\), the factors are at least one and counts in
the tiling are independent. By the moment calculation in Section 10,
\(\mathbb E(1+N e^{-pD}/\lambda)^7\le1+3\cdot10^{-6}\).
There are at most \(T/36+2\) relevant blocks. The two arms are
independent for the Poisson average. Combining (16) and (17) for
every pair of bins costs a polynomial in \(1+T\) times
\(e^{3\cdot10^{-8}T+O(1)}\). The discarded probabilities and the
oscillation exception sum to at most \(e^{-T^2/2}\) for large
\(T\). Absorbing the polynomial proves (5).

## 8. From point probabilities to integrated bills

Under the comparison law, adding a constant \(b\in[0,1]\) to
every unnormalized Gaussian drop on one arm has bounded squared
shift norm independent of \(n,i\). For example, on the log axis
use the mean profile \(b e^{-H|t|}\). It equals \(b r^{-H}\)
at the observed distances \(r\ge1\), and its squared shift norm
is bounded by the integral of squared derivative plus \(.508^2\)
times squared function, divided by \(.928\), by (7). For a Gaussian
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
on the other arm. Set
\[
           p_*=\frac{q}{2q-1}=\tfrac12+(1-\tau)(p-\tfrac12).
\]
There is such a \(\tau\) since \(1/2<p_*<p\).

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
           J(t)\le n^{2p_*\eta+10^{-6}}(A(t)B(t))^{p_*}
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
\(n\), since
\[
      (2p_*-1)\delta>2p_*\eta+10^{-6},\qquad (2q-1)p_*=q
\]
and \(x\ge n^{-10}\). Label plus if the next letter is higher,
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
pay and the bound holds as well. Since \(1+s/2\ge q\), monotonicity
of the score gives (1).

## 10. Rational certificate for the inequalities

The supplied verifier uses the rational data in `RESULT.json`.
This section specifies the finite checks. The probability and limiting
arguments above are analytic.

**Elementary enclosures.** Use
\(\pi=16\arctan(1/5)-4\arctan(1/239)\), from the tangent addition
formula and quadrant, with 20 alternating terms and the first omitted
term. On \([0,1]\) sum the exponential through degree 25 and use
twice the first omitted term as an upper error by the decreasing
ratio of terms. Halving and squaring, and reciprocation for negative
arguments, suffice elsewhere. For sine and cosine use Taylor through
degree 25 with error \(|x|^{26}/26!\) on \([-1,1]\) and double the
angle as needed. For logs reduce by powers of two to \([1,2]\)
and sum \(2\sum_{j=0}^{23}z^{2j+1}/(2j+1)\) for \(z=(x-1)/(x+1)\),
bounding the positive remainder by
\(2z^{49}/(49(1-z^2))\). Square roots use integer square roots at
scale \(10^{32}\). Rounding any interval means taking the floor
of the lower endpoint and the ceiling of the upper endpoint on
that grid, always outward.

**One variable reduction of (10).** Set \(h_1=pd/d'\),
\(b_0=c\sqrt{2D}=.45\). After multiplying (10) by two we need
\[
 2e_0 k_*(x)+C(x-cv)^2+h_1(v^2-2D)_+\ge\gamma x^2.
\]
For \(0\le x\le5\) the last two terms are at least
\(C(x-.45)_+^2\). Indeed take \(v\ge0\) since a negative sign only
increases the square. Above \(\sqrt{2D}\) the sum is increasing
because \(h_1\sqrt{2D}\ge5 Cc\). Below that point the bound is
immediate. For \(x\ge5\), use
\[
 C(x-cv)^2+h_1(v^2-2D)_+
 \ge \frac{Ch_1}{h_1+C c^2}(x-b_0)_+^2
 \ge \gamma x^2 .
\]
The first inequality follows by minimizing two squares using
\((v^2-2D)_+\ge(v-\sqrt{2D})_+^2\) for \(v\ge0\). The second
uses \(x-.45\ge.91 x\). The entropy remainder is nonnegative.

In the bounded range it suffices to prove
\[
   h(x)\ge G(x):=\frac{(e_0+\gamma)x^2-C(x-.45)_+^2}{2e_0}.
\]
This function \(G\) is increasing and convex on \([0,\infty)\)
since \(e_0+\gamma>C\). For \(t\le-2\), put \(r=-t\).
The usual one-step integration by parts on the normal tail gives
\(Q(r)\ge r\varphi(r)/(1+r^2)\) by bounding the remaining integral
by \(Q(r)/r^2\). We have \(Q(t)\ge.9\) and
\(r\varphi(r)\le2\varphi(2)<.12\). Therefore
\[
 h(x(t))\ge Q(r)\ge\varphi(r)/(2r)\ge3 x(t)^2\ge G(x(t)).
\]
For the rest take successive \(t=j/40\), \(-80\le j\le200\), so
the last \(x(t)\) exceeds \(5\). At every left knot use the tangent
line of \(h\) with slope \(1/(x(t)-t)\). Its difference from \(G\)
is concave, so lower bounds at the two endpoints suffice. For
\(Q(t)\) integrate the Taylor polynomial of \(e^{-u^2/2}\)
through the term with index 95 from zero to \(t\). The absolute
error before normalizing is at most
\(|t|^{193}/(2^{96}96!\,193)\) by Taylor's theorem on the negative
real axis. With \([a,b]\) the enclosure of \(x(t)\), \([a',b']\)
that of the next knot and \(H_-\) the lower bound on \(h(x(t))\),
test
\[
 H_- -G(b)>0,\qquad
 H_-+(a'-b)/(b-t)-G(b')>0 .
\]
The 280 intervals have verified margin greater than \(.001161\).

**Kernel check (7).** The first two kernel weights have sum
greater than \(.928\) and weighted average squared rate less than
\(.508^2\). The contribution beyond \(j=16\) to \(k(0)\) is
at most \((1-\sum_{j\le16}c_j)/(17-H)\), giving \(k(0)\le3.892\).
To check the private lower bound, form the finite sum of
\[
  b_v\frac{.73^2+\omega^2}{v^2+\omega^2},
  \qquad (b_v,v)=(H,H),\ (c_j(j-H),j-H)\quad(1\le j\le16).
\]
On a nonnegative frequency interval, take each term at the
endpoint giving its smaller value by monotonicity. Multiply the
sum of lower bounds by a lower bound on \(1-R/\kappa\) from
the left endpoint, and subtract \(1.096\). For the interval
\([4,\infty)\) use limit one for any decreasing ratio. Bisect
\([0,4]\) until each lower bound is positive. The check takes
49 finite intervals, depth at most 8, with margin greater than
\(.000344\) including the infinite interval.

**Frequency check (11).** The transform of a profile with scale factor
\(s_0=\sqrt{b/(a^2 B_d)}\) is
\[
 \widehat\phi(\omega)=
  \frac{2s_0}{a^2+\omega^2}
   \left(a^2\frac{\sin(d\omega/2)}{\omega}
                  -a\tanh(ad/2)\cos(d\omega/2)\right).
\]
This follows by integrating the defining function. The removable
zero value is the mass \(s_0 B_d\). The height is
\(s_0(1-1/\cosh(ad/2))\). Integration by parts bounds
\(|\omega\widehat\phi|\) by twice this height. On \(\omega\ge1\),
put \(r_1=\rho/\cosh(\pi)\). After multiplication by \(\omega^2\),
put \(D_z=2\|Z\|_\infty\) and
\(D_w=2c(1+r_1)\|W\|_\infty\). We have
\[
 \frac{d b'}{1+(a')^2}(1-p(1+r_1))(1-r_1)
  > (C-\gamma)D_z^2 + C(2D_zD_w+D_w^2).
\]
The left side lower-bounds the scaled first term. The right side
upper-bounds the negative of the scaled remaining terms by expansion
since \(C\ge\gamma\). The verified excess is above \(.24022\).
For \(0\le\omega\le1\) bisect from \([0,1]\) until
both signs of (11) have positive lower interval endpoint. For
midpoint \(x\), radius \(h_2\), enlarge the transform at \(x\)
by the following absolute error bound on either side,
\[
    s_0B_d\,(d/2) h_2\min(1,(x+h_2)d/2).
\]
This follows by differentiating the cosine integral. Use monotonicity
for \(R\). With interval endpoints \(u,v\), take
\[
 \frac{.928}{.508^2+v^2}\le k\le 3.892-u^2
 \left(\frac{1}{H(H^2+u^2)}+
       \frac{2H}{(1-H)((1-H)^2+u^2)}\right).
\]
The upper bound deducts the decrease of just the first two terms
from \(k(0)\). The verifier covers the full interval in 296 pieces,
depth at most 11, with lower endpoints above \(.0000372\).
Evenness handles negative frequencies.

**Remaining arithmetic.** The bounds for \(\rho\) verify
\(\rho<\kappa\), and \(p(1+\kappa^2)\le1\) by direct calculation.
For (13) one gets \(0<\lambda<10^{-19}\). For a Poisson count of
mean \(0<\lambda\le1\), raw moments of orders \(1\le k\le7\) are bounded
by \(\lambda(1+\lambda(B_k-1))\le2\lambda\) for the present mean,
where \(B_0=1\) and \(B_k=\sum_{j<k}{k-1\choose j}B_j\).
Indeed \(\mathbb E N^k=\lambda\mathbb E(N+1)^{k-1}\) by shifting
the Poisson sum, giving the bound by induction using
\(\mathbb E N^j\le\lambda B_j\) for \(1\le j<k\). The binomial expansion
now bounds the excess over one in (17) by
\[
 2\sum_{k=1}^7 {7\choose k} e^{-pkD}\lambda^{1-k}<3\cdot10^{-6}.
\]
Finally the verifier checks
the insertion powers, \(s,g\), and each strict target comparison.
