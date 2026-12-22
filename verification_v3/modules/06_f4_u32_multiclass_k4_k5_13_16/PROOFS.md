# Single-band Poisson valleys for exact multiclass calibration: four finite-class certificates

## 1. Precise claims, parameters, and what is not assumed

At horizon \(T\) in a simultaneous game, the forecaster samples one probability vector
\(p_t\) in the \(K\)-simplex (with \(K\) coordinates summing to 1); the adversary selects a
coordinate vector \(Y_t\) without seeing this draw. Strategies use the public past and
independent private random tapes. The value \(V_K(T)\) is the minimax expected value of
\(\sum_p\|\sum_{t:p_t=p}(Y_t-p)\|_1\), where equality of forecasts is literal.
For a finite random word tree on \(n\) ordered ranks let \(a_v,b_v\) be the probabilities at
entry \(v\), conditional on all signals available there, of strictly higher, respectively
strictly lower, future letters. Empty suffixes count in both directions. The pressure
\(M_q(n)\) is the supremum of the expected sum of \((a_v b_v)^q\) over visited entries;
finite horizons, repeated ranks and random termination are allowed.

**Theorem.** In each row below \(M_{q_i}(n)\le n^s\) for every \(n\ge1\), hence also at
\(q_d\ge q_i\). Moreover \(V_K(T)\le C_K T^\alpha(\log(2T))^\beta
\le C'_K T^\nu\), where \(\alpha=1-1/(K+s)\), \(\beta=2/(K+s)\).
Each rational \(\nu\) is strictly less than the sharp rectangular Gaussian **certificate's**
polynomial power at the same K. No optimality for the actual minimax game is asserted.

|K|s|inner q_i|reported q_d|alpha|pure nu|
|---:|---:|---:|---:|---:|---:|
|3|90358001/200000000|29442125187/25000000000|235537093/200000000|490358001/690358001|710295238543/1000000000000|
|4|381434297/1000000000|39303786137/25000000000|1572152429/1000000000|3381434297/4381434297|771764236957/1000000000000|
|5|333332617/1000000000|49999973137/25000000000|2|4333332617/5333332617|812499974817/1000000000000|
|10|44334347/200000000|26841695283/6250000000|4294672073/1000000000|1844334347/2044334347|902168644629/1000000000000|

The scalar proof uses \(q=q_i\), \(H=s-\delta\), \(\delta=10^{-10}\), \(\eta=10^{-12}\);
\(\rho=\cos(\pi H)\) **exactly**, \(p_*=q/(2q-1)\),
\(p=p_*+10^{-11}\), \(e_0=1-p\), \(C=4\gamma\),
\(\gamma=(1-p)/(451Dc^2)\); both profiles have the *same* length \(d=d'\),
parameters \(a=a'=H,\ b=b'\). Here \(d\) denotes a profile length only in Part I.
Use \(T=\log n\) in Part I only. We take sufficiently large \(n\) until tensorization.
The nominal exponent \(p_d=q_d/(2q_d-1)\) satisfies
\(1/(1+\rho)<p_d<p_*<p\): the first inequality follows from
\(s<H_G(q_d)\) and \(H<s\), the next from \(q_i<q_d\).
Therefore the point estimate (5) proved at the stronger \(p\) holds also at the exact
conjugate \(p_d\), with \(q_d=p_d/(2p_d-1)\). Simply identifying a point exponent
with the integrated one without slack would not prove the claim.

|K|d=d′|D|b|κ|c|Hölder ceiling|bin exponent B|
|---:|---:|---:|---:|---:|---:|---:|---:|
|3|16|56|1381501991/5000000000|97107/250000|868901/1000000|8|7|
|4|16|60|756633401/5000000000|120653/200000|366587/500000|4|8|
|5|16|70|488148419/5000000000|353553/500000|133333/200000|4|10|
|10|24|85|34393581/1250000000|27371/31250|565881/1000000|3|14|

The argument below supplies both the scalar and multiclass proofs, not merely the finite
checks. Independently recertified replacements are in §§4,6–10 and Part II. The unmodified
entropy, excursion and rectangular-game arguments are reproduced from the supplied P2 and v2
proofs for a self-contained account. No conclusion depends on the previously fixed binary
relation \(q=1+H/2\); the precise audit is at the end. In particular we do **not** cite a
one-sided black-box transfer with the inequality sign in the question.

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
          j_0(y)\le e^{\epsilon T}(f_0(y)h_0(y))^p + e^{-T^2/2}.
                                                                    \tag{5}
\]

Here \(\epsilon=10^{-13}<10^{-7}\). This stronger value matters in the final bill; polynomial factors are absorbed using a strict margin.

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
 \widehat L=kR,\quad {H\over H^2+\omega^2}\le k\le k_0^+:=1/H+1/(1-H),
 \quad k(1-R/\kappa)\ge {b\over H^2+\omega^2}.                    \tag{7}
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
the identity. Fourier transforming the nonnegative exponential series termwise
gives \(k=H/(H^2+\omega^2)+\sum_{j\ge1} c_j(j-H)/((j-H)^2+\omega^2)\);
absolute integrability of the series of kernels and of its transforms follows from
\(\sum c_j=1\) and the exponential transform formula. The first term gives the lower
bound and evaluation term by term at zero gives the upper bound. The final bound uses
\(b\le H(1-\rho/\kappa)\) and \(R\le\rho\).
The Gaussian arm space may be identified with functions of \(\omega\)
having conjugate symmetry and measure \(k\,d\omega/(2\pi)\), using
the real inner product. The observation at \(t\) has vector
\(e_t(\omega)=e^{-i\omega t}\). The cross inner products insert
the multiplier \(R\). This follows from (7). It constructs both
spaces jointly, since \(0\le R\le\rho<1\). All the finite collections
considered below therefore obey (6), including when we enlarge either
arm by further vectors in its own space.

Use the same even profile in the two roles, with the displayed admissible
parameters \((d,a,b)=(d',a',b')\). The roles are different: one is a private conditional
normal and the other is a one-arm mean shift. They are never required to be independent of
one another or packed jointly, so equal lengths and identical functions are legitimate.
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

Partition \([0,T]\) into bins of length at most \(T^{-B}\) using
\(O(1+T^{B+1})\) bins. For each nonempty bin of observations, choose
the first log distance as a representative. Except on a Gaussian
event of probability at most \(e^{-T^3}\), on both sides all
normalized Gaussian observations differ from their representative
by at most \(1/T\). Indeed their difference variance is bounded by
a constant times \(T^{-2BH}\), by the increment variance formula and
the change of normalization. Since \(2BH\ge6\), the single-point tail at level \(1/T\) is at most \(2\exp(-cT^4)\). A Gaussian tail estimate and a union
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
centers \(u\). Write \([a,a+d']\) for one of these log blocks.
If it meets \([0,T]\), associate to it, on the corresponding arm,
the following region in the space of Poisson intervals. In outward
coordinates the nearer endpoint is at distance \(z_0\in(0,e^{a-.01})\)
and the interval length lies in \([e^{a+d'+.01},e^{a+d'+3+.01}]\).
These lengths are admissible since \(-d'\le a\le T\). All such
intervals are private and cover the physical distances of the
enlarged block \([a-.01,a+d'+.01]\) in log coordinates. In particular
they cover every point of any bin whose representative belongs to
the block, once \(T^{-B}<.01\). Their count has mean
\[
             \lambda=\eta e^{-(d'+.02)}(1-e^{-3}).                     \tag{13}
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

For fixed tiling phase \(\theta\in[0,d')\), on one arm write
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
\(1/d'\) times the integral. Hence we obtain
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
    \left(\mathbb E(1+N e^{-pD}/\lambda)^{m}\right)^{(1-p)|\mathcal I|},
 \qquad N\sim{\rm Poisson}(\lambda),\quad m=\lceil1/(1-p)\rceil . \tag{17}
\]
The factors are at least one, \(m\ge1/(1-p)\), and counts are independent.
There are at most \(T/d'+2\) blocks per side. If \(\Lambda\) bounds the moment
excess in (17), §10 certifies \(2(1-p)\Lambda/d'<\epsilon\).
Apply (16) and (17) to each bin pair and average over the independent private
Poisson laws. The union of polynomially many bin pairs multiplies the bound by
a polynomial in \(1+T\); absorb it, and the fixed constants, by the strict slack.
The discarded orthants and exceptional oscillations cost at most
\(e^{-T^2/2}\) altogether, giving (5).
## 8. From point probabilities to integrated bills

Under the comparison law, adding a constant \(b\in[0,1]\) to
every unnormalized Gaussian drop on one arm has bounded squared
shift norm independent of \(n,i\). For example, on the log axis
use the mean profile \(b e^{-H|t|}\). It equals \(b r^{-H}\)
at the observed distances \(r\ge1\), and its squared shift norm
is bounded by the integral of squared derivative plus \(H^2\)
times squared function, divided by \(H\), by (7). For a Gaussian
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
           J(t)\le n^{2p_*\eta+10^{-12}}(A(t)B(t))^{p_*}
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
\([0,1]\). The expected sum of \(d_v\)'s is at most one. Set \(u_0=2/(q-1)\). Skip
insertions with \(x<n^{-u_0}\). Their expected \(x^q\) sum is at
most \(n^{1-u_0(q-1)}\), since \(x\le u\) and there are at most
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
      (2p_*-1)\delta>2p_*\eta+10^{-12},\qquad (2q-1)p_*=q
\]
and \(x\ge n^{-u_0}\), \(\delta+q u_0<50\), so the additive remainder is \(o(b_n x^q)\). Label plus if the next letter is higher,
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
             M_q(n)\le q+n^{1-u_0(q-1)}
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
pay: indeed \(ab\) is the square of the stopping probability, and its \(q\)-th
power is no larger than that probability; the expected total of stopping probabilities
is at most one. Since \(q_d\ge q\), monotonicity gives the nominal moment bound as well.

## 10. Uniform checks for (10), (11), the Poisson price and the powers

**Hard-crossing scalar inequality (10).** Denote the normal upper tail by \(Q\);
do not confuse it with a pressure exponent. For \(x=x(t)\) of §5 we first prove
\[
 k_*(x)\ge \min(x^2/2,1/50).
\]
For \(t=-r,\ r\ge1\), integration by parts gives
\(Q(r)\ge r\varphi(r)/(1+r^2)\ge\varphi(r)/(2r)\). We have
\(Q(-r)\ge3/4\): integrate \(1-u^2/2\) from 0 to 1 as a lower bound for
\(e^{-u^2/2}\) and use \(\sqrt{2\pi}<3\). Also \(r\varphi(r)\le\varphi(1)<1/4\)
by differentiation and \(2\pi e>16\). Consequently
\(h(x)=-\log(1-Q(r))\ge Q(r)\ge x^2 Q(-r)^2/(2r\varphi(r))\ge9x^2/8\).
For \(t\ge-1\), the centered truncated normal is supported on \([t-x,\infty)\).
Its centered entropy \(k_*(x)\) is at least minus the log of this set's Gaussian
probability, hence at least \(Q(x-t)\). Since \(x'(t)<1\) and \(x(-1)<1/3\),
\(x-t<3/2\) and \(Q(x-t)\ge\int_{3/2}^2\varphi(u)\,du
\ge\varphi(2)/2>1/50\), using \(e^2<8\) and \(\sqrt{2\pi}<3\).
These estimates also cover \(x=0\) by continuity.

With \(d=d'\), multiply (10) by 2 and move the negative square to the left.
For \(x\le3c\sqrt{2D}\), \(2e_0 k_*(x)\ge\gamma x^2\) because
\(\gamma\le e_0,\ 9Dc^2\gamma\le e_0/50\). The remaining terms are nonnegative.
For \(x\ge3c\sqrt{2D}\), \(v\) may be replaced by \(|v|\) without increasing
the cost. Using \((v^2-2D)_+\ge(v-\sqrt{2D})_+^2\) for \(v\ge0\), completing the
square gives
\[
 C(x-cv)^2+p(v^2-2D)_+\ \ge\
 \frac{Cp}{p+Cc^2}(x-c\sqrt{2D})_+^2
 \ \ge\ \frac{4Cp}{9(p+Cc^2)}x^2\ge\gamma x^2 .
\]
For the first inequality one can also use
\((x-c\sqrt{2D})_+\le |x-cv|+c(v-\sqrt{2D})_+\) and weighted Cauchy–Schwarz.

**All-frequency inequality (11), no frequency mesh.** Write \(F=z^2/(d k)\), where
\(z=w\) is real by evenness. By Cauchy–Schwarz over the length-\(d\) support,
\((a^2+\omega^2)z^2\le d\int(a^2 Z^2+(Z')^2)=d b\), using the transform
of the derivative at the same frequency. By (7) this gives \(0\le F\le1\).
When \(|\omega|\le1/d\), \(\cos(\omega t)\ge7/8\) throughout the support,
\(\int Z=\sqrt{b B_d/a^2}\) and \(B_d/d\ge1-2/(da)>0\); hence
\[
 F\ge Z_0=\frac{49b(1-2/(da))}{64a^2(1/H+1/(1-H))} .
\]
Divide (11) by \(dk\); the symbol for \(B_\pm=1\pm R\) is exactly
\[
 B_\pm(1-pB_\pm)+F[\gamma-C(1-cB_\pm)^2].
\]
For the minus mode \(B_-(1-pB_-)\ge(1-\rho)(1-p)>C\); also
\(0<cB_\pm<2\). For the plus mode with \(|\omega|\ge1/d\),
\(R\le r_{\rm far}:=\rho_+/(1+\pi_-^2/(2d^2))\), by \(\cosh x\ge1+x^2/2\).
Here \(1-p(1+r_{\rm far})>C\), so \(B_+\ge1\) proves the claim.
For low plus frequencies use \(R\in[r_{\rm near},\rho_+]\), where
\(r_{\rm near}=\rho_-(1-\pi_+^2/(2d^2))\); indeed
\(\cosh x\le(1-x^2/2)^{-1}\) for \(x^2<2\) by the power series.
Set \(G=\gamma-C\max_{r\in\{r_{\rm near},\rho_+\}}(1-c(1+r))^2\).
Convexity bounds the square throughout this interval. The finite check is
\(G>0,\ Z_0G>(1+\rho_+)[p(1+\rho_+)-1]_+\). This proves (11) even at
zero frequency, where the *unmodified* Gaussian term is negative.

**Integer/interval details.** All rational inequalities just used are checked separately
for every displayed row. To reproduce the trigonometric enclosures, use
\(\pi=16\arctan(1/5)-4\arctan(1/239)\): tangent doubling gives
\(\tan(4\arctan(1/5))=120/119\) and the final difference is in the first quadrant
with tangent 1. Use 20 alternating terms and the next term to enclose arctangent.
Round the combined endpoints out to \(10^{-21}\). For \(\cos(\pi H)\) use monotonicity
in the two arguments for \(\pi\), outward rounding after multiplication by \(H\),
and the cosine series through indices 11 and 12 at the respective endpoints. The
alternating remainder bound applies since the terms decrease from index one onward.
These give \(\rho_-,\rho_+\), solely enclosures of the *same* exact cosine, not an
adjustment to the joint law. The same checks certify every Gaussian comparison:
\(Q_G(h)=1/(1-\cos(\pi h))\);
\(2Q_G(h)-[K-2+2h+\min(h,(1+h)/(2Q_G(h)-h))]\) is strictly decreasing in \(h\)
on \(0<h\le1/2\), positive near 0 and negative at the right endpoint for these K.
The individual test at rational endpoints uses that it increases with the cosine.
In units of \(10^{-15}\) the lower root endpoints for \(K=3,4,5,10\) are respectively
451790309585169, 381434952285221, 333333333333333, 221672522513862; the uppers
are one unit greater. At \(K=5\) the Gaussian root is exactly \(1/3\).

For the Poisson bound set \(\lambda_-=\eta 2^{-\lceil3(d'+1)/2\rceil-1}\)
and \(a_+=2^{-\lfloor7pD/5\rfloor}\); then
\(\lambda_-\le\lambda\le\eta,\ e^{-pD}\le a_+\). This follows from
\(e^2<8,\ e^5>2^7\) and \(1-e^{-3}>1/2\). The verifier checks the elementary
exponential bounds by positive Taylor sums and a geometric upper tail.
For integer \(j\le m\), \(\mathbb E N^j\le2\lambda\) when \(j\ge1\):
the identity \(\mathbb E N^j=\lambda\mathbb E(N+1)^{j-1}\) gives the bound
\(\lambda[1+(\mathrm{Bell}_j-1)\lambda]\) by induction using
\(\mathbb E N^i\le\lambda\,\mathrm{Bell}_i\) and \(\lambda\le1\).
Here \(\mathrm{Bell}_0=1\),
\(\mathrm{Bell}_j=\sum_{i<j}{j-1\choose i}\mathrm{Bell}_i\), and the verifier checks
\(1+(\mathrm{Bell}_m-1)\eta\le2\). Thus one may take
\(\Lambda=2\sum_{j=1}^m {m\choose j}a_+^j/\lambda_-^{j-1}\).
The actual bounds \(2(1-p)\Lambda/d'<10^{-13}\) and
\((2p_*-1)\delta>2p_*\eta+10^{-12}\) are separate tests. In particular a fixed
arbitrary \(10^{-7}\) loss alone would not pay the present insertions.

**Pressure and uniformity audit.** In §1 the old binary diagonal chose the constants
and read out a binary conclusion, neither required here. §2 uses \(H,\eta\), not \(q\).
§3 uses Gaussian geometry and the actual angle, independently of \(q,p\). §4 requires
\(0<H<1/2\), an actual private covariance and two legal profile norm bounds; none of
the old numerical kernel bounds are reused. §5 uses \(p(1+\kappa^2)\le1\),
\(e_0=1-p\), (10) and (11), with no binary relation. In §6 the old fixed mesh exponent
10 is not justified uniformly as \(H\downarrow0\): use \(B=\lceil3/H\rceil\).
Here \(3\le d'=d\le36\) both permits the original \(e^{40}n\) maximum interval
length and ensures disjoint length bins of width 3 in log space. A fixed profile's
finite height, not height at most one, suffices because \(T^2\) dominates \(O(T)\).
§7 requires the actual Hölder exponent, not rounding it down: at \(K=5\),
\(p>2/3\), so \(1/(1-p)>3\) and we use the **fourth** moment. At \(K=10\) we
use the third; at \(K=3\) the eighth, not the previously hard-coded seventh.
§8 loses an arbitrarily small fixed amount in \(p\) on integration, accounts for
the deletion factor \(2p_*\eta\) and absorbs constants strictly. §9 uses \(q>1\)
for the stopping derivative and skipped products, \((2q-1)p_*=q\) and a tail that
pays the *chosen* cutoff. §10 in the old verifier hard-coded \(q=1+H/2,\ 1<q<2\),
\(\rho<1/5\), previous numerical kernels and finite cutoffs; those are NOT
general-q certificates. No asserted Gaussian angle gain, exchange of limits or old
verification transcript enters this result.

# Part II. Transfer to exact-bucket calibration: a single-pressure strict-slack lemma

**Notation reset.** To keep the rectangular argument's formulas readable, *only in Part II*
write \(H=s\) for the scalar **pressure power**, not the Hurst parameter of Part I;
\(q=q_i\), \(d=K-1\), \(T\) is the forecasting horizon and \(D\) is a shape-specific
correction distance, not a Poisson cost. The only pressure input, denoted (4') here,
is \(M_q(N)\le N^H\) for arbitrary finite signals and all \(N\).
Use \(t=2q-1-H>0,\ A=d-1+3H-2q\). We prove the transfer for
\[
 0<H<1,\quad q>1,\quad A>\max(0,(Ht-1)/(t+1)),\quad A\le 1+H. \tag{27a}
\]
All four inner pairs meet these inequalities. The first strict inequality is equivalent
to \(2q<d-1+2H+\min(H,(1+H)/(2q-H))\). The opposite weak inequality, satisfied
by the reported \(q_d\), is **not** used as a sufficient fixed-pressure hypothesis.
The original Gaussian boundary argument at equality uses (28a), a local family of
exponents. Substituting a single nongeneric point into that argument is invalid.
We avoid that step: the stronger moment gives literal geometric decay in scale.

## A. Finite minimax, prices and observed balances
Logarithms are natural unless the base is displayed. We use finite minimax in the following form. If for each mixture over columns some row of a finite payoff matrix has average at most $b$, a mixture over rows has every column payoff at most $b$. To see this, let $C$ be the compact convex hull of the row vectors and $D=(-\infty,b]^m$ for $m$ columns. If disjoint, choose $a\in C$ minimizing the squared distance to $D$ and set $z_j=(a_j-b)_+$. Differentiating the squared distance $\sum_j(x_j-b)_+^2$ along segments in $C$ gives $z\cdot(x-a)\ge0$ for all $x\in C$. But $z\ne0$, $z\ge0$ and $z\cdot a=b\sum z_j+\|z\|_2^2$, contradicting the premise for column weights proportional to $z$.

A candidate $x\in\Delta_{K-1}$ is a point used for the decision and noise bookkeeping. Its chart has pivot $k$ the least index attaining $\max_j x_j$, so $x_k\ge1/K$. Use the other $d$ coordinates in their natural order, with index set $I_k=[K]\setminus\{k\}$. At level $n$ let
$i_j=\min(n-1,\lfloor n x_j\rfloor)$ for $j\in I_k$. The cell index is $i=(i_j)_{j\in I_k}$. This convention includes the right endpoint only in the last cell and respects dyadic nesting. An internal ledger is indexed by $(k,n,i,\sigma)$, where $\sigma\in\{+1,-1\}^{I_k}$. The one physical price on it is
$$
 p_j=
 \begin{cases}
     \max(0,(i_j-1)/n), & \sigma_j=+1,\\
     (i_j+2)/n, & \sigma_j=-1,
 \end{cases}
 \qquad p_k=1-\sum_{j\in I_k}p_j .                                \tag{15}
$$

At a rectangular shape, replace \(n\) by the coordinate width denominator \(n_j\)
throughout these formulas and in (16)–(17). Every nonpivot price differs by at most
\(2/n_j\) from the placement candidate, and nonpivot prices sum to at most
\(1-1/K+2d/\min_j n_j\le1-1/(2K)\) since the minimal scale below is at least
\(4dK\). Reuse leaves the price unchanged. Distinct ledgers may have equal physical
prices; merging them only lowers the final score by the triangle inequality.
On an internal ledger $a$ store all the signed **observed** balances
$$
               Z_{a,j}=\sigma_j\sum_{t:a_t=a}(Y_{t,j}-p_j),
                     \qquad j\in I_k .                            \tag{16}
$$
Use only the actually selected ledger $a_t$ each round. If $x_j$ lies in the ledger's $j$th cell, then
$$
 0\le \sigma_j(x_j-p_j)\le2/n,\qquad
 \sigma_j(x_j-p_j)\ge1/n\quad\text{unless }\sigma_j=+1,\ i_j=0.    \tag{17}
$$
In that exception $p_j=0$ and every signed observed increment is nonnegative. At $i_j=1$ with plus the price also equals zero and the lower drift estimate holds.

For each ledger the pivot error is the negative sum of the nonpivot errors since prices
and outcomes both sum to one, so it costs at most their sum of absolute values.

## 8.1. Rectangular shapes and summability
Let $L=\lceil\log_2(2T)\rceil$, let $n_*$ be the least power of two at least $4dK$, and let $M>4n_*$ be a power of two at most $T$ to be set in Section 12. All bounds until the final optimization are uniform in such $T,M$. Write $\mathbf n=(n_1,\ldots,n_d)$ for a rectangular shape with dyadic sizes $n_j\in[n_*,M]$. Define
$$
 m=\max_j n_j,\quad u=M/m,\quad w_j=m/n_j,\quad v=\max_j w_j,\quad
 W=\prod_j w_j,\quad D_0=\max\{uv,u^2/v^t\},\quad D=16n_*D_0 .
$$
Thus $D\ge 16n_* M/n_j$ for each $j$. Use the following weight for the shape.
$$
 B(\mathbf n)=
 \frac{v}{W}
 \begin{cases}
   u^{-A}v^{Ht-1},&v\le u^{1/(t+1)},\\[2mm]
   u^{-A+(Ht-1)/(t+1)}(v/u^{1/(t+1)})^{-H},
                    &v\ge u^{1/(t+1)} .
 \end{cases}                                                       \tag{28}
$$
The branches agree at equality. We have $0<B\le1$. In the first branch, if $Ht-1<0$ use $u,v\ge1$ and $A\ge0$, otherwise use the upper bound on $v$ and (27a). In the second use (27a) and $H>0$.

Set \(\widetilde B=B,\; \mathcal B=\sum_{\mathbf n}\sqrt{B(\mathbf n)}\).
We now prove \(\mathcal B=O_K(1)\), in particular (29), \(\mathcal B=O_K(\sqrt L)\).
Use base-two logs \(X=\log_2u,\ Y=\log_2v,\ V_j=\log_2 w_j\).
Choose two distinct indices \(i,l\) with \(V_i=0,V_l=Y\), even when \(Y=0\).
Then \(v/W=\prod_{j\notin\{i,l\}}2^{-V_j}\).
Write \(\zeta=A-\max(0,(Ht-1)/(t+1))>0\). In the first branch of (28) the
remaining weight is at most \(2^{-\zeta X}\) for every \(0\le Y\le X/(t+1)\);
there are at most \(X+1\) such integers. In the second branch it is at most
\(2^{-\zeta X}2^{-H(Y-X/(t+1))}\). Summing square roots over the other nonnegative
\(V_j\)'s costs a bounded product of geometric sums; the second-branch \(Y\)-tail
is geometric too. Finally sum \((X+2)2^{-\zeta X/2}\) and allow the at most
\(d(d-1)\) index choices. \(m=M/2^X,\ n_j=m/2^{V_j}\) make the encoding injective
at fixed indices. Constants may deteriorate as slack goes to zero; it is fixed
at each of the four K. This also covers \(Ht=1\).

### 8.2. Weak records with a probability floor

Here we need a slightly sharper estimate than a conversion with a logarithmically enlarged alphabet. Use only the fixed exponent $p=q$ and write $H_p=H$ in this paragraph. Consider a random word of finite horizon on $N$ ranks with arbitrary finite entry signals and no equal adjacent ranks. At an entry denote by $p_+,p_-$ the conditional probabilities of all later ranks being respectively at least, at most, the current rank. For $0<\delta\le1$, let $\sum_*$ range over entries with both probabilities at least $\delta$. We claim
$$
 \mathbb E\sum_*1\le C N^{H_p}\delta^{-2p},
 \qquad
 \mathbb E\sum_*(p_++p_-)\le C N^{H_p}\delta^{1-2p}.                \tag{30}
$$
The constant is uniform in the word length, $N,\delta$ for this fixed pressure pair.

Write $F$ for the next direction, using an independent fair sign on termination. Given entry history let $r_s=\Pr(F=s)$, $b=\min_s r_s$. For a counted entry $b>0$ because $r_s\ge p_s/2$. Divide counted entries into bins
$$
 B/2<b\le B,\quad B=2^{-l},\ l\ge1,\qquad
 2^a\delta\le\max_s p_s<2^{a+1}\delta,\quad a\ge0 .
$$
Bin membership is known at entry. Work with one bin at a time. Mark only entries in this bin, with probability $b/r_F$ using an independent coin. The next direction always refers to the original word. Expose the mark and the original entry information, withholding $F$ and the auxiliary random draw used for marking. The marking probability is $2b$, and conditional on marking, $F$ is fair. Weak success on side $s$ then has probability at least $p_s/(4r_s)$, because before selection its intersection with $F=s$ has probability at least $p_s/2$. Only termination can lose a factor two. Earlier lookaheads are resolved by the current arrival, and earlier auxiliary coins give no further information about the future.

For every rank maintain the signed length of the current run of equal marked departure signs there, starting at zero. A marked $+$ increments a positive value by one and sets every nonpositive value to 1. A marked $-$ decreases a negative value by one and sets every nonnegative value to $-1$. At a marked entry emit the rank paired with its coordinate **before** this update if the absolute pre-value is at most 3. Otherwise skip the emission. Update on every mark, even if skipped. The paired alphabet has $7N$ ranks in lexicographic order. On weak success every marked departure from the current rank before any subsequent return must have the required sign since adjacent original ranks differ. Thus at each later emitted return the paired rank is strictly on that side. Different ranks already satisfy strictness. Conditional on marking, whether to emit is determined by the pre-value. The emission reports only the mark and past and current entry information, withholding $F$ and the post-update coordinate. The effect of revealing the mark was included in the conditional probabilities above. The original history and the earlier marking information may be included as entry signals in (4′).

Each skip can be mapped to the first of the four preceding marks at its rank. These four signs coincide, and the map is injective on each path (the mark of ordinal $i$ at that rank maps to ordinal $i-4$). Given any marked arrival the probability it starts four such identical marked departures is at most $2\cdot 2^{-4}=1/8$. For either specified sign iterate conditional fairness at successive marked arrivals of this rank, with an absent return counted as failure. More explicitly, conditional on the history and the mark, the first sign has probability $1/2$ of matching. Conditional on matching, integrate over the next marked arrival histories, whose total probability is at most one, and apply the same bound inductively to the remaining signs. This argument allows the selection of the next mark to depend on past directions. Hence expected emissions are at least $7/8$ of expected marks, and the latter are at least $B$ times the expected number of entries in the bin.

At every emission the product of conditional strict probabilities is at least
$p_+p_-/(16r_+r_-)\ge 2^a\delta^2/(16B)$ since $r_+r_-=b(1-b)\le B$. Applying (4′) on $7N$ bounds the expected number of bin entries by
$$
           \tfrac87 16^p(7N)^{H_p}\delta^{-2p} B^{p-1}2^{-ap}.
$$
For the second estimate multiply by $2^{a+2}\delta$, which bounds $p_++p_-$ in this bin. Both double sums are geometric, with ratios bounded away from one at this fixed $p>1$. This proves (30). The constant-size skip device follows the marked-departure construction in the supplied scalar manuscript's comparison argument.

## 9. The rectangular placement game

### 9.1. Words, actions and fees

A letter is a chart $k$ and the $d$ finest cell indices of a candidate $x$ in that chart at mesh $1/M$, using Part II §A. We restrict to attainable letters. All coarser cells can be read from them by dyadic nesting. Within a chart reindex nonpivot coordinates in their original order as $1,\ldots,d$. An action consists of one shape $\mathbf n$ and a vector $\sigma\in\{+1,-1\}^d$. Write $i_j=\lfloor n_j x_j\rfloor$ with the same endpoint convention as before. The resulting ledger is $a=(k,\mathbf n,i,\sigma)$ with price (15) using $n_j$ in place of $n$ on each axis. Its pivot has slack at least $1/(2K)$ by $n_j\ge n_*$. For a fixed input letter there are exactly $2^d$ available actions per shape and one resulting ledger per action. Across all letters there are at most
$K2^d(\sum_n n)^d\le K4^d M^d$ distinct ledgers, where the sum is over dyadic $n\in[n_*,M]$.

For a coordinate $j$, sign $s$ and dyadic $b$ between 1 and $n_j$, the event $E_{j,b}^s$ for a hit of this ledger's cell means that every later letter in the same chart and same transverse cells at shape $\mathbf n$ satisfies
$$
                       s(i'_j-i_j)\ge -4D\,n_j/b.                  \tag{31}
$$
There is no restriction on letters outside this row. The event uses all later input letters, independently of the actions there. Write $E_{j,b}=E_{j,b}^+\cup E_{j,b}^-$.

For any action sequence, charge the sum of

* the placement price $\sum_j n_j^{-1}1_{E_{j,n_j}^{\sigma_j}}$ for each chosen action,
* a base fee $M/D$ for each used ledger,
* a fee $b$ for each triple $(a,j,b)$ with a chosen hit of $a$ at which $E_{j,b}$ holds.

The latter two are opening fees, each invoiced at most once per label or triple. Write $P$ for the total placement price, $F$ for the total of both sorts of opening fees. We will construct a deterministic prefix policy with
$$
           P+L F\le C_K\big(T/M+M^{d+H}L^2\big)               \tag{32}
$$
on every word of length at most $T$.

For each shape put
$$
          \tau_{\mathbf n}=\frac{\sqrt{\widetilde B(\mathbf n)}}{2^{d+1}\mathcal B}.
$$
Then $\sum_{\mathbf n}2^d\tau_{\mathbf n}=1/2$. Consider a finite auxiliary game. A column specifies a word and a hidden decoration of it. For each ledger it can attach one base coupon to at most one hit where that ledger is available. For each triple it can attach its one coupon to at most one such hit with $E_{j,b}$. Different coupons may coincide in time. A coupon pays only when the corresponding action is taken, and its amount is the associated fee times $L/\tau_{\mathbf n}$. The placement price is unchanged. Rows are deterministic policies seeing only the successive input letters. The decoration and the word are fixed in each column, independently of the policy. Empty words and missing coupons are allowed.

Fix any probability distribution on columns. At each visible prefix let $r$ be the least conditional expected current charge over actions. All conditionings in this game are on visible input prefixes, without revealing coupons. The expected cost of choosing a minimizing action at each entry is $\mathbb E\sum r$, since the prefix law does not depend on actions. It suffices to bound this quantity uniformly before applying finite minimax.

### 9.2. Finding neighboring high probabilities for every axis

At a prefix set $r'=\min(r,d/n_*)$. The total expected excess $\mathbb E\sum (r-r')$ is bounded by the expected coupon expense of always using the all-$n_*$ shape and a fixed sign vector, since its placement price is at most $d/n_*$. This is at most $C_K L/\tau_{\mathbf n_*}$, where $\mathbf n_*=(n_*,\ldots,n_*)$. Indeed the number of ledgers and triples at this fixed shape is bounded in $K$ and $M/D\le n_*$. At this shape \(v=W=1\) and \(B=(M/n_*)^{-A}\); hence \(1/\tau_{\mathbf n_*}=O_K((M/n_*)^{A/2})\) by the summability already proved. As \(A\le1+H\), the excess is at most \(C_K M^{d+H}L^2\). Discard hits with $r'\le4d/M$ at total truncated cost at most $4dT/M$.

At each remaining hit put, for each shape,
$$
    g_j(\mathbf n)=n_j^{-1}\min_{s\in\{+,-\}}
                         \Pr(E_{j,n_j}^s\mid\text{visible prefix}).
$$
Here $E$ refers to the current cell of the given shape. Call coordinate $j$ high when $g_j\ge r'/(2d)$. When $n_j=n_*$ it is high, since the tolerance $4D\ge n_*$ makes both events certain. When $n_j=M$ it is low because $g_j\le1/M<r'/(2d)$. These statements hold independently of all other sizes.

**Finite coloring lemma.** There is a shape $\mathbf n$ where every coordinate is low and for each $j$ a shape $\mathbf n^{(j)}$ where $j$ is high, with each component ratio between any two of these shapes in $[1/2,2]$.

To prove this, take the integer lattice of log sizes $z_j=\log_2(n_j/n_*)$ on the cube $[0,J]^d$, $J=\log_2(M/n_*)$. At a vertex with some zero coordinate choose the least such index as color. At any other vertex choose the least high index if one exists and color zero otherwise. Color $j$ cannot occur on $z_j=J$. Divide each unit cube into simplices by ordering the fractional coordinates, equivalently taking all paths from its lower to upper corner by unit steps in permutation order. This partitions the cube, with common boundaries for equal fractional coordinates, and the induced partitions agree on shared faces.

The number of simplices with all colors $0,1,\ldots,d$ is odd. In one dimension the endpoints have colors 1 and 0, so there are an odd number of changes. In dimension $d$ count incidences with facets having exactly the colors $1,\ldots,d$. Interior such facets count twice. On an upper boundary face one required color is absent. On a lower face $z_i=0$ with $i<d$, color $d$ is absent by the first-zero rule. On the remaining face $z_d=0$, relabel $d$ as zero. This yields the same boundary rules in dimension $d-1$ (the only interior rule needed is that colors belong to the permitted list). By induction the boundary count is odd. A simplex containing zero and all nonzero colors contributes once. One containing all nonzero colors without zero has just one repeat and contributes twice. Every other simplex contributes zero. This proves oddness and the lemma, as vertices of a simplex lie in one unit cube.

Select such vertices by fixed tie rules depending only on the visible prefix. At the all-low vertex choose for each coordinate its cheaper sign under the conditional law, using a fixed tie rule. The total conditional placement price is below $r'/2$, while every action has conditional cost at least $r\ge r'$. Thus the selected action's **conditional coupon cost** is at least $r'/2$. We may bound $\mathbb E\sum r'$ over these hits by twice the expected total of their selected coupons. The high vertices will serve as pressure witnesses. These selections are made solely to bound the matrix game. They need not be the minimizing policy.

## 10. Counting the selected coupons

Fix an all-low shape $\mathbf n$, one chart, one selected sign vector, a reference direction $j$ and its selected high shape $\mathbf n'=\mathbf n^{(j)}$. For a given $\mathbf n$ the number of choices of these other parameters is bounded solely in $K$, since neighboring sizes change by factors $1/2,1,2$. Filter to hits having these parameters. All filtering depends only on the current visible prefix. With $D'$ computed at $\mathbf n'$, $D'\le C_0 D$ for $C_0=\max(8,4\cdot4^t)$. Indeed $u'/u\le2$ and $1/4\le v'/v\le4$.

Fix a dyadic $b\le n_j$. Subdivide the filtered hits according to their transverse cell indices at the componentwise finer sizes $\max(n_l,n'_l)$, $l\ne j$. This has at most $2^{d-1}\prod_{l\ne j} n_l$ rows and guarantees agreement of transverse cells at both shapes within a row. Subdivide each row by the residue of $i_j$ modulo
$$
             S=\lceil32 C_0 D\, n_j/b\rceil .
$$
Use ranks $1+\lfloor i_j/S\rfloor$ within a residue. Two different such ranks have index difference of magnitude at least $S$, in the same order. At the other size $n'_j$ their index difference in the same direction is at least $S/2-1$ by dyadic nesting. This exceeds $4D'$, and $S>4D n_j/b$. Hence high-vertex survival on either specified side implies weak survival on that side in this subword. So does survival on that side for (31) at $\mathbf n,b$.

Compress consecutive equal ranks in the subword into runs, emitting the first entry of each run. Give each emitted entry the visible input prefix through that hit as a signal. Knowing that the entry is selected and starts its run adds no information to this prefix, as comparisons with earlier hits require no future data. The resulting word is a finite random word without equal neighbors. Its conditional weak probabilities $p_\pm$ at run entry satisfy
$$
               p_\pm\ge \frac{r' n'_j}{2d}
                           \ge \frac{n_j}{M}=:\delta_j,             \tag{33}
$$
using the high condition, $r'>4d/M$ and $n'_j\ge n_j/2$. A coupon of type $(a,j,b)$ at **any** hit of that run implies that the whole run's emitted rank is a weak record on at least one side. All intervening hits in that subword had equal rank. Moreover, all hits of the run have the same ledger, since the rank and residue specify $i_j$ and the chart, other indices, shape and signs agree. Thus at most one coupon of this type is attached in the run.

The conditional probability of either weak event is at most $p_++p_-$. Apply (30) to the compressed word, using (33) at every entry. The expected number of these coupons within this subword is bounded by
$$
                   C_K N^H\delta_j^{-(2q-1)},\qquad
                      N=\lceil n_j/S\rceil .                        \tag{34}
$$
For a coupon attached without any survival condition on the reference axis, provided at most one can occur per run, use the first bound in (30). This gives (34) with exponent $2q$ in place of $2q-1$. The latter bound will use $b=n_j$ for the subdivision. It can also count a different coordinate's fixed coupon type, since the ledger stays fixed throughout a run. Only the one pressure pair in (4′) is needed.

There are at most $\min(S,n_j)$ nonempty residues, and
$$
 \min(S,n_j)\lceil n_j/S\rceil^H
                 \le 2^H n_j^H S^{1-H}.
$$
If $S\le n_j$, use $\lceil n_j/S\rceil\le2n_j/S$. For $S>n_j$ the alphabet is a singleton and the left side equals $n_j$. This handles large tolerances without postulating ranks of size less than one.

For the moment omit the common factor $L/\tau_{\mathbf n}$ in the coupon prices. Multiplying (34) by the fee $b$ and summing over residues, rows, charts, signs, high neighbors and dyadic $b$ bounds the expected selected fees for coordinate $j$ by
$$
 C_K M^{2q-1}
        \left(\prod_{l\ne j}n_l\right)n_j^{\,2-2q+H}D^{1-H}.        \tag{35}
$$
Indeed $S\le C_K D n_j/b$, so the sum in $b$ involves
$\sum_b b(n_j/b)^{1-H}=n_j\sum_b(b/n_j)^H\le n_j/(1-2^{-H})$.

There is a second bound for the same fees. Use as reference a coordinate $f$ with $n_f=m$, taking its own high vertex, and subdivide with $b=m$ in that coordinate. For any fixed type count all runs without requiring a survival event on axis $f$. Summing the fees on axis $j$ now uses $\sum_{b\le n_j}b<2n_j$. For base coupons use their price $M/D$ in place of this sum. The resulting bounds are
$$
 C_K M^{2q}\left(\prod_{l\ne f} n_l\right)m^{H-2q}D^{1-H}
             \begin{cases} n_j,&\text{axis }j,\\ M/D,&\text{base}.\end{cases}  \tag{36}
$$
Both calculations upper bound actual selected coupons for the same original set of hits with all-low shape $\mathbf n$. The grouping can differ between the calculations, since each sum ranges over all the auxiliary groups. This justifies taking the smaller bound for each coordinate.

## 11. The shape sum and a pure placement policy

### 11.1. Comparing (35) and (36)

Divide the estimates by $M^{d+H}$ and absorb constants depending only on $K$. Using $\prod n_l=m^d/W$, $n_j=m/w_j$, $m=M/u$ and $t=2q-1-H$, (35) becomes at most a constant times
$$
        \frac{u^{-A}}{W}(D_0/u^2)^{1-H}w_j^t .                     \tag{37}
$$
In detail the original size factor is $m^{d-t}w_j^t/W$, and $d-t=A+2-2H$, so $M^{2q-1}m^{d-t}/M^{d+H}=u^{-A-2+2H}$. The two lines of (36) in the same units become at most constants times
$$
        \frac{u^{-A}}{W}(D_0/u^2)^{1-H}\frac{u}{w_j},
        \qquad
        \frac{u^{-A}}{W}(u^2/D_0)^H,                               \tag{38}
$$
respectively. This follows by taking the expression in (37) for $j=f$ and multiplying by $M n_j/m^2$ or $M^2/(m^2D)$, respectively, with $D=16n_*D_0$.

For $1\le w_j\le v$, the smaller of $w_j^t$ and $u/w_j$ is at most $\min(v^t,u^{t/(t+1)})$, by splitting at $w_j=u^{1/(t+1)}$. If $v\le u^{1/(t+1)}$, then $D_0=u^2/v^t$. Substitution bounds the minimum of the two coordinate estimates and the base estimate by $u^{-A}v^{Ht}/W=B(\mathbf n)$. If $v\ge u^{1/(t+1)}$, then $D_0=uv$. The coordinate estimate is at most
$$
       \frac{u^{-A}}{W}(v/u)^{1-H}u^{t/(t+1)}=B(\mathbf n).
$$
The base estimate divided by this last expression is $u^{1/(t+1)}/v\le1$. This proves the bound $B$ for every shape.


Restoring the coupon multiplier, the total expected expense of selected coupons is at most
$$
 C_K M^{d+H}L\sum_{\mathbf n}\widetilde B(\mathbf n)/\tau_{\mathbf n}
 = C_K M^{d+H}L\,2^{d+1}\mathcal B^2
 \le C'_K M^{d+H}L^2.
$$
Together with the excess and discarded hits from Section 9, this bounds $\mathbb E\sum r$ by the right side of (32) for every law on decorated words.

### 11.2. Deterministic rounding

Finite minimax from §A gives a mixed prefix policy with that expected charge for each decorated word. For every visible prefix take the marginal action probabilities $\lambda_a$ under this mixture run on that input prefix, setting unavailable entries to zero. These are functions of the prefix alone. For a fixed decorated word the mixed price is exactly the corresponding weighted sum of charges, by linearity since all indicators use just the word and the selected action at that hit.

Discard actions with $\lambda_a<\tau_{\mathbf n}$ and renormalize the rest. At most $1/2$ mass is discarded, so the remaining lottery gives each label probability at most $2\lambda_a$. Keep a nonnegative debt $z_a$ initially zero for every possible ledger, updating all of them at each hit by
$$
 z'_a=\max\{0,z_a+1_{\{a\ \mathrm{chosen}\}}-4\lambda_a\}.
$$
Among retained choices choose one minimizing $\sum_a e^{z'_a}$ with a fixed tie rule. Before reflection, under the retained lottery the mean exponential multiplier for any label is at most
$e^{-4\lambda_a}(1+2\lambda_a(e-1))\le1$, using $e<3$. Reflection adds at most one per label. If there are $N_0$ possible ledgers then the deterministic sum is at most $N_0(1+T)$ at every step. Hence every ledger on every interval of hits is selected at most four times the sum of its marginal masses there plus $\log(N_0(1+T))\le C_K L$. This follows by summing the lower bounds on debt increments and dropping the nonnegative starting debt.

For a fixed ledger and coordinate, eligible hits satisfying $E_{j,n_j}^{\sigma_j}$ form a suffix of its eligible hits. At any later such cell occurrence the same row, sign and threshold apply to a shorter remaining word. The interval bound therefore pays $P$ by four times the fractional placement price plus at most $C_K L N_0$ in total, using $\sum_j1/n_j\le d$. For every base fee or coordinate fee actually incurred, attach its coupon at one witnessing selected hit. These attachments form a permitted single decoration of the word. The chosen action there had marginal mass at least $\tau_{\mathbf n}$, so the mixed coupon cost pays at least $L$ times this fee. Combining with the mixed bound on that decoration proves (32), since $N_0=O_K(M^d)$ and $H>0$. All decisions of the resulting deterministic rule are prefix decisions. This makes (32) valid also on adaptively generated words.

## 12. Transferring (32) to the actual game

### 12.1. A predictable best response

All possible prices of the rectangular game are a fixed finite set, independent of the opponent. Restrict the forecaster to this set and consider any prior over the opponent's pure adaptive policies on the resulting finite public histories. For this prior we design a deterministic forecaster. At each reached history compute the conditional mean $x$ of the next outcome. The mean is predictable because the move is simultaneous. Specify arbitrary legal actions at zero-probability histories. We will remove the prior at the end.

On each used ledger $a$ keep the signed observed balances $Z_{a,j}$ of (16) using the local chart ordering, with its chosen signs fixed. For a candidate $x$ first search for any used ledger of its chart and any coordinate $j$ satisfying the following conditions.
$$
 \begin{gathered}
    |Z_{a,j}|>1,\qquad
    x_l\text{ is in the ledger's cell on every axis }l\ne j
                        \text{ other than the pivot},\\
    \operatorname{sgn}(Z_{a,j})\,\sigma_j(x_j-p_j)
                       \le -D/\min(|Z_{a,j}|,n_j).                \tag{39}
 \end{gathered}
$$
In this notation $x_j,p_j$ denote nonpivot coordinates in the ledger's chart. If any pair qualifies, choose one by fixed priority, use that ledger's price and do not issue a placement request. This is a correction targeting $j$. Otherwise issue the chart and finest cell indices as one letter to (32), take its selected shape and signs and place at their ledger. Update all observed coordinates on the ledger actually used. This rule can correct **either** sign of an observed balance. A correction in one coordinate may increase the balance in another.

### 12.2. The expected number of corrections

For $n>0$ put
$$
 \Phi_n(z)=
 \begin{cases} z^2,&|z|\le n,\\ 2n|z|-n^2,&|z|>n.\end{cases}
$$
It is nonnegative and has derivative $2\max(-n,\min(z,n))$, which is 2-Lipschitz. Integrating the derivative difference gives
$\Phi_n(z+y)-\Phi_n(z)\le\Phi'_n(z)y+y^2$.

For one ledger let $P_a$ be its placement count, $R_{a,j}$ its correction count targeting $j$, and $R_a=\sum_j R_{a,j}$. All counts in this section concern actual visits. A signed observed increment has absolute value at most 1. Its conditional mean on a placement or transverse update is between zero and $2/n_j$ by (17). The corresponding conditional increase of $\Phi_{n_j}$ is at most 5. For a targeted update, (39) makes this increase at most $1-2D$. Apply these bounds at every round to this ledger's potential summed over coordinates, with change zero on other ledgers. Telescoping in expectation from zero to a nonnegative value gives
$$
       2D\,\mathbb E R_a\le 5d\,\mathbb E(P_a+R_a).
$$
Since $D\ge 16n_*\ge5d$, it follows that
$$
           \sum_a D(a)\,\mathbb E R_a\le5dT.                      \tag{40}
$$
The sum is over the deterministic finite label list and $D(a)$ is fixed by its shape. This argument pays for fluctuations of the absolute balances near zero without treating their signs as fixed.

### 12.3. Terminal balances and opening fees

With probability at least $1-T^{-2}$, for every ledger, coordinate and terminal suffix of actual rounds,
$$
              \left|\sum_{s\text{ in suffix}:a_s=a}
                              (Y_{s,j}-x_{s,j})\right|
                        \le C_K\sqrt{v_0 L},                      \tag{41}
$$
where $v_0$ counts that ledger's visits in the suffix. For a proof take $W_0=\log(2dN_0 T^4)$ and rates $\eta=\pm\min(1/2,\sqrt{W_0/l})$ for $1\le l\le T$. Starting at any fixed round, multiply by $1+\eta(Y_{s,j}-x_{s,j})$ on the chosen ledger and by one otherwise. The conditional mean multiplier is one by predictability, so the product has mean one. A union bound and Markov's inequality over at most $2dN_0 T^2$ choices keep all products below $e^{W_0}$ except with probability at most $T^{-2}$. Since \(\log(1+y)\ge y-y^2\) for \(|y|\le1/2\), $\eta S-\eta^2 v_0\le W_0$ for the indicated sum $S$. If $v_0>4W_0$, use $l=v_0$ and the aligned sign, giving $|S|\le2\sqrt{v_0 W_0}$. If $v_0\le4W_0$, use $|S|\le v_0$. This includes $v_0=0$, and $W_0=O_K(L)$ proves (41).

Work on (41). Fix a used ledger and coordinate, let $n=n_j$, $z=|Z_{a,j}(T)|$, and for $z>2$ put $\xi=\operatorname{sgn}(Z_{a,j}(T))$. The charge for $z\le2$ will be at most two per coordinate per ledger. For $z>2$ choose $b=n$ if $z\ge2n$, and otherwise take the largest dyadic $b\le z/2$. Then $1\le b\le n$, $b\le z/2$, and if $b<n$ then $z<4b$. Take the last stretch on which $\xi Z_{a,j}>b$, including the crossing from a value at most $b$. When $b>1$, a correction targeting $j$ can itself cause that crossing by an upward fluctuation of at most one from a pre-value in $(1,b]$. In that case the pre-value has sign $\xi$ since a step of size at most one cannot reach a value above $b\ge1$ from a nonpositive value. Thus on every realized path a targeted update $s$ in the stretch, including a targeted crossing, has $\xi\sigma_j(x_{s,j}-p_j)\le-D/n$ by (39). In this terminal calculation, drift means the predictable mean increment multiplied pathwise by the realized sign $\xi$. We never condition on that sign or on the stretch.

Every placement of this ledger in the stretch satisfies $E_{j,b}^{\xi\sigma_j}$. Indeed a subsequent adverse letter of the placement word in the same row would be displaced in the forbidden direction by more than $4D n/b$ cells. Formula (15) and the cell width give displacement from the price in that direction of at least $(4D n/b-2)/n\ge D/b$. This implication uses $p_j\in[(i_j-1)/n,(i_j+2)/n]$ even at a clipped edge. Immediately before that later placement, $\xi Z_{a,j}>b$, so (39) holds and a correction would have preempted all placements. This proves the assertion. The later letter need not use the same shape.

If $b<n$ and there is any such placement, its opening fee pays $b$ and therefore controls $z<4b$. In all other cases let $P',R',R''$ count respectively placements, corrections targeting $j$, and transverse corrections in this stretch. Thus $P'=0$ or $b=n$. For $\xi=+1$ the placement drift is at most $2/n$ each. For $\xi=-1$ it is at most $-1/n$ each, since the clipped exception in (17) would make $\xi Z_{a,j}>b$ impossible. Transverse drift is at most $2/n$ regardless of $\xi$. Equation (41) and the starting value give
$$
 z\le b+\frac{2\,1_{\{\xi=+1\}}-1_{\{\xi=-1\}}}{n}P'
          -\frac{D}{n}R'+\frac2n R''
          +C_K\left(\sqrt{LP'}+\sqrt{LR'}+\sqrt{LR''}\right).
$$
The square-root terms bound the noise of the whole suffix by subadditivity, without conditioning on the random stretch. For $a_0>0$ the inequality $C_K\sqrt{Lx}\le a_0 x+C_K^2L/(4a_0)$ follows by completing a square. Use $a_0=1/n$ on placements when $P'>0$, $D/n$ on targeted corrections and $D/M$ on transverse corrections. Since $n\le M$ and $1/n\le D/M$, and $b\le z/2$, this gives
$$
 z\le C_K\left(
     \frac{1_{\{\xi=+1\}}P'}{n}
     + 1_{\{P'>0\}} nL
     +\frac{D R_a}{M}+\frac{ML}{D}
          \right).                                                 \tag{42}
$$
In the first term, whenever present, $b=n$ and all those placements pay their directional price in $P$. In the second term, whenever present, the witness at $b=n$ pays the corresponding opening fee in $F$, including for a negative terminal sign. The last term is $L$ times the base fee for this ledger. This argument also covers a stretch entirely made up of corrections.

Sum (42) and the two earlier cases over coordinates and ledgers. Each charged placement-coordinate pair is used at most once, and so is each charged coordinate fee. The pivot and physical merging cost at most a factor two by the pivot identity in §A. On (41) we get
$$
       C_T\le C_K\left(N_0+P+L F+M^{-1}\sum_a D(a)R_a\right).
$$
The realized placement word is a valid word of length at most $T$ even if many actual rounds were corrections. Use (32) pathwise and (40) in expectation, dropping the good-event restriction on the nonnegative correction term. On the exceptional event pay at most $2T$. Thus for every opponent prior the predictable best response has
$$
       \mathbb E C_T\le C_K\big(T/M+M^{d+H}L^2+2/T\big).         \tag{43}
$$

### 12.4. Removing the prior and optimizing

The finite set of physical prices was chosen before the prior. The payoff matrix has deterministic forecaster policies on finite public histories for rows and deterministic opponent policies for columns. Each prior used above is a column mixture. The constructed forecaster for that prior is a row because its internal state and the conditional means are determined along histories, with arbitrary completions elsewhere. Finite minimax gives a row mixture valid against each pure opponent. Sampling its policy privately produces one price each round. Against a randomized adaptive opponent fix its independent tape first, obtaining a pure policy on these histories, and then average. This uses simultaneity at every step. It proves (43) for the game defined at the start.

For large $T$ choose the largest dyadic $M\le(T/L^2)^{1/(K+H)}$. This satisfies the earlier size conditions for all sufficiently large $T$ at fixed $K$. Now $M^{d+H}L^2\le T/M$ and taking the dyadic floor loses at most a factor two in $T/M$. Bounded smaller horizons are covered by $C_T\le2T$ after increasing the constant. This is \(C_K T^{1-1/(K+H)}(\log(2T))^{2/(K+H)}\). Since \(\nu>\alpha\), the factor \((\log(2T))^\beta/T^{\nu-\alpha}\) has finite supremum on \(T\ge1\) (exponential domination after taking a logarithm of \(T\)); this yields the asserted pure power with a possibly very large constant. $\square$

## C. Large-q diagnostic: what is and is not uniform

As the scalar Hurst parameter \(H\downarrow0\) (return to Part I notation),
\(\rho=1-\pi^2H^2/2+O(H^4)\) by Taylor. On the Gaussian boundary
\(q_G=1/(1-\rho)\sim2/(\pi^2H^2)\). A P2 point improvement must satisfy
\[
 \frac1{1+\rho}<p\le\frac1{1+\kappa^2}<\frac1{1+\rho^2},
 \qquad \rho<\kappa<\sqrt{\rho}.
\]
Thus the possible *absolute* improvement of \(p\) over the Gaussian point exponent
is \(O(H^2)\); the private zero-frequency fraction is
\(1-\rho/\kappa<1-\sqrt\rho=O(H^2)\). The nominal point moment
\(q_{\rm pt}=p/(2p-1)\) lies between \(1/(1-\rho^2)\) and \(q_G\).
This is degeneracy, not a proof that the sign of the improvement reverses. In the
energy-to-word step the exact inequality for the present bookkeeping is
\(\delta>2q\eta+(2q-1)\epsilon_{\rm bill}\). Fixed positive leakage therefore cannot
be sent to arbitrary \(q\) at fixed small \(\delta\). Our coarse positive low-band
minorant further uses \(dH>2,\ d\le36\), hence it alone stops working at \(H\le1/18\).
That is a limitation of the *certified inequalities*, not a lower bound on minimax
calibration and not an all-large-\(K\) impossibility result. For \(K=10\) it is not
a barrier: all inequalities were recalculated there with length 24 and bin exponent 14.

## D. Independent review findings and scope

* The binary $q=1+H/2$ and the equality-case Gaussian rectangular optimization are
  separate specializations. Neither a changed scalar title nor a larger $q$ establishes
  the alleged unrestricted multiclass premise. Part II supplies a proof for the actual
  witnesses instead. It does not refute the possibility of a different transfer argument
  on the other side of the boundary.
* There is a small but material distinction between the classes 3 and 5 for the original
  seventh-moment shortcut and between the nominal and the inner power for class 5.
  Fees, final density conversion, concentration, cutoff and exponent directions are
  checked with positive slack, not equality at a rounded decimal.
* The calculation is an existential minimax upper bound with constants depending on the
  fixed row. No finite-horizon advantage, practical efficient forecaster, global optimum
  of all profiles, improvement over every other method, or matching lower bound follows.
  The optional ternary row improves this Gaussian comparator only; it does **not** beat
  the supplied independent .7064 comparator.
