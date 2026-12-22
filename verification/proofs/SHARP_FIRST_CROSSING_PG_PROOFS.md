# Hard first crossings, changes of potential, and the word problem

## 1. What is optimized

Fix \(0<e<1/2\), put \(H=1/2-e\), \(\rho=\sin(\pi e)\), and
\(p_G=(1+\rho)^{-1}\). The increments \(X_k=S_{k+1}-S_k\) are centered
Gaussian with spectral density \(w(\theta)=|1-\exp(i\theta)|^{2e}\) relative
to \(d\theta/(2\pi)\). This normalization is used even for a finite array.
For an interior free site \(i\), write
\[
 U_j=S_i-S_{i-j},\qquad V_j=S_i-S_{i+j}.
\]
On either arm write \(D\) for its drop process and \(t_j\ge0\) for the
barrier at distance \(j\), with infinity permitted. At height \(y>0\)
the successful event on that arm is
\[
 E(y)=\bigcup_{k}\{D_k\ge y,\ D_j>y-t_j\ (1\le j<k)\}.                 \tag{1}
\]
Indeed, the earliest nonpositive height suffices. No condition is imposed
on its barrier. In particular early exits must be included. Write
\(f,h,j_0\) for the two marginal and joint probabilities at height \(y\).
Let \(A(t),B(t),J(t)\) be their integrals from \(t\) to infinity.

**Theorem 1.** The following statements hold.

1. For either \(e=2897/50000\) or \(e=1/10\), at every cut having at least
   ten increments on **each** side, the literal supremum of
   \(\log J/\log(AB)\), even restricted to \(0<AB<1\), is \(+\infty\).
2. Over arbitrary finite arrays, the infimum of
   \(\log j_0/\log(fh)\) at a positive height is \(p_G\). Its supremum
   over all sizes is 1.
3. The sharp uniform power, defined as the supremum of the \(p\) for
   which \(J\le C_{e,p}(AB)^p\) at every free site of every finite array
   with arbitrary barriers, is \(p_G\). More precisely,
   \[
     \lim_{a\downarrow0}\inf_{0<AB\le a}
        \frac{\log J}{\log(AB)}=p_G .                              \tag{2}
   \]
   The same explicit sequence realizes both lower envelopes, with
   \(A=B\). This statement does not require an estimate at the endpoint
   \(p=p_G\) with a uniform constant.

The quantifiers in (2) allow an arbitrary initial barrier array.
No assertion of reachability by an online threshold rule is made here.

### 1.1 Basic facts and the literal supremum

Let \(r_d=\mathbb E X_k X_{k+d}\) and \(s_m^2=\operatorname{Var}(S_{k+m}-S_k)\).
Then
\[
 r_d/r_{d-1}=(d-1-e)/(d+e)\quad(d\ge1),\qquad
 s_m^2=m r_0+2\sum_{d=1}^{m-1}(m-d)r_d.                            \tag{3}
\]
For the recurrence integrate the derivative of
\(\sin(\theta/2)^{1+2e}\cos((d-1/2)\theta)\) from 0 to \(2\pi\),
use product-to-sum, and cancel the common factor. Jensen's inequality
gives \(r_0\ge1\), since the mean of \(\log|1-\exp(i\theta)|\) is zero
(by the double angle identity for the integral of \(\log\sin\)).
All off-diagonal \(r_d\) are negative. The variances \(s_m^2\) are
strictly increasing. Indeed their differences \(r_0+2\sum_{d=1}^m r_d\)
strictly decrease and cannot become nonpositive, since eventually this
would give negative variances. The geometric sum in the spectral
integral is bounded by \(C\min(m,|\theta|^{-1})\), and is bounded below
by \(c m\) for \(|\theta|\le1/m\). Hence \(s_m\asymp_e m^H\).
The covariance of two drops on the same arm is
\((s_j^2+s_k^2-s_{|j-k|}^2)/2\), at least \(s_{\min(j,k)}^2/2\).
Between opposite arms it is positive by the sign of \(r_d\).
Every finite increment vector has full support by positivity of
the spectral density almost everywhere.

With empty barriers the incoming mass at zero on one arm is the
expected maximum of zero and all drops. If there are ten increments, it
is at least half the expected range of the partial drops, by reflection,
and hence at least half the expected absolute value of the ten-step drop.
The exact recurrence below gives (s_{10}^2>44/7>2\pi), so this lower
bound is (s_{10}/\sqrt{2\pi}>1). Both integrals are continuous
strictly decreasing to zero.
At the unique \(t_*\) where \(AB=1\), one has
\(0<J<\min(A,B)\le1\). Strictness follows from full support, since
either arm may succeed and the other fail on an open set. Approaching
\(t_*\) from the right or left proves the first claim.

The point events are coordinatewise increasing in the drops by (1).
For smooth bounded increasing approximations, interpolate the cross
covariance from zero to its true value by multiplication by \(z\in[0,1]\).
Differentiation of the Gaussian integral gives a sum of cross covariances
times expectations of products of the two partial derivatives, all
nonnegative. This identity follows by differentiating the Gaussian
density and integrating by parts twice. Smoothing by independent
Gaussian noise and taking a limit gives \(j_0\ge fh\). Thus the point
ratio is at most one. To approach one, keep a single left edge and let
the free right arm grow, taking \(y\to\infty\) and \(s_{\rm right}\ge y\).
Then \(f\to0\), \(h\) stays bounded below and \(j_0\le f\).
This proves the point supremum over sizes.

### 1.2 Universal lower bounds for the log ratios at small probabilities

We give the analytic estimates to make the sharpness statement
self-contained. If finite coefficient vectors \(a,b\) are supported on
opposite sides in increasing order, \(\overline{\hat a}\hat b\) has
strictly positive frequencies for \(\hat a=\sum a_k e^{ik\theta}\).
Its integral against \((1-e^{i\theta})^{2e}\) vanishes, by first using a
radius less than one and then bounded convergence. The quotient of this
last weight by \(w\) has modulus 1 and argument at most \(\pi e\) in
absolute value. Subtract the vanishing integral times \(\cos(\pi e)\)
and use \(|1-\cos(\pi e)z|\le\rho\) on this arc and Cauchy–Schwarz.
The cross covariance operator after whitening therefore has norm
at most \(\rho\).

For completeness let \(g,k\) be positive smooth functions bounded above
and bounded away from zero with bounded derivatives, and put
\(r=1+\rho\), \(u=(P_{1-t}g^r)^{1/r}, v=(P_{1-t}k^r)^{1/r}\) for
Gaussian convolution \(P_s\) of covariance \(sI\).
Evaluate \(uv\) on a joint Gaussian of covariance \(t\) times the
whitened block covariance. Differentiating its expectation gives the
expectation of a quantity bounded by
\[
 -\tfrac\rho2\{v|\nabla u|^2/u+u|\nabla v|^2/v\}
        +\rho|\nabla u||\nabla v|\le0.
\]
Indeed \(u^r,v^r\) solve the backward heat equation and the mixed term
comes from the cross covariance. Comparing the endpoints and approximating
the indicators in (1) gives \(j_0\le(fh)^{p_G}\). The boundaries lie in
finitely many Gaussian-null hyperplanes.

An increase \(b\in[0,1]\) in starting height can be offset on one arm by
shifting the nearest increment by \(b\) in the drop direction. The squared
Gaussian shift norm is bounded uniformly by \(C_e=\int w^{-1}d\theta/(2\pi)\)
by weighted Cauchy–Schwarz on a Fourier coefficient.
Hölder applied to the likelihood ratio with exponent \(1/\delta\)
therefore gives
\( f(y)\le \exp((1/\delta-1) C_e/2) f(y+b)^{1-\delta}\).
Integrating after raising to \(1/(1-\delta)\) gives
\( f(y)\le C_{e,\delta}A(t)^{1-\delta}\) for \(y\ge t\), and similarly
on the right. Split \((fh)^{p_G}=(fh)^{p_G-1/2}\sqrt{fh}\) and integrate,
using Cauchy–Schwarz on the square root. This proves every uniform power
\(1/2+(1-\delta)(p_G-1/2)\), giving the lower half of (2).

### 1.3 A positive family of contact weights

For \(m\ge2\), set
\[
 a_1=1,\qquad a_{k+1}=a_k(1-H/k)\quad(1\le k<m),\qquad
 \lambda_j=a_j-a_{j+1}\ (j<m),\qquad \lambda_m=a_m .
\]
The \(\lambda_j\) are positive and sum to one. Define
\[
 Z_L=\sum_{j\le m}\lambda_j U_j,\quad Z_R=\sum_{j\le m}\lambda_j V_j,
 \quad v_m=\mathbb E Z_L^2,\quad b_m=\mathbb E Z_L Z_R,\quad
 r_m^*=b_m/v_m,\quad d_j=\mathbb E[U_j(Z_L+Z_R)] .
\]
By reflection the same \(d_j\) work on the other arm. The following
asymptotics will be useful:
\[
 v_m=\pi^{-1}\log m+O_e(1),\qquad
 b_m=\rho\pi^{-1}\log m+O_e(1).                                    \tag{4}
\]
Here are details. With \(F_m(z)=\sum_{k=1}^m a_k z^{k-1}\), the spectral
integrands for \(v_m,b_m\) are \(w|F_m|^2\) and
\(-w\operatorname{Re}(z F_m^2)\), respectively, where \(z=e^{i\theta}\).
The extra factor \(z\) accounts for adjacent increments and the minus
sign for opposite drop directions. The recurrence gives
\(a_k\le C_H k^{-H}\), and \(F_\infty=(1-z)^{H-1}\) by the binomial
series and convergence off \(z=1\) by summation by parts. For
\(|\theta|<1/m\), \(|F_m|\le C m^{1-H}\) gives total integral \(O(1)\).
Elsewhere the tail is at most \(C m^{-H}/|\theta|\) by summation by parts.
Replacing \(F_m\) by \(F_\infty\) in either integral costs at most
\[
 C\int_{1/m}^{\pi} (m^{-H}\theta^{-1-H}
                      +m^{-2H}\theta^{-1-2H})\,d\theta=O(1).
\]
Now \(w|F_\infty|^2=|1-z|^{-1}\) and
\(-\operatorname{Re}(z F_\infty^2)/|F_\infty|^2=\cos(\pi H)+O(|\theta|)\)
near zero. Since \(\cos(\pi H)=\rho\), (4) follows.

### 1.4 Explicit first-crossing barriers and control of early exits

Use \(N=m^2\) increments on **each** arm, \(n=2N+1, i=N+1\).
Put
\[
 R=m^8,\qquad Y=3s_m\sqrt{v_m},\qquad t=RY,\qquad
 t_{i\pm j}=R(Y-d_j)\quad(1\le j\le m),\qquad
 t_{i\pm j}=+\infty\quad(m<j<N).                                  \tag{5}
\]
These are nonnegative since \(0<d_j\le2s_m\sqrt{v_m}\). There is a
long free interval after the contacts. It will make reaching zero cheap
after the required constraints have been met.

At height \(RY+z\), \(z\ge0\), a successful left arm either has some
\(U_j\ge RY+z\) with \(j\le m\), or satisfies all \(U_j>Rd_j+z\)
for \(1\le j\le m\). In the latter case
\[
 Z_L>R(v_m+b_m)+z .
\]
This uses the positive contact weights, not a premise that every
successful path stays positive throughout the constrained region.
The Gaussian tail bound gives
\[
 f(RY+z)\le m\exp(-(RY+z)^2/(2s_m^2))
       +\exp(-(R(v_m+b_m)+z)^2/(2v_m)).                            \tag{6}
\]
Since \(Y^2/s_m^2=9v_m\) and \(1+r_m^*\le2\), (6) at zero and its integral
yield, for either \(F=f(t)\) or \(F=A(t)\),
\[
 -\log F\ \ge\ R^2 v_m (1+r_m^*)^2/2-O_e(\log m).                 \tag{7}
\]
The integration introduces only polynomial factors, by dropping the
nonnegative cross term in each squared exponent.

For a matching joint lower estimate tilt the full law by the Gaussian
linear form
\[
 W=R\left[ Z_L+Z_R+\frac{2Y}{s_N^2}(U_N+V_N)\right],
 \qquad dQ/dP=\exp(W-\operatorname{Var}(W)/2).
\]
Under \(Q\) the covariance is unchanged, and each drop has mean equal to
its covariance with \(W\) under \(P\), by completing the square.
For \(j\le m\) these means are at least
\(Rd_j+RYs_1^2/s_N^2\) by §1.1. Both terminal means are at least
\(2RY\). The excesses over the required levels \(Rd_j+1\) and
\(RY+1\), in units of the corresponding standard deviations, grow at
least as a positive power of \(m\) by (4) and \(s_k\asymp k^H\).
A union bound gives probability tending to one under \(Q\) of joint
success simultaneously for every height in \([t,t+1]\), since the
contact inequalities and the two final drops suffice by (1).

Write \(D=\sqrt{\operatorname{Var}(W)}\). The triangle inequality gives
\[
 D\le R\big(\sqrt{2(v_m+b_m)}+4Y/s_N\big)
       =R\big(\sqrt{2(v_m+b_m)}+o(\sqrt{v_m})\big).
\]
Under \(Q\), \(W\sim N(D^2,D^2)\). Intersect the preceding success set
with \(W\le D^2+2D\), retaining probability at least \(1/2\) for large
\(m\). Returning to \(P\) shows that for either \(G=j_0(t)\) or \(G=J(t)\)
\[
 -\log G\le D^2/2+2D+\log 2
       \le R^2 v_m(1+r_m^*+o(1)).                                 \tag{8}
\]
Division of (8) by twice (7) gives the required limsup
\(1/(1+\rho)\). Section 1.2 gives the reverse liminf. This proves
Theorem 1, including the integrated cost. The free interval and the
separate estimate (6) avoid an unjustified identification of a
first-exit event with a single orthant.

## 2. What the scalar nonlinear transforms do and do not prove

For a fixed path, integrate over the vertical shift with Lebesgue measure.
Let \(D_+\) and \(D_-\) be the total masses of interior starts and ends
of positive runs, and let \(C\) be the mass of completed positive runs
that meet no barrier. Put
\[
 \Phi=D_++D_--C .
\]
Then \(\Phi\ge0\). At a cut separating all plus barriers from all minus
barriers, every bill and every surviving completed run uses a distinct
start or end resource. Hence
\[
 \text{plus bills}+\text{minus bills}\le\Phi.                       \tag{11}
\]
Inserting a hard threshold \(t\) changes \(\Phi\) by
\[
 D_t=(\min(T_L,T_R)-t)_+,
\]
where \(T_L,T_R\) are the two allowed first-crossing heights. Thus
\(A=\mathbb E(T_L-t)_+\), \(B=\mathbb E(T_R-t)_+\), and
\(J=\mathbb E D_t\). In particular the ordinary linear potential has
increment exactly \(J\), and Theorem 1 already proves that its sharp
small-tail exponent is \(p_G\).

For \(\gamma\ge1\) and \(\beta>0\), the natural candidates
\[
 P_\gamma=(\mathbb E\Phi^\gamma)^{1/\gamma},\qquad
 F_\beta=\beta^{-1}\log\mathbb E e^{\beta\Phi}
\]
do satisfy cut domination and erasure monotonicity. The available
argument does not prove their insertion inequality. The finite
importance-sampling audit in importance.json is therefore recorded as
a probe, not a theorem. At \(\varepsilon=2897/50000\), \(n=64\), the
symmetric contact profile gave ratios \(0.94011\) for \(\log J/\log(AB)\),
\(1.03996\) for the square-root norm increment divided by \(J\), and
\(0.92027\) for the \(L^2\)-norm increment divided by \(J\). At
\(\varepsilon=0.10\), the corresponding values were \(0.89815\),
\(1.02886\), and \(0.94220\). These are finite-sample diagnostics only.
A concave power \(0<\gamma<1\) or a negative-temperature log-MGF is at
most \(\mathbb E\Phi\) on a nonconstant nonnegative residual and therefore
fails cut domination in general.

The exact obstruction proved here is thus the sharpness of the linear
first-crossing exponent, together with the explicit counterexamples to
treating these scalar transforms as already verified nonlinear
supersolutions. No claim is made that every nonlinear functional of the
full bill measures is impossible.

## 3. Fixed batches of moves

For a word tree write \(u,v\) for the conditional probabilities of
nonempty suffixes strictly above and strictly below the reached letter.
The bonus at a continuing entry is \((uv)^q\). A terminal entry pays one
in the full word score. The following is a structural equivalence for
fixed batches with universal quantifiers.

Let \(\mu\) be a law of the minimum and maximum of a nonempty suffix.
Prepending a deterministic pivot \(i\) sends an interval \([a,b]\) to
\([\min(i,a),\max(i,b)]\), inducing \(T_i\mu\). For a state function
\(F\), the one-step supersolution test at a mixture of child laws
\(\mu=\sum p_j\mu_j\) is
\[
 F(T_i\mu)\ \ge\ \sum_j p_j F(\mu_j)
           +[\Pr_\mu(a>i)\Pr_\mu(b<i)]^q.                          \tag{13}
\]
The same argument applies to a function of the endpoint marginals.

**Proposition 4.** For every fixed \(k\ge1\), replacing (13) by its
telescoped \(k\)-step inequality for **all** depth-\(k\) decisions,
with arbitrary continuing laws at the bottom, gives exactly the same
class of functions. Indeed, prepend \(k-1\) deterministic additional
copies of \(i\) to the one decision in (13). Each added copy has zero
bonus by equality with its successor, the initial state is unchanged by
\(T_i^k=T_i\), and the bottom laws and original bonus are unchanged.
The converse is summation and conditional expectation. This also applies
if the tested laws must be realizable, since the padded tree is then
realizable. The same padding defeats a purely fixed-window aggregation
of the original single-insertion accounting with null insertions on
equal moves and arbitrary initial barriers. Use the unblocked center
used in Section 1.1 and put the nontrivial decision last.

The proposition does not compare different state functions. It leaves
open a new one-step function, a method using a restricted normalized
class without the padding operation, or a stopping-time batch whose end
depends on the history. A finite optimum alone cannot be used as a
submultiplicative upper bound. For example \(M_q(2)=1\), whereas the
tree with initial letter 2 and equally likely terminal letters 1 and 3
gives \(M_q(4)\ge1+4^{-q}\).

## 4. Scope of the obstruction result

The first-crossing construction in Section 1 is an analytic obstruction
to improving the Gaussian event exponent on the class of arbitrary
hard first-crossing barriers. Section 2 records the audit of the specific
fixed-\(\gamma\) scalar \(L^\gamma\) and fixed-temperature log-MGF
transforms of the valid scalar residual \(\Phi\). Section 3 rules out a
fixed-size regrouping that leaves the state function unchanged.

These facts do not prove a universal nonlinear Burkholder–Bellman
obstruction for arbitrary functions of the full bill measures or of
the complete survival-martingale vector. No strict new binary upper
bound is claimed here. The remaining universal nonlinear-potential
opening is therefore open.
