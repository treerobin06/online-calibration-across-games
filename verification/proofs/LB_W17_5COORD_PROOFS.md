# A strict calibration lower bound from conditional Gaussian memory

## 1. Statement and organization

Let $[n]$ have its usual order. A finite probability tree emits a word.
At each reached arrival $v$ its symbol and the history through entry are
known. Entry signals may refine the past. Random decisions about the future
need not be disclosed at entry. Repetitions, empty continuations and empty
words are allowed. Write $\rho_v$ for reach probability and $p_v^+,p_v^-$
for the conditional chances that **every** later letter is, respectively,
strictly larger or strictly smaller. Both events hold for an empty suffix.
Ignore vertices of reach zero. For $0\le s\le1$ define
$$
q=1+s/2,\qquad Z_s=\sum_v \rho_v(p_v^+p_v^-)^q,\qquad
D_s(n)=\sup Z_s,\qquad g(s)=\frac{1+s}{2+s}=1-\frac1{2q}.
$$
Let $s_*$ be the smallest $s$ passing $D_s(n)\le n^s$ for all $n\ge2$,
and $g_*=g(s_*)$. This minimum exists. The expected number of strict
suffix minima is $\sum_v\rho_v p_v^+\le n$, so $s=1$ passes. Each
finite constraint is closed and passes at every larger exponent once
it passes. A violation by one finite tree therefore implies $s_*>s$.

**Theorem.** Use the exact parameters of `certificate.json`, displayed
in Section 6. Then $D_s(n)/n^s\to\infty$ and
$$
g_*>\frac{24216785303321}{41731742120121}>\frac{1608}{2771}.
$$
For some $\eta>0$ and all sufficiently large integer horizons $T$ the
four binary costs defined in Section 7 satisfy
$$
\Omega(T^{g(s)+\eta})\ \le\ F_T\ \le\ B_T=O_T\ \le\ V_T .
$$
Section 8 independently bounds the reach of the conditional order-moment
test. It places no upper bound on $g_*$.

A simple example fixes the information convention. Emit 2, then emit 1
or 3 by an independent fair coin. At 2 the product is $1/4$, and the
terminal product is one. Revealing the coin at the first entry changes
the first product to zero. The walk below also uses a coin **after**
entry. All selections in the final game reduction use only entry data.

The stationary peak walk, the block coupling and the separated-block
argument are adapted from the supplied `snapshot_1608_2771/PROOFS.md`
and `main_frozen.tex`. We give the arguments in full. The new ingredients
are a quadratic conditional change of Gaussian law with a matrix norm
bound, a translated Hermite trial and a separate comparison for the
conditional order moment. We use elementary integration and probability,
finite-dimensional linear algebra, Brownian motion with continuous paths
and independent normal increments, and the finite matrix minimax theorem.

## 2. How an order moment gives a finite violation

For independent simple symmetric walks $U,V$ from zero put
$$
S_N(q)=\mathbb E_U\Pr_V(V_i\le U_i\ \text{for }1\le i\le N\mid U)^q .
$$
We first show, for $m\ge2$, that
$$
 D_s(2m-1)\ \ge\ c_q\,\frac{m^{3/2}}{1+\log m}\,S_{2m-1}(q)^2. \tag{1}
$$
All walk constants in this section are absolute unless subscripted.

### 2.1. Stationary exterior signs

Use heights on $\mathbb Z$ with slopes $a_j=h_{j+1}-h_j\in\{-1,1\}$.
At the initial position zero fix $a_{-1}=1,a_0=-1$. All exterior
slopes are independent fair signs. From the current peak $P_t$ lower
its height by two, toss a fresh fair coin, and slide uphill on that
side to the next peak $P_{t+1}$. Begin at $P_0=0$.

The slopes viewed from the current peak have the initial distribution
at every deterministic time. For a right move of length $j$ the
exterior signs on the right started with $j-1$ pluses followed by a
minus, of probability $2^{-j}$. The new central slopes are fixed. In
the original orientation the new exterior signs read from near to far
on the left start with $j-1$ pluses followed by one minus, then fresh
fair signs. Mixing over $j$ produces independent fair signs, independently
of the unused right tail. Reflecting positions and negating slopes
handles the other direction. This proves stationarity by induction,
almost sure existence at every finite time, and
$\Pr(|P_{t+1}-P_t|=j)=2^{-j}$.

### 2.2. Excursions and skipped sites

In current local coordinates let $E_r^+$ mean that some subsequent
position is at least $r$ before any subsequent position is nonpositive.
Let $E_r^-$ be the reflected event, and $p_r^\pm$ their conditional
probabilities given the profile and past. For every integer $r\ge1$,
$$
 p_r^+=\frac12\Pr_\zeta\left\{
   \sum_{j=1}^i\zeta_j\le\sum_{j=1}^i a_j\quad(1\le i<r)\right\} , \tag{2}
$$
where the $\zeta_j$ are independent fair signs. The left formula uses
outward slopes $-a_{-1-j}$.

To prove this, require a right first move. Stop slides at the endpoints
of $[0,r]$, force a move back after lowering at $r$, and end on return
to zero. Before the first endpoint encounter this has exactly the
original decisions, with overshoots recorded at the endpoint. If $N_j$
counts departures up to a given time, including the initial one at zero,
edge $j$ has slope $a_j+2N_j-2N_{j+1}$. Thus $N_1\le1$ and
$N_{j+1}\le N_j+1$. The total possible number of departures is bounded
and every nonterminal move is defined. At return edge zero has slope
$-1$, so $N_1=1$.

A right crossing of edge $j$ leaves its slope $+1$. At the first crossing
back the slope is $-1$. In between, only a departure at $j+1$ can
change it, and exactly one is necessary, including a departure making
the crossing back. Hence a skipped site visited only in transit cannot
be omitted from the counts if the walk ever crosses into it from the
left. A zero count forces all farther counts to be zero.

At the last departure from an interior $j$ with $N_j>0$, a left choice
leaves the final right edge slope $+1$. A later crossing of edge $j-1$
from the left would force another departure at $j$ by the preceding
crossing argument. A right choice leaves final slope $-1$ after the
necessary return crossing, which must land strictly left of $j$. Again
there is no later reentry. Thus the final slope $\zeta_j$ up to extinction
is the sign specified by the last coin at $j$, and
$N_{j+1}=N_j+(a_j-\zeta_j)/2$.
To justify freshness, give each interior site its own independent stack
of coins. Beginning at $N_1=1$, the index $N_j$ is determined entirely
by the fixed profile and the stacks at strictly smaller positive sites.
Consequently the indicated coin at $j$ is fair and independent of all
previously selected ones. Extend by independent signs after extinction.
Reaching $r$ means $N_r>0$, equivalent to the stated partial sums, since
their differences are even. This also includes $r=1$.

Independence of the exterior halves at each fixed time now gives
$$
 \mathbb E(p_r^+p_r^-)^q=4^{-q} S_{r-1}(q)^2. \tag{3}
$$
Also $\Pr(E_r^\pm)\le r^{-1/2}$. Indeed the difference of the walks in
(2) divided by two has step probabilities $1/4,1/2,1/4$ at $-1,0,1$.
Reflecting after the first hit of $-1$ subtracts from the nonnegative
endpoint probability the chance of ending at most $-2$. By symmetry
this leaves the masses at 0 and 1, each at most
$4^{-l}\binom{2l}{l}\le(l+1)^{-1/2}$ at $l=r-1$. Pairing two fair signs
gives this binomial law and the bound follows by induction from the
ratio $(2l+1)/(2l+2)$. Multiply by the first coin probability.

### 2.3. Segment cost

On times $0,\ldots,H_0-1$ start a segment at zero and each new segment
at the first time $v$ with $|P_v-P_u|\ge m$ after its predecessor's
start $u$. The old segment excludes $v$. Let $L_0$ count segments.
Record $P_t-P_u+m$ in the current segment. Conditional on a start time
and a window of slopes of radius $4m$ there, this is a finite law on
$[2m-1]$. The window suffices to decide slides truncated on exit and
to compute (2) for radius $2m$ throughout the segment. Future coins
are fresh by partitioning over each possible start time and its past.
One may therefore generate each such law independently from the fixed
window. The infinite profile only mixes these laws.

At any entry $E_{2m}^+$ guarantees a strictly larger suffix within
the segment because reaching displacement $2m$ already forces exit.
An earlier cutoff only shortens that suffix. The left event has the
corresponding implication. These probabilities are valid conditional
on entry since (2) uses only the current window. Adding over segment
starts on one side and deterministic times on the other gives
$$
 D_s(2m-1)\,\mathbb E L_0\ge H_0\,4^{-q} S_{2m-1}(q)^2 . \tag{4}
$$
For a completed right exit consider the $k=\lfloor m/2\rfloor$ cuts
after $P_u+j$, $0\le j<k$. For each take its last crossing from at
or below to strictly above, say at step $t$ ending by $v$. All positions
from $t+1$ through $v$ exceed $P_t$, and $P_v-P_t\ge k$. This step
can serve at most $J_t=|P_{t+1}-P_t|$ cuts. Reflect on a left exit.
Steps used by different segments are disjoint, so
$$
 k(L_0-1)\le\sum_{t=0}^{H_0-1} J_t
       (\mathbf1_{E_k^+(t)}+\mathbf1_{E_k^-(t)}).
$$
Splitting at $a=\lceil\log_2 m\rceil$ bounds each expected summand by
$2a/\sqrt{k}+2(a+2)2^{-a}$ without assuming independence. Consequently
$\mathbb E L_0\le1+C H_0(1+\log m)m^{-3/2}$. Let $H_0$ grow through
finite integers in (4) to obtain (1).

## 3. Conditional Gaussian memory

### 3.1. Brownian coordinates and rates

Take independent stationary Ornstein–Uhlenbeck processes $X,Y$ of
unit variance. Concretely $X_t=e^{-t/2}(X_0+B_{e^t-1})$ for an
independent standard normal $X_0$ and standard Brownian motion $B$.
Use independent copies for $Y$. Set
$R=X-Y,\ W=X+Y,\ x=(R+W)/2=X$. The full stationary law has independent
$R,W$ of variance two. For $0<\varepsilon<K$ write $\mathcal A_T$ for
$$
 \varepsilon<R_t<K,\qquad |W_t|<K\qquad (0\le t\le T).
$$
In particular $|X_t|,|Y_t|<K$ on this event.

Fix a positive finite dimension $\ell$, real polynomial profiles
$C=(C_i)_{i=1}^\ell$, a real polynomial $h$, and
$D=\operatorname{diag}(\delta_i)$ with $0<\delta_i<1$. Put $t=C'$ and
$S=I-2D$. The argument $x$ of fields will often be suppressed. In
formulas with a time index, $t(x)$ always denotes the derivative field.
Choose real matrix polynomials $L$ of size $\ell\times\ell$ and $G$
of size $\ell\times(\ell+1)$ with equal row Gram matrices. Define
$$
\begin{aligned}
 A&=2LL^\top=2GG^\top,\qquad Y_0=[SL,\ t],\\
 B&=tt^\top-DA-AD+2DAD=Y_0Y_0^\top-LL^\top,\\
 \gamma&=\operatorname{tr}(G Y_0^\top)-\operatorname{tr}(LL^\top).
\end{aligned} \tag{5}
$$
Here $Y_0$ in a matrix expression denotes the displayed factor, separate
from the starting scalar of the comparison path. Both $A$ and
$A+2B=2Y_0Y_0^\top$ are positive semidefinite. No sign restriction on
$B$ is needed. The matched factors imply
$\operatorname{tr}(B)/2-\gamma=\|Y_0-G\|_F^2/2$.

A second option, used for the linear control trials, is
$$
 A_{ij}=\frac{t_i t_j}{\delta_i+\delta_j-2\delta_i\delta_j},
 \qquad B=0,\qquad\gamma=0. \tag{6}
$$
This is the Gram matrix on $L^2([0,\infty),du)$ of the functions
$t_i(1-\delta_i)^{-1}\exp(-u\delta_i/(1-\delta_i))$, by integrating
two exponentials. Singular rates cause no problem. Formula (6) cancels
the quadratic term in (5) entrywise. The norm cost is zero in this case,
and no factors are required.

### 3.2. The process and time reversal

Given a continuous observed path $X$, let $P(b,a)$ solve
$\partial_bP(b,a)=-A(X_b)P(b,a)$ with $P(a,a)=I$. Its successive
integrals converge uniformly on compact intervals, by the majorant
$(M|b-a|)^j/j!$ when $\|A\|\le M$. The integral equation gives
uniqueness by the same bound applied to differences. It gives
measurability in $X$ and the composition law as well. Differentiating
$\|P(b,a)v\|^2$ shows contraction. Given the path, use a centered
Gaussian memory $Z$, independent of $Y$, starting from $N(0,I)$ with
transitions
$$
 Z_b\mid Z_a=z\ \sim\ N(P(b,a)z,\ I-P(b,a)P(b,a)^\top). \tag{7}
$$
The covariance is positive semidefinite. These transitions compose
and preserve $N(0,I)$.

For existence, sample consistent Gaussian vectors on a countable dense
set containing the dyadic times. Singular Gaussian conditionals can
use orthogonal projection onto the range of the conditioning covariance,
or its inverse regularized by $\lambda I$ and then limited on that
range as $\lambda\downarrow0$. This construction is measurable. On
a compact time interval for fixed $X$, $P(b,a)=I+O(|b-a|)$. Formula
(7) therefore gives fourth moments of increments bounded by
$C|b-a|^2$. This holds also from bounded deterministic initial $z$
using the uniform fourth moments of (7). On level $j$ of a dyadic
subdivision of a time interval of length $u$, the probability of some
neighboring increment exceeding $\lambda 2^{-j/8}$ is at most
$C_\lambda u^2 2^{-j/2}$. Summability gives uniform convergence of
piecewise linear interpolants almost surely. The continuous extension
has (7) by continuity of the Gaussian parameters. Summing these failure
bounds also gives probability $O(u^2)$ to move a fixed distance from
the initial point on a short interval, uniformly for bounded starting
points and bounded rates, by choosing $\lambda$ so that
$\lambda\sum_j2^{-j/8}$ is smaller than that distance.

The joint processes $(X,Z)$ and $(R,W,Z)$ are Markov. Up to each time
the conditional law of the past memory uses only the past base path.
Thus future base increments still have their original conditional law,
and the future memory then evolves by (7). At stationarity the joint
law is reversible. The base covariance depends only on the absolute
time difference. On the time-reversed base path the propagator from
$T-b$ to $T-a$ is $P(b,a)^\top$. Indeed reversing time reverses the
order of the symmetric factors in each Peano–Baker integral, exactly
the operation of transposition. Given $X$, the forward cross-covariance
$\mathbb E[Z_bZ_a^\top\mid X]=P(b,a)$ then has the correct reversed
law. This argument permits noncommuting rates at different times.

### 3.3. Local expansions and mean control

The memory generator at height $x$ is
$\mathcal L_z^x=A:\nabla_z^2-(Az)^\top\nabla_z$, with the colon denoting
entrywise contraction. The two base generators needed below are
$$
 \mathcal L_x=\tfrac12(\partial_{xx}-x\partial_x),\qquad
 \mathcal L_{R,W}=\partial_{RR}+\partial_{WW}
                 -\tfrac12(R\partial_R+W\partial_W).
$$
In each set of coordinates the joint generator is the sum.

Here and below short-time expansions for smooth compactly supported
functions are uniform for starts in a specified compact set. In time
$u$ the base displacements have mean $-u/2$ times the initial point
and covariance $u$ times the marginal covariance, up to $O(u^2)$.
The chance of a fixed excursion before $u$ is exponentially small in
$1/u$ by the Brownian representation and
$\Pr(\sup_{s\le v}|B_s|\ge a)\le4\Pr(B_v\ge a)$. Reflection at a first
hit gives this inequality, justified by the stopping-time approximation
in Section 5. On a larger compact base neighborhood,
$P(u,0)=I-\int_0^u A(X_s)\,ds+O(u^2)$ and the averaged integral equals
$uA(x)+o(u)$ in mean by uniform continuity and the excursion bound.
Thus the memory displacement has first moment $-uA(x)z+o(u)$ and second
moment $2uA(x)+o(u)$. Its mixed second moments with the base are $o(u)$
because its conditional drift is $O(u)$. Third absolute moments on this
neighborhood are $O(u^{3/2})$. On exceptional base paths contraction
and (7) bound all fixed conditional moments uniformly, so their effect
on the expansion is $o(u)$. Taylor's formula proves the claim. The
preceding dyadic estimate also gives $o(u)$ probability of joint exit
from a box a fixed distance away. For memory alone along a deterministic
continuous base path, the same expansion holds uniformly in time on
a fixed compact interval, by uniform continuity of the rates there.

Now put
$$
\begin{aligned}
 U&=(xh-h'-h^2)/2-C^\top AC-\operatorname{tr}(AD),\\
 F&=(x/2-h)t-t'/2+SAC,\\
 V_1&=U+F^\top z-z^\top Bz/2,\\
 \Phi(x,z)&=\exp\left\{\int_0^x h(a)\,da+C^\top z+z^\top Dz/2\right\}.
\end{aligned} \tag{8}
$$
Then $(\mathcal L_x+\mathcal L_z^x+V_1)\Phi=0$. To see every sign,
divide the differential terms by $\Phi$. They give
$$
 \tfrac12[h'+(t')^\top z-x(h+t^\top z)+(h+t^\top z)^2]
 +\operatorname{tr}(AD)+(C+Dz)^\top A(C+Dz)-(Az)^\top(C+Dz).
$$
The constant, linear and quadratic parts are $-U,-F^\top z,z^\top Bz/2$.

Consequently the nonnegative functional
$$
 \Lambda(X)=\mathbf1_{\{\sup_{[0,T]}|X|<K\}}
       \mathbb E_{Z\mid X}\exp\!\int_0^T V_1(X_a,Z_a)\,da
 \quad\text{satisfies}\quad \mathbb E_X\Lambda(X)\le b_K<\infty \tag{9}
$$
with $b_K$ independent of $T$. Set it to zero outside the indicated
event. For the proof fix the closed box $|x|\le K,\|z\|_\infty\le M$.
A smooth nonnegative compact cutoff agreeing with $\Phi$ on a neighborhood
majorizes $\mathbf1_{\rm box}\Phi$. The local expansion and (8) imply
$$
 e^{u V_1(x,z)}\mathbb E_{x,z}[\mathbf1_{\rm box}(X_u,Z_u)
 \Phi(X_u,Z_u)]\le(1+o(u))\Phi(x,z)
$$
inside the box, using its positive minimum there. Iterate with $u=T/n$
from the stationary law restricted to the box. The final $\Phi$ is
bounded below uniformly in $M$ by a positive number depending on $K$,
by minimizing at $-D^{-1}C(x)$. The integral of the initial $\Phi$
on $|x|\le K$ is uniformly finite since every $\delta_i<1$.
With $K,M,T$ fixed, $(1+o(T/n))^n\to1$. Every path staying in the
box survives all mesh tests and its left sums converge. Fatou's lemma
bounds the expectation on those paths. Increasing $M$ and using path
continuity and monotone convergence proves (9). No global exponential
moment is assumed.

### 3.4. A conditional estimate for the quadratic term

Fix any observed continuous path on $[0,T]$. Let
$Q=\int_0^T Z_a^\top B(X_a)Z_a\,da/2$. We claim
$$
 \mathbb E_{Z\mid X}\exp\{\textstyle\int_0^T\gamma(X_a)\,da-Q\}
 \le 1. \tag{10}
$$
For (6) this is equality. For (5), read coefficients at $X_{T-b}$
and solve the following ordinary differential equations in $b$,
$$
 \dot M=A+2B-MAM,\quad M(0)=I,\qquad
 \dot c=\tfrac12\operatorname{tr}(A(I-M))+\gamma,\quad c(0)=0.
$$
Their right sides are continuous in time and locally Lipschitz in
the unknowns. Symmetry is preserved. While $M$ is positive definite,
$\dot M\preceq A+2B$ and
$\frac{d}{db} M^{-1}=A-M^{-1}(A+2B)M^{-1}\preceq A$.
Both right sides are bounded above on the compact interval. Integrating
controls the largest eigenvalues of $M$ and $M^{-1}$, so neither
blowup nor loss of positive definiteness occurs. This extends the
solution through $T$ including singular $A$.

Put $u_b(z)=\exp(c(b)+z^\top(I-M(b))z/4)$. Differentiation gives
$\partial_b u_b=\mathcal L_z^{X_{T-b}}u_b+
(\gamma-z^\top Bz/2)u_b$ and $u_0=1$. Indeed the quadratic coefficient
of $\mathcal L_z u_b/u_b$ is $(MAM-A)/4$. Against the standard normal
law $\nu$ the squared norm is $\exp(2c)/\sqrt{\det M}$. Its logarithmic
derivative is
$$
\begin{aligned}
 &\operatorname{tr}A+2\gamma
 -\tfrac12\operatorname{tr}\{AM+M^{-1}(A+2B)\}\\
 &\hspace{1cm}=-\|M^{1/2}G-M^{-1/2}Y_0\|_F^2\le0 .
\end{aligned}
$$
This uses both Gram identities and needs no common eigenbasis.
Consequently $\int u_T\,d\nu\le\|u_T\|_2\le1$.

To connect this estimate to paths, at forward time $a$ use the terminal
function $u_{T-a-\Delta}$ at time $a+\Delta$. Restrict the memory to
a fixed box on the mesh. Multiply the terminal function by a nonnegative
smooth cutoff equal to one in a neighborhood of the box. The uniform
time-dependent version of the expansion in Section 3.3 gives
$$
 e^{\Delta(\gamma-z^\top Bz/2)}
 \mathbb E_{a,z}[\mathbf1_{\rm box}(Z_{a+\Delta})
                    u_{T-a-\Delta}(Z_{a+\Delta})]
 \le (1+o(\Delta))u_{T-a}(z)
$$
with fields at $X_a$. The time derivative is continuous on the compact
set and the functions there have a common positive lower bound. Iterate
to the terminal function 1, integrate the initial law, use Fatou on
continuous paths in the box, then increase the box. This proves (10)
even if the quadratic potential is indefinite.

### 3.5. Interpolating a Gaussian change of law

Write $J=\int_0^T F(X_a)^\top Z_a\,da$ and
$M_\tau=\mathbb E_{Z\mid X}e^{-Q+\tau J}$. Equation (10) gives
$0<M_0\le e^{-\int\gamma}$. Under the probability law with density
$e^{-Q}/M_0$, $J$ is still a centered, possibly degenerate Gaussian.
Here is a direct proof which also covers singular processes. Take two
independent copies. Orthogonal mixing of the two original Gaussian
paths preserves their joint law by their covariances. It preserves
the sum of their two quadratic forms pathwise and hence the reweighted
product law. The characteristic function $\chi$ of $J$ is real and
even and satisfies $\chi(a)\chi(b)=\chi(\sqrt{a^2+b^2})$. Iterating
$\chi(a)=\chi(a/\sqrt2)^2$ from continuity at zero gives strict
positivity. Thus $\log\chi(\sqrt v)$ is continuous additive on $v\ge0$
and nonpositive. It equals $-c v$ for some $c\ge0$, proving the claim.

For $q>1$ let $\theta=1-1/q$ and $0<\sigma\le\sqrt{\theta}$.
The Gaussian formula gives $M_\sigma\le M_0^{1-\theta} M_1^\theta$,
with equality at $\sigma^2=\theta$. Define the numerator potential
$$
 V=\theta U+\sigma F^\top z-z^\top Bz/2+(1-\theta)\gamma . \tag{11}
$$
Conditionally on $X,Y$ on $\mathcal A_T$ we have
$\mathbb E_{Z\mid X}\exp(\int V)\le\Lambda(X)^\theta$.
The term involving $\gamma$ cancels the bound on $M_0^{1-\theta}$.
It matters that this law of $Z$ uses only $X$. Hölder's inequality
with conjugates $q,1/\theta$ and (9) now yields
$$
 \mathbb E[\mathbf1_{\mathcal A_T} e^{\int_0^T V}]
 \le \mathbb E[\Pr(\mathcal A_T\mid X)\Lambda(X)^\theta]
 \le b_K^\theta\{\mathbb E_X\Pr(\mathcal A_T\mid X)^q\}^{1/q}.
 \tag{12}
$$

## 4. Reversible killing and a translated trial

Let $\mu$ be the product of $R\sim|N(0,2)|$, $W\sim N(0,2)$ and
$z\sim N(0,I_\ell)$. Use the quotient
$$
 \mathcal R(f)=
 \frac{\int [ f_R^2+f_W^2+(\nabla_z f)^\top A\nabla_z f-Vf^2]\,d\mu}
      {\int f^2\,d\mu}. \tag{13}
$$
We prove that for the trial below and **every** $\beta>q\mathcal R(f)$,
some fixed $\varepsilon,K,b>0$ give
$$
 \mathbb E_X\Pr(\mathcal A_T\mid X)^q\ge b e^{-\beta T}
 \qquad (T>0). \tag{14}
$$

Take $\Omega=(\varepsilon,K)\times(-K,K)\times(-K,K)^\ell$. From
$p=(R,W,z)$ define $K_a u(p)$ as the expectation of $u$ at time $a$
times $e^{\int_0^a V}$, restricted to paths staying in $\Omega$ for
the entire closed time interval. This is a semigroup by the Markov
property. Stationary reversal preserves both the path restriction and
the weight. As $\mu$ on $\Omega$ is twice the unrestricted stationary
law there, $K_a$ is symmetric for the restricted measure. The potential
is bounded on the closed box, so bounded functions have finite killed
expectations. For smooth nonzero $u$ compactly supported inside,
$$
 \langle u,K_a u\rangle/\|u\|_2^2=1-a\mathcal R(u)+o(a).
$$
On the support exit probability is $o(a)$ by Section 3.3. Before exit
the weight contributes $Vu$ at first order by boundedness, uniform
continuity and convergence in probability of the short path to its
start. Integration by parts against $\mu$ gives the three derivative
terms in (13), since $A$ is independent of $z$.

For this normalized scalar product $b(a)$, symmetry, composition and
Cauchy–Schwarz give $b(a)\ge b(a/2)^2$. Iterate and use the expansion
at zero to get $b(a)\ge e^{-a\mathcal R(u)}$. No positivity of $u$ is
needed. The left side of (12) dominates
$\langle u,K_Tu\rangle/(2\|u\|_\infty^2)$ by restricting to $\Omega$
and bounding the product of endpoint values above. This proves (14)
for any compact trial with $q\mathcal R(u)<\beta$.

For a nonzero polynomial $P(R,W,v)$ **divisible by $R$**, use
$$
 v=z-2\sigma C(x),\qquad
 f(R,W,z)=e^{\sigma C(x)^\top z-\sigma^2 C(x)^\top C(x)}P(R,W,v).
 \tag{15}
$$
Squaring the exponential and multiplying by the standard Gaussian
density changes it exactly to the standard density in $v$. Derivatives
of $f$ divided by its exponential are polynomials in $(R,W,v)$.
Consequently the squared norm, the absolute potential integral and
all derivative terms are finite even for unbounded polynomial profiles.
Cut off all tails smoothly, with value one through half the box scale,
support inside the box in the tail directions, and derivatives $O(1/K)$.
All errors there tend to zero by this integrability, also for
$\|A\|f^2$. Cut off the wall with a function zero at $R\le2\varepsilon$,
one by $3\varepsilon$, of derivative $O(1/\varepsilon)$. The squared
error caused by that derivative is bounded by
$C\varepsilon^{-2}\int_0^{3\varepsilon}R^2\,dR=O(\varepsilon)$,
since after translation $P/R$ is polynomial with uniformly bounded
Gaussian second moment in the remaining coordinates for $0\le R\le1$.
Other errors vanish by dominated convergence and Cauchy–Schwarz.
Thus the compact quotients approach (13). Choose a single box and
trial before varying $T$. This proves (14).

## 5. From the compact test back to walks

Fix $0<q\mathcal R(f)<\beta<\alpha$. We show
$S_N(q)\ge c_\alpha N^{-\alpha}$ for every $N\ge1$ with the trial
and $q$ fixed. The construction first fixes one finite scale, then
takes a mesh limit at that scale. This order is needed for the
conditional moment.

### 5.1. A Brownian block with reset

Use (14) and increase $K$ above one if necessary. For an integer $b_0>2$
take $T=\log(b_0/2)$. Start independent Brownian paths $X^*,Y^*$ at
$K,-K$. Let $\mathcal G$ require strict order $X^*>Y^*$ throughout
$[0,b_0-1]$ and endpoints $X^*(b_0-1)>K\sqrt{b_0}$,
$Y^*(b_0-1)<-K\sqrt{b_0}$. Then
$$
 \mathbb E_{X^*}\Pr(\mathcal G\mid X^*)^q\ge c b_0^{-\beta},
 \qquad c>0\ \text{independent of }b_0. \tag{16}
$$
For the first $b_0/2-1$ units of Brownian time use the same increments
as in Section 3.1. On $\mathcal A_T$ moving the initial normals to
$K,-K$ increases the gap. At the end of this part in units of
$\sqrt{b_0/2}$ the gap exceeds $\varepsilon$, the upper value exceeds
$-K$, and the lower value is below $K$. For the remaining interval of
length $b_0/2$, scale time to one and space by $\sqrt{b_0/2}$.
Require the upper increments to stay above $-\varepsilon/4$ and end
above $(1+\sqrt2)K$, and impose the reflected requirement on the
lower increments. These two events have common probability $p>0$,
independent of $b_0$. Indeed reflection gives
$\Pr(\min_{[0,1]}B>-a,B_1>b)=\Pr(B_1>b)-\Pr(B_1>b+2a)>0$ for
$a,b>0$. These restrictions imply $\mathcal G$.

For each upper initial normal and upper path of increments, the
conditional chance of $\mathcal G$ is at least the indicator of the
last upper event times $p\Pr(\mathcal A_T\mid X)$. Integrate the unused
lower initial normal together with the lower Brownian increments to
see this implication. The chance on the left ignores the upper normal
as well. Raise to $q$ before averaging over the upper randomness.
Independence of the final upper increments gives (16) with
$c=p^{q+1} b 2^\beta$, where $b$ is from (14).

### 5.2. Independent first-displacement couplings and two applications of Fatou

Fix $b_0$ so large that $c b_0^{-\beta}>b_0^{-\alpha}$.
Replace each path of increments in $\mathcal G$ by the piecewise linear
simple walk with step size $1/\sqrt m$ on the time mesh $1/m$, using
the same nominal starts. Call its conditional moment $P_m$.

On each Brownian path independently mark successive first displacements
of magnitude $1/\sqrt m$. Their signs are independent fair coins and
the successive durations are independent copies of $\tau/m$, where
$\tau$ is the first exit time from $(-1,1)$ by a standard Brownian
motion. For completeness, fresh Brownian increments after an almost
surely finite stopping time follow by rounding that time up to the
dyadic mesh. At each rounded time sum over its possible values and
apply independent increments to any bounded variable measurable up to
the stopping time. Bounded continuous functions of finitely many future
increments then pass to the limit by continuity and dominated convergence.
These determine the continuous path law. Reflection at a hit used above
follows from symmetry of these increments, and scaling follows from
Gaussian covariances.

An absolute increment exceeding two in any unit interval forces exit
if exit has not already occurred, so $\tau$ has a geometric tail at
integer times. Also $\mathbb E\tau=1$. The process $B_a^2-a$ has zero
conditional mean increments. Stop at the upward mesh approximation to
$\tau\wedge l$ for integer $l$ and sum conditional increments. Let
the mesh vanish using the integrable squared maximum through $l+1$
from the reflection bound. Then $l\to\infty$ gives the identity since
$|B_{\tau\wedge l}|\le1$ and $|B_\tau|=1$.

For each $j\le (b_0-1)m$, the centered sum of $j$ durations has
fourth moment $O_{b_0}(m^{-2})$ by independence. A union bound over
these $j$ gives convergence of the maximum clock error to zero in
probability. Uniform continuity of the Brownian paths on $[0,b_0]$
now gives uniform convergence in probability of both interpolants on
$[0,b_0-1]$.

From a subsequence realizing the lower limit choose a further subsequence
with summable error probabilities, so both interpolants converge
uniformly almost surely. The event $\mathcal G$ is open in this topology
because a strictly positive continuous gap on a compact interval has
positive minimum. Its indicator is at most the lower limit of the
coupled indicators. For almost every upper Brownian path apply Fatou
over the independent lower construction. Raise the resulting conditional
probabilities to $q$, then apply Fatou over the upper construction.
Independence gives the correct conditional walk integrals, so
$$
 \liminf_{m\to\infty}P_m\ge
 \mathbb E_{X^*}\Pr(\mathcal G\mid X^*)^q>b_0^{-\alpha}.
$$
This avoids any continuity assumption on conditional hitting probabilities.

### 5.3. Multiplicative blocks and finite witnesses

Choose $m_0\ge K^2$ large enough that $P_m\ge b_0^{-\alpha}$ for
every $m\ge m_0$. Require all first $m_0$ upper signs to be positive
and all first $m_0$ lower signs negative. At $m_i=m_0 b_0^i$, test
the next $(b_0-1)m_i$ increments with nominal starts
$K\sqrt{m_i},-K\sqrt{m_i}$ and space scaled by $\sqrt{m_i}$.
By induction, after earlier successes the actual starts are at least
as favorable as those nominal starts. Success thus preserves order and
resets the endpoint inequalities. Given the upper walk the sufficient
events use disjoint lower increments. Their conditional chances multiply.
After taking the power, independent upper blocks give
$$
 S_{m_j}(q)\ge 2^{-(1+q)m_0}\prod_{i=0}^{j-1} P_{m_i}
             \ge 2^{-(1+q)m_0}b_0^{-j\alpha}.
$$
Monotonicity under extending the comparison, and a smaller constant
for the finite initial range, give the claimed power at every $N$.

It follows that a single trial satisfying
$$
              0<q\mathcal R(f)<7/4-q \tag{17}
$$
suffices. Choose $\beta,\alpha$ strictly between these bounds in order.
Then $3/2-2\alpha>2q-2=s$. By (1) the ratio to $(2m-1)^s$ diverges,
and embedding alphabets proves divergence for all $n$. For a fixed
sufficiently large $m$, inequality (4) already beats the target using
the segment estimate for some finite $H_0$. If every segment law
were at most $(2m-1)^s$, (4) with that number on the left would
contradict the estimate. Thus a single finite tree exists even if no
supremum is attained.

## 6. Exact rational witness and two calculations

### 6.1. File conventions and strict inequality

The file `certificate.json` supplies the following exact numbers.
$$
\begin{aligned}
 \ell&=5,\qquad \sigma=\frac{2588789}{6460011},\\
 q&=\frac{41731742120121}{35029913633600},\qquad
 s=\frac{6701828486521}{17514956816800},\\
 g(s)&=\frac{24216785303321}{41731742120121},\qquad
 g(s)-\frac{1608}{2771}=\frac{70746347923}{115638657414855291}.
\end{aligned}
$$
The fields `sigma`, `q`, `s` and `g` are reduced numerator-denominator
pairs. They satisfy $\sigma^2=\theta$ exactly. The fields `delta`, `H`
and `C` have common denominator `scale`. The stored scalar drift `h`
has denominator `h_scale` and is checked against $H=h+2C^\top C'$.
Polynomials are in ascending powers of $x$. The array entries of `L`
and `G` in `quadratic-pair-v2` have denominator `rate_scale` and are
used in (5). The control format `translated-gaussian-v1` uses (6).

A row $[k_1,\ldots,k_\ell,i,j,m]$ in `poly` contributes
$$
 \frac{m}{\text{poly_scale}}R^iW^j \prod_a\operatorname{He}_{k_a}(v_a)
$$
to $P$ in (15). Here $\exp(tz-t^2/2)=\sum_k\operatorname{He}_k(z)t^k/k!$.
The common scale cancels from (13). Every one of the 10491 nonzero rows
has $i\ge1$. The only exponential factor in this trial is the explicitly
specified Gaussian translation. All data defining it are rational.
Both calculations yield the strict enclosure
$$
 \frac{558682700258091911341857}{10^{24}}
 <q\mathcal R(f)<
 \frac{558682700258091911341858}{10^{24}}
 <\frac{19570606738679}{35029913633600}=\frac74-q. \tag{18}
$$
In particular the numerical minimizer, its stopping rule and its putative
eigenvalue play no logical role.

The factors can be rounded while preserving the Gram constraint. With
a skew matrix $K_0$, column $v_0$, square matrix $T_0$ of polynomials
and a constant orthogonal $O$, put $W_0=I+K_0+v_0v_0^\top$. Use
$L=T_0 W_0$ and $G=T_0[2I-W_0,2v_0]O$. Expanding the difference of
the two Gram matrices gives zero by $W_0+W_0^\top=2I+2v_0v_0^\top$.
Rational plane rotations with entries $(1-a^2)/(1+a^2),2a/(1+a^2)$
keep $O$ exactly orthogonal. The verifiers check the final Gram
identity directly, independent of this construction.

### 6.2. Weak form used by `verify_breakthrough.py`

Write $P_x=P_R+P_W$ at fixed $v$, $P_i=\partial_{v_i}P$ and
$\mathcal D_i P=v_iP-2P_i$. At fixed original $z$ the $x$ derivative
of $f$ divided by the exponential in (15) is $P_x+\sigma t^\top
\mathcal D P$. The corresponding $y=Y$ derivative is $-P_R+P_W$
and the $z$ gradient becomes $\nabla_v P+\sigma C P$.
Brackets now average the independent standard vector $v$. Define
$$
\begin{aligned}
 N&=\langle P^2\rangle,\quad K_P=\langle P_R^2+P_W^2\rangle,\quad
 M_P=\langle PP_x\rangle,\quad b=DC,\\
 Z_i&=\langle P P_i\rangle,\quad T_i=\langle P_x P_i\rangle,\quad
 I_{ij}=\langle P_iP_j\rangle,\quad J_{ij}=\langle P P_{ij}\rangle .
\end{aligned}
$$
The denominator is the remaining spatial integral of $N$. The numerator
is the spatial integral of
$$
\begin{aligned}
 K_P
 &+\left\{\theta\left[\tfrac12H^2+\operatorname{tr}(D^2A)+4b^\top Ab\right]
    +\tfrac{1-\theta}2\|Y_0-G\|_F^2\right\}N-\theta H M_P\\
 &+2\sigma[(Ht-2SAb)^\top Z-t^\top T]\\
 &+(A+\theta tt^\top+B):I+(B-\theta tt^\top):J . \tag{19}
\end{aligned}
$$
Here $I$ in a contraction denotes the displayed derivative matrix.
Omit the norm cost in (6).

For the derivation, $\partial_R^2$ and $\partial_W^2$ in the energy
correspond to half the sum of the squared $x,y$ derivatives. Their
new cross term after translation is
$\sigma\sum_i t_i\langle P_x\mathcal D_iP\rangle$. Gaussian integration
by parts gives
$$
\begin{aligned}
 \langle P_x\mathcal D_iP\rangle &= \partial_x Z_i-2T_i,\\
 \langle v_i v_j P^2\rangle &= \mathbf1_{i=j}N+2(I_{ij}+J_{ij}),\\
 \langle\mathcal D_iP\,\mathcal D_jP\rangle
 &=\mathbf1_{i=j}N+2(I_{ij}-J_{ij}).
\end{aligned}
$$
In the $z$ derivative cross term use $2Z_i=\langle v_i P^2\rangle$.
Combining this with the translated potential, the linear coefficient
of $v P^2$ is
$$
 \sigma(AC-F+2BC)=\sigma[(H-x/2)t+t'/2-2SAb].
$$
The scalar part apart from $-(1-\theta)\gamma$ is
$$
 \theta(C^\top AC-U-2F^\top C+2C^\top BC)
 =\theta[(H^2+H'-xH)/2-\|t\|^2+\operatorname{tr}(AD)+4b^\top Ab].
$$
These equalities follow by substituting $B,F,U$ and $H=h+2 C^\top t$.
The remaining quadratic term is $v^\top Bv\,P^2/2$.
For spatial integration at fixed $y$ the density is proportional to
$e^{-x^2/2}$ on $x>y$. The boundary terms vanish because $N,Z_i$
are zero at $x=y$ and all functions here are polynomial. Therefore
$t_i\partial_x Z_i$ integrates as $(xt_i-t_i')Z_i$ and
$(H'-xH)N/2$ as $-H M_P$. Finally
$\operatorname{tr}B=\|t\|^2-2\operatorname{tr}(AD)+2\operatorname{tr}(D^2A)$.
Substitution gives (19) including the factor $1/2$ in the mismatch cost.

To evaluate the brackets write $P=\sum_k P_k(R,W)\operatorname{He}_k(v)$.
Differentiating the generating series lowers order $k_i$ with multiplier
$k_i$. Multiplying two generating functions and averaging gives
$e^{tu}$ in one dimension, hence the squared norm in several dimensions
is $k!=\prod_i k_i!$ and distinct indices are orthogonal. The calculation
combines equal resulting indices, including all needed indices one
step below the support, and uses the convention that every absent
coefficient is zero. Second derivatives in $J$ meet only indices of $P$.

### 6.3. Direct generator calculation and sign comparisons

`validation/crosscheck_expanded.py` starts from (8), evaluating
$-(\mathcal L_x+\mathcal L_z^x)\Phi/\Phi$ at $z=0,\pm e_i,e_i-e_j$
to recover the constant, linear and quadratic terms, with an additional
mixed-direction check. It uses the three translated derivatives given
above **before** spatial integration by parts and substitutes
$z=v+2\sigma C$ in (11). In particular the scalar multiplier is
$\theta(C^\top AC-U-2F^\top C+2C^\top BC)-(1-\theta)\gamma$,
the two memory linear multipliers are $2\sigma AC$ for $P\nabla_v P$
and $\sigma(2BC-F)$ for $vP^2$. The $x$ cross multiplier is $\sigma t$
for $P_x\mathcal D P$. The three quadratic matrices multiply
$\mathcal D_iP\mathcal D_jP,P_iP_j,v_iv_jP^2$ with respective coefficients
$\theta tt^\top/2,A,B/2$. This evaluation bypasses (19).

If $d$ bounds the degrees of $C,H$ and $m$ bounds the factor degrees,
then $h$ has degree at most $2d-1$, $A$ at most $2m$ in (5), and $B$
at most $\max(2d-2,2m)$. Thus all multipliers have degree at most
$\max(4d-2,2(d+m))$. In (6) take $m=d-1$. Evaluation at all integers
from zero to that bound determines every coefficient by finite
differences. It also certifies the Gram and drift identities by polynomial
uniqueness. A check at $-1$ is redundant. This implementation expands
$\operatorname{He}_{j+1}=v\operatorname{He}_j-j\operatorname{He}_{j-1}$
into ordinary powers, evaluates products by raw normal moments
$0$ in odd degree and $(2k-1)!!$ in even degree $2k$ including one at
degree zero, and factors over coordinates.

Both implementations ultimately integrate monomials in $R,W$ times
powers of $(R+W)/2$. The even moments of either variable of order
$2k$ are $(2k)!/k!$. Odd moments of $W$ vanish. Those of $R$ of
order $2k+1$ are $2^{2k+1}k!/\sqrt\pi$. These follow by integrating
the Gaussian density by parts or substituting $u=R^2/4$. One program
uses a recurrence for powers of $R+W$, the other a binomial expansion.
Every final integral has form $a+b/\sqrt\pi$ with $a,b$ rational.

For independent bounds on $\pi$ the first program uses
$\pi/4=\arctan(1/2)+\arctan(1/3)$ and an integer square root enclosure
for $1/\sqrt\pi$. The second uses Machin's formula
$\pi=16\arctan(1/5)-4\arctan(1/239)$ and compares squares after checking
signs. The first identity follows by tangent addition. For the second,
doubling twice gives $\tan(4\arctan(1/5))=120/119$, and subtraction
of $\arctan(1/239)$ gives tangent one, with the difference between zero
and $\pi/2$. In both cases adjacent alternating arctangent sums bracket
the true values. The programs check positivity of the norm and energy
and strict comparisons with rational endpoints. Formula (18) and
Section 5 prove the strict tree claim.

## 7. Exact transfer to all four binary games

### 7.1. Information and cost

At horizon $T$, outcomes are bits $y_t$ and a point announcement is
$p_t\in[0,1]$. Its cumulative cost is
$\sum_p|\sum_{t:p_t=p}(y_t-p)|$ over distinct prices. The fractional
cost uses $z_t(p)$ instead of that indicator, with $z_t$ a finite
probability distribution. The forecaster sees past outcomes and its
own history. Private randomness is independent across players.

* $F_T$ minimizes worst-string cost over deterministic fractional
  policies depending on the outcome prefix.
* $B_T$ maximizes over presampled string laws the minimum expected
  point cost of a forecaster told the law but kept ignorant of the draw.
* $O_T$ minimizes over private randomized point policies the maximum
  expected cost against a fixed string.
* $V_T$ permits the opponent to use realized past prices and outcomes,
  with the current price hidden until both choices have been made.

Taking the marginal law of a randomized price at each fixed prefix
and applying Jensen to each terminal absolute value gives $F_T\le O_T$
for finite mixtures. Such mixtures suffice for $O_T$ and $B_T$. Indeed
freeze a tape to obtain a finite decision tree. Round each distinct
price once to its two neighboring fractions with denominators at most
$T$, sharing the same unbiased rounding wherever that price occurs,
and simulate the internal original tree. A bucket with $j$ visits and
$k$ ones costs $|k-jp|$, affine across each such gap. Merging collisions
only decreases cost. Thus for every string the expected cost cannot
increase and one may use the finite dictionary. The finite matrix
minimax theorem then gives $B_T=O_T$. Fixed strings are available to
the adaptive opponent, so $O_T\le V_T$ without rounding against it.

### 7.2. Separated means force payment

Consider a random generator emitting $K_0\le N$ means in $[1/4,3/4]$.
At each reached entry, for each sign $d$, suppose the conditional chance
that every later mean differs from the current one by at least $1/(2m)$
in direction $d$ is at least $\xi$. For integer $m\ge1$ and $T\ge Nm^2$
it forces expected fractional cost at least
$$
               \xi m\,\mathbb E K_0/384 . \tag{20}
$$
At each mean $\nu$ generate $m^2$ independent Bernoulli trials of mean
$\nu$. Complete unused rounds by repeating a single independent fair
bit. All trial noise and this bit are independent of the latent generator.
This specifies a presampled law on strings.

Fix a policy, freezing any private tape. At a price $p$ let $B,B'$ be
its balances immediately before and after a block, $e=B'-B$. For a
near price $|p-\nu|\le1/(12m)$ choose $d=\operatorname{sign}(e)$ with
positive ties. For a far price choose $d=\operatorname{sign}(\nu-p)$.
Use the positive part and define
$$
 U=(dB')_+-(dB)_+,\qquad 2U=|B'|-|B|+de.
$$
Charge $U$ only on directional success and a fill bit with matching
sign (one for positive). Near $U$ is nonnegative pointwise. Far $d$
is fixed at entry and far $U$ has nonnegative conditional expectation
by predictable drift and convexity. Conditional on entry and past,
future generator randomness is independent of current noise. For
near prices condition additionally on block noise to fix $d$. For
far prices factor the success probability out of the expected $U$
before using its sign. Expected charges thus dominate $\xi/2$ times
expected total $U$.

Conversely fix all means and the fill bit. For each price consider
the maximal final suffix of blocks far on the fill side. A charged far
block lies in this suffix, and every uncharged increment of the
fill-side positive part within it has nonnegative conditional expectation,
since charge status there is fixed by the means and bit. A charged
near block forces **all** later blocks to be far on this same side by
separation. Hence there is at most one and it immediately precedes the
suffix, allowing an empty suffix. Its charge is at most the fill-side
positive part at suffix entry, also if the price was near on multiple
earlier visits. If there is no such charge the entry part is nonnegative.
Telescoping and then using that the fill never decreases this positive
part bounds expected total charges by the expected terminal cost.

For the size of $U$, condition on block entry and let $a$ be the
conditional expected fraction of mass at far prices. The far drift
contributes at least $ma/12$ to the expected sum of $de$. The total
centered noise in the block has variance $v=m^2\nu(1-\nu)\ge3m^2/16$
and fourth moment $3v^2+v(1-6\nu(1-\nu))\le3v^2$, by expansion of
independent centered bits. Hölder interpolation between first and fourth
absolute moments gives mean absolute size at least $\sqrt{v/3}\ge m/4$.
The centered noise assigned to far prices has expected absolute size
at most $m\sqrt a/2$ by predictable orthogonality, since the square of
the total far fraction on a round is at most that fraction. Near drift
can lose at most $m(1-a)/12$. The sum of absolute near increments
dominates the absolute sum of near noise less that drift loss. For
$a\ge1/8$ the far contribution alone gives $m/96$. For $a<1/8$ the
combined bound is $m(1/6-\sqrt a/2+a/6)\ge m/96$, by monotonicity
on this interval and evaluating its right endpoint. Summing the
identities for $2U$ over prices and blocks telescopes the absolute
changes to a nonnegative quantity. The two charge comparisons now
give (20).

### 7.3. Tensoring with entry information

Fix the finite tree supplied by Section 5 and write $Z=Z_s>n^s$.
For each positive-weight entry let
$$
 f_i=(p_i^+p_i^-)^q/Z,\qquad \pi_i=\rho_i f_i,\qquad
 b=\mathbb E_\pi[-\log(p_i^+p_i^-)],\qquad H=\log Z+q b .
$$
The $\pi_i$ sum to one. Zero-weight entries are advanced in the latent
tree but emit nothing. In lexicographic order replace each retained
letter by an independent new copy recursively to depth $k$. Reflect
the alphabet independently by a fair coin at each fresh invocation,
revealing its orientation on entry. Continuation draws of a parent
are kept hidden while the inner invocation runs. A reached address has
weight $F=\prod f_i$ and has lower directional guarantees given by the
products of the oriented local probabilities. Indeed strict success
within every unfinished ancestor makes all later addresses lie on the
required side at their first differing letter. The conditional chances
multiply by independent copies and hidden continuation randomness.

Expected weighted counts of addresses, their local entries and
orientations agree with $k$ independent draws from $\pi$ and the fair
orientations. This follows iteratively from $\sum_i\rho_i f_i=1$.
These are counting probabilities. Several addresses can occur on one
physical path. For total weight $W$ we have $\mathbb E W=1$ and
$$
             \mathbb E W^2\le 1+\frac{2m_0}{Z-1},
$$
where $m_0$ is the maximal original word length. The diagonal is at
most $\mathbb EW$ since each factor is at most $1/Z$. For distinct
addresses order them by visit time. Given the earlier entry, group
later ones by the number $j$ of common invocation levels. At the
first difference there are at most $m_0$ possible later sibling visits
on a realization. At each such later **entry** the earlier weight and
this sibling's prefix weight are known. The conditional expected total
descendant weight equals that prefix weight by fresh substitution,
at most $Z^{-j-1}$. One can index siblings by later visit number, using
zero for a missing visit. Summing over these stopping entries, then
over reached earlier addresses and $0\le j<k$, gives the bound with
both chronological orders. No conditioning on a future suffix report
is involved.

For small $\epsilon>0$ retain the first
$N=\lfloor e^{(H-\epsilon)k}\rfloor$ addresses with
$F\le e^{-(H-\epsilon)k}$ and both guarantees at least
$\xi=e^{-(b/2+\epsilon)k}$. Eligibility and the cap are determined
at entry. Thinning can only help each directional event. Under the
counting law the mean negative log weight per level is $H$ and the
mean negative log of each oriented probability is $b/2$. By the
weak law the eligible weight before capping has expectation at least
$1/2$ for large $k$. Its second moment is bounded by the bound for
$W$. Cauchy–Schwarz therefore gives probability bounded away from
zero of eligible weight at least $1/4$. On this event at least $N/4$
eligible addresses survive the cap. Thus expected retained count is
$\Omega(N)$.

Set $m=n^k$ and place lexicographic ranks $i$ at $1/4+i/(2m)$.
All retained means are separated on directional success as required
in (20). For every large $T$ choose
$k=\lfloor\log T/(2\log n+H-\epsilon)\rfloor$. Then $Nm^2\le T$,
and (20) gives the power
$$
 \frac{\log n+H-b/2-2\epsilon}{2\log n+H-\epsilon}.
$$
At zero slack the numerator minus $g(s)$ times the denominator is
$(\log Z-s\log n)/(2+s)>0$. Taking $\epsilon$ sufficiently small keeps
a positive gap and $H-\epsilon>0$. Floors only change multiplicative
constants depending on the fixed tree and slack. Worst-string cost
dominates the forced expectation. This proves the all-large-horizons
lower bound for $F_T$ and hence all four games.

## 8. A dimension-free obstruction for this order-moment method

This section is independent of the lower certificate. Write
$$
 g_0=\frac{1451}{2500},\quad q_0=\frac{1}{2(1-g_0)}=\frac{1250}{1049},
 \quad v=q_0/2,\quad k=10-14g_0,\quad \alpha_0=kv/2=7/4-q_0 .
$$
For every fixed $0<\varepsilon<K$ there is a finite constant
$c_{\varepsilon,K}$ such that
$$
 \mathbb E_X\Pr(\mathcal A_T\mid X)^{q_0}
 \le c_{\varepsilon,K}\,e^{-\alpha_0 T} \qquad(T>0). \tag{21}
$$
For $q\ge q_0$ the left side with exponent $q$ can only decrease,
whereas $7/4-q\le\alpha_0$. Thus no trial giving (14) can meet (17)
at or above $g_0$, in any dimension. This excludes $0.5805,0.581$
and $7/12$ for this method. The inequality concerns the compact OU
order test and makes no claim about other ways to obtain a tree.

### 8.1. A posterior on a finite mesh

Observe $X$ and impose the two interval restrictions of $\mathcal A_T$
at mesh times $jT/n$ only. Given observations through the current time,
let $\lambda$ be the unnormalized law of $r=X-Y$ weighted by survival
so far. Its mass $p$ is the conditional mesh survival probability.
The probability law $\nu=\lambda/p$ for $p>0$ is supported in
$[\varepsilon,K]$ and is log-concave. Indeed at time zero it is a
normal truncated to an interval, since $W=2X-r$. Each update scales
and shifts the old variable, convolves it with an independent normal
and restricts it to another interval. Conditioning on the next $X$
observation gives no extra information about the old $Y$ given the
past $X$.

For an elementary justification of log-concavity under convolution,
let the old density $f$ be smooth and positive inside its bounded
support interval $[l,h]$, with finite one-sided values and log-concave
there. These properties hold at each nonempty update. At argument $x$
the second log derivative of its Gaussian convolution of variance $a$
equals $-1/a+\operatorname{Var}_\rho(r)/a^2$, with
$\rho(r)\propto f(r)\exp(-(x-r)^2/(2a))$ on this interval.
Integration by parts gives
$\int(r-\bar r)\rho'(r)dr=[(r-\bar r)\rho(r)]_l^h-1\ge-1$
for the $\rho$-mean $\bar r$. The same integral is at most
$-\operatorname{Var}_\rho(r)/a$ since $(\log f)'$ is decreasing,
using the covariance of oppositely monotone functions. This proves
the required sign. Affine changes and restriction to intervals preserve
log-concavity. A zero measure contributes nothing thereafter.

### 8.2. Kernel drift before endpoint restriction

Let $r,s$ be independent under $\nu$, with common mean $m$. Use
$S=r+s,\ t=(r-s)/S,\ z=t^2$ for this section only. Let $w,p_1,p_2,p_3,p_4$
be the five polynomial rows of `validation/ceiling.json`, in ascending
powers divided by `scale`. Define
$$
 h(z)=\tfrac14(1-z)w(1-z),\qquad H(r,s)=S^k h(z),\qquad
 N(\lambda)=\iint H(r,s)\,d\lambda(r)d\lambda(s).
$$
The sign test below ensures $w>0$ on $[0,1]$. Thus $H$ has positive
minimum and finite maximum on $[\varepsilon,K]^2$. Write
$$
\begin{aligned}
 J&=H_r+H_s=S^{k-1}j(z),& j&=2kh-4zh',\\
 G&=H_{rr}+H_{ss}+H_{rs}=S^{k-2}a(z),&
 a&=3k(k-1)h+(2-6(2k-3)z)h'+4z(1+3z)h'' .
\end{aligned}
$$
The second differential operator is $3\partial_S^2+\partial_{r-s}^2$
in the sum and difference coordinates. This gives both identities
by direct differentiation.

Consider one step of length $\Delta$. Extend $H$ to a nonnegative
smooth compactly supported function agreeing with it near the support
square, by cutting off within the positive quadrant. Propagate first
without the next interval restriction, using this extension. Restricting
afterwards can only decrease $N^v$. Given the shared upper increment
$\xi\sim N(0,1)$, the two propagated coordinates are
$$
 e^{-\Delta/2}(r,s)+
 \sqrt{1-e^{-\Delta}}\,(\xi-\eta_1,\xi-\eta_2),
$$
where the $\eta_i$ are independent standard normals independent of
$\xi,r,s$. Thus the new unrestricted $N$ divided by $p^2$ is the
conditional expectation of the extension given $\xi$. Its expectation
equals
$$
 \mathbb E H+\Delta(\mathbb E G-k\mathbb E H/2)+O(\Delta^{3/2}),
$$
by the variances $2,2$, covariance one, and homogeneity. Its first
random increment is $\sqrt{\Delta}\,\xi\mathbb E J$ up to an
$O(\Delta(1+|\xi|^2))$ error by bounded second derivatives. In
particular the expected squared increment is
$\Delta(\mathbb E J)^2+O(\Delta^{3/2})$. Here the expectations of
$H,J,G$ refer to the current independent pair.

Since $\mathbb E H$ is uniformly bounded below, Taylor expansion of
the power $v$ is uniform. More explicitly on $|\xi|\le\Delta^{-1/8}$
the change is uniformly small and its third absolute moment is
$O(\Delta^{3/2})$. On the complement Gaussian tails and boundedness
of the extension give smaller errors, even for the fractional power.
Consequently the conditional expected next $N^v$ divided by the
current $N^v$ is at most
$$
 1+\Delta\left[-kv/2+v\,\frac{\mathbb E G}{\mathbb E H}
 +\frac{v(v-1)}2\left(\frac{\mathbb E J}{\mathbb E H}\right)^2\right]
 +O_{\varepsilon,K}(\Delta^{3/2}). \tag{22}
$$
The constant depends also on the fixed kernel, uniformly over all
posterior laws.

Put $D_0=1911/1000$, $B_0=(1-v)D_0$ and $C_0=(1-v)D_0^2/2$.
Upper bound the concave quadratic $-(1-v)d^2/2$ by its tangent at
$D_0$, with $d=m\mathbb E J/\mathbb E H$. The bracket in (22) is at
most $-\alpha_0$ if
$$
            \mathbb E[-m^2 G+B_0 m J-C_0 H]\ge0. \tag{23}
$$

### 8.3. Two inequalities for a log-concave density

For any differentiable $\psi(r,s)$ decreasing in $r$ one has
$\mathbb E[(m-r)\psi]\ge0$, by conditioning on $s$ and comparing
two independent copies of $r$. For $\psi$ increasing in $r$ we have
$$
 \mathbb E[(m-r)\psi+mr\partial_r\psi]\ge0. \tag{24}
$$
To see this let $f$ now denote the density of $\nu$ on $[l,h]$
and let $Q(r)=\int_l^r(m-u)f(u)\,du$. This vanishes at both endpoints.
The difference $mr f(r)-Q(r)$ has derivative
$r f(r)(1+m(\log f)'(r))$. Since $r>0$ and $(\log f)'$ is decreasing,
the derivative can only change sign from positive to negative.
Both endpoint differences are nonnegative. Integrating by parts
against $\partial_r\psi\ge0$ gives (24).

Conditionally on $S$, the density of $t$ is proportional to
$f(S(1+t)/2) f(S(1-t)/2)$ on its support in $[-1,1]$.
It is even and log-concave, hence nonincreasing in $|t|$. By writing
such a density as an integral of its superlevel indicators, any
function with nonnegative integral on every symmetric interval
$[-c,c]$ has nonnegative conditional mean.

### 8.4. Rational polynomial verification over the entire domain

Use the functions
$$
 \psi_- = 2s S^{k-2}p_1(t)+m S^{k-2}p_2(t),\qquad
 \psi_+ = S^{k-1}p_3(t)+m S^{k-2}p_4(t).
$$
For a factor $S^e p(t)$ its $r$ derivative is
$S^{e-1}d_e p$ where $d_e p=e p+(1-t)p'$. The exact sign checks
are $-d_{k-2}p_1,-d_{k-2}p_2,d_{k-1}p_3,d_{k-2}p_4>0$ on $[-1,1]$.
Thus the expected quantities $(m-r)\psi_-$ and
$(m-r)\psi_++mr\partial_r\psi_+$ are nonnegative. Subtract both
from the integrand in (23). With $R_0=(1+t)/2$, $S_0=(1-t)/2$,
$y=m/S$, the result divided by $S^k$ is $A y^2+B y+C$ with
$$
\begin{aligned}
 A&=-a(t^2)-p_2-p_4-R_0 d_{k-2}p_4,\\
 B&= B_0 j(t^2)-2S_0p_1+R_0p_2-p_3-R_0d_{k-1}p_3+R_0p_4,\\
 C&=-C_0 h(t^2)+2R_0S_0p_1+R_0p_3.
\end{aligned}
$$
Average each coefficient over $[-c,c]$, replacing $t^{2i}$ by
$(c^2)^i/(2i+1)$ and odd powers by zero. Write the resulting
polynomials as $\bar A,\bar B,\bar C$. For all $c^2\in[0,1]$,
$\bar A,\bar C\ge0$ and either $\bar B\ge0$ or
$4\bar A\bar C-\bar B^2\ge0$. Thus the averaged quadratic is
nonnegative for every $y\ge0$. Both $S^k$ and $y$ are fixed when
conditioning on $S$. The symmetric interval argument proves (23).

All the polynomial assertions in this section are finite rational
tests in `validation/verify_angular.py`. For $p(x)=\sum_{j=0}^n a_j x^j$
on $[0,1]$ the Bernstein coefficients are
$b_i=\sum_{j\le i}\binom ij a_j/\binom nj$ by binomial expansion.
They bound the values because the Bernstein basis is nonnegative
and sums to one. The sign tests on $[-1,1]$ first substitute $2x-1$.
Inconclusive intervals split at the midpoint by repeated adjacent
averages of coefficients, equivalently substituting $x/2,(1+x)/2$
in the two children. Positive common integer scalings preserve signs.
The checker requires a covering by successful intervals, including
their endpoints. An unresolved interval is a failure.

Finally iterate (22) for $\Delta=T/n$ at fixed $T$. Initially
$N^v\le(\max H)^v$ on the support square, and at the end
$N^v\ge(\min H)^v p^{2v}$. Full continuous survival implies mesh
survival. Conditioning on the entire $X$ gives the same mesh probability
as conditioning on mesh observations, since $Y$ is independent.
Using $(1-\alpha_0\Delta+O(\Delta^{3/2}))^n\to e^{-\alpha_0 T}$
proves (21). The ratio of the kernel extrema is independent of $T$.
