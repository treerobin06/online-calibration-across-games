# A common-history martingale bound for exact ternary calibration

## 1. Claim, assumptions and proof structure

**Theorem.** At each of $T$ stages a forecaster reports one point $p_t$ of the probability simplex in $\mathbb R^3$ and an opponent produces one coordinate vector $Y_t$. The two moves are simultaneous, past pairs are public, and current private randomization is independent between players. For the exact-price score and its minimax value
$$
 C_T=\sum_p\left\|\sum_{t:p_t=p}(Y_t-p)\right\|_1,\qquad
 V_3(T)=\inf_{\mathcal F}\sup_{\mathcal A}\mathbb E C_T,
$$
one has the pure power bound
$$
 V_3(T)\ \le\ C T^{1-1/(3+h)},\qquad
 h=4061/10000.
 \tag{1}
$$
In fact the limsup polynomial power is **strictly less than**
$24061/34061<70641/100000$. The strictness follows from uniform slack as explained in §9.
The same conclusion holds for an exponent defined as the infimum of pure upper powers. The bound is existential. No efficiency or sharpness claim is made.

**Status.** Proved under the assumptions just stated. We do not infer the stronger targets $7/10$ or $69/100$ from (1).

The main change from W17 (the supplied multiclass reference) is to track the posterior of the **terminal sign of the observed balance** of every price. A finite fixed point makes these posteriors available to a response against a prior. If we use an old price on a request at a new location, the martingale variation at that price can be bounded using future tests at the new location. On the same history, a stronger test at an old price controls transverse variation even though the price is off the new coordinate line. Within each band of posterior sizes, a convex function bounds the expected sum of its Taylor remainders and vanishes at adverse stops. We can choose which property to use separately in each band and each correction range. The resulting estimates use two unequal scalar moments in addition to a symmetric one. This changes the reserve cost. In particular the effective range for the ordinary rank test and the threshold for paying a full reserve are different powers. Neither the aligned-word comparison nor the factorized positive invoice relaxation of the supplied W25 analysis gives such a test.

**Dependency map.** Section 2 gives the scalar estimates used below, with a proof so that no external pressure theorem is needed. Section 3 supplies the martingale inequalities and the finite fixed point. Sections 4–5 construct a continuous rule on the finite history tree and obtain a consistent law. Section 6 bounds the number of hits at each scale under that law. Sections 7–8 pay for actual placements and corrections. Section 9 performs the shape calculation and finite minimax step. The scalar Gaussian and weak-record arguments and the coloring in two dimensions are adaptations of W17 §§2, 8–9. Only elementary finite minimax, elementary analysis, and the lemmas proved here are needed.

Throughout, $C$ may increase from one bound to the next. The symbols $\lesssim$ and $\asymp$ allow constants independent of the horizon, mesh, prior, word law, activation scales and cell sizes. Dyadic numbers here are powers of two with integer exponent. The constants may depend on the fixed design parameters. We set
$$
  q=141/100,\quad a=301/250,\quad a'=611/500,\quad b'=47/25,\qquad
 c=1-h,\quad t_0=2q-1-h .
$$
For each pair
$$
 (\alpha,\gamma)\in\mathcal E=\{(q,q),(a,2),(a',b')\},
$$
in either order, we have
$$
 \alpha,\gamma>1,\qquad |\alpha-\gamma|<1,\qquad
 0<h<1/2,\qquad \cos^2(\pi h)<(1-1/\alpha)(1-1/\gamma).
 \tag{1a}
$$
The final paragraph explains a short rational check. Our use of $h$ in the proof below also works with a slightly smaller value, with the other numerical design parameters unchanged.

## 2. Ordered words with signals

### 2.1. The bounds needed

At an entry of a finite random word on $N$ ordered ranks, use all information at that entry, including its letter and any extra signals in the filtration. Future letters may be arbitrarily dependent and the word may stop. Both one-sided tests count an empty suffix as success. Write $a_+,a_-$ for the conditional probabilities that the remaining ranks are all strictly greater, respectively all strictly less. For every ordered pair of exponents in (1a), in either order,
$$
 \mathbb E\sum a_+^\alpha a_-^\gamma\lesssim N^h. \tag{2}
$$
For words with no equal neighbors let $p_+,p_-$ use non-strict comparisons. Restrict to entries where both are at least $\delta$ and at least one is at least $b_0$, with $0<\delta,b_0\le1$. Then
$$
 \mathbb E\sum_*1\lesssim N^h\delta^{-\alpha}b_0^{-\gamma},\qquad
 \mathbb E\sum_*(p_++p_-)\lesssim N^h\delta^{-\alpha}b_0^{1-\gamma}. \tag{3}
$$
In particular $(\alpha,\gamma)=(q,q)$ and $b_0=\delta$ give the two bounds with factors $\delta^{-2q}$ and $\delta^{1-2q}$. The sums include the probabilities of being reached. They will be applied to compressed subwords, with each emitted entry carrying the full pre-action history through that hit. All random words in this proof have finite trees.

### 2.2. Scalar excursion argument for (2)

Take $N\ge3$. Fix one ordered pair of exponents for (2). Put
$$
 p_L=\frac{\alpha}{\alpha+\gamma-1},\quad p_R=\frac{\gamma}{\alpha+\gamma-1},\quad S=p_L+p_R.
$$
By (1a) both $p_L,p_R$ lie in $(1/2,1)$ and $S>1$. Choose $0<\varepsilon<1/2$ with $1/2-\varepsilon<h$ and $\rho=\sin(\pi\varepsilon)$ satisfying
$$
 \rho^2<(1/p_L-1)(1/p_R-1)=(1-1/\alpha)(1-1/\gamma).
$$
This follows by continuity at $\varepsilon=1/2-h$. Choose $1<r_i<1/p_i$ for $i=L,R$ with $(r_L-1)(r_R-1)>\rho^2$.

On a separate probability space let the $N-1$ real centered Gaussian increments $X_j$ have covariance $G$ defined by
$$
 \xi^TG\omega=\int_{-\pi}^{\pi}\overline{\widehat\xi}\widehat\omega
 |1-e^{i\theta}|^{2\varepsilon}\frac{d\theta}{2\pi},\qquad
 \widehat\xi=\sum_j\xi_j e^{ij\theta}.
$$
Symmetry makes the form real, and a nonzero trigonometric polynomial is nonzero on a set of positive measure, so $G$ is positive definite. Write $S_i=\sum_{j<i}X_j$, $1\le i\le N$. The common positive-part mean of the increments and of their negatives is a constant $d>0$. The geometric sum and $|1-e^{i\theta}|\asymp|\theta|$ on this interval give
$$
 \operatorname{Var} S_i\lesssim \int_0^\pi \min(N^2,\theta^{-2})\theta^{2\varepsilon}d\theta\lesssim N^{1-2\varepsilon}.
$$
Split at $1/N$ for the last inequality. For a variance upper bound $V$, applying the exponential moment of a normal to the $2N$ variables $\pm S_i$ bounds $\mathbb E\max_i|S_i|$ by $\log(2N)/b+bV/2$ for $b>0$. Optimizing gives $O(N^{1/2-\varepsilon}\sqrt{\log(2N)})$.

Integrate a common vertical shift $w$ against Lebesgue measure and use heights $w+S_i$. A run is a maximal interval of positive heights, completed if it has a nonpositive neighbor at both ends. At interior columns a threshold in $[0,\infty]$ blocks the run if the positive height reaches it. Start with infinite thresholds. Put
$$
 \mathcal P=(N-2)d-\mathbb E\int \#\{\text{completed runs without blocks}\}\,dw .
$$
Each interior start and each interior end has integrated mean $d$ by the length of the corresponding interval of shifts. Initially an interior start not counted by a completed run can only belong to the one run reaching the right boundary. It requires a shift in an interval of length at most $\max S-\min S$. Thus $0\le\mathcal P_0\lesssim N^{1/2-\varepsilon}\sqrt{\log(2N)}$.

When finite thresholds are labelled $+$ to the left of all $-$, a plus bills the integrated mean on which it is the first block of a run with a left nonpositive neighbor. A minus bills when it is the last block with a right nonpositive neighbor. Cut between the two groups and count interior starts left of the cut and interior ends right of it. The bills use distinct such resources. Each unblocked completed run uses at least one distinct remaining resource. Their total integrated mean supply is $(N-2)d$. Hence bills sum to at most $\mathcal P$.

At a free interior column $i$, fix height $y>0$. Let $E_L(y)$ and $E_R(y)$ denote hitting a nonpositive neighbor or more distant nonpositive height before leaving the alphabet, without encountering a block on the way, on their respective sides. The other heights are $y+S_j-S_i$. Write $f,g$ for the two probabilities, and
$$
 A(s)=\int_s^\infty f,\qquad B(s)=\int_s^\infty g,\qquad
 J(s)=\int_s^\infty\Pr(E_L(y)\cap E_R(y))\,dy.
$$
All three tails are continuous, finite by the expected range, and tend to zero. The nearest neighbors give $A(0),B(0)\ge d$. A threshold $s$ there has bills $A(s)$ or $B(s)$ and increases $\mathcal P$ by $J(s)$, since exactly the unblocked completed runs that get blocked there are lost. Removal decreases or preserves $\mathcal P$. These integrations use translation in $w$ for fixed increments and Tonelli for nonnegative Borel integrands.

We give the analytic bound for $J$. For two sequences supported on separated left and right sets of increments in that order, $\overline{\widehat\xi}\widehat\omega$ has only positive frequencies. Its integral against $(1-e^{i\theta})^{2\varepsilon}$ vanishes, first by the absolutely convergent series with $re^{i\theta}$ for $r<1$, then by bounded convergence. The phase $z$ of this factor has $|\arg z|\le \pi\varepsilon$, so $|1-z\cos(\pi\varepsilon)|\le\rho$. Subtract the vanishing integral times $\cos(\pi\varepsilon)$ and use weighted Cauchy–Schwarz. This gives
$$
 |\xi^TG\omega|\le \rho(\xi^TG\xi)^{1/2}(\omega^TG\omega)^{1/2}.
$$
On whitening the marginals, the two Gaussian vectors $U,V'$ on the sides have standard marginals and cross-covariance of operator norm at most $\rho$.

For completeness, if $P_sF(x)=\mathbb E F(x+\sqrt s\,Z)$ for a standard Gaussian $Z$, let $u(t,x)=(P_{1-t}F^{r_L}(x))^{1/r_L}$ and $v(t,y)=(P_{1-t}K^{r_R}(y))^{1/r_R}$ for smooth bounded positive functions bounded below with bounded derivatives through order two. The heat equation yields $(\partial_t+\Delta/2)u=-(r_L-1)|\nabla u|^2/(2u)$ and the corresponding identity for $v$. Differentiate $\mathbb E[u(t,\sqrt t U)v(t,\sqrt t V')]$ for $0<t<1$. Gaussian integration by parts replaces the spatial differentiation of $\sqrt t$ by one half the covariance contracted with the spatial Hessian. This follows by writing the joint normal as a linear map of a standard normal, differentiating, and integrating each coordinate against its density. The same calculation gives the heat equation. Bounded derivatives and finite first moments justify differentiation on compact subintervals, and the Gaussian density kills boundary terms. The resulting integrand is bounded by
$$
 -\tfrac12\big((r_L-1)(v/u)|\nabla u|^2+(r_R-1)(u/v)|\nabla v|^2\big)
 +\rho|\nabla u||\nabla v|\le0 .
$$
Taking endpoints proves $\mathbb E F(U)K(V')\le(\mathbb E F^{r_L})^{1/r_L}(\mathbb E K^{r_R})^{1/r_R}$. Apply this to heat-smoothed event indicators plus a positive constant, then let smoothing and the constant go to zero. Fixed-time smoothing has bounded derivatives by integrability of the Gaussian density derivatives. Bounded convergence applies at endpoints and to the approximants, since the side events have boundaries contained in finitely many affine hyperplanes of marginal measure zero. Thus the joint probability at $y$ is at most $f(y)^{1/r_L}g(y)^{1/r_R}$.

Weighted Cauchy–Schwarz on a Fourier coefficient gives
$|\xi_j|^2\le C_\varepsilon\xi^TG\xi$ since $\int |1-e^{i\theta}|^{-2\varepsilon}d\theta$ is finite. Taking $\xi=G^{-1}\mathbf e_j$ bounds each diagonal entry of $G^{-1}$ by $C_\varepsilon$. For $0\le b\le1$ raise the central height from $y$ to $y+b$ and shift $X_{i-1}$ up by $b$ on the left, or $X_i$ down by $b$ on the right. This preserves the respective other heights. A Gaussian translation by vector $v$ has likelihood ratio $\exp(v^TG^{-1}X-v^TG^{-1}v/2)$ of $L^{1/\zeta}$ norm $\exp((1/\zeta-1)v^TG^{-1}v/2)$. Hölder gives $f(y)\le C_{\varepsilon,\zeta} f(y+b)^{1-\zeta}$ for $0<\zeta<1$, and the right-side bound for $g$. Raise to the power $1/(1-\zeta)$ and integrate $b$ over $[0,1]$. For $y\ge s$ this gives $f(y)\lesssim A(s)^{1-\zeta}$ and $g(y)\lesssim B(s)^{1-\zeta}$. Take $\zeta$ so small that $(1-\zeta)(1/r_i-1/2)\ge p_i-1/2$ for both sides. Since $f,g\le1$, this gives $f^{1/r_L-1/2}\lesssim A(s)^{p_L-1/2}$ and the analogous bound with $B(s)$. When a tail exceeds one its inequality is immediate. Integrating the remaining factor $\sqrt{fg}$ by Cauchy–Schwarz yields
$$
 J(s)\le C_0 A(s)^{p_L}B(s)^{p_R}.
$$

At each word entry erase old pluses except those strictly below it and old minuses except those strictly above. Let $u,v$ be the conditional probabilities of nonempty strictly higher and strictly lower suffixes, and $d_0$ the chance of stopping immediately. When $x=u^\alpha v^\gamma>0$ the rank is interior and free. Choose a threshold with
$$
 A^{p_L/S}B^{p_R/S}=\lambda x^{1/S}
$$
by continuity, where $0<\lambda\le d$ and $C_0\lambda^{S-1}\le1/2$. This costs at most $\lambda x/2$. Give the threshold the direction of the next move, discarding it on equality or termination. This last label is only for the accounting and past labels are known at the next entry. Skip insertion when $x=0$. Signs stay separated. A terminal plus has its entire left configuration unchanged from insertion, since all later ranks are strictly larger and all former left blocks were plus. A terminal minus has its right configuration unchanged by the reversed inequalities. Thus expected terminal bills are at least the expected sum of
$$
 uA+vB\ge (uA)^{p_L/S}(vB)^{p_R/S}=\lambda x.
$$
Here $1/S+1/(\alpha+\gamma)=1$. The cut bound and the insertion costs imply $(\lambda/2)\mathbb E\sum x\le\mathcal P_0$. The map $(u,v)\mapsto u^\alpha v^\gamma$ is Lipschitz on the unit square, $(a_+,a_-)=(u+d_0,v+d_0)$ and $\mathbb E\sum d_0\le1$. This proves (2) using $1/2-\varepsilon<h$ to absorb the logarithm. For $N\le2$ we have $x=0$ everywhere and need no field.

### 2.3. Weak comparison

In a word with unequal neighbors let $F$ be the next direction, with an independent fair direction on termination. Write $r_s=\Pr(F=s\mid\text{entry})$ and $b=\min_s r_s$. At a counted entry $r_s\ge p_s/2$. Partition these entries into predictable bins
$$
 B/2<b\le B,\quad B=2^{-l},\ l\ge1,\qquad
 2^k\delta\le\max_s p_s<2^{k+1}\delta,\quad k\ge0.
$$
In one bin mark each entry with probability $b/r_F$ using fresh randomization. Reveal the mark but withhold $F$ and the coin. Conditional on marking, $F$ is fair, the mark probability is $2b$, and each weak success has conditional probability at least $p_s/(4r_s)$. Indeed its intersection with $F=s$ before marking has probability at least $p_s/2$. Earlier lookaheads have been resolved at the next entry. Earlier auxiliary randomness reveals nothing further about future original letters given the original entry history.

At each rank keep the signed length of the latest constant run of marked departure directions there, starting at zero. Update on every mark. Emit the rank paired with its pre-update value only if that value has magnitude at most three. Use lexicographic order on the $7N$ possible pairs. On a weak success, every marked departure at this rank before another return has the required sign. The paired value at any later emitted return is then strictly farther in that direction than the current pre-value. Other ranks satisfy strictness directly. All preceding marked information and the current original prefix, but no current departure, may be supplied at emission. Assign $\gamma$ to the larger of the original weak probabilities and $\alpha$ to the other one. At emission the product of the two strict probabilities raised to the assigned powers is at least
$$
 C^{-1}\delta^\alpha (2^k\delta)^\gamma B^{-\min(\alpha,\gamma)}.
$$
Indeed the two denominators are $4r_+,4r_-$ in the lower bounds from marking, and the smaller $r_s$ is at most $B$. The assignment is covered by summing the two fixed orders in (2).

Each skipped mark can be assigned injectively to the fourth previous mark at its rank. The four preceding departures must agree. Given a marked arrival the probability that it starts four identical marked departures there is at most $2(1/2)^4$, by iterating conditional fairness at the successive marked arrivals, treating absent returns as failures. Consequently expected emissions are at least $7/8$ of expected marks, which are at least $B$ times the expected bin count. By (2) the latter count is at most
$$
 C N^h \delta^{-\alpha}(2^k\delta)^{-\gamma} B^{\min(\alpha,\gamma)-1}.
$$
For the second estimate multiply by $2^{k+2}\delta$. Sum over $B$ and the $k$ with $2^{k+1}\delta>b_0$. Both geometric sums converge in the required directions by (1a). This proves (3), also for $b_0<\delta$.

## 3. Martingale tools and finite fixed points

Use a finite filtered tree with time indices $1,\ldots,T+1$, the first $T$ just before each round and the last after the final outcome. For a martingale $Z$ in $[-1,1]$ put $\Delta Z_t=Z_{t+1}-Z_t$. Write
$$
 D_F(x,y)=F(y)-F(x)-F'(x)(y-x)
$$
for a differentiable convex $F$. On any interval from a stopping time $\tau$ through the step just before another stopping time $\nu\ge\tau$,
$$
 \mathbb E_\tau\sum_{t=\tau}^{\nu-1}D_F(Z_t,Z_{t+1})
 =\mathbb E_\tau F(Z_\nu)-F(Z_\tau). \tag{4}
$$
Indeed the linear terms have zero conditional expectation after multiplication by the predictable interval indicators. We only use bounded derivatives at each fixed mesh. In particular $F(z)=z^2$ pays for squared changes. Nonnegativity permits dropping any subset of the terms on the left.

Two other consequences will be useful.

* For $0<\delta\le1$ define $U_\delta(z)$ to vanish for $z\le0$, with $U_\delta(0)=U_\delta'(0)=0$ and $U_\delta''(z)=1/(\delta+z)$ for $z>0$. Then $0\le U_\delta(z)\le z_+\log(1+1/\delta)$ on $[-1,1]$. With $F(z)=U_\delta(z)+U_\delta(-z)$, integration on the segment gives
$$
 D_F(x,y)\ \ge\ \frac{|y-x|^2}{2(\delta+|x|+|y-x|)}. \tag{5}
$$
For $n\ge1$, any fixed $\kappa>0$, and $I$ an arbitrary zero-one indicator,
$$
 I|y-x|\le I\kappa(\delta+|x|)/n+C_\kappa nD_F(x,y). \tag{6}
$$
If the first term fails to cover the left side, $|y-x|>\kappa(\delta+|x|)/n$ and (5) supplies the bound.

* For $b=1,1/2,1/4,\ldots$ let $F_b(z)$ vanish through $b/4$, equal $(z-b/4)^2$ between $b/4$ and $2b$, and continue by the tangent line beyond $2b$. Then $0\le F_b(z)\le4b$ on $[-1,1]$ and
$$
 |y-x|^2\lesssim\sum_{b}\sum_{\sigma=\pm1}D_{F_b}(\sigma x,\sigma y). \tag{7}
$$
For a nonzero pair take $b\le\max(|x|,|y|)<2b$ and choose the sign making the larger endpoint positive. On the eighth of the segment nearest this endpoint the signed argument is at least $b/2$, since the whole length is at most $4b$. There the second derivative is two except at possible endpoints. In the formula $D_F(x,y)=(y-x)^2\int_0^1(1-v)F''(x+v(y-x))\,dv$ this gives at least $(y-x)^2/64$ whichever endpoint is larger. The formula follows from integrating the absolutely continuous derivative. Zero pairs satisfy (7) directly. All sums of these nonnegative remainders can be interchanged with expectation by monotone convergence.

**Finite coloring and fixed point.** On the integer vertices of a rectangular box in dimension $d$, with positive integer side lengths, triangulate each unit box by the paths from its lower corner to its upper corner that increment coordinates in permutation order. These simplices correspond to sorting the fractional parts and agree on shared faces. Color by $0,\ldots,d$ with the least zero coordinate index mandatory on lower faces, and color $j$ forbidden on upper face $j$. There is a simplex with all colors. In dimension one the number of color changes is odd. Inductively count incidences with facets carrying exactly colors $1,\ldots,d$. Internal facets count twice, upper faces lack a required color, and on lower face $j<d$ the color $d$ is impossible. The lower face $d$ has an odd count by induction with $d$ relabelled zero. A simplex with all colors contributes once, one with just $1,\ldots,d$ contributes twice, and all others zero. This proves oddness.

For a continuous self-map $f$ of $[0,1]^d$, on each mesh $1/J$ give lower faces the prescribed colors. Else choose any index with $x_j<f_j(x)$ if possible, and zero otherwise. Upper face $j$ forbids $j$. Take fully colored simplices and a converging subsequence of their zero vertices as $J\to\infty$ by compactness. Every color has the same limit point, since diameters tend to zero. At color $j$ one has $x_j\le f_j(x)$, including the lower-face rule, and at color zero every reverse inequality holds. Continuity gives a fixed point. Affine rescaling gives the result on any finite product of nondegenerate closed bounded intervals.

## 4. Price catalogue and the choice of a pattern

Take a dyadic integer $M>128$. Use three charts, each indexed by the least maximizer of a candidate mean $x\in\Delta_2$. The pivot thus has mass at least $1/3$. In the chart refer to the two nonpivot coordinates by indices $1,2$ in their original order. A shape $\mathbf n=(n_1,n_2)$ has dyadic sizes from $32$ to $M$. Its main cell has indices $i_j=\lfloor n_j x_j\rfloor$ (nonpivots are strictly below one). For a sign pair $s$ the catalogue price is
$$
 p_j=\begin{cases}
 \max(0,(i_j-1)/n_j)&s_j=+1,\\
 (i_j+2)/n_j&s_j=-1 .
 \end{cases} \tag{8}
$$
The pivot is the remaining mass. Each nonpivot differs from $x_j$ by at most $2/n_j$, so the pivot is positive. Catalogue labels include chart, shape, cell and signs. Take only attainable cells. The price on an old label never changes. Equal physical prices can have separate internal labels, as the triangle inequality upper bounds the merged score by the sum over labels.

At each history for each label $p$ there are two real numbers $z_{p,j}\in[-1,1]$, for now arbitrary guesses. Set $z_{p,j}=1$ whenever $p_j=0$. Write
$$
 d_p(x)=\sum_j z_{p,j}(x_j-p_j),\qquad
 u_p=\sum_j |z_{p,j}|/n_j
$$
using the sizes of the label in $u_p$. For the current cell at each shape call axis $j$ high if for each sign $s_j=\pm1$ there is a corner label of that sign in (8) with
$$
 s_j z_{p,j}\ge 4 n_j/M.
$$
The other sign of the corner may differ between witnesses. Also declare $j$ high unconditionally at $n_j=32$. Axis $j$ is never high at $n_j=M$. Color the square of log sizes by the least axis on a lower face, elsewhere by any high axis if one exists and zero otherwise. By §3 there is a shape with neither axis high and for each axis a neighboring high shape. Every size ratio between the chosen shapes is between $1/2$ and $2$.

At the shape with neither high, choose a missing sign for each coordinate, so the joint label satisfies $s_j z_{p,j}<4n_j/M$ for both. For $p_j>0$ the signed displacement $s_j(x_j-p_j)$ is between $1/n_j$ and $2/n_j$. If $s_jz_{p,j}\le0$ the product contributes at most $-|z_{p,j}|/n_j$. If positive it contributes at most $8/M$ and $|z_{p,j}|/n_j<4/M$. When $p_j=0$ the forced value $z_{p,j}=1$ and the same positive-case upper bounds apply. We conclude
$$
 d_p(x)+u_p\le24/M. \tag{9}
$$

A **pattern** consists of the chart, the main shape, a pair of signs for its candidate placement, the two neighboring shapes just described, and a pair of witness corner labels specified by signs at each neighboring shape (omitted for a coordinate at the automatic lower boundary there). Enumerate in advance all such combinations of chart, main shape, neighboring shapes and signs, requiring the pairwise size ratios above. In this enumeration the shapes may coincide and need not form a colored simplex. Only the pairwise size ratios are required. No coloring or guess is used to delete patterns. A pattern records shapes and signs within a chart, without any cell indices. On occurrence at $x$ the pattern supplies a list of at most five labels, using that occurrence's actual cells. All these labels have
$$
 |p_j-x_j|\le4/n_j \quad(j=1,2)
 \tag{10}
$$
in main sizes. For a fixed main cell there are only a bounded number of possible lists, by dyadic nesting. The number of patterns is $O((1+\log M)^2)$.

Use a continuous quality $w\in[0,1]$ for each pattern at a hit in its chart. For the placement take a factor one for $M(d_p+u_p)\le24$, zero for values at least $48$, and linear between. For each nonautomatic witness at size $n'_j$ take a factor one for $M s_j z_{p,j}/n'_j\ge4$, zero at two and below, and linear between. Use the minimum of the factors. There is always a pattern with quality one. Positive quality implies (9) with $48$ in place of $24$, and for every nonautomatic witness, in main sizes,
$$
 s_j z_{p,j}\ge \delta_j,\qquad \delta_j=n_j/M. \tag{11}
$$
In the automatic case $n_j\le64$ and the corresponding count will have singleton rank alphabet.

For later use write $n_f=m=\max n_j$ (breaking ties by the first coordinate), $n_l=m/v$ for the other axis, and $u=M/m$. Thus $u,v\ge1$, $\delta_f=1/u$, $\delta_l=1/(uv)$. Fix $K_0=2^{16}$. The following parameters belong to the main shape of the pattern.

Fix $r=5/4$. For $v\le u^{18/25}$ define $y=\log_u v$, with $y=0$ if $u=1$. Define $d,e,g$ by linear interpolation of the consecutive rows in this table. These letters refer to exponents of $u$.
$$
\begin{array}{c|ccc}
 y& d&e&g\\\hline
 0&493/500&493/500&2\\
 1/5&1&163/200&183/100\\
 29/50&49/40&14/25&79/50\\
 18/25&43/25&43/25&43/25
\end{array} \tag{12}
$$
Use $D_f=K_0u^d$, $D_l=K_0u^e$ and $G=K_0u^g$. For $v>u^{18/25}$ use $D_f=D_l=G=K_0uv$. We have
$$
 K_0\le D_j\le G,\qquad D_f\le K_0uv\le G.
 \tag{12a}
$$
Indeed $0<d,e\le g$ and $d\le 1+y\le g$ at every row. The general correction threshold $G$ is measured against $-M d_p(x)$. The two $D_j$ are measured in cells. At equal scales, for example, the row distances start at $K_0u^{493/500}$, while $G=K_0u^2$. Section 6 accounts separately for interference from the other coordinate on either axis.

## 5. The forecast rule and its common law

### 5.1. Continuous priorities

A hit is a pre-action round in the indicated chart. Keep the following data for **every** pattern of that chart at every hit, whether or not used. In this subsection all tests use one fixed pattern. At hit $t$ calculate its quality $w_t$ and list. Each earlier hit $s<t$ has a tag $\beta_s\in[0,1]$. For each label $p$ in its list use the current $z_{p,j,t}$ and $x_t$ to make the offers below. An offer uses the physical price of that label. In formulas without time subscripts, $z$ and $d_p$ are always current. Define the ramp $L(r)=\max(0,\min(1,r-1))$. Let $J(r)$ be continuous, zero outside $(1/4,2)$, one on $[1/2,1]$ and linear on the two intervening intervals.

1. A general correction has score
$$
 z L(\beta_s z),\qquad z=(-M d_p(x_t)/G)_+.
 \tag{13}
$$
Here $z$ without indices is a scalar score parameter.

2. A row correction in axis $j$, with $k$ the other axis, requires equality of the $k$th main cell index. Write $R=|i_{j,t}-i_{j,s}|>0$ and $\epsilon=\operatorname{sgn}(i_{j,t}-i_{j,s})$. For a dyadic $A\ge1$ require divisibility of $R$ by
$$
 S_j(A)=2^{\lceil\log_2(A^{r}D_j)\rceil}.
$$
This leaves only finitely many scales since $A^{r}D_j\le R<M$. Define
$$
 H=\max(0,\min(1,2-1024 |z_{p,k,t}|/(R\delta_k))).
$$
The row score is
$$
 (R/D_j)^{1/r}J(A\beta_s)L(-8\epsilon z_{p,j,t}/\delta_j)H. \tag{14}
$$
Whenever $R\ge K_0/\delta_k$ one has $H=1$ automatically.

3. Include the current placement from the main shape with score one. Let $F_t$ be the maximum of the scores, including one, and store
$$
 \beta_t=w_t/F_t .
 \tag{15}
$$

At a round give every offer of every pattern weight
$$
 (w_t-1/2)_+\;(\mathrm{score}-F_t/2)_+
$$
with the scores and $F_t$ of its own pattern. Normalize by the sum of the weights and draw one offer. There is positive total weight by the quality-one pattern. The rule never uses a future hit. It is continuous in all guesses on the past and present histories, with the means held fixed. In particular no discontinuous decision about a past tag is needed by this rule. We will use bins of tags only for analysis.

Some deterministic implications will be used repeatedly.

* A positive-weight placement has $\beta_t\ge1/4$ and $d_p(x_t)+u_p\le48/M$. A positive-weight general correction has $\beta_s>0$ and $-d_p(x_t)\ge G/(M\beta_s)$.
* For a positive-weight row correction at scale $A$, $1/4<A\beta_s<2$, $R\ge A^{r}D_j$, $-\epsilon z_{p,j,t}\ge\delta_j/8$ and $|z_{p,k,t}|\le R\delta_k/512$. By (10) the displacement in the indicated direction from $p_j$ is at least $(R-5)/n_j$, and the other displacement is at most $5/n_k$. Hence
$$
 -d_p(x_t)\ge (R-5)|z_{p,j,t}|/n_j-5R/(512M)
 \ge R |z_{p,j,t}|/(2n_j)\ge R/(16M). \tag{16}
$$
If $B$ is dyadic with $B\le (R/D_j)^{1/r}<2B$, then $B\ge A$, $F_t<4B$ and $\beta_t\ge1/(8B)$.
* If $\beta_t\ge1/(C_1 B)$ then $F_t\le C_1 B$. For every past source with $\beta_s\ge1/(C_2 B)$, (13) gives
$$
 d_p(x_t)\ge -\max(C_1,2C_2) B G/M. \tag{17}
$$
Indeed for a larger scalar in (13) the ramp is one. This holds regardless of the two cell locations.
* If both tags lie in $(1/(2A),1/A]$ and the two main cells agree off $j$, a difference $R$ divisible by $S_j(A)$ with $R> (2A)^{r}D_j$ forces
$$
 -\epsilon z_{p,j,t}\le \delta_j/4 \quad\text{or}\quad
 |z_{p,k,t}|>R\delta_k/1024. \tag{18}
$$
Otherwise the two factors following $J$ in (14) are one, as is the tag factor, contradicting $F_t<2A$. This applies to every label of the earlier list. The second alternative is impossible for $R\ge K_0/\delta_k$.

These implications include occurrences of patterns that were never sampled. A correction may even be the first actual visit to its price. All uses below refer to these precise offers, without assuming an existing balance of either sign.

### 5.2. A finite fixed point for the terminal signs

Fix a prior on pure opponent policies on the finite public histories of the catalogue of physical prices. Enlarge the forecaster's history by the internal labels it used. At every such history form the opponent's posterior by conditioning its prior on precisely those pure tables consistent with the past outcomes at the past public histories. If there are none of positive prior mass, use an arbitrary outcome distribution. The mean $x_t$ at every node has now been fixed independently of the guesses. This conditioning is correct at every reached history for any behavioral forecaster using only these histories and independent randomization. Indeed for every consistent table the probabilities of the forecaster's earlier labels multiply to the same factor. Simultaneity gives independence of the current outcome and the sampled label conditional on the history. The future rule needs only the label drawn, not the identity of the offer if several coincide.

At the terminal node, for each label $p$ and its own chart coordinates let
$$
 Z_{p,j,T+1}=\operatorname{sgn}_+\left(\sum_{t:\,\text{label }p\text{ drawn}}(Y_{t,j}-p_j)\right)
$$
where $\operatorname{sgn}_+(0)=1$. This is one for $p_j=0$. Take guesses at every nonterminal node as independent coordinates of a finite box, omitting the forced coordinates. Compute the behavioral rule above on every history. By backward averaging of terminal signs under the resulting probabilities and the fixed node outcome laws, obtain new guesses. This is a continuous self-map of the box, also at unreached histories, because it involves finite sums and products of the continuous probabilities. There is no division by a reach probability. By §3 it has a fixed point.

Use that policy. Write $\mathcal H_t$ for the full pre-action history and $Z_{p,j,t}$ for the fixed guesses, now martingales with the stated terminal values. Everything in §§4–5.1 at a hit is $\mathcal H_t$-measurable. There is no inference of the conditional law after imposing a future event. The forecast sampled from the policy updates a single exact label. If $I_{p,t}$ is its indicator, expansion of the terminal signs, the tower rule, and conditional independence give
$$
 \mathbb E C_T
 \ \le\ 2\,\mathbb E\sum_{t,p} I_{p,t}
 \left(d_p(x_t)+\sum_j|\Delta Z_{p,j,t}|\right). \tag{19}
$$
Indeed each label's pivot balance is minus the sum of its other two balances, so their absolute values pay the full norm up to factor two. In the signed expansion replace the terminal sign by its conditional expectation at $t+1$, since the update is known then. Its value at $t$ gives the drift in expectation and the difference costs at most the absolute martingale increment. This proves (19) for the observed score, including private sampling noise. We split a selected label according to the offer drawn for it when bounding the right hand side.

## 6. Counts at a fixed pattern

Put $L_M=1+\log(2M)$ and for $j\in\{1,2\}$, $k\ne j$, write
$$
 N_j(P)=n_k n_j^h P^c\delta_j^{-2q},\quad N_{j,\alpha}(P)=n_k n_j^h P^c\delta_j^{-\alpha},\quad P\ge1 . \tag{20}
$$
Both functions are real upper estimates. Work within one pattern and a single tag bin $\beta_t\in(1/(2A),1/A]$, $A\ge1$ dyadic.

**Exceptional hits.** For either axis $j$ call a hit $j$-exceptional if an earlier hit $s$ of this bin has the same $k$ index, $R=|i_{j,t}-i_{j,s}|\ge A^r D_j$, and some price $p$ of its list satisfying $|Z_{p,k,t}|>R\delta_k/1024$. There is no requirement of an offer being drawn. This test uses only pre-action information.

**Grouping.** Use any subset of hits defined by pre-action information. Choose a power of two $P\ge 8 A^r D_j$, so it is divisible by $S_j(A)$. If $P<K_0/\delta_k$, omit the $j$-exceptional hits. For $P\ge K_0/\delta_k$ no such omission is necessary. This excludes the second alternative of (18) between hits separated by nonzero multiples of $P$ on the same row. Group by the other main cell and the residue of $i_j$ modulo $P$. In one group emit a rank $1+\lfloor i_j/P\rfloor$ at the first hit and whenever it changes. Call the hits for one emission its run. Reveal the full pre-action history at that first hit. Selection and compression are known then. In a run the main cell is fixed.

At emission the current pattern has positive quality. For sign $\sigma$ take its witness in (11). At the first later emitted rank strictly in the adverse direction $-\sigma$ **relative to this emission**, (18) bounds $\sigma Z_{p,j}$ by $\delta_j/4$. The time of this first hit, with $T+1$ on no such hit, is a stopping time. Conditional on the current history, optional sampling of the bounded martingale gives
$$
 \delta_j\le \delta_j/4+\Pr(\text{no such adverse hit}\mid\mathcal H_t).
$$
The conditional probability is the weak-record probability for this emitted rank on side $\sigma$. The end of a run need not be predicted. In the automatic case $n_j\le64$ the alphabet is a singleton and both probabilities are one. Thus (3) applies with floor $3\delta_j/4$. Summing over groups, the expected number of runs and the expected count of runs successful on either specified side are at most, respectively,
$$
 C N_j(P),\qquad C\delta_j N_j(P). \tag{21}
$$
Indeed there are at most $n_k\min(P,n_j)$ groups and at most $\lceil n_j/P\rceil$ ranks. The product $\min(P,n_j)\lceil n_j/P\rceil^h\le2^h n_j^h P^c$ also covers $P>n_j$. If one of the two probabilities is also bounded below by $b_0\in(0,1]$ at each emission, the corresponding pair by (3) for any $(\alpha,\gamma)$ in (1a) is
$$
 C N_{j,\alpha}(P)b_0^{-\gamma},\qquad C N_{j,\alpha}(P)b_0^{1-\gamma}.
 \tag{21a}
$$
The side with the stronger bound can vary by emission. Filtering into a bounded number of finer subcell offsets or choice of list slot costs a bounded factor. A subdivision by $D$ choices costs at most a factor $D$.

**Counting $j$-exceptional hits in direction $k$.** Set
$$
 H_k^*=\max(D_k,\,1/\delta_j,\,G/D_j),\qquad
 X_j=(D_j\delta_k)^{-2}N_{k,a}(H_k^*).
$$
Group a pre-action filter of these hits in direction $k$ with $P$ the dyadic ceiling of $K_0 A^r H_k^*$. All hits are admissible in this wide grouping. At an emission take the earliest qualifying source and a qualifying price by fixed ties, and choose $\sigma$ with $\sigma Z_{p,k,t}>R\delta_k/1024$. At its first adverse $k$ hit $t'$ within this grouped word, the $j$ index is that of the emission and the $k$ index has moved by at least $P$. Apply (17) to the earlier source, with $C_1=C_2=2$, $B=A$. In particular $d_p(x_{t'})\ge-4AG/M$. By (10),
$$
 \sigma Z_{p,k,t'}\le \frac{4AG\delta_k+(R+5)n_k/n_j}{P-5}
 \le \frac{R\delta_k}{2048}.
$$
For the last step, divide the numerator by $R\delta_k$. This gives $4AG/R+(1+5/R)/\delta_j\le (5+5/K_0)A^r H_k^*$, since $R\ge D_j$ and $r\ge1$. The denominator is at least $(K_0-5)A^r H_k^*$. Optional sampling gives weak probability at least $D_j\delta_k/2048$ on that side. If this floor exceeds one there is no such hit. Taking $(\alpha,\gamma)=(a,2)$ in (21a) bounds the expected numbers of runs and hence distinct cells of this filter by
$$
 C A^{rc} X_j. \tag{21b}
$$

**Tags and label multiplicity.** For the full bin the expected number of distinct labels in all its lists is at most
$$
 C A^{rc}\Lambda,\qquad \Lambda=N_f(D_f)+X_f. \tag{21c}
$$
In fact (21) applied in direction $f$ to the non-$f$-exceptional hits with $P$ the dyadic ceiling of $8 A^r D_f$ gives the first term. Equation (21b) with $j=f$ gives the second. Each run has a single main cell, and the union of possible lists there has bounded size. In the outer regime $v>u^{18/25}$ we may take $\Lambda=N_f(D_f)$ alone since $D_f=K_0/\delta_l$ excludes $f$-exceptions.

For a predictable filter with tag lower bound $1/(C_1 B)$, subdivide by the dyadic tag bins with $A\le C_1 B$. If $P$ is a power of two at least $8(C_1 B)^{r}D_j$, all the required divisibilities follow. There are $O(1+\log(2 C_1 B))$ such bins, hence $O(L_M)$ in applications with row corrections or placements. The arbitrarily small positive tags for general corrections can be counted directly in their own bins. Only $O(L_M)$ of these can supply a positive correction since $|d_p|\le2$ and a positive score in (13) requires $\beta_s>G/(2M)$.


## 7. Paying for placements and the larger corrections

In the following estimates, any charge for an offer is used only if that offer was drawn. Applying a pointwise inequality leaves a nonnegative martingale remainder. We can then replace the draw indicator in front of the remainder by the larger predictable indicator that the offer was available with positive weight. For multiple ways to choose the same label in a group, this requires only the indicator of their union. We will also bound variation by all future variation from a predictable first availability. This convention is essential for using (4) without conditioning on a current draw.

**Placements.** By (6) with $\kappa=1/2$ the two increment terms of (19) for a placement can be charged to $1/M+u_p/2$ and the remainders for $U_{\delta_j}(\pm z)$ multiplied by $C n_j$. Its drift then leaves at most $49/M$ outside the remainders. For coordinate $j$, first consider placements in a grouping admissible in §6, subdividing into the bounded number of bins by $\beta_t\ge1/4$. In each run the placement label is fixed. For either sign stop at the first adverse rank after the emitted entry, or at $T+1$ if absent. All steps of this run occur before the stop. At an adverse stop the signed posterior for the placement label is at most $\delta_j/4$ by (18), which applies to every earlier listed label. On no adverse stop it is at most one. Equation (4) bounds the expected sum of the one-sided remainders in that run, conditionally on its entry, by
$$
 C L_M\big(\delta_j + p_\sigma\big),
$$
where $p_\sigma$ is its conditional weak-record probability. Stopping intervals for different runs may overlap. For each run we use the nonnegative sum over an interval containing its own steps. We do not add the overlapping intervals and telescope them as one interval.

Use three bounds for the remainders. We omit a common factor $C L_M$.
* For either $j$ group the non-$j$-exceptional hits at $P\asymp D_j$ with a sufficiently large fixed multiplier. Apply (21) to the preceding display. For $j$-exceptional hits charge both remainders of each label from first such availability through $T+1$ by (4) and $U_{\delta_j}\le C L_M$, counting labels by (21b). The result is
$$
 P_j^{\rm own}=n_j\delta_j N_j(D_j)+n_j X_j .
$$
* In direction $f$ we can group all hits at the wider spacing $P\asymp K_0uv$ by (12a). The result by (21) is $P_f^{\rm wide}=n_f\delta_f N_f(K_0uv)$.
* In direction $l$ we can also charge both remainders of each label from first availability through $T+1$ and use (21c). This gives $P_l^{\rm full}=n_l\Lambda$.

Number the three interpolation intervals in (12) from left to right, assigning a shared endpoint to the earlier one. For $v>u^{18/25}$ use the same choice as for interval 3. With the same common factor omitted, the placement bounds used are
$$
 (P_f^{\rm own},P_l^{\rm own}),\qquad
 (P_f^{\rm wide},P_l^{\rm own}),\qquad
 (P_f^{\rm wide},P_l^{\rm full}).
 \tag{22}
$$

**General corrections and distant row corrections.** For a past source tagged in $(1/(2A),1/A]$, a positive-weight general correction has $-d_p\ge A G/M$. Include also a positive-weight row correction from (14) with $A$ the scale of that offer and $R\ge A G$. Its tag lies in at most a constant number of bins comparable to $A$, and (16) gives $-d_p\ge A G/(16M)$. In both cases the pointwise inequality
$$
 |b|\le \lambda+b^2/(4\lambda),\qquad\lambda=A G/(64M)
$$
for each increment absorbs the two linear terms into the negative drift. For each label that has ever been listed in the indicated source bins, bound the sum of its subsequent squared increments by (4) for $F(z)=z^2$, starting at its first such occurrence. The expected cost of both coordinates is at most two times the probability of that occurrence before multiplying by $C M/(A G)$. The expected number of such labels is at most $C A^{rc}\Lambda$ by (21c). The bound summed over dyadic $A$ is
$$
 C (M/G) \Lambda, \tag{23}
$$
since $rc<1$. At $v>u^{18/25}$ all row offers have $R\ge A G$.

## 8. Paying for the remaining row corrections

Assume $v\le u^{18/25}$. Consider a positive-weight row correction along $j$ at offer scale $A$, with $A^{r}D_j\le R<A G$. Write $k$ for the other coordinate. We must pay the martingale variation of the offered old label in coordinate $k$, even if it has never been sampled before.

### 8.1. Splitting the cost and grouping the hits

The row condition implies $|Z_{p,j,t}|\ge\delta_j/8$. Use (6) with $n=n_j/R\ge1$ and a sufficiently small fixed $\kappa$, for instance $1/1000$. Here (16) gives $-d_p\ge R |Z_{p,j,t}|/(2n_j)$. Therefore the linear term of (6) costs less than half the available negative drift. Use the remaining half for the linear term in
$$
 |\Delta Z_{p,k,t}|\le R/(64M)+16(M/R)|\Delta Z_{p,k,t}|^2 ,
 \tag{24}
$$
by (16). Use (24) for $|\Delta Z_{p,k,t}|\le\delta_k$. For larger jumps use $|\Delta Z_{p,k,t}|\le |\Delta Z_{p,k,t}|^2/\delta_k$. For a fixed pattern there are $O(n_f n_l)$ possible offered labels, including neighboring shapes. Thus by (4) the total large-jump cost per pattern for either choice of $k$ is $O(n_f n_l/\delta_k)=O(M^2)$. This charge is taken once, before any subdivision, bounding the draw indicator by one.

Fix the pattern, $j,A$ and dyadic $B$ with $B\le (R/D_j)^{1/r}<2B$. Then
$$
 A\le B,\qquad B^{r}D_j\le R<\min(4B^{r}D_j,A G),\qquad
 \beta_t\ge 1/(8B),\quad \beta_s\ge 1/(4A).
 \tag{25}
$$
In particular this hit is itself a positive-quality occurrence of this pattern. Use a separate predictable filter for each **signed index difference** $i_{j,t}-i_{j,s}$. There are at most $C(B/A)^{r}$ possibilities by the divisibility in (14). Also fix which of the bounded list slots is used and the bounded subcell offsets at the source needed to determine its label. More precisely, the source main cell is the current cell shifted by the negative signed index difference in coordinate $j$. At any neighboring shape a source main index determines the neighboring index up to at most two choices on each axis. Thus once those offsets are fixed, the current main cell determines the offered label $p$. Include a hit if there is some such earlier source making the specified offer with positive weight. Multiple sources for the same label and hit cost no additional factor. All these filters are known before the action draw.

Subdivide into the $O(L_M)$ possible current tag bins as in §6 using (25).

### 8.2. The targeted coordinate

The remainder in (6) has coefficient $C n_j/R$. If $R\ge A\delta_j G$, this is at most $CM/(A G)$. As with (23), pay all subsequent remainders from first listing in a comparable source bin. Using $U_{\delta_j}\le C L_M$, this contributes at most (23) times $C L_M$.

Suppose $R<A\delta_j G$. Apply §6 in axis $j$ to the offset filters in §8.1. Use $P$ the dyadic ceiling of $K_0 B G$. Thus $P\ge K_0/\delta_k$ and $P\ge 8(8B)^rD_j$ by (12a) and $B^rD_j\le R<AG\le BG$. No exceptional deletion is needed. For each sign $\sigma$ stop at the first adverse emitted rank or at $T+1$. At any such adverse hit $t'$ the price $p$ offered at the run's first hit is still in the list of a previous source satisfying (25). By (17), $d_p(x_{t'})\ge-8 B G/M$. Its $k$ displacement is at most $5/n_k$. Its $j$ displacement has adverse sign and magnitude at least $(P-R-5)/n_j$. Consequently
$$
 \sigma Z_{p,j,t'}\le
 \frac{8BG\delta_j+5n_j/n_k}{P-R-5}\le \delta_j/4 .
$$
Here $R<BG$, $G\ge1/\delta_k$ and $K_0=2^{16}$. As for placements, (4) and (21) therefore cost at most $C L_M\delta_j N_j(BG)$ per offset and current tag bin for the one-sided remainders. Multiplying by $C n_j/(B^rD_j)$ and the $C(B/A)^r$ offsets leaves $C n_j/(A^rD_j)$ as the coefficient. Sum over $B<(A\delta_j G/D_j)^{1/r}$ using $c>0$, then over $A$ using $c/r-r<0$. We obtain
$$
 C L_M^2 \frac{n_j\delta_j}{D_j}
 N_j\left(G(\delta_j G/D_j)^{1/r}\right).
 \tag{25a}
$$
A nonempty range requires $\delta_j G>D_j$. When the range is empty we may still use this nonnegative expression, extending the monomial (20) to all positive arguments for this convention.

### 8.3. The transverse coordinate at the new location

Put
$$
 W=\max\{ B^rD_k,\ B^rD_j n_k/n_j,\ B\delta_k G\}.
$$
For each $b$ of (7) and each sign $\sigma$, use the following further filter. When $b\ge2\delta_k$ require $\sigma Z_{p,k,t}\ge b/2$. When $b<2\delta_k$ impose no additional condition. For the small jumps under consideration, the proof of (7) still works with just the retained terms. Indeed for its chosen $b,\sigma$ the larger signed endpoint is at least $b$ and the jump is at most $\delta_k$. Thus the pre-action signed value is at least $b/2$ when $b\ge2\delta_k$. After this pointwise comparison the large-jump exclusion and the action indicator can both be dropped from the nonnegative remainders.

Apply (21) to the resulting filter **at the current location in axis $k$**, with $P$ the dyadic ceiling of $\max(2^{12}W/b,K_0/\delta_j)$. This grouping permits all hits since also $P\ge8(8B)^rD_k$. In each run the offered old price is fixed. At the first hit of this run choose the earliest qualifying source $s$. It satisfies (25) and remains an earlier source at every later hit in the filter. At the first later adverse rank for sign $\sigma$ on axis $k$, say at $t'$, (17) applied to this same $s$ gives $d_p(x_{t'})\ge-8 B G/M$. Indeed (25) also holds for the current tag at $t'$ and $A\le B$. The $j$ cell of $x_{t'}$ is the $j$ cell of the run, displaced from the source, and the $k$ cell has moved at least $P$ from the source in the adverse direction. Therefore
$$
 \begin{split}
 |x_{t',j}-p_j|&\le(4B^{r} D_j+5)/n_j,\\
 -\sigma (x_{t',k}-p_k)&\ge(P-5)/n_k,\\
 \sigma Z_{p,k,t'}&\le
 \frac{8B\delta_k G+(4B^{r}D_j+5)n_k/n_j}{P-5}
 \le b/4 . \tag{26}
 \end{split}
$$
Here $B\delta_k G\le W$ and $D_j\ge K_0$. The second inequality follows from (10) also for a clipped price. The general test (13) is what permits the nonzero transverse offset. The last line uses $8B\delta_k G\le 8W$, $(4B^{r}D_j+5)n_k/n_j\le (4+5/K_0)W$ and $(P-5)b\ge(4096-5/K_0)W$.

Apply (4) to $F_b(\sigma Z_{p,k})$ from this emission to that stop or to $T+1$. The terminal function is zero at an adverse stop by (26), and at most $4b$ on success. The conditional expected total of these nonnegative remainders over the run is at most $4b p_\sigma$. When $b\ge2\delta_k$, optional sampling of the signed posterior itself gives $b/2\le b/4+p_\sigma$, hence $p_\sigma\ge b/4$. When $b<2\delta_k$, the regular floor $3\delta_k/4$ already implies this. The regular two-sided floor comes from the **current** witnesses at (11) or the singleton alphabet. The extra one-sided floor for larger $b$ comes from the selected **old** label by (26). Both use the same filtration.

We have two ways to pay. First fix $j,A,B,b$ as above, one sign and a current tag bin. For one offset and subcell filter we have just bounded the remainders by $4b$ times the success probability. With the floor $b/4$, equation (21a) bounds the expected total by
$$
  C b^{2-\gamma} N_{k,\alpha}(P).
$$
Choose $(\alpha,\gamma)=(a',b')$ when the maximum defining the unrounded $P$ is attained by $2^{12} B\delta_k G/b$. Otherwise use $(a,2)$. The displacement multiplicity $C(B/A)^r$ cancels $B^{-r}$ from the coefficient in (24). Allowing all current tag bins thus gives the following bound per $j,A,B,b$.
$$
 C L_M\frac{M}{A^rD_j}\, b^{2-\gamma} N_{k,\alpha}(P).
 \tag{26a}
$$

Second, for the very same $j,A,B,b$ we can **omit all filters** after bounding each nonnegative remainder by all future remainders of its label starting at first listing in a source bin comparable to $A$. A label needs to be counted only once, no matter how many offsets or later hits use it. Since $0\le F_b\le4b$, (4) and the distinct label count of §6 yield, with the coefficient from (24), the alternative
$$
 C \frac{M}{B^{r}D_j}\, b A^{rc}\Lambda.
 \tag{26b}
$$
This argument is applied to the union of available offers for each label before any splitting by offsets. Both estimates concern the same sum, with the draw indicator bounded by availability. In particular (26b) has a factor $b$ even when $b$ is very small.

Use (26b) when $b A G\le B^{r}D_j$. For each $A,B$ the sum of these $b$ is at most $2 B^{r}D_j/(A G)$. There are $O(L_M)$ possible $B$ at each $A$. Summing over $A$ using $rc-1<0$ gives at most (23) times $C L_M$.

Otherwise $B<(b A G/D_j)^{1/r}$. Use (26a) on these bands. Put
$$
 W_j^*=\max\{D_k G/D_j,\, G n_k/n_j\},\qquad
 W_j'=\delta_k G (G/D_j)^{1/r}.
$$
When the pair is $(a,2)$, the first two terms defining $W$, after division by $b$, are at most $A W_j^*$. Also $1/\delta_j\le G n_k/n_j$ since $G\ge1/\delta_k$. Thus $P\lesssim A W_j^*$. For $(a',b')$ instead $P\lesssim A^{1/r} b^{1/r-1} W_j'$. The net power of $b$ in these bounds for (26a) is respectively zero or $2-b'+c(1/r-1)=61/50000>0$. There are at most $C L_M$ bands in this range since $B\ge A$, $r\ge1$ and $b>D_j/G$. The number of possible $B$ is also $O(L_M)$. Finally $c-r<0$ and $c/r-r<0$ make the $A$ sums convergent. The new contribution, in addition to the multiple of (23) just noted, is
$$
 C L_M^3\,\frac{M}{D_j}
 \left[N_{k,a}(W_j^*)+N_{k,a'}(W_j')\right].
 \tag{27}
$$
In (27) and below, evaluating the same monomial as in (20) for any positive argument is understood. These estimates cover repeated corrections at the same position or to the same label. They use no independence between axis records.

## 9. All shapes, minimax, and the exponent

Use the unit $P_0=m\delta_f N_f(1)=M^{2+h}/(v u^{2-t_0})$. Thus the budget in these units is $v u^{2-t_0}$. Ignore fixed numerical factors and powers of $L_M$ until after the comparison. For $v\le u^{18/25}$ write
$$
 y_f=0,\quad y_l=y,\quad d_f=d,\quad d_l=e,\quad
 \nu_j=(2+t_0)y_j,\qquad \frac{N_j(1)}{N_f(1)}=u^{\nu_j}.
$$
Put
$$
 \chi_j=\nu_k+(a+2-2q)(1+y_k)-2d_j+
 c\max\{d_k,1+y_j,g-d_j\},\quad
 \lambda=\max(cd,\chi_f).
$$
Then $X_j/N_f(1)\asymp u^{\chi_j}$ and $\Lambda/N_f(1)\asymp u^\lambda$. These follow by (20) and (21b)–(21c) since $\delta_j=u^{-1-y_j}$. For $w_j(\alpha)=2-d_j+\nu_k+(\alpha-2q)(1+y_k)$ the entries in the table are obtained by substitution. Each entry is an exponent of $u$ in units of $P_0$.
$$
\begin{array}{c|l}
\text{term}&\text{exponent}\\\hline
(23)&2-g+\lambda\\
 P_j^{\rm own}&\max\{t_0 y_j+c d_j,\ 1-y_j+\chi_j\}\\
 P_f^{\rm wide}&c(1+y)\\
 P_l^{\rm full}&1-y+\lambda\\
(25\mathrm a)& t_0 y_j-d_j+c\left(g+(g-1-y_j-d_j)/r\right)\\
(27),\,W_j^*&w_j(a)+c\max\{d_k+g-d_j,\,g+y_j-y_k\}\\
(27),\,W_j'&w_j(a')+c\left(g-1-y_k+(g-d_j)/r\right)
\end{array}
$$
Use (22) to select the two placement bounds. Expand every maximum into its branches and check each branch. This yields 20, 17 and 17 affine expressions on intervals 1, 2 and 3 respectively. For example, the first four always come from (23), including all three branches inside $\chi_f$. The last eight always come from the last three rows for both choices of $j$. At each endpoint the smallest slack, defined as $2-t_0+y$ minus the respective exponent, is as follows.
$$
\begin{array}{c|c|c}
 \text{interval}& y&\text{minimum slack}\\\hline
1&0&3/10000\\
1&1/5&11483/1000000\\
2&1/5&11483/1000000\\
2&29/50&17589/2000000\\
3&29/50&17589/2000000\\
3&18/25&287/62500
\end{array}
$$
This proves the budget on all three intervals, including the endpoints. When $u=1$ in these intervals we have $v=1$ and the comparison holds directly. For $v>u^{18/25}$ there are no terms from §8. Use interval 3 in (22) with $\Lambda=N_f(D_f)$ as allowed in §6. The factors are $(uv)^c$ and $(u/v)(uv)^c$, the second also covering (23). At $v=u^{18/25}$ their exponent slacks are $17787/62500$ and $287/62500$ respectively. For larger $v$ the two ratios to the budget decrease since their $v$ powers are $c-1$ and $c-2$.

Equation (19) and the number of patterns now give, for every prior on the opponent tables, a behavioral response with expected score at most
$$
 C\left(T/M + M^{2+h}(1+\log(2M))^8\right).
 \tag{28}
$$
The power eight is a convenient overestimate. The tag subdivisions in the transverse argument cost one logarithm, the local variation estimates cost at most one in their respective terms, and the pattern count costs two. The distance and band sums in §8 cost at most two more logarithms. The large jumps contribute only $O(M^2)$ per pattern. All estimates are uniform in the prior.

The catalogue was fixed before the prior. Use the finite matrix of pure policies on these histories. The forecaster may use its own past labels, the opponent sees only physical reports and outcomes. Sampling the forecaster's entire behavioral tape in advance represents the response as a row mixture. For clarity, if the convex hull of the row vectors in payoff space were disjoint from the box of coordinatewise upper bounds $b$ given by (28), minimize squared distance to the box over this compact hull at a vector $v'$. The nonzero nonnegative vector $(v'-b)_+$ then has scalar product with every row at least its scalar product with $v'$, by the one-sided derivative on line segments. Normalizing gives a prior with every row payoff strictly above $b$, a contradiction. Thus one mixture works against every pure table, and against any independently randomized adaptive opponent by first fixing its private tape. This argument uses no randomization shared with the opponent.

All inequalities involving $h$ needed for this argument persist if $h$ decreases sufficiently little. This follows from (1a), the strict endpoint and slope margins, $rc<1$, $c<r$, and the positive margin $2-b'+c(1/r-1)>0$ in §8. At $(a,2)$ the corresponding exponent is zero identically. The shape inequalities (12a) are independent of $h$. For example the verifier also checks all margins at $h_0=40609/100000<h$. Thus (28) holds with $M^{2+h_0}$ in place of $M^{2+h}$. For sufficiently large $T$ take the largest dyadic $M\le T^{1/(3+h_0)}$. This yields
$$
 V_3(T)\le C T^{1-1/(3+h_0)}(1+\log(2T))^8.
$$
For bounded smaller horizons use $C_T\le2T$ and enlarge $C$. Since $h_0<h$, this implies (1) and the strict exponent claim. The rational comparisons are
$$
 \frac{706409089574586}{10^{15}}<\frac{24061}{34061}<\frac{706409089574587}{10^{15}},
 \qquad \frac{708}{1000}-\frac{24061}{34061}=\frac{13547}{8515250}>0 .
$$
This proves the theorem. $\square$

### Numerical assumptions and verification boundary

For (1a) use $\pi>314159/100000$ and the alternating cosine series through the positive term of degree 12 at $314159h/100000$. That argument is below $3/2$, the tail after degree 12 is negative and the square of this positive rational upper sum is below $(1-1/\alpha)(1-1/\gamma)$ for all three pairs. The same test works with $h_0$. The lower bound on $\pi$ follows by the alternating arctangent series in $\pi=16\arctan(1/5)-4\arctan(1/239)$. For the identity, twice and four times the first angle have tangents $5/12$ and $120/119$. Subtracting the second angle from four times the first gives tangent one in the first quadrant. All checks use rationals. The verifier checks finite constants, inequalities and examples of the bookkeeping. The general word, martingale, fixed-point and minimax arguments are analytical.

