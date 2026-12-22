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
 h=2039/5000.
 \tag{1}
$$
In fact the limsup polynomial power is **strictly less than**
$12039/17039<70656/100000$. The strictness follows from uniform slack as explained in §9.
The same conclusion holds for an exponent defined as the infimum of pure upper powers. The bound is existential. No efficiency or sharpness claim is made.

**Status.** Proved under the assumptions just stated. We do not infer the stronger targets $7/10$ or $69/100$ from (1).

The main change from W17 (the supplied multiclass reference) is to track the posterior of the **terminal sign of the observed balance** of every price. A finite fixed point makes these posteriors available to a response against a prior. If we use an old price on a request at a new location, the martingale variation at that price can be bounded using future tests at the new location. On the same history, a stronger test at an old price controls transverse variation even though the price is off the new coordinate line. Within each band of posterior sizes, a convex function bounds the expected sum of its Taylor remainders and vanishes at adverse stops. We can choose which property to use separately in each band and each correction range. The resulting estimates use two unequal scalar moments in addition to a symmetric one. This changes the reserve cost. In particular the effective range for the ordinary rank test and the threshold for paying a full reserve are different powers. Neither the aligned-word comparison nor the factorized positive invoice relaxation of the supplied W25 analysis gives such a test.

**Dependency map.** Section 2 gives the scalar estimates used below, with a proof so that no external pressure theorem is needed. Section 3 supplies the martingale inequalities and the finite fixed point. Sections 4–5 construct a continuous rule on the finite history tree and obtain a consistent law. Section 6 bounds the number of hits at each scale under that law. Sections 7–8 pay for actual placements and corrections. Section 9 performs the shape calculation and finite minimax step. The scalar Gaussian and weak-record arguments and the coloring in two dimensions are adaptations of W17 §§2, 8–9. Only elementary finite minimax, elementary analysis, and the lemmas proved here are needed.

Throughout, $C$ may increase from one bound to the next. The symbols $\lesssim$ and $\asymp$ allow constants independent of the horizon, mesh, prior, word law, activation scales and cell sizes. Dyadic numbers here are powers of two with integer exponent. The constants may depend on the fixed design parameters. We set
$$
  q=7/5,\quad a=299/250,\quad a'=123/100,\quad b'=1777/1000,\qquad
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
The three tails are continuous and finite by the expected range and tend to zero. Moreover, $A(0),B(0)\ge d$ by the nearest neighbors; no lower bound on $J(0)$ is used. A threshold $s$ there has bills $A(s)$ or $B(s)$ and increases $\mathcal P$ by $J(s)$, since exactly the unblocked completed runs that get blocked there are lost. Removal decreases or preserves $\mathcal P$. These integrations use translation in $w$ for fixed increments and Tonelli for nonnegative Borel integrands.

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

A **pattern** consists of the chart, the main shape, a pair of signs for its candidate placement, the two neighboring shapes just described, and a pair of witness corner labels specified by signs at each neighboring shape (omitted for a coordinate at the automatic lower boundary there). Enumerate in advance all such combinations of chart, main shape, neighboring shapes and signs, requiring the pairwise size ratios above. No coloring or guess is used to delete patterns. A pattern records shapes and signs within a chart, without any cell indices. On occurrence at $x$ the pattern supplies a list of at most five labels, using that occurrence's actual cells. All these labels have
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

For $v\le u^{7/10}$ define $y=\log_u v$, with $y=0$ if $u=1$. Define $d,e,g$ by linear interpolation of the consecutive rows in this table. The letters $d,e,g$ without subscripts in this table refer only to exponents of $u$.
$$
\begin{array}{c|ccc}
 y& d&e&g\\\hline
 0&1&1&2\\
 7/40&47/40&363/400&383/200\\
 7/10&17/10&557/1000&1703/1000
\end{array} \tag{12}
$$
Use $D_f=K_0u^d$, $D_l=K_0u^e$, $G=K_0u^g$, $r_f=1$, with $r_l=1$ through $y=7/40$ and $r_l=8/5$ thereafter. For $v>u^{7/10}$ use instead $D_f=D_l=G=K_0uv$ and $r_f=r_l=1$. We have
$$
 D_f\ge K_0uv,\qquad D_j\ge K_0,\qquad
 \delta_j G\le D_j\le G,\qquad G\le D_f D_l. \tag{12a}
$$
Indeed $d\ge1+y$, $e>0$, $g-1\le d\le g$, $g-1-y\le e\le g$ and $g\le d+e$ hold at the three rows. The general correction threshold $G$ is measured against $-M d_p(x)$. The two $D_j$ are measured in cells. In particular $D_l$ is allowed to be smaller than $u$. Section 6 will separately count occurrences where a transverse term obstructs a row test.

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
 S_j(A)=2^{\lceil\log_2(A^{r_j}D_j)\rceil}.
$$
This leaves only finitely many scales since $A^{r_j}D_j\le R<M$. Define
$$
 H=\max(0,\min(1,2-1024 |z_{p,k,t}|/(R\delta_k))).
$$
The row score is
$$
 (R/D_j)^{1/r_j}J(A\beta_s)L(-8\epsilon z_{p,j,t}/\delta_j)H. \tag{14}
$$
When $j=f$, $R\ge D_f\ge K_0/\delta_l$ makes $H=1$ automatically.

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
* For a positive-weight row correction at scale $A$, $1/4<A\beta_s<2$, $R\ge A^{r_j}D_j$, $-\epsilon z_{p,j,t}\ge\delta_j/8$ and $|z_{p,k,t}|\le R\delta_k/512$. By (10) the displacement in the indicated direction from $p_j$ is at least $(R-5)/n_j$, and the other displacement is at most $5/n_k$. Hence
$$
 -d_p(x_t)\ge (R-5)|z_{p,j,t}|/n_j-5R/(512M)
 \ge R |z_{p,j,t}|/(2n_j)\ge R/(16M). \tag{16}
$$
If $B$ is dyadic with $B\le (R/D_j)^{1/r_j}<2B$, then $B\ge A$, $F_t<4B$ and $\beta_t\ge1/(8B)$.
* If $\beta_t\ge1/(C_1 B)$ then $F_t\le C_1 B$. For every past source with $\beta_s\ge1/(C_2 B)$, (13) gives
$$
 d_p(x_t)\ge -\max(C_1,2C_2) B G/M. \tag{17}
$$
Indeed for a larger scalar in (13) the ramp is one. This holds regardless of the two cell locations.
* If both tags lie in $(1/(2A),1/A]$ and the two main cells agree off $j$, a difference $R$ divisible by $S_j(A)$ with $R> (2A)^{r_j}D_j$ forces
$$
 -\epsilon z_{p,j,t}\le \delta_j/4 \quad\text{or}\quad
 |z_{p,k,t}|>R\delta_k/1024. \tag{18}
$$
Otherwise the two factors following $J$ in (14) are one, as is the tag factor, contradicting $F_t<2A$. This applies to every label of the earlier list. The second alternative is impossible for $j=f$.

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

**Exceptional hits.** Mark a hit exceptional if there is any earlier hit $s$ of this bin with the same $f$ index, $R=|i_{l,t}-i_{l,s}|\ge A^{r_l}D_l$, and some price $p$ of its list satisfying $|Z_{p,f,t}|>R/(1024u)$. There is no requirement of a row offer actually being drawn. This test uses only pre-action information. At ordinary (nonexceptional) hits the second alternative of (18) is excluded also for $j=l$.

**Grouping.** Use any subset of hits defined by pre-action information, allowing exceptional ones when $j=f$ and requiring ordinary ones when $j=l$. Choose a power of two $P\ge 8 A^{r_j}D_j$, so it is divisible by $S_j(A)$. Group by the other main cell and the residue of $i_j$ modulo $P$. In one group emit a rank $1+\lfloor i_j/P\rfloor$ at the first hit and whenever it changes. Call the hits for one emission its run. Reveal the full pre-action history at that first hit. Selection and compression are known then. In a run the main cell is fixed.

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

**Counting exceptional hits in the fine direction.** For any pre-action filter of exceptional hits of this bin group along $f$ with $P$ the dyadic ceiling of $2^{16} A D_f$. At an emission take the earliest qualifying source and a qualifying price by fixed ties, and choose $\sigma$ with $\sigma Z_{p,f,t}>R/(1024u)$. At its first adverse $f$ hit $t'$ within this grouped word, the $l$ index is that of the emission and the $f$ index has moved by at least $P$. Apply (17) to the earlier source, with $C_1=C_2=2$, $B=A$. In particular $d_p(x_{t'})\ge-4AG/M$. By (10),
$$
 \sigma Z_{p,f,t'}\le \frac{4AG/u+(R+5)v}{P-5}
 \le \frac{R}{2048u}.
$$
The last comparison uses $G\le D_fD_l$, $R\ge D_l\ge K_0$, and $uv\le D_f/K_0$. Optional sampling gives weak probability at least $R/(2048u)\ge D_l/(2048u)$ on that side. When the latter lower bound exceeds one, no exceptional hit exists. Thus with $(\alpha,\gamma)=(a,2)$, equation (21a) bounds the expected number of exceptional runs by
$$
 C X(A D_f),\qquad X(P)=(u/D_l)^2 N_{f,a}(P).
 \tag{21b}
$$
Consequently the same bound holds for the expected number of distinct main cells in the filter.

**Tags and label multiplicity.** For the full bin, (21) with $j=f$ bounds the expected number of distinct labels in its lists by $C N_f(A D_f)$, taking $P$ the dyadic ceiling of $8 A D_f$. Each run has a single main cell and the union of all possible lists there has bounded size. For a predictable filter with tag lower bound $1/(C_1 B)$, subdivide by the dyadic tag bins with $A\le C_1 B$. If $P$ is a power of two at least $8(C_1 B)^{r_j}D_j$, all the required divisibilities follow. There are $O(1+\log(2 C_1 B))$ such bins, hence $O(L_M)$ in applications with row corrections or placements. The arbitrarily small positive tags for general corrections can be counted directly in their own bins. Only $O(L_M)$ of these can supply a positive correction since $|d_p|\le2$ and a positive score in (13) requires $\beta_s>G/(2M)$.


## 7. Paying for placements and the larger corrections

In the following estimates, any charge for an offer is used only if that offer was drawn. Applying a pointwise inequality leaves a nonnegative martingale remainder. We can then replace the draw indicator in front of the remainder by the larger predictable indicator that the offer was available with positive weight. For multiple ways to choose the same label in a group, this requires only the indicator of their union. We will also bound variation by all future variation from a predictable first availability. This convention is essential for using (4) without conditioning on a current draw.

**Placements.** By (6) with $\kappa=1/2$ the two increment terms of (19) for a placement can be charged to $1/M+u_p/2$ and the remainders for $U_{\delta_j}(\pm z)$ multiplied by $C n_j$. Its drift then leaves at most $49/M$ outside the remainders. For the fine coordinate at all positive-weight placements, and for the other coordinate at ordinary positive-weight placements, apply (21) with $P\asymp D_j$, using $\beta_t\ge1/4$ and a fixed sufficiently large dyadic multiplier. In a run the placement label is fixed. For a given sign stop at the first adverse rank after the emitted entry, or at $T+1$ if absent. All the steps of this run occur before the stop. At an adverse stop the signed posterior for the placement label is at most $\delta_j/4$ by (18), which applies to every earlier listed label. On no adverse stop it is at most one. Equation (4) therefore bounds the expected sum of the one-sided remainders in that run, conditionally on its entry, by
$$
 C L_M\big(\delta_j + p_\sigma\big)
$$
where $p_\sigma$ is its conditional weak-record probability. We need only an upper bound from an interval containing all the steps of the run. Such intervals for different runs may overlap. No disjointness of the enlarged intervals is used. For the $l$ coordinate of exceptional placements, bound all the remainders for each distinct placement label from its first such availability through $T+1$ by (4) and $U_\delta\le C L_M$, using (21b) to count these labels. For $v\le u^{7/10}$ the resulting bound per pattern, excluding the per-round term, is
$$
 C L_M\left(\sum_{j=1,2} n_j\delta_j N_j(D_j)+n_l X(D_f)\right). \tag{22}
$$
For $v>u^{7/10}$ retain the fine-coordinate bound and for coordinate $l$ use instead $C L_M n_l N_f(D_f)$. Indeed for each distinct placement label charge both one-sided remainders from its first available placement until $T+1$ by (4), using $U_\delta\le C L_M$. Then apply the distinct label count in axis $f$. This avoids needing a successful record for that coordinate.

**General corrections and distant row corrections.** For a past source tagged in $(1/(2A),1/A]$, a positive-weight general correction has $-d_p\ge A G/M$. Include also a positive-weight row correction from (14) with $A$ the scale of that offer and $R\ge A G$. Its tag lies in at most a constant number of bins comparable to $A$, and (16) gives $-d_p\ge A G/(16M)$. In both cases the pointwise inequality
$$
 |b|\le \lambda+b^2/(4\lambda),\qquad\lambda=A G/(64M)
$$
for each increment absorbs the two linear terms into the negative drift. For each label that has ever been listed in the indicated source bins, bound the sum of its subsequent squared increments by (4) for $F(z)=z^2$, starting at its first such occurrence. The expected cost of both coordinates is at most two times the probability of that occurrence before multiplying by $C M/(A G)$. The expected number of such labels is at most $C N_f(A D_f)$ by §6. The bound summed over dyadic $A$ is
$$
 C (M/G) N_f(D_f), \tag{23}
$$
since $N_f(A D_f)/A=N_f(D_f)A^{-h}$. At $v>u^{7/10}$ all row offers have $R\ge A G$.

## 8. Paying for the remaining row corrections

Assume $v\le u^{7/10}$. Consider a positive-weight row correction along $j$ at offer scale $A$, with $A^{r_j}D_j\le R<A G$. Write $k$ for the other coordinate. We must pay the martingale variation of the offered old label in coordinate $k$, even if it has never been sampled before.

### 8.1. The targeted coordinate

The row condition implies $|Z_{p,j,t}|\ge\delta_j/8$. Use (6) with $n=n_j/R\ge1$ and a sufficiently small fixed $\kappa$, for instance $1/1000$. Here (16) gives $-d_p\ge R |Z_{p,j,t}|/(2n_j)$. Therefore the linear term of (6) costs less than half the available negative drift. Use the remaining half for the linear term in
$$
 |\Delta Z_{p,k,t}|\le R/(64M)+16(M/R)|\Delta Z_{p,k,t}|^2 ,
 \tag{24}
$$
by (16). The targeted remainder in (6) has coefficient $C n_j/R\le C n_j/(A D_j)$. Charge it over all later times from first listing in a comparable source bin for the label, just as for (23), using $U_\delta\le C L_M$ in (4). Since $\delta_j G\le D_j$, this contributes at most $C L_M (M/G)N_f(D_f)$ after summation over $A$.

### 8.2. The transverse coordinate at the new location

Use (24) only for $|\Delta Z_{p,k,t}|\le\delta_k$. For larger jumps use $|\Delta Z_{p,k,t}|\le |\Delta Z_{p,k,t}|^2/\delta_k$. For a fixed pattern there are $O(n_f n_l)$ possible offered labels, including neighboring shapes. Thus by (4) the total large-jump cost per pattern for either choice of $k$ is $O(n_f n_l/\delta_k)=O(M^2)$. This charge is taken once, before any subdivision, bounding the draw indicator by one.

Fix the pattern, $j,A$ and dyadic $B$ with $B\le (R/D_j)^{1/r_j}<2B$. Then
$$
 A\le B,\qquad B^{r_j}D_j\le R<\min(4B^{r_j}D_j,A G),\qquad
 \beta_t\ge 1/(8B),\quad \beta_s\ge 1/(4A).
 \tag{25}
$$
In particular this hit is itself a positive-quality occurrence of this pattern. Use a separate predictable filter for each **signed index difference** $i_{j,t}-i_{j,s}$. There are at most $C(B/A)^{r_j}$ possibilities by the divisibility in (14). Also fix which of the bounded list slots is used and the bounded subcell offsets at the source needed to determine its label. More precisely, the source main cell is the current cell shifted by the negative signed index difference in coordinate $j$. At any neighboring shape a source main index determines the neighboring index up to at most two choices on each axis. Thus once those offsets are fixed, the current main cell determines the offered label $p$. Include a hit if there is some such earlier source making the specified offer with positive weight. Multiple sources for the same label and hit cost no additional factor. All these filters are known before the action draw.

Subdivide into current tag bins as in §6 using (25). If $k=l$, first put aside exceptional hits of their respective bins, to be handled in §8.3. All other hits are admissible for (21) in axis $k$. Put
$$
 W=\max\{ B^{r_k}D_k,\ B^{r_j}D_j n_k/n_j\}.
$$
For each $b$ of (7) and each sign $\sigma$, use the following further filter. When $b\ge2\delta_k$ require $\sigma Z_{p,k,t}\ge b/2$. When $b<2\delta_k$ impose no additional condition. For the small jumps under consideration, the proof of (7) still works with just the retained terms. Indeed for its chosen $b,\sigma$ the larger signed endpoint is at least $b$ and the jump is at most $\delta_k$. Thus the pre-action signed value is at least $b/2$ when $b\ge2\delta_k$. After this pointwise comparison the large-jump exclusion and the action indicator can both be dropped from the nonnegative remainders.

Apply (21) to the resulting filter **at the current location in axis $k$**, with $P$ the dyadic ceiling of $2^{12}W/b$. In each run the offered old price is fixed. At the first hit of this run choose the earliest qualifying source $s$. It satisfies (25) and remains an earlier source at every later hit in the filter. At the first later adverse rank for sign $\sigma$ on axis $k$, say at $t'$, (17) applied to this same $s$ gives $d_p(x_{t'})\ge-8 B G/M$. Indeed (25) also holds for the current tag at $t'$ and $A\le B$. The $j$ cell of $x_{t'}$ is the $j$ cell of the run, displaced from the source, and the $k$ cell has moved at least $P$ from the source in the adverse direction. Therefore
$$
 \begin{split}
 |x_{t',j}-p_j|&\le(4B^{r_j} D_j+5)/n_j,\\
 -\sigma (x_{t',k}-p_k)&\ge(P-5)/n_k,\\
 \sigma Z_{p,k,t'}&\le
 \frac{8B\delta_k G+(4B^{r_j}D_j+5)n_k/n_j}{P-5}
 \le b/4 . \tag{26}
 \end{split}
$$
Here $\delta_k G\le D_k$, $r_k\ge1$ and $D_j\ge K_0$. The second inequality follows from (10) also for a clipped price. The general test (13) is what permits the nonzero transverse offset. The last line uses $8B\delta_k G\le 8W$, $(4B^{r_j}D_j+5)n_k/n_j\le (4+5/K_0)W$ and $(P-5)b\ge(4096-5/K_0)W$.

Apply (4) to $F_b(\sigma Z_{p,k})$ from this emission to that stop or to $T+1$. The terminal function is zero at an adverse stop by (26), and at most $4b$ on success. The conditional expected total of these nonnegative remainders over the run is at most $4b p_\sigma$. When $b\ge2\delta_k$, optional sampling of the signed posterior itself gives $b/2\le b/4+p_\sigma$, hence $p_\sigma\ge b/4$. When $b<2\delta_k$, the regular floor $3\delta_k/4$ already implies this. The regular two-sided floor comes from the **current** witnesses at (11) or the singleton alphabet. The extra one-sided floor for larger $b$ comes from the selected **old** label by (26). Both use the same filtration.

We have two ways to pay. First fix $j,A,B,b$ as above, one sign and a current tag bin. For one offset and subcell filter we have just bounded the remainders by $4b$ times the success probability. With the floor $b/4$, equation (21a) bounds the expected total by
$$
 C b^{2-\gamma} N_{k,\alpha}(W/b).
$$
Hereafter use the pair
$$
 (\alpha_j,\gamma_j)=
 \begin{cases}
 (a,2)&r_k\ge r_j,\\
 (a',b')&r_k<r_j .
 \end{cases}
$$
The subscript indicates the direction of the correction, while the count uses $k$. The displacement multiplicity $C(B/A)^{r_j}$ cancels $B^{-r_j}$ from the coefficient in (24). Allowing all current tag bins thus gives the following bound per $j,A,B,b$.
$$
 C L_M\frac{M}{A^{r_j}D_j}\, b^{2-\gamma_j} N_{k,\alpha_j}(W/b).
 \tag{26a}
$$

Second, for the very same $j,A,B,b$ we can **omit all filters** after bounding each nonnegative remainder by all future remainders of its label starting at first listing in a source bin comparable to $A$. A label needs to be counted only once, no matter how many offsets or later hits use it. Since $0\le F_b\le4b$, (4) and the distinct label count of §6 yield, with the coefficient from (24), the alternative
$$
 C \frac{M}{B^{r_j}D_j}\, b N_f(A D_f).
 \tag{26b}
$$
This argument is applied to the union of available offers for each label before any splitting by offsets. Both estimates concern the same sum, with the draw indicator bounded by availability. In particular (26b) has a factor $b$ even when $b$ is very small.

Use (26b) when $b A G\le B^{r_j}D_j$. For each $A,B$ the sum of these $b$ is at most $2 B^{r_j}D_j/(A G)$. There are $O(L_M)$ possible $B$ at each $A$. Summing over $A$ using $N_f(A D_f)/A=A^{-h}N_f(D_f)$ gives at most (23) times $C L_M$.

Otherwise $B<(b A G/D_j)^{1/r_j}$. For those bands use (26a). The sum in $B$ is geometric up to that endpoint since $W$ grows at least linearly with $B$ and $c>0$. There
$$
 W/b\le A^{\max(1,r_k/r_j)} b^{-\theta_j} W_j^*,\qquad
 \theta_j=\max(0,1-r_k/r_j),\qquad
 W_j^*=\max\{D_k(G/D_j)^{r_k/r_j},\,G n_k/n_j\}.
$$
The resulting power of $b$ is $2-\gamma_j-c\theta_j\ge0$. It equals zero for $r_k\ge r_j$. Otherwise it is $2-b'-3c/8=37/40000$. The number of these bands is $O(L_M)$ because $B\ge A$, $r_j\ge1$ and $b>D_j/G$ with $G$ bounded above by a fixed power of $M$ times $K_0$. Finally $c\max(1,r_k/r_j)\le8c/5<1\le r_j$ makes the $A$ sum convergent. The new contribution, in addition to the multiple of (23) just noted, is
$$
 C L_M^2\,\frac{M}{D_j} N_{k,\alpha_j}(W_j^*).
 \tag{27}
$$

### 8.3. Exceptional hits put aside in §8.2

These only arise for $j=f$, $k=l$, so $r_j=1$. For each signed offset and subcell choice the offered label is determined by the current main cell. Bound the full square variation from its first such exceptional availability through $T+1$ by (4). For each current tag bin of scale at most $8B$, (21b) bounds the expected number of contributing cells by $C X(BD_f)$. There are at most $C B/A$ offset choices and $O(L_M)$ tag bins. With the coefficient $C M/(B D_f)$ in (24), the contribution for these $A,B$ is at most
$$
 C L_M \frac{M}{A D_f} X(BD_f).
$$
Summing over $B<AG/D_f$ and then $A$ gives
$$
 C L_M\frac{M}{D_f} X(G). \tag{27a}
$$
This argument also covers multiple corrections at the same position or to the same price. No independence of axis records is used.

## 9. All shapes, minimax, and the exponent

Use the unit $P_0=m\delta_f N_f(1)=M^{2+h}/(v u^{2-t_0})$. We have $N_l(1)/N_f(1)=v^{2+t_0}$. Ignore fixed factors, $K_0$ and the common logarithm. For $v\le u^{7/10}$ each expression below is a power of $u$ in units of $P_0$. Put $p=r_l$ and $\eta=a+2-2q-2e$. Then $X(P)/N_f(P)=u^\eta$. The entries are obtained by substitution from (20), (22), (23), (27) and (27a). Both alternatives in each maximum have to fit. The explicit coefficients are
$$
\begin{array}{c|l}
\text{term}&\text{exponent}\\\hline
\text{placement }f & cd\\
\text{placement }l & ce+t_0 y\\
\text{exceptional placement }l & 1-y+\eta+cd\\
\text{general and targeted}&2-g+cd\\
 j=f,\ k=l&2-d+a-2q+(2+t_0+a-2q)y+c\max(e+p(g-d),g-y)\\
 j=l,\ k=f&2-e+\alpha_l-2q+c\max(d+(g-e)/p,g+y)\\
\text{exceptional correction}&2-d+\eta+cg
\end{array}
$$
Here $\alpha_l=a$ for $p=1$ and $\alpha_l=a'$ for $p=8/5$. All nine expressions are affine in $y$ on each interval in (12), after taking both branches. At each endpoint the smallest slack, defined as $2-t_0+y$ minus the respective exponent, is as follows. The table is exact.
$$
\begin{array}{c|c|c}
 y&p&\text{minimum slack}\\\hline
0&1&39/2500\\
7/40&1&3487/2000000\\
7/40&8/5&3487/2000000\\
7/10&8/5&17023/5000000
\end{array}
$$
This proves the budget $v u^{2-t_0}$ everywhere on these two intervals, with $u=1$ handled directly. For $v>u^{7/10}$ there are no terms from §8. Use the alternative placement bound of §7. The factors are $(uv)^c$ and $(u/v)(uv)^c$, the second also covering (23). At $v=u^{7/10}$ their exponent slacks are $15053/50000$ and $53/50000$ respectively. For larger $v$ the two ratios to the budget decrease since their $v$ powers are $c-1$ and $c-2$.

Equation (19) and the number of patterns now give, for every prior on the opponent tables, a behavioral response with expected score at most
$$
 C\left(T/M + M^{2+h}(1+\log(2M))^8\right).
 \tag{28}
$$
The power eight is a convenient overestimate. The tag subdivisions in the transverse argument cost one logarithm, the local variation estimates cost at most one in their respective terms, and the pattern count costs two. The distance sums in §8 are geometric and its extra finite band sum costs at most one more logarithm. The large jumps contribute only $O(M^2)$ per pattern. All estimates are uniform in the prior.

The catalogue was fixed before the prior. Use the finite matrix of pure policies on these histories. The forecaster may use its own past labels, the opponent sees only physical reports and outcomes. Sampling the forecaster's entire behavioral tape in advance represents the response as a row mixture. For clarity, if the convex hull of the row vectors in payoff space were disjoint from the box of coordinatewise upper bounds $b$ given by (28), minimize squared distance to the box over this compact hull at a vector $v'$. The nonzero nonnegative vector $(v'-b)_+$ then has scalar product with every row at least its scalar product with $v'$, by the one-sided derivative on line segments. Normalizing gives a prior with every row payoff strictly above $b$, a contradiction. Thus one mixture works against every pure table, and against any independently randomized adaptive opponent by first fixing its private tape. This argument uses no randomization shared with the opponent.

All inequalities involving $h$ needed for this argument persist if $h$ decreases sufficiently little. This follows from (1a), the strict endpoint and slope margins, $8c/5<1$, and the positive margin when $\theta_j=3/8$ in §8. The equality $2-\gamma_j-c\theta_j=0$ at $\theta_j=0$ holds identically. The shape inequalities (12a) are independent of $h$. For example the verifier also checks all margins at $h_0=40779/100000<h$. Thus (28) holds with $M^{2+h_0}$ in place of $M^{2+h}$. For sufficiently large $T$ take the largest dyadic $M\le T^{1/(3+h_0)}$. This yields
$$
 V_3(T)\le C T^{1-1/(3+h_0)}(1+\log(2T))^8.
$$
For bounded smaller horizons use $C_T\le2T$ and enlarge $C$. Since $h_0<h$, this implies (1) and the strict exponent claim. The rational comparisons are
$$
 \frac{706555549034567}{10^{15}}<\frac{12039}{17039}<\frac{706555549034568}{10^{15}},
 \qquad \frac{708}{1000}-\frac{12039}{17039}=\frac{6153}{4259750}>0 .
$$
This proves the theorem. $\square$

### Numerical assumptions and verification boundary

For (1a) use $\pi>314159/100000$ and the alternating cosine series through the positive term of degree 12 at $314159h/100000$. That argument is below $3/2$, the tail after degree 12 is negative and the square of this positive rational upper sum is below $(1-1/\alpha)(1-1/\gamma)$ for all three pairs. The same test works with $h_0$. The lower bound on $\pi$ follows by the alternating arctangent series in $\pi=16\arctan(1/5)-4\arctan(1/239)$. For the identity, twice and four times the first angle have tangents $5/12$ and $120/119$. Subtracting the second angle from four times the first gives tangent one in the first quadrant. All checks use rationals. The verifier checks finite constants, inequalities and examples of the bookkeeping. The general word, martingale, fixed-point and minimax arguments are analytical.


## 10. P4 six-knot refinement and audit boundary

This P4 artifact keeps the preceding theorem and does **not** claim a lower
exponent.  It refines the shape ledger with six exact knots and five priorities,
so that the interpolation can be audited at more locations without silently
using a floating-point search.  The knots are ordered tuples $(y,d,e,g)$:

\[
\begin{array}{c|cccc}
0&1&1&2\\
7/40&47/40&363/400&383/200\\
49/160&209/160&6559/8000&931/500\\
7/16&23/16&2929/4000&1809/1000\\
91/160&251/160&5157/8000&439/250\\
7/10&17/10&557/1000&1703/1000
\end{array}
\]

The priority list is
\[
 (1,8/5,8/5,8/5,8/5).
\]
The middle four rows are exact affine subdivisions of the original interval
$[7/40,7/10]$; therefore they do not alter the interpolation rule, only add
check points.  `verify_s22.py` recomputes every row at both $h=2039/5000$ and
$h_0=40779/100000$ using `Fraction`, and rejects any noncanonical rational,
changed knot, changed priority, angle failure, or negative shape slack.  The
minimum slacks remain respectively $53/50000$ and $1033/1000000$.

### 10.1. A scalar wall (why more knots cannot reach the second tier)

At the first knot, the placement row at $w=5$ has exact slack
\[
 \sigma_0=2(1+h-q).
\]
Consequently this proof template requires $q<1+h$, independently of the
number of later knots.  The symmetric scalar condition in §2 is
\[
 (1-1/q)^2>\cos^2(\pi h).
\]
For $0<h<1/2$, this implies
\[
 q>\frac1{1-\cos(\pi h)}.
\]
The two inequalities are incompatible for all $h$ below their unique crossing
(the crossing is near $0.4066$; no decimal is used in the certificate).  In
particular, $h\le2/5$ is impossible: on $0<h\le2/5$, monotonicity of cosine
makes the right-hand lower bound no smaller than its value at $2/5$, while
\[
 \cos(2\pi/5)^2>4/49=(1-1/(7/5))^2,
\]
which contradicts $q<7/5$.  The verifier establishes this last displayed
inequality with the exact alternating lower polynomial at the rational upper
angle $(22/7)(2/5)$, not with a decimal approximation.  Thus six knots (or
more knots that retain this first knot and row) can improve presentation or
local slack but cannot prove the $h<2/5$ region, hence cannot reach the
$0.7$ exponent tier through this ledger alone.

This is a **template wall**, not a lower bound for the calibration game.  A new
first-row potential, a different scalar excursion inequality, or a different
price catalogue would be needed to cross it.  We make no such claim here.

### 10.2. Poisson/exponential valley substitution is rejected

The Gaussian excursion field in §2 is not replaceable by a Poisson/exponential
valley while retaining the super-bilinear $q$ invoice.  The exact two-sided
Laplace witness has independent side hazards with
\[
 A_m=B_m=2^{-(m+1)},\qquad J_m=2^{-(2m+3)}.
\]
For the certified $q=7/5$ and $m=2$,
\[
 J_m^{5}=2^{-35}>2^{-42}=(A_mB_m)^7.
\]
Moreover the ratio $J_m/(A_mB_m)^q$ is multiplied by
$2^{2q-2}>1$ when $m$ increases.  Hence no constant independent of the
valley depth can make $J\le C(A B)^q$ for this substitution.  The exact
verifier records `FAIL_UNIFORM_SUPERBILINEAR`; this failed substitution is not
used in the theorem.

### 10.3. Off-row transfer at priority $r=3/2$

The geometric off-row witness from §8 is replayed with $B=4$ and
$B^{3/2}=8$ (an integer, so no root is evaluated).  For the knot
$(7/40,47/40,363/400,383/200)$, `verify_s22.py` checks the exact dyadic
spacing, transverse exit threshold, and all four sign choices.  The checks
use the same $K_0=65536$ and the same stopped-martingale inequalities as the
main proof.  They show that the off-row accounting transfers to a
$3/2$-priority source in this finite witness.  This is a consistency probe,
not an assertion that the global shape bound improves at $r=3/2$.

### 10.4. P2 reference audit and scope

For provenance, `refs/P2_PROOFS.md`, `refs/P2_RESULT.json`, and
`refs/P2_VERIFY.py` are byte-for-byte snapshots of the stage-2 artifacts.
The stage-2 verifier exits zero and reports $193/273<707/1000$, with 14
negative controls rejected.  Their hashes are recorded in `SHA256SUMS`.
The stage-2 f3b result is used only as a historical reference.  The separate
non-Gaussian P2 snapshot (`refs/P2_NONGAUSS_*`) independently verifies 49 kernel
subintervals, 280 tangent segments, 296 frequency subintervals, and 12 negative
controls with exact slack floors 344650, 1161798, and 37274.  Neither P2 result
is imported: the P4 certificate is recomputed independently by
`verify_s22.py`.
The three f3b review snapshots in this directory are likewise audit context;
review 3's local R3-1 wording fix (the zero-point lower bound applies to
$A(0),B(0)$, not to $J(0)$) is reflected in this proof's §2 wording.

The theorem proved remains the f3b Tier-1 bound
$V_3(T)\le C T^{12039/17039}$ (and its logarithmic inner bound).  The P4
six-knot extension is a mechanically checked refinement with an explicit
no-improvement wall.  It does not claim Tier 2, Tier 3, optimality, efficiency,
or any unproved Poisson replacement.
