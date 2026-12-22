# Multi-direction correction for exact multiclass calibration

The strongest bound is **Theorem 3 in Section 8**. It gives a ternary power strictly between $0.710295264105953$ and $0.710295264105954$. Theorem 1 gives a shorter, separately usable proof with rational ternary power $5/7$. Both use the same exact-bucket game and the scalar pressure proof of Section 2.

## 1. Claim, model and dependencies

Let $K\ge3$ be a fixed integer and $T\ge1$ a known integer. Write $d=K-1$ and
$\Delta_{K-1}=\{p\in[0,1]^K:\sum_jp_j=1\}$. At time $t$ a forecaster emits one point $p_t\in\Delta_{K-1}$ and an opponent selects one coordinate vector $Y_t\in\{e_1,\ldots,e_K\}$. They move simultaneously. Both may use the public past and independent private randomness. The opponent knows the algorithm but cannot observe the current private draw before choosing the outcome. The score and value are
$$
 C_T=\sum_{p}\left\|\sum_{t:p_t=p}(Y_t-p)\right\|_1,\qquad
 V_K(T)=\inf_{\mathcal F}\sup_{\mathcal A}\mathbb E C_T .
$$
Equality of forecasts is literal. No partial allocations are scored. For two classes the vector norm would be twice the absolute first-coordinate balance.

**Theorem 1 (proved).** Define $H=H(K)$ and $q$ by
$$
  0<H\le\tfrac12,\qquad q=\tfrac{K-2}{2}+H,\qquad
  \cos(\pi H)=1-1/q.                                                \tag{1}
$$
Then $q\ge1$ and
$$
 \boxed{\displaystyle V_K(T)\le C_K\,T^{1-1/(K+H)}
                    (\log(2T))^{2/(K+H)}.}                         \tag{2}
$$
In particular $V_3(T)\le C_3 T^{5/7}(\log(2T))^{4/7}$. The power saving over the specified comparator is
$$
 \frac{5K-1}{5K+4}-\left(1-\frac1{K+H}\right)
 =\frac{4/5-H}{(K+H)(K+4/5)}>0 ,
$$
equal to $3/133$ for $K=3$. The change in the logarithmic factor is included in (2). All constants in the forecasting bound may depend on $K$, uniformly over horizons and opponents.

Indeed the left side of the cosine equation decreases strictly on $[0,1/2]$ and the right side increases strictly. At zero the difference is positive and at $1/2$ it is nonpositive, with equality exactly when $K=3$. At a root the cosine is nonnegative, giving $q\ge1$. Thus $H=H_q$ for the scalar certificate
$$
 H_q=\tfrac12-\pi^{-1}\arcsin(1-1/q),\qquad q\ge1.                 \tag{3}
$$

**Proof map.** Sections 2–3 rederive the word and sign bounds from the supplied Gaussian argument. Sections 4–6 give the new transfer. Each placement chooses all $d$ price offsets simultaneously. A correction targets only one coordinate. Its displacement there pays for the other $d-1$ coordinates, including corrections that start a new terminal excursion. We use the actual observed balances, with a one-sided drift on every non-targeted update. This reduces the stochastic charge to order $n\log(2T)$ per visited ledger of mesh $1/n$. Section 7 audits the proposed persistent extension and the older scalar transfer independently. Sections 8–12 prove a stronger result using rectangular cells, variable correction distances and a price for opening a ledger. Section 13 records finite checks and scope. The argument is an existence proof and makes no computational complexity or priority claim.

Logarithms are natural unless the base is displayed. We use finite minimax in the following form. If for each mixture over columns some row of a finite payoff matrix has average at most $b$, a mixture over rows has every column payoff at most $b$. To see this, let $C$ be the compact convex hull of the row vectors and $D=(-\infty,b]^m$ for $m$ columns. If disjoint, choose $a\in C$ minimizing the squared distance to $D$ and set $z_j=(a_j-b)_+$. Differentiating the squared distance $\sum_j(x_j-b)_+^2$ along segments in $C$ gives $z\cdot(x-a)\ge0$ for all $x\in C$. But $z\ne0$, $z\ge0$ and $z\cdot a=b\sum z_j+\|z\|_2^2$, contradicting the premise for column weights proportional to $z$.

## 2. Scalar pressure, including the endpoint

At each reached entry of a finite random word tree on ranks $1,\ldots,N$, condition on its full entry history, including the current letter and any signals revealed by then. Denote the probabilities of all later letters being strictly larger and strictly smaller by $a,b$. Both events include the empty suffix. Write
$$
 M_q(N)=\sup\mathbb E\sum_{\rm entries}(ab)^q ,
$$
where the supremum includes repetitions, optional termination and all finite horizons. The expectation uses reach probabilities, counting each visited entry once. We prove
$$
                     M_q(N)\le N^{H_q}\qquad(q\ge1).               \tag{4}
$$

### 2.1. An excursion account on the alphabet

First take $N\ge3$. On an auxiliary probability space take centered integrable increments $X_j$ for $1\le j<N$ with $\mathbb E(X_j)_+=\mathbb E(-X_j)_+=c>0$ independent of $j$. Set $S_1=0$, $S_i=\sum_{j<i}X_j$, $Y_i'=w+S_i$. Integrate $w$ with Lebesgue measure and average over the increments. A run is a maximal nonempty consecutive set of positive heights. A completed run has a nonpositive neighbor at both ends in the alphabet. Each interior column has threshold $t_i\in[0,\infty]$, initially infinite. A block occurs at a positive height at least the threshold. Let $C$ be the integrated mean number of completed runs without a block and put
$$
                         P=(N-2)c-C.
$$
For a given interior column $i$, shifts giving a start have length $(X_{i-1})_+$, and shifts giving an end have length $(-X_i)_+$. This proves finiteness. With no blocks each completed run uses one interior start. At most one further interior start can lack a following nonpositive neighbor, and this requires both signs of height in the alphabet, with zero counted as nonpositive. Consequently
$$
 0\le P_0\le\mathbb E(\max_i S_i-\min_i S_i).                       \tag{5}
$$

Label finite thresholds plus or minus with all plus columns strictly left of all minus columns. A plus bills the integrated mass on which it is the first block of a run with a preceding nonpositive neighbor. A minus bills the mass on which it is the last block of a run with a following nonpositive neighbor. Cut between columns $k,k+1$, $1\le k<N$, separating the signs, with an empty sign class allowed. Count interior starts at or to the left of $k$ and interior ends to its right. Each plus bill uses a distinct counted start, each minus bill a distinct counted end. A completed unblocked run uses at least one counted resource and none used for a bill. The mean integrated supply is $(N-2)c$, so the total bills are at most $P$.

At a free interior column $i$ fix its height to $y>0$. The other heights are $y+S_j-S_i$. The event $E_L(y)$ means that moving left one hits a nonpositive height before leaving the alphabet with no intervening block. Use $E_R(y)$ for moving right. Write $f(y),h(y)$ for their probabilities, $A(t)=\int_t^\infty f(y)\,dy$, $B(t)=\int_t^\infty h(y)\,dy$. The tails at zero are at least $c$ by the immediate neighbors, and are finite by bounding the maximum displacement by $\sum|X_j|$. They are continuous and vanish at infinity. Inserting threshold $t$ gives bill $A(t)$ for plus or $B(t)$ for minus, increasing $P$ by exactly
$$
 J(t)=\int_t^\infty \Pr(E_L(y)\cap E_R(y))\,dy .                    \tag{6}
$$
These are precisely the formerly unblocked completed runs lost through that column. For each realization $w\mapsto y$ is a translation. All count and event integrands are nonnegative and measurable, so Tonelli applies. Removal can only decrease $P$.

### 2.2. From insertion to pressure

Assume $J\le C_0(AB)^p$ for all configurations, with $p>1/2$ and $c,C_0,p$ uniform in $N$. Set $Q=p/(2p-1)$ and choose $0<\lambda\le c$ with $C_0\lambda^{2p-1}\le1$.

Traverse a word realization. At each entry erase all old pluses except those strictly below the new rank and all old minuses except those strictly above. Let $d_0$ be the conditional probability of stopping immediately, and $u,v$ the probabilities of nonempty strictly higher and lower suffixes. Thus $d_0+u+v\le1$, $a=d_0+u$, $b=d_0+v$. Put $x=uv$. When $x=0$ skip insertion. Otherwise the current column is interior and free. By continuity choose a finite threshold with
$$
 \sqrt{AB}=\lambda x^{1/(2(2p-1))}.
$$
The right side is positive and at most $c$. Insertion costs at most $C_0\lambda^{2p}x^{p/(2p-1)}\le\lambda x^Q$. Give the block the next move's sign and discard it on equality or stopping. This lookahead labels only the auxiliary accounting. The threshold is fixed at entry. At the next entry all past lookaheads are known.

The signs stay separated. A surviving plus has all later letters strictly above its position, so all blocks to its left at insertion were plus, persist unchanged, and none can be added on that side. This freezes its left bill. For a surviving minus all later letters are strictly below it, and all blocks to its right were minus, persist unchanged and cannot be joined by any new block there. This freezes its right bill. The expected terminal bill contributed at this entry is
$$
 uA+vB\ge2\sqrt{xAB}=2\lambda x^Q.
$$
The cut bound at the end and the pathwise cost of all insertions give
$\lambda\mathbb E\sum x^Q\le P_0$. For $q\ge\max(1,Q)$, $0\le ab-x=d_0(d_0+u+v)\le d_0$ and the derivative of $z^q$ is at most $q$ on $[0,1]$. Since $\mathbb E\sum d_0\le1$ by counting actual terminal entries,
$$
                    M_q(N)\le q+P_0/\lambda.                     \tag{7}
$$
Section 7 gives the modified stopping estimate for $q<1$.

### 2.3. Gaussian increments and the two-sided bound

For $0<\varepsilon<1/2$ use centered joint Gaussians with Toeplitz covariance $G$ given by
$$
 a^\top G b=\int_{-\pi}^{\pi}\overline{\widehat a}\widehat b\,w_\varepsilon(\theta)
                   \frac{d\theta}{2\pi},\quad
 \widehat a=\sum_j a_j e^{ij\theta},\quad
 w_\varepsilon=|1-e^{i\theta}|^{2\varepsilon}.
$$
The form is real for real coefficients by symmetry and strictly positive for nonzero vectors since a nonzero trigonometric polynomial has only finitely many zeros. The common variance is positive, finite and independent of $N$. For a sum of $l$ consecutive increments its variance is at most
$$
 C\int_0^\pi \min(l^2,\theta^{-2})\theta^{2\varepsilon}\,d\theta
 \le C_\varepsilon l^{1-2\varepsilon}.
$$
Here $2\theta/\pi\le|1-e^{i\theta}|\le\theta$ on $[0,\pi]$, the geometric sum has modulus at most $\min(l,2/|1-e^{i\theta}|)$, and splitting at $1/l$ gives the last estimate. Constants with subscript $\varepsilon$ are uniform in all lengths and thresholds. If $V$ bounds the partial-sum variances then for $s>0$,
$\mathbb E\max_i |S_i|\le s^{-1}\log(2N)+sV/2$ by the exponential moment of a normal and Jensen. Taking $s=\sqrt{2\log(2N)/V}$ in (5) gives
$$
 P_0\le C_\varepsilon N^{1/2-\varepsilon}\sqrt{\log(2N)} .         \tag{8}
$$

If $a$ is supported strictly left of $b$, $\overline{\widehat a}\widehat b$ has only strictly positive frequencies. Its integral against $(1-e^{i\theta})^{2\varepsilon}$ is zero. Indeed replace $e^{i\theta}$ by $r e^{i\theta}$ in that factor, use the absolutely convergent Taylor series for $0<r<1$, then use bounded convergence as $r\uparrow1$. The ratio of the boundary factor to $w_\varepsilon$ has modulus one and absolute argument at most $\pi\varepsilon$, since the argument of $1-e^{i\theta}$ lies in $[-\pi/2,\pi/2]$ off zero. For such a ratio $z$,
$$
 |1-z\cos(\pi\varepsilon)|^2
 =1+\cos^2(\pi\varepsilon)-2\cos(\pi\varepsilon)\Re z
 \le \sin^2(\pi\varepsilon).
$$
Subtract the zero integral times $\cos(\pi\varepsilon)$ and apply weighted Cauchy–Schwarz. We obtain
$$
 |a^\top G b|\le\rho\sqrt{a^\top G a}\sqrt{b^\top G b},
 \qquad \rho=\sin(\pi\varepsilon)<1.                               \tag{9}
$$
Whitening the marginal Gaussian vectors on each side by their own inverse square roots thus gives standard marginals with cross covariance $R$ of operator norm at most $\rho$.

For these whitened vectors $U,V$ and the two side events $E,F$ we need
$$
          \Pr(E,F)\le[\Pr(E)\Pr(F)]^{1/(1+\rho)}.                 \tag{10}
$$
Here is a heat proof. Write $P_s g(z)=\mathbb E g(z+\sqrt{s}\,Z)$ for a standard normal $Z$ of the relevant dimension. Start with positive smooth bounded functions $g,k$ bounded below away from zero with bounded first and second derivatives. Set $r=1+\rho$,
$u(t,\cdot)=(P_{1-t}g^r)^{1/r}$, and define $v$ using $k$. Differentiation of the Gaussian convolution gives
$(\partial_t+\Delta/2)u=-(r-1)|\nabla u|^2/(2u)$ by the chain rule on $u^r$, and the same identity for $v$.

For a centered Gaussian $W$ of covariance $\Sigma$ and a smooth function $F(t,z)$ of the regularity above, the derivative of $\mathbb E F(t,\sqrt t W)$ at $0<t<1$ is
$\mathbb E[(\partial_t+\frac12\sum_{ij}\Sigma_{ij}\partial_{ij})F(t,\sqrt t W)]$.
Indeed differentiating gives the extra term $\mathbb E[W\cdot\nabla F]/(2\sqrt t)$, and writing $W=\Sigma^{1/2}Z$ and integrating each standard Gaussian coordinate by parts gives the formula. Derivatives on compact time subintervals are dominated by a constant times $1+\|W\|$, and the boundary terms vanish by Gaussian decay. This computation also gives the heat identity used above. For $W=(U,V)$ and $F=uv$ the resulting integrand is bounded above by
$$
 -\frac{\rho}{2}\big((v/u)|\nabla u|^2+(u/v)|\nabla v|^2\big)
       +\rho|\nabla u||\nabla v|\le0.
$$
Bounded convergence at both endpoints gives $\mathbb E[g(U)k(V)]\le
(\mathbb E g^r\,\mathbb E k^r)^{1/r}$. Apply this to heat-smoothed indicators plus a positive constant, letting both the smoothing time and constant go to zero. The event boundaries lie in finite unions of affine hyperplanes of zero marginal measure. The approximants are uniformly bounded, and for each positive smoothing time have bounded derivatives by integrability of derivatives of the Gaussian density. This proves (10).

### 2.4. Tail shifts, insertion and removal of constants

Weighted Cauchy–Schwarz on the Fourier coefficient $a_j$ gives
$|a_j|^2\le(a^\top G a)\int w_\varepsilon^{-1}d\theta/(2\pi)$. The integral $C_\varepsilon$ is finite because $2\varepsilon<1$. Taking $a=G^{-1}e_j$ gives $e_j^\top G^{-1}e_j\le C_\varepsilon$. Raise the central height from $y$ to $y+b$ for $0\le b\le1$. Shifting $X_{i-1}$ up by $b$ leaves all left heights unchanged, and shifting $X_i$ down by $b$ achieves this on the right. Under a mean shift $z$, the density ratio with respect to the centered law is
$\exp(z^\top G^{-1}X-z^\top G^{-1}z/2)$, of $L^r$ norm $\exp((r-1)z^\top G^{-1}z/2)$ by the Gaussian moment formula. Hölder with $r=1/\delta$ and $0<\delta<1$ now gives
$$
 f(y)\le \exp((1/\delta-1)C_\varepsilon/2)f(y+b)^{1-\delta}.
$$
Raise to $1/(1-\delta)$, integrate $b$ from $0$ to $1$, and bound the resulting integral by $A(t)$ for $y\ge t$, $y>0$. The right shift gives the other bound, so
$$
  f(y)\le C_{\varepsilon,\delta}A(t)^{1-\delta},\qquad
  h(y)\le C_{\varepsilon,\delta}B(t)^{1-\delta}.                 \tag{11}
$$
With $p_0=1/(1+\rho)>1/2$, equations (6), (10), (11) and Cauchy–Schwarz give
$$
 J\le\int_t^\infty(fh)^{p_0}
 \le C_{\varepsilon,\delta}(AB)^{(1-\delta)(p_0-1/2)}
       \int_t^\infty\sqrt{fh}
 \le C_{\varepsilon,\delta}(AB)^{1/2+(1-\delta)(p_0-1/2)} .
$$
For fixed $q>1$, choose $0<\varepsilon<\arcsin(1-1/q)/\pi$. Then
$p_0/(2p_0-1)=1/(1-\rho)<q$. By continuity a small positive $\delta$ makes $p=1/2+(1-\delta)(p_0-1/2)$ satisfy $Q\le q$. Equations (7)–(8) yield $M_q(N)\le C_{q,\varepsilon}N^{1/2-\varepsilon}\sqrt{\log(2N)}$ with a length-independent constant. At $N=1,2$ every entry has $uv=0$, so $(ab)^q\le d_0$ and $M_q(N)=1$ for $q\ge1$.

For any fixed finite tree of score $Z$ on $N$ ranks, replace each letter by an independent copy of another tree on $m$ ranks, using lexicographic pairs. Advance the outer tree even if an inner copy is empty. At an inner entry reveal the corresponding outer history through its entry and the current inner entry history, along with all completed histories, withholding future random choices. Each conjunction of outer and inner strict successes in the same direction suffices for the combined success, and its conditional probability factors by independence. Multiplying the two directional bounds, raising to $q$ and summing first within each copy gives a score at least the product of scores. Iteration gives $Z^k\le M_q(N^k)$. Taking $k$th roots of the uniform bound and letting $k\to\infty$ removes its constant and logarithm. Next let $\varepsilon$ increase to $\arcsin(1-1/q)/\pi$. Taking the supremum over fixed trees proves (4) for $q>1$. For $q=1$ let $q\downarrow1$ for each fixed finite tree, by continuity of each summand, before taking the supremum. This establishes (4) including $N=1$.

## 3. A deterministic sign board

At each request for a rank in $[N]$ write one sign. A plus survives through a prefix if all subsequent requests of that prefix are strictly larger, a minus if all are strictly smaller. This convention erases both signs on equality. For
$$
 \beta=1/(2q),\qquad g=1-\beta,\qquad H=H_q,
$$
there is a deterministic rule with at most
$$
                    C_q N^{H\beta}v^g                             \tag{12}
$$
survivors at every prefix of length $v$ (zero for $v=0$).

First fix a positive budget $m$. For any distribution of words of length at most $m$, a deterministic prefix policy choosing the cheaper sign under that law has expected total price at most
$$
 \mathbb E\sum\min(a,b)\le\mathbb E\sum\sqrt{ab}
 \le(\mathbb E\sum1)^{1-\beta}(\mathbb E\sum(ab)^q)^\beta
 \le m^g N^{H\beta}.
$$
Hölder uses reach weights. The sign cannot influence the input law in this matrix game. Rows are deterministic prefix policies and columns are words, including all truncations. Finite minimax gives one mixed policy with the bound on every fixed word. For each input prefix, compute the marginal sign under this mixture run on that prefix. Write the majority sign, with a fixed tie convention. If it survives on a given word then the mixture's probability of a surviving sign at this position is at least $1/2$, since the suffix test for that sign uses the word alone. Thus the deterministic price is at most twice the mixed bound on each word. This is a pointwise statement and also holds on words generated adaptively.

Restart the policy on request numbers $2^r,\ldots,2^{r+1}-1$ with budget $2^r$ for $r\ge0$. A survivor from an earlier phase survived its end. Sum the bounds over begun phases, using $\sum_{r\le\lfloor\log_2v\rfloor}2^{rg}\le v^g/(1-2^{-g})$. This proves (12) for all prefixes, including singleton alphabets.

## 4. A coupled grid on the simplex

Use (1) throughout Sections 4–6. In particular
$$
                2q=d-1+2H,\qquad 2q+2-H=K+H.                    \tag{13}
$$
Let $L=\lceil\log_2(2T)\rceil$, and take $M$ to be the largest power of two at most $(T/L^2)^{1/(K+H)}$. We first treat $T$ sufficiently large depending only on $K$, so $M$ exists and
$$
 n_0=2^{\lceil(\log_2 M)/2\rceil}\ge4dK,\qquad n_0<M.
$$
We have $\sqrt M\le n_0<2\sqrt M$ and $M^{K+H}L^2\le T$. Levels $n=n_0,2n_0,\ldots,M$ have width $h_n=1/n$. Level $M$ consists of leaves. At the other levels define the integer capacity, displacement in cells and color spacing
$$
 C_n=M n L,\qquad D_n=4d M/n,\qquad B_n=8d M/n .                  \tag{14}
$$

### 4.1. Charts, cells and physical prices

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
At a leaf use one ledger $(k,M,i)$ with $p_j=i_j/M$ for $j\in I_k$ and the same pivot convention. At first placement each nonpivot internal price deviates from $x_j$ by at most $2/n$. Therefore the nonnegative nonpivot prices sum to at most $1-1/K+2d/n\le1-1/(2K)$. Leaf rounding only decreases the sum. These are legal simplex prices. Reusing any such ledger emits its unchanged price. Ledgers sharing a physical price may be kept distinct internally. The triangle inequality bounds the score after merging them.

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

### 4.2. One transition for a candidate

For a fixed past and $x$ preview the following deterministic transition.

1. **Correction first.** Look at all used internal ledgers of this chart at all levels and all $j\in I_k$. A pair $(a,j)$ is eligible when $Z_{a,j}>1$, every other nonpivot coordinate of $x$ is in the corresponding cell of $a$, and
   $$
                    \sigma_j(x_j-p_j)\le-D_n/n .
   $$
   If any pair qualifies, choose the first in a fixed total order and reuse $a$, targeting $j$. There is no placement, count change or board write.
2. **Placement.** If none qualifies, descend the nested cells of $x$ from $n_0$. Skip each internal cell with $C_n$ previous direct placements, counted across all its signs. Stop at the first unsaturated cell or a leaf. A leaf uses its own single ledger. At an internal cell let $l$ be the new one-based ordinal of direct placements. For each $j\in I_k$ make one request on the board indexed by
   $$
             (k,n,j,i_{-j},i_j\bmod B_n,l).
   $$
   Here $i_{-j}$ consists of all other nonpivot cell indices. The board has $N_n=\lceil n/B_n\rceil$ ranks. Request $1+\lfloor i_j/B_n\rfloor$ and take its sign from (12). The $d$ signs together select (15). Count this placement once.

Previews do not change the state. The selected transition is executed once and its outcome updates all coordinates on that ledger. In particular the other coordinates of a correction do receive the real outcome. The words fed to individual boards need not be independent.

### 4.3. How many ledgers are used?

Let $A_n$ count all ledgers used at level $n$, and $P_n$ the number of direct placements there, including leaf placements. Write $R_n$ for the number of corrections at $n$, with $R_M=0$. Thus $\sum_n(P_n+R_n)=T$. A root cell has at most $2^d$ ledgers. A used nonroot cell has a saturated parent with $C_{n/2}$ disjointly counted placements. Each such parent can have at most $2^d$ children each with at most $2^d$ ledgers. Corrections use old ledgers only. Hence
$$
 A_{n_0}\le K2^d n_0^d,\qquad
 A_n\le 4^d P_{n/2}/C_{n/2}\quad(n>n_0).
$$
This yields a pathwise bound
$$
 \sum_n n L A_n\le K2^d n_0^{d+1} L
          +\frac{2\cdot4^d}{M}\sum_{n<M}P_n
       \le C_K\, T/M .                                             \tag{18}
$$
Indeed $n_0^{d+1}L\le2^{d+1}M^{(d+1)/2}L$, $(d+1)/2\le d+H$, and $T/M\ge M^{d+H}L^2$. This pays for the number of ledgers actually opened, even on highly concentrated inputs.

## 5. Obtaining one simultaneous forecast

We construct the candidate selection directly, without observing the opponent's law. Use the finite simplex lattice of denominator $F=8KT^2$. For every potential ledger $a$ of level $n$, each nonpivot coordinate $j$, each starting time $s=1,\ldots,T$, and each signed rate $\eta=\pm1/(2n)$, start one weight at 1. It suffices to list cells attainable in their chart. All chart-cell labels also give a polynomial upper bound on their number since $\sum_{n\le M}n^d$ over the dyadic levels is $O_K(M^d)$. Thus the initial total weight $U_0$ is at most $C_K T M^d$ and at least 1.

On round $t$, with past weights fixed, a candidate $x$ selects a ledger through the preview. For a monitor of $(a,j,s,\eta)$ set $m=1$ if this is ledger $a$ and $t\ge s$, otherwise $m=0$. The multiplier after observing $Y$ is
$$
                          1+\eta m(Y_j-x_j).
$$
It is positive. The change of the sum $U$ of weights is $b(x)\cdot(Y-x)$, where $b_j(x)$ sums the old weights times their signed active rates for that coordinate. Hence $\|b(x)\|_\infty\le U/2$. For any opponent mixture with mean $e$ there is a lattice $x$ within $2K/F$ of $e$ in $\ell_1$, by flooring all coordinates and distributing the leftover units. Its average change is at most $KU/F$, regardless of any jumps in $b(x)$. Finite minimax gives a single distribution on candidates with average change at most $KU/F$ against every pure outcome.

Use a fresh private draw from that distribution and commit exactly its one transition. Conditional on the full past, even including past private draws and the opponent's independent random tape, this draw is independent of the simultaneous outcome. The forecaster uses only its own state to select the distribution. Iteration gives
$$
 \mathbb E U_T\le U_0(1+K/F)^T\le U_0 e^{1/(8T)}\le 2U_0 .
$$
Markov's inequality gives $U_T\le 2U_0T^2$ except on an event of probability at most $T^{-2}$. Put $W=\log(2U_0T^2)\le C_K L$. For every suffix $s,\ldots,T$, every ledger and each monitored coordinate, let $v$ be the number of its visits in the suffix. The elementary inequality $\log(1+z)\ge z-z^2$ for $|z|\le1/2$ follows by differentiating the difference, which has derivative $z(1+2z)/(1+z)$ and value zero at zero. Applying this to both rates gives on the same event
$$
 \left|\sum_{t\ge s:a_t=a}(Y_{t,j}-x_{t,j})\right|
                \le \frac{v}{2n}+2n W .                           \tag{19}
$$
This holds simultaneously for all deterministic starts, so it also holds for any retrospectively selected terminal stretch. The empty suffix needs no estimate. All randomness in (19) is that of actual play.

## 6. Paying for every coordinate

Work on (19) and set $h=1/n$, $E_n=2n W$ for a fixed internal level $n$. For an internal ledger $a$ let $P_a$ count its placements and $R_{a,j}$ its corrections targeting coordinate $j$. Put $R_a=\sum_j R_{a,j}$.

### 6.1. A bound for the transverse changes

For every $a,j$ one has $Z_{a,j}(T)\ge-E_n$. In fact after the last correction targeting $j$ the balance is positive, since it was above one and a signed increment is at least $-1$. If there was no such correction start at balance zero. In the remaining suffix, placements and corrections targeting other coordinates satisfy (17) for $j$. Except in its clipped case, their signed drift is at least $h$ each. Equation (19) can subtract at most $h/2$ per update and $E_n$ in total beyond that. The clipped case has nonnegative signed increments pathwise.

For the whole horizon the upper side of (19) and the displacement test imply
$$
 Z_{a,j}(T)\le
 \tfrac52 h(P_a+R_a-R_{a,j})-(D_n-\tfrac12)h R_{a,j}+E_n .
$$
Sum this and the lower bounds over $j$. The coefficient of $hR_a$ on moving it to the left is
$D_n-1/2-(5/2)(d-1)\ge d M/n$ since $D_n=4dM/n$ and $M/n\ge1$. Consequently
$$
       (dM/n)\,h R_a\le \tfrac52 d h P_a+2d E_n.
$$
Multiplying by $n/(dM)$ gives $h R_a\le 5P_a/(2M)+4n^2 W/M$. Using $n^2/M\le n$, summing ledgers and levels, and using (18) gives
$$
                 \sum_{n<M} R_n/n\le C_K T/M .                    \tag{20}
$$
All transverse drifts from a correction have size at most $2h$ per coordinate. Equation (20) pays their aggregate, including their per-visit noise allowance from (19). It does not require that the transverse balances decrease.

### 6.2. Charging placements to surviving signs

Fix $a,j$. If $Z_{a,j}(T)>1$, take the greatest $s-1\in\{0,\ldots,T-1\}$ with $Z_{a,j}(s-1)\le1$, using zero initial balances. The balance stays above one at every time from $s$ through $T$. A correction targeting $j$ cannot start that stretch, since it needs pre-balance above one. A correction targeting a different coordinate can start it. Let $P^*_{a,j}$ count placements in the stretch, allowing zero. By (19) on the stretch, the upper drift bounds and $D_n>1/2$,
$$
 Z_{a,j}(T)\le 1+\tfrac52 h(P^*_{a,j}+R_a)+E_n.
$$
If $Z_{a,j}(T)\le1$, set $P^*_{a,j}=0$. Combining with the lower bound yields in both cases
$$
 |Z_{a,j}(T)|\le 1+E_n+\tfrac52 h(P^*_{a,j}+R_a).                 \tag{21}
$$

Every placement counted by $P^*_{a,j}$ has its $j$th mark surviving to the end on its own board. A later equal rank on that board would require the same cell, chart and ordinal, which cannot recur. For a plus at $i_j$, an adverse later rank on the same board would come from $i'_j\le i_j-B_n$, forcing $i_j\ge B_n$, so no clipping occurs. Its candidate satisfies
$$
 x'_j\le (i_j-B_n+1)/n,\qquad p_j-x'_j\ge (B_n-2)/n\ge D_n/n.
$$
For a minus an adverse later rank has $i'_j\ge i_j+B_n$, so
$x'_j-p_j\ge(B_n-2)/n\ge D_n/n$. The transverse cells and chart agree by the board index. The old signed balance immediately before this alleged later placement is above one. Thus some correction would be compulsory, precluding every placement, even if the selected correction concerned a different ledger. This proves strict survival. The map from charged placement-coordinate pairs to board writes is injective, since each placement writes once on each of its differently indexed coordinate boards.

At a leaf $n=M$, (19) and the rounding error give a per-coordinate upper bound on absolute terminal balance of $3P_a/(2M)+2M W$ for a leaf of $P_a$ visits. Every ledger's pivot balance is the negative sum of its other balances, since the outcome and price each sum to one. Thus the full norm is at most twice the sum of the nonpivot absolute balances. From (18), (20), (21) and the merging inequality, it remains to pay
$$
                   \sum_{n<M} \frac{1}{n}\sum_b S_{n,b},         \tag{22}
$$
where $b$ indexes the boards at a level and $S_{n,b}$ counts their survivors.

### 6.3. Summation and the exponent

The number of boards at $n$ is at most
$$
 Kd\,n^{d-1} B_n C_n =8Kd^2 M^2 L\, n^{d-1}.
$$
Empty residues may be counted. Since $n^2/M\ge1$,
$N_n=\lceil n^2/(8dM)\rceil\le 2 n^2/M$, including the singleton case. The total length of their words is $dP_n$. Apply (12) and Hölder to their lengths, with the bound interpreted as zero when $P_n=0$. We get
$$
 \frac1n\sum_b S_{n,b}
 \le C_K \frac1n(n^2/M)^{H\beta}
            (M^2 L n^{d-1})^\beta P_n^{1-\beta}
 = C_K (M^{2-H} L)^\beta P_n^{1-\beta} .                          \tag{23}
$$
The power of $n$ vanishes because $(d-1+2H)\beta=1$. There are at most $L$ internal levels. A second Hölder bound makes (22) at most
$$
 C_K (M^{2-H} L^2)^\beta T^{1-\beta}
   = C_K\frac{T}{M}\left(\frac{M^{K+H}L^2}{T}\right)^\beta
   \le C_K T/M ,
$$
using (13). This proves the same bound on $C_T$ on the good event. The score is at most $2T$ on every path, so the exceptional contribution is at most $2/T$. Finally $M>(T/L^2)^{1/(K+H)}/2$ and $L=O(\log(2T))$. For the bounded set of excluded small horizons use a fixed simplex point and increase $C_K$ using $C_T\le2T$. This proves Theorem 1. $\square$

## 7. Audit of persistent Gaussian excursions and of the scalar transfer

### 7.1. Two laws with the same scaling power

**Proposition 2.** Fix $0<\varepsilon<1/2$, $H'=1/2+\varepsilon$. Consider either the Toeplitz law with spectral density proportional to $|1-e^{i\theta}|^{-2\varepsilon}$ or the unit time increments of fractional Brownian motion with Hurst exponent $H'$. Normalize each to variance one. With the events and integrals of Section 2.1 the events have nonpositive covariance for every fixed barrier configuration. Neither law admits a bound
$$
                  J(t)\le C_0(A(t)B(t))^p                           \tag{24}
$$
for any $p>1$ with finite $C_0$ independent of the configuration, threshold and alphabet. The event analogue with $f,h$ also fails, even with an arbitrary fixed prefactor. The power $p=1/(1-\sin(\pi\varepsilon))$ fails already for three columns with no blocks.

For the Toeplitz law put $c_0=1$ and let $c_j$ be the lag-$j$ covariance. Then
$$
             c_j=c_{j-1}\frac{j-1+\varepsilon}{j-\varepsilon}
                         \quad(j\ge1).                              \tag{25}
$$
Indeed integrate the derivative of
$\sin(\theta/2)(2\sin(\theta/2))^{-2\varepsilon}\cos((j-1/2)\theta)$
on $(0,2\pi)$. The endpoint values vanish since $1-2\varepsilon>0$ and the derivative is integrable. Expanding the products of the two cosines and the two sines gives
$(j-\varepsilon)c_j+(1-j-\varepsilon)c_{j-1}=0$.
All these covariances are strictly positive. Since the factor is
$1-(1-2\varepsilon)/(j-\varepsilon)$, taking logarithms and using
$\sum_{j=1}^m1/j\ge\log(m+1)$ gives $c_m\le(m+1)^{2\varepsilon-1}$. In particular
$$
 a_m:=\sum_{j=1}^m c_j=O_\varepsilon(m^{2\varepsilon}),\qquad
 V_m:=\operatorname{Var}(X_2+\cdots+X_{m+1})
             \asymp_\varepsilon m^{1+2\varepsilon}.                \tag{26}
$$
For the variance upper bound use $V_m=m+2\sum_{j=1}^{m-1}(m-j)c_j$. For the lower bound integrate the spectral form over $0<\theta<1/m$, where a sum of $m$ successive exponentials has magnitude at least $m\cos(1)$ after removing its initial phase, and the unnormalized weight is at least $\theta^{-2\varepsilon}$. Normalization depends only on $\varepsilon$.

For genuine fractional Gaussian noise (fGn) the covariance of the underlying centered process at $s,t\ge0$ is $(s^{2H'}+t^{2H'}-|s-t|^{2H'})/2$. Taking one-step differences gives
$$
 c_j=\tfrac12((j+1)^{1+2\varepsilon}+|j-1|^{1+2\varepsilon}
                              -2j^{1+2\varepsilon}).
$$
For $j\ge1$ it is positive by strict convexity. Telescoping gives
$a_m=((m+1)^{1+2\varepsilon}-m^{1+2\varepsilon}-1)/2$ and
$V_m=m^{1+2\varepsilon}$, so (26) holds by the mean value theorem. In particular the two covariance formulas need not coincide.

### 7.2. What the phase and the sign imply

For the persistent spectral law replace the analytic factor in Section 2.3 by $(1-r e^{i\theta})^{-2\varepsilon}$. For $r\ge1/2$,
$|1-r e^{i\theta}|^2=(1-r)^2+r|1-e^{i\theta}|^2\ge |1-e^{i\theta}|^2/2$.
The resulting integrable dominant is a constant times $|1-e^{i\theta}|^{-2\varepsilon}$. The zero integral and (9) follow by dominated convergence and the same disk estimate, with the phase reversed. In particular the bound is on **absolute** correlation.

For completeness the continuous phase argument gives the same upper bound on the absolute correlation of separated linear forms of genuine fGn. Associate a coefficient vector to the step function $g$ equal to its coefficients on the corresponding unit intervals. For $\widehat g(\xi)=\int e^{it\xi}g(t)\,dt$, the covariance form is a positive constant times
$$
                    \int_{\mathbb R}\overline{\widehat g}\widehat h
                                       |\xi|^{-2\varepsilon}\,d\xi .
$$
To verify this, a prefix interval of length $s$ has squared norm proportional to
$\int |e^{is\xi}-1|^2|\xi|^{-2-2\varepsilon}d\xi$, finite at zero and infinity, scaling as $s^{1+2\varepsilon}$ by substitution. Choose the constant to give variance one for a unit interval. Norms of differences of prefixes then give the stated covariance by polarization, and linearity gives the form on all step functions here. It is positive definite since a nonzero finite coefficient polynomial is nonzero almost everywhere.

With $g$ left of $h$, the integral against $(b-i\xi)^{-2\varepsilon}$ instead of the real weight vanishes for every $b>0$. Indeed this factor equals
$\Gamma(2\varepsilon)^{-1}\int_0^\infty u^{2\varepsilon-1}e^{-bu}e^{iu\xi}\,du$
by the Laplace integral (substitution for positive real argument and analytic continuation on the right half-plane, with integrable exponential dominance on compact subsets). The product of transforms is integrable since each is bounded near zero and $O(1/|\xi|)$ at infinity, justifying Fubini. For each $u\ge0$ the inner integral divided by $2\pi$ is $\int g(t)h(t-u)\,dt=0$ by the Fourier inner product for square-integrable step functions, since the right support shifts right. Equivalently, insert $e^{-\delta\xi^2/2}$ in the integral and use the Gaussian Fourier integral to convolve the shifted $h$ with a centered Gaussian of variance $\delta$. The convolution tends to $h(t-u)$ off finitely many endpoints, bounded by $\|h\|_\infty$. Dominated convergence in $t$ against $|g|$ and in $\xi$ against $|\widehat g\widehat h|$ proves the identity. As $b\downarrow0$, domination by $|\widehat g\widehat h||\xi|^{-2\varepsilon}$ applies. The ratio of the limiting analytic factor to the real weight has argument $\pm\pi\varepsilon$. Subtraction and Cauchy–Schwarz again give (9).

At a cut, each backward height relative to the center is a negative sum of left increments and each forward height is a positive sum of right increments. All cross covariances are strictly negative by positivity of $c_j$. The side events decrease in their own relative heights. In fact lowering any heights along a successful path either produces an earlier nonpositive hit or leaves every earlier positive height below its blocking threshold. This verifies monotonicity for arbitrary fixed thresholds, including zero and infinity.

To obtain the event sign, keep the two marginal covariance matrices fixed and multiply the cross block $R'$ of the relative heights by $s\in[0,1]$. The resulting covariance is positive definite, being a convex combination of the independent and original covariances, both positive definite by the invertible triangular summations on the two sides. Smooth both decreasing indicators by an independent small Gaussian convolution, obtaining $F,G$ with nonpositive partial derivatives. For the interpolating centered Gaussian pair $(U_s,V_s)$,
$$
 \frac{d}{ds}\mathbb E[F(U_s)G(V_s)]
          =\sum_{ij} R'_{ij}\mathbb E[\partial_i F(U_s)\partial_j G(V_s)]\le0 .
$$
For this differentiation, a Gaussian density $\phi_{\Sigma(s)}$ satisfies
$\partial_s\phi=\frac12\sum_{ij}\Sigma'_{ij}\partial_{ij}\phi$, by differentiating its determinant and quadratic form. The eigenvalues on the compact segment are bounded away from zero and infinity, so the derivatives have an integrable polynomial-times-Gaussian bound. Two integrations by parts give the formula, with equal contributions from the two off-diagonal blocks. At $s=0$ the events are independent. Let the smoothing variance tend to zero as in (10). Hence $\Pr(E_L,E_R)\le f h$. Neither the phase bound nor this monotonicity argument gives a fixed negative correlation coefficient for the indicators.

### 7.3. An unblocked counterexample for every fixed power above one

Take $N=m+2$, $i=2$ and no blocks. Put $U=X_1$ and $V=-\sum_{j=2}^{m+1}X_j$. This pair has covariance
$$
 \begin{pmatrix}1&-a_m\\-a_m&V_m\end{pmatrix},
 \qquad \Delta_m=V_m-a_m^2>0.
$$
For $t\ge0$, if both $U,V\in[t+1,t+2]$, then $E_L(y)$ and $E_R(y)$ hold for all $t\le y\le t+1$ with $y>0$. A nonpositive right endpoint suffices because there are no blocks. On the square, the numerator of the Gaussian quadratic form $V_m u^2+2a_m uv+v^2$ is at most $(V_m+2a_m+1)(t+2)^2$. Thus
$$
 J(t)\ge \frac{\exp(-c_m^*(t+2)^2/2)}{2\pi\sqrt{\Delta_m}},
 \qquad c_m^*=\frac{V_m+2a_m+1}{V_m-a_m^2}
             =1+\frac{(1+a_m)^2}{V_m-a_m^2}.                      \tag{27}
$$
By the immediate left hit,
$A(t)=\mathbb E(U-t)_+\le e^{-t^2/2}/\sqrt{2\pi}$ by integrating $u$ times the standard normal density over $u\ge t$. The maximum rightward drop is bounded above by the sum of the negative parts of its $m$ increments, so $B(t)\le m/\sqrt{2\pi}$. By (26),
$a_m^2/V_m=O_\varepsilon(m^{2\varepsilon-1})\to0$ and $c_m^*\to1$. For **any** fixed $p>1$, first fix $m$ with $c_m^*<p$. Then
$$
 \log\frac{J(t)}{(A(t)B(t))^p}
 \ge \tfrac12\big(pt^2-c_m^*(t+2)^2\big)
            -\log(2\pi\sqrt{\Delta_m})-p\log m\longrightarrow+\infty .
$$
The same square bounds the joint event at height $t>0$ from below, while $f(t)h(t)\le\Pr(U\ge t)\le e^{-t^2/2}$ by the exponential moment bound. This proves the event failure as well. In particular a prefactor even depending on this fixed $m$ cannot rescue the indicated power. For growing $m$ the correlation of these two individual drop variables is $-a_m/\sqrt{V_m}\to0$.

For $m=1$ put $r=c_1$. Now $A=B$ and $f=h$, $c_1^*=2/(1-r)$, and both factors in each product have the Gaussian exponent $-t^2/2$ as an upper bound on their logarithms. Equation (27) therefore excludes any $p>1/(1-r)$ even for balanced sides. The spectral value $r=\varepsilon/(1-\varepsilon)$ is strictly below $2\varepsilon$, and the genuine fGn value $r=2^{2\varepsilon}-1$ is strictly below $2\varepsilon$ by strict convexity between 0 and 1. Strict concavity of the sine on $[0,\pi/2]$ gives $2\varepsilon<\sin(\pi\varepsilon)$. This proves the claimed three-column failure. Even the balanced necessary bound $p\le1/(1-r)$ would force $Q\ge1/(1+r)>1-2\varepsilon$, outside the strict-improvement region in Section 7.5. This completes Proposition 2. $\square$

**Exact finite witnesses.** For $q=4/5$ in the proposed continuation, set $\varepsilon=\arcsin(1/4)/\pi$. Then $0<\varepsilon<1/12$ because $\sin(\pi/12)>1/4$ (square the half-angle identity). Thus $H'<7/12<3/5$ and the proposed $p$ equals $4/3$. For $m=15,31,63$, (25) evaluated at $1/12$ gives $a_m<2/3$ by finite rational products, since each ratio increases with $\varepsilon$. For genuine fGn, the mean value theorem gives $a_m\le((7/6)64^{1/6}-1)/2=2/3$. For both laws $m\le V_m\le m^2$ by nonnegative covariances and unit variance. Therefore $c_m^*\le1+25/(9m-4)$. For $t=64$ a lower bound for the displayed log ratio is
$$
 \tfrac12\left(\tfrac43\,64^2-\left(1+\frac{25}{9m-4}\right)66^2\right)-9-8>0.
$$
Indeed $2\pi\sqrt{\Delta_m}<8\cdot64<e^9$ and $m<e^6$. These give strict failures with prefactor 1 at exactly $N=17,33,65$. The divergence proof handles all prefactors.

### 7.4. Shifts, powers and stopping for the proposed extension

The height translation in Section 2.4 works unchanged for the persistent spectral density. Its reciprocal is integrable, in fact bounded up to a normalization constant. For genuine fGn the continuous form in Section 7.2 restricted to $[-\pi,\pi]$ bounds the variance below by a positive constant times the coefficient square sum. Indeed the unit interval transform has modulus $|1-e^{i\xi}|/|\xi|\ge2/\pi$ there and $|\xi|^{-2\varepsilon}\ge\pi^{-2\varepsilon}$, and integration of the squared coefficient polynomial gives $2\pi$ times that sum. Thus inverse diagonal entries are uniformly bounded for both laws. Positive correlations do not reverse the likelihood-ratio inequality. The $\delta$ loss in (11) cannot be replaced by the heat kernel's exact tail domination. For a single standard normal neighbor, $f(t)=\Pr(U\ge t)$ satisfies $f(t+b)\le e^{-tb}f(t)$ for $t,b>0$ by translating the density. Hence $A(t)\le f(t)/t<f(t)$ for $t>1$. This fails already for a single marginal. In contrast the Laplace kernel $K(s,t)=e^{-|s-t|}/2$ in the supplied heat proof has $K(s,t+b)\ge e^{-b}K(s,t)$, which integrates to the opposite comparison for its mixtures. With only $\Pr(E_L,E_R)\le f h$, the shift argument of Section 2.4 gives $p=1-\delta/2<1$.

There is no sign reversal in the insertion-payment calculation for $p>1$. In Section 2.2, $2p-1>0$ and $1/2+1/(2(2p-1))=p/(2p-1)=Q\in(1/2,1)$. Thus the hypothesized insertion inequality would yield
$uA+vB-J\ge\lambda(uv)^Q$ whenever $uv>0$. At $uv=0$ the skipped insertion costs and pays zero. The derivative estimate for stopping in (7) **does** fail below one. For example at a letter followed by a larger final letter with probability $1-d_0$ and otherwise stopping, $x=0,\ ab=d_0$, and $d_0^q/d_0$ is unbounded as $d_0\downarrow0$.

A repair under the hypothetical uniform insertion estimate is available. For $Q\le q<1$ use subadditivity of $z^q$ on nonnegative reals (divide by the positive sum to reduce to $s^q\ge s$ for $s\in[0,1]$). We get
$$
 (ab)^q\le x^Q+d_0^q(a+b)^q
        \le x^Q+2^{2q-1}d_0^q(a+b)^{1-q}.
$$
Each realized strict directional record must be a last occurrence of its letter, so $\mathbb E\sum(a+b)\le2N$. Hölder on reach weights bounds the stopping contribution by $2^{2q-1}(2N)^{1-q}$, using $\mathbb E\sum d_0\le1$. The extra power $1-q$ is below $1/2$. In particular it would be absorbed by a persistent range estimate of power $H'>1/2$ from (26) and the maximum argument of Section 2.3. The tensor step would still remove constants. The obstruction proved here is the missing insertion bound. It does not disprove a word-pressure estimate obtained by another method.

### 7.5. The earlier scalar transfer, checked below one

Suppose for this paragraph only that $1/2<q<1$, $0\le H'<1$ and $M_q(N)\le C_q N^{H'}$. Section 3 uses only $2q>1$, so the board bound is $O_q(N^\rho v^g)$ with $g=1-1/(2q)>0$, $\rho=H'/(2q)$ and $g+\rho<1$. For a scalar epoch of length budget $m$, root mesh count $\asymp m^a$ and cell capacity $\asymp m^c$, the balancing choice in the supplied scalar construction is $c=1-a$. Indeed root support costs $O(m^a)$ and nonroot support costs $O(m^{1-c})$ by counting saturated parents. The count thus suffices whenever $c\ge1-a$, and equality minimizes the following board bound under this constraint. At resolution $n$, the constant number of colors times $O(m^c)$ ordinal boards have total length at most $m$. Hölder and price $O(1/n)$ give $O(n^{\rho-1}m^{g+c(1-g)})$. Summing up from the root is geometric because $\rho<1$. The exponent to balance with support noise is consequently
$$
  g+(\rho-1)a+c(1-g)=1-(2-\rho-g)a
             =\lambda=(1+a)/2 .
$$
Solving gives $a=1/(5-2\rho-2g)$, $\lambda=(3-\rho-g)/(5-2\rho-2g)$. In particular $0<a<1/3$, so $a<1-\lambda$ and the leaf resolution $m^{1-\lambda}$ suffices. The threshold charge $O(m^a)$ is smaller than $m^\lambda$.

Flooring the other $K-2$ coordinates at width $\Delta$ gives $O_K(\Delta^{-(K-2)})$ rows. The sum of the epoch bounds per row is bounded by a constant times its total visits to the same power by dyadic summation. Across rows the bias term has order at most $\Delta^{-(K-2)(1-\lambda)}T^\lambda$ by concavity. Total support $S$ is $O_K(\Delta^{-(K-2)(1-a)}T^a)$, so the noise bound $O_K(\sqrt{TS})$ up to logarithms has the same powers since $(1-a)/2=1-\lambda$. Balancing with $T\Delta$ at the level of polynomial powers gives
$$
 \begin{aligned}
  \frac1{1-u_K}&=K-2+\frac1{1-\lambda}=K+b(q),\\
  b(q)&=\frac1{2-\rho-g}=\frac1{1+(1-H')/(2q)}.
 \end{aligned}
$$
Thus $b(q)<4/5$ exactly when $H'<1-q/2$. The arithmetic at $q=4/5$ would improve the older scalar power. It supplies no such certificate. In particular the premise for the requested conditional binary $\ell_r$ improvement has not been obtained by the persistent argument. Theorem 1 is for a sum of vector norms over buckets. It gives no new binary $\ell_2$ bound.

## 8. A sharper bound using rectangular cells

**Theorem 3 (proved).** In the game of Section 1, let $d=K-1\ge2$ and use the unique $q>1$ solving
$$
 H=H_q,\qquad 2q=d-1+2H+\min\left\{H,\frac{1+H}{2q-H}\right\}.       \tag{25a}
$$
Here and throughout Sections 8–12, $q,H$ denote these new values. Then
$$
 \boxed{\displaystyle V_K(T)\le C_K T^{\,1-1/(K+H)}
                (\log(2T))^{2/(K+H)} .}                      \tag{26a}
$$
For $K=3$ this is $O(T^{\,1-1/(3+H)}(\log(2T))^{2/(3+H)})$ with $2q=1+3H$. For $K=5$ one has $q=2$, $H=1/3$ and power $13/16$.

To verify existence, $H_q$ from (3) is continuous and strictly decreasing from $1/2$ to zero on $[1,\infty)$. Both terms in the minimum decrease strictly, since $2q-H_q$ is positive and increasing. At one the right side of (25a) is $d+1/2>2$, and as $q$ tends to infinity it tends to $d-1$. This proves existence and uniqueness. At the solution of (13) the new right side still exceeds $2q$. Hence Theorem 3 uses strictly larger $q$, strictly smaller $H$, and strictly smaller polynomial power than Theorem 1 for every $K$. The comparison with the original record is again $(4/5-H)/((K+H)(K+4/5))$.

**What changes.** A ledger with many placements can be expensive even when few of those placements survive. We will charge a large opening price for coordinate $j$ only when there is a placement with a surviving directional event in that coordinate. Each coordinate can use its own cell width. A finite coloring argument finds neighboring widths with the two directional probabilities simultaneously large for whichever coordinate needs the opening. This permits one physical price to carry all $d$ signs. A clipped quadratic potential counts the corrections in expectation, including near-zero fluctuations. Small terminal balances use a larger tolerance in their survival tests.

The weak-record censoring and hidden opening idea below adapt the scalar tools in the read-only reference `shared_refs/w7_refs/main_frozen.tex`, Appendix B. All estimates needed here are proved below. In particular the argument does not invoke a multiclass extension of a binary theorem. Section 9 controls a finite word game, Section 10 proves the counting estimates for that game, Section 11 sums the estimates and rounds the policy, and Section 12 transfers it to play. We use Section 1's finite minimax, Section 2's (4), and the chart, drift and elementary inequalities in Sections 4–6. The rate in Theorem 1 is not needed.

### 8.1. Parameters and one geometric estimate

Set
$$
 t=2q-1-H>0,\qquad A=d-1+3H-2q
      =\max\{0,(Ht-1)/(t+1)\}.
                                                                    \tag{27a}
$$
The equality follows from $t+1=2q-H$. In particular the minimum in (25a) is $H$ when $Ht\le1$. At $d=2$ we have $t\le2H$ by (25a), proving the ternary formula. For $d=4$, substitution of $q=2,H=1/3$ gives $Ht=8/9<1$, verifying the stated special case.

We will use $Ht\ne1$. If equality held, $t=d-2+2H$ and $H(d-2+2H)=1$. For $d\le3$ this is impossible since $H<1/2$. The case $d=4$ was evaluated above. For $d\ge5$ equality forces $H<2/7$, since $(2/7)(3+4/7)>1$. But then $2q=1+H+1/H$ and (3) give
$$
 1-\cos(\pi H)=\frac{2H}{1+H+H^2}>\frac{\pi^2 H^2}{2}.
$$
The strict inequality follows from $\pi^2<10$ and $10(2/7)(1+2/7+4/49)<4$. It contradicts $1-\cos x\le x^2/2$. A rational justification of the bound on $\pi$ is given in Section 13.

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

**A scale-dependent pressure parameter.** The shape and the target power are determined by $q$ from (25a). The pressure bound (4) can be applied with a nearby exponent $p$ separately for each estimate. We bound the resulting factors and their sum. Write
$$
 N_*=\log_2 M,\quad X=\log_2 u,\quad Y=\log_2 v,\quad
 V_j=\log_2 w_j,\quad a_j=X+V_j=\log_2(M/n_j),\quad
 Z=\log_2 D_0=\max(X+Y,2X-tY).
$$
In particular $0\le a_j\le N_*$ and $0\le Z\le2N_*$. For
$\eta=-H'_q=1/(\pi q\sqrt{2q-1})>0$ put
$$
       \lambda_j=2a_j-\eta(N_*-a_j-Z).
$$
The derivative follows by differentiating (3). There exist $c>0$ and a compact interval of exponents inside $(1,\infty)$, depending only on $K$, so that for each $j$ some $p$ in this interval gives
$$
 \left(\frac{M}{n_j}\right)^{2(p-q)}
 \left(\frac{n_j}{D_0}\right)^{H_p-H}
             \le 2^{-c\lambda_j^2/N_*}.                             \tag{28a}
$$
Indeed take a closed interval of radius $(q-1)/2$ about $q$. On it the second derivative of (3) is bounded in absolute value by a finite $C_K$ by continuity. Taylor's theorem bounds the base-two logarithm on the left by
$\lambda_j(p-q)+C_K N_*(p-q)^2$, since $|N_*-a_j-Z|\le2N_*$. Put $p=q-\kappa\lambda_j/N_*$, with $\kappa>0$ so small that $\kappa(2+2\eta)\le(q-1)/2$ and $C_K\kappa\le1/2$. This proves (28a) with any $0<c\le\kappa/2$. Decrease $c$ if necessary so $c(2+2\eta)^2\le1$. Define
$$
 G(\mathbf n)=\max_j 2^{-c\lambda_j^2/N_*},\qquad
 \widetilde B(\mathbf n)=B(\mathbf n)G(\mathbf n).
$$
Then $1/M\le G\le1$ and we claim
$$
                  \mathcal B:=\sum_{\mathbf n}\sqrt{\widetilde B(\mathbf n)}
                        \le C_K\sqrt L.                             \tag{29}
$$

Choose distinct indices $i,l$ with $V_i=0,V_l=Y$ (possible even at $Y=0$) and upper bound the sum by summing over all at most $d(d-1)$ choices. Let $\alpha=0$ when $Ht<1$, and $\alpha=1/(t+1)$ when $Ht>1$. By (28),
$$
 B(\mathbf n)\le
           2^{-c_1|Y-\alpha X|}\prod_{j\ne i,l}2^{-V_j}
 \quad\text{with } c_1=\min(|Ht-1|,H)>0.
$$
For $Ht>1$ the two slopes in $Y$ are $Ht-1$ and $-H$, and after removing $v/W$ the value at $X/(t+1)$ is one. For $Ht<1$ the value at zero is one and both slopes are at most $-c_1$.

Fix the integer $z=Y-\lfloor\alpha X\rfloor$ and all $V_j$ other than $V_i,V_l$. Vary $X$ over the allowed integers. Replace $Y$ by $\bar Y=\alpha X+z$ in $Z$ and in $V_l$, keeping the other $V_j$ fixed. The resulting $\bar\lambda_j$ differs from $\lambda_j$ by at most $C_K$, since $|Y-\bar Y|\le1$ and a maximum of two numbers changes by at most the maximum change of its arguments. As a function of $X$, $\bar Z$ is a maximum of affine functions of slopes $1+\alpha$ and $2-t\alpha$, both at least one. Each $\bar a_j$ has slope at least one. Thus
$\bar\lambda_j=(2+\eta)\bar a_j+\eta\bar Z-\eta N_*$ increases by at least two per unit of $X$. The number of allowed integer $X$ with $|\lambda_j|\in[r\sqrt{N_*},(r+1)\sqrt{N_*})$ is therefore at most $C_K\sqrt{N_*}$ for each nonnegative integer $r$, by enlarging the two intervals for $\bar\lambda_j$ by the bounded error at both ends. Summing $2^{-c r^2/2}$ over $r$ gives a finite constant by geometric comparison. Sum over the $d$ indices to bound $\sum_X\sqrt G\le C_K\sqrt{N_*}$. Finally $|Y-\alpha X|\ge|z|-1$, so the sum over $z\in\mathbb Z$ and the sums over nonnegative integers $V_j$, $j\ne i,l$, are all bounded geometric series. As $N_*\le L$, this proves (29).

### 8.2. Weak records with a probability floor

Here we need a slightly sharper estimate than a conversion with a logarithmically enlarged alphabet. Let the exponent $p>1$ range over a fixed compact interval in $(1,\infty)$, and write $H_p$ for (3). Consider a random word of finite horizon on $N$ ranks with arbitrary finite entry signals and no equal adjacent ranks. At an entry denote by $p_+,p_-$ the conditional probabilities of all later ranks being respectively at least, at most, the current rank. For $0<\delta\le1$, let $\sum_*$ range over entries with both probabilities at least $\delta$. We claim
$$
 \mathbb E\sum_*1\le C N^{H_p}\delta^{-2p},
 \qquad
 \mathbb E\sum_*(p_++p_-)\le C N^{H_p}\delta^{1-2p}.                \tag{30}
$$
The constant is uniform in the word length, $N,\delta$ and in the indicated compact interval.

Write $F$ for the next direction, using an independent fair sign on termination. Given entry history let $r_s=\Pr(F=s)$, $b=\min_s r_s$. For a counted entry $b>0$ because $r_s\ge p_s/2$. Divide counted entries into bins
$$
 B/2<b\le B,\quad B=2^{-l},\ l\ge1,\qquad
 2^a\delta\le\max_s p_s<2^{a+1}\delta,\quad a\ge0 .
$$
Bin membership is known at entry. Work with one bin at a time. Mark only entries in this bin, with probability $b/r_F$ using an independent coin. The next direction always refers to the original word. Expose the mark and the original entry information, withholding $F$ and the auxiliary random draw used for marking. The marking probability is $2b$, and conditional on marking, $F$ is fair. Weak success on side $s$ then has probability at least $p_s/(4r_s)$, because before selection its intersection with $F=s$ has probability at least $p_s/2$. Only termination can lose a factor two. Earlier lookaheads are resolved by the current arrival, and earlier auxiliary coins give no further information about the future.

For every rank maintain the signed length of the current run of equal marked departure signs there, starting at zero. A marked $+$ increments a positive value by one and sets every nonpositive value to 1. A marked $-$ decreases a negative value by one and sets every nonnegative value to $-1$. At a marked entry emit the rank paired with its coordinate **before** this update if the absolute pre-value is at most 3. Otherwise skip the emission. Update on every mark, even if skipped. The paired alphabet has $7N$ ranks in lexicographic order. On weak success every marked departure from the current rank before any subsequent return must have the required sign since adjacent original ranks differ. Thus at each later emitted return the paired rank is strictly on that side. Different ranks already satisfy strictness. Conditional on marking, whether to emit is determined by the pre-value. The emission reports only the mark and past and current entry information, withholding $F$ and the post-update coordinate. The effect of revealing the mark was included in the conditional probabilities above. The original history and the earlier marking information may be included as entry signals in (4).

Each skip can be mapped to the first of the four preceding marks at its rank. These four signs coincide, and the map is injective on each path (the mark of ordinal $i$ at that rank maps to ordinal $i-4$). Given any marked arrival the probability it starts four such identical marked departures is at most $2\cdot 2^{-4}=1/8$. For either specified sign iterate conditional fairness at successive marked arrivals of this rank, with an absent return counted as failure. More explicitly, conditional on the history and the mark, the first sign has probability $1/2$ of matching. Conditional on matching, integrate over the next marked arrival histories, whose total probability is at most one, and apply the same bound inductively to the remaining signs. This argument allows the selection of the next mark to depend on past directions. Hence expected emissions are at least $7/8$ of expected marks, and the latter are at least $B$ times the expected number of entries in the bin.

At every emission the product of conditional strict probabilities is at least
$p_+p_-/(16r_+r_-)\ge 2^a\delta^2/(16B)$ since $r_+r_-=b(1-b)\le B$. Applying (4) on $7N$ bounds the expected number of bin entries by
$$
           \tfrac87 16^p(7N)^{H_p}\delta^{-2p} B^{p-1}2^{-ap}.
$$
For the second estimate multiply by $2^{a+2}\delta$, which bounds $p_++p_-$ in this bin. Both double sums are geometric, with ratios bounded away from one on the compact interval since $p>1$. This proves (30). The constant-size skip device follows the marked-departure construction in the supplied scalar manuscript's comparison argument.

## 9. The rectangular placement game

### 9.1. Words, actions and fees

A letter is a chart $k$ and the $d$ finest cell indices of a candidate $x$ in that chart at mesh $1/M$, using Section 4.1. We restrict to attainable letters. All coarser cells can be read from them by dyadic nesting. Within a chart reindex nonpivot coordinates in their original order as $1,\ldots,d$. An action consists of one shape $\mathbf n$ and a vector $\sigma\in\{+1,-1\}^d$. Write $i_j=\lfloor n_j x_j\rfloor$ with the same endpoint convention as before. The resulting ledger is $a=(k,\mathbf n,i,\sigma)$ with price (15) using $n_j$ in place of $n$ on each axis. Its pivot has slack at least $1/(2K)$ by $n_j\ge n_*$. For a fixed input letter there are exactly $2^d$ available actions per shape and one resulting ledger per action. Across all letters there are at most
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

At a prefix set $r'=\min(r,d/n_*)$. The total expected excess $\mathbb E\sum (r-r')$ is bounded by the expected coupon expense of always using the all-$n_*$ shape and a fixed sign vector, since its placement price is at most $d/n_*$. This is at most $C_K L/\tau_{\mathbf n_*}$, where $\mathbf n_*=(n_*,\ldots,n_*)$. Indeed the number of ledgers and triples at this fixed shape is bounded in $K$ and $M/D\le n_*$. To bound the reciprocal threshold here, $v=W=1$ in (28) gives
$1/\tau_{\mathbf n_*}\le C_K\sqrt L\,M^{1/2}(M/n_*)^{A/2}$ by (29) and $G\ge1/M$. Since $0\le A\le H$, the excess is bounded by $C_K M^{d+H}L^2$. Discard hits with $r'\le4d/M$ at total truncated cost at most $4dT/M$.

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
For a coupon attached without any survival condition on the reference axis, provided at most one can occur per run, use the first bound in (30). This gives (34) with exponent $2q$ in place of $2q-1$. The latter bound will use $b=n_j$ for the subdivision. It can also count a different coordinate's fixed coupon type, since the ledger stays fixed throughout a run. Both estimates work with $q,H$ replaced by $p,H_p$ from (28a), keeping the shape, the subdivisions, and $D$ fixed.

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

We now include the gain in (28a). Repeating (35) with $p,H_p$ changes the size expression by the factor $(M/n_j)^{2(p-q)}(n_j/D)^{H_p-H}$. The analogous factor for both estimates in (36) uses $j=f$. Constants are uniform on the compact interval of (28a) by (30) and the positive minimum of $H_p$ there, which bounds the geometric sums. Replacing $D$ by $D_0$ in each factor costs at most a constant since $D/D_0=16n_*$. For each estimate use the exponent supplied by (28a) for its reference direction, obtaining a common upper factor $C_K G(\mathbf n)$. These are bounds on counts under the same law and the same fixed choices, with no change to the game or to which coupons are counted. Thus the minimum and base estimates just proved hold with $C_K\widetilde B$ in place of $C_K B$.

Restoring the coupon multiplier, the total expected expense of selected coupons is at most
$$
 C_K M^{d+H}L\sum_{\mathbf n}\widetilde B(\mathbf n)/\tau_{\mathbf n}
 = C_K M^{d+H}L\,2^{d+1}\mathcal B^2
 \le C'_K M^{d+H}L^2.
$$
Together with the excess and discarded hits from Section 9, this bounds $\mathbb E\sum r$ by the right side of (32) for every law on decorated words.

### 11.2. Deterministic rounding

Finite minimax from Section 1 gives a mixed prefix policy with that expected charge for each decorated word. For every visible prefix take the marginal action probabilities $\lambda_a$ under this mixture run on that input prefix, setting unavailable entries to zero. These are functions of the prefix alone. For a fixed decorated word the mixed price is exactly the corresponding weighted sum of charges, by linearity since all indicators use just the word and the selected action at that hit.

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
where $v_0$ counts that ledger's visits in the suffix. For a proof take $W_0=\log(2dN_0 T^4)$ and rates $\eta=\pm\min(1/2,\sqrt{W_0/l})$ for $1\le l\le T$. Starting at any fixed round, multiply by $1+\eta(Y_{s,j}-x_{s,j})$ on the chosen ledger and by one otherwise. The conditional mean multiplier is one by predictability, so the product has mean one. A union bound and Markov's inequality over at most $2dN_0 T^2$ choices keep all products below $e^{W_0}$ except with probability at most $T^{-2}$. As in Section 5, $\eta S-\eta^2 v_0\le W_0$ for the indicated sum $S$. If $v_0>4W_0$, use $l=v_0$ and the aligned sign, giving $|S|\le2\sqrt{v_0 W_0}$. If $v_0\le4W_0$, use $|S|\le v_0$. This includes $v_0=0$, and $W_0=O_K(L)$ proves (41).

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

Sum (42) and the two earlier cases over coordinates and ledgers. Each charged placement-coordinate pair is used at most once, and so is each charged coordinate fee. The pivot and physical merging cost at most a factor two as in Section 6. On (41) we get
$$
       C_T\le C_K\left(N_0+P+L F+M^{-1}\sum_a D(a)R_a\right).
$$
The realized placement word is a valid word of length at most $T$ even if many actual rounds were corrections. Use (32) pathwise and (40) in expectation, dropping the good-event restriction on the nonnegative correction term. On the exceptional event pay at most $2T$. Thus for every opponent prior the predictable best response has
$$
       \mathbb E C_T\le C_K\big(T/M+M^{d+H}L^2+2/T\big).         \tag{43}
$$

### 12.4. Removing the prior and optimizing

The finite set of physical prices was chosen before the prior. The payoff matrix has deterministic forecaster policies on finite public histories for rows and deterministic opponent policies for columns. Each prior used above is a column mixture. The constructed forecaster for that prior is a row because its internal state and the conditional means are determined along histories, with arbitrary completions elsewhere. Finite minimax gives a row mixture valid against each pure opponent. Sampling its policy privately produces one price each round. Against a randomized adaptive opponent fix its independent tape first, obtaining a pure policy on these histories, and then average. This uses simultaneity at every step. It proves (43) for the game in Section 1.

For large $T$ choose the largest dyadic $M\le(T/L^2)^{1/(K+H)}$. This satisfies the earlier size conditions for all sufficiently large $T$ at fixed $K$. Now $M^{d+H}L^2\le T/M$ and taking the dyadic floor loses at most a factor two in $T/M$. Bounded smaller horizons are covered by $C_T\le2T$ after increasing the constant. This proves (26a). $\square$

## 13. Exact numerical certificates and scope of the checks

### 13.1. Trigonometric intervals

Let $a=\arctan(1/5)$ and $b=\arctan(1/239)$. Then $\tan(2a)=5/12$, $\tan(4a)=120/119$ and $\tan(4a-b)=1$ by the addition law. Also $0<4a-b<4/5<\pi/2$, where $\pi>2$ follows, for example, from $\pi/4=\int_0^1(1+x^2)^{-1}dx>1/2$. Hence $\pi=16a-4b$. For each arctangent use the sum of terms $j=0,\ldots,23$ of $(-1)^j x^{2j+1}/(2j+1)$ as a lower bound and include term 24 for an upper bound. These follow by integrating the finite geometric expansion of $1/(1+x^2)$ with its signed remainder. Combining endpoints and rounding outwards to multiples of $10^{-32}$ gives $3.14159265<\pi<3.14159266$, in particular $\pi^2<10$.

For each rational $0\le h\le1/2$ enclose $\cos(\pi h)$ by taking the upper and lower endpoints for $\pi$ in that order, using monotonicity of cosine on the resulting range. At argument $x$, use terms $j=0,\ldots,19$ of $(-1)^j x^{2j}/(2j)!$ for a lower bound and add term 20 for an upper bound. The series is the Taylor series with remainder tending to zero by bounded derivatives, and the terms decrease in magnitude from $j=1$ since $x^2<3$. This also bounds $\sin(\pi\varepsilon)$ by taking $h=1/2-\varepsilon$.

In (1) test the sign of $\cos(\pi h)-1+1/((K-2)/2+h)$, with $K=3$ handled exactly. For (25a), set $c=\cos(\pi h)$ and $R=2/(1-c)$ for $0<h\le1/2$. The sign tested is that of
$$
 R-\left(K-2+2h+\min\{h,(1+h)/(R-h)\}\right).
$$
At each fixed $h$ this expression increases with $c$ because $R$ increases and the fraction decreases. As $h$ increases with the true cosine, $R$ decreases and both arguments of the minimum increase. Positive lower and negative upper signs at successive rational endpoints thus enclose the unique root. The power increases with $h$ and the log power decreases. In particular Theorem 3 at $K=3$ satisfies
$$
 \begin{aligned}
 0.451790309585169&<H<0.451790309585170,\\
 0.710295264105953&<1-1/(3+H)<0.710295264105954,\\
 0.579409471788092&<2/(3+H)<0.579409471788093.
 \end{aligned}
$$
All displayed finite decimals in these intervals denote exact rationals. The same procedure gives $0.080430623255166<\arcsin(1/4)/\pi<0.080430623255167$ in Section 7. The root tables in the result file use the common denominator $10^{15}$.

### 13.2. Finite covariance bounds

At the center of an odd alphabet of size $N=2l+1$, reverse the order of the $l$ left increments. For the spectral law of Section 7 the two marginal covariance blocks now equal $T_0=(c_{|i-j|})$, and the cross block is the symmetric matrix $C_0'=(c_{i+j+1})$, with indices $0\le i,j<l$. The norm of $T_0^{-1/2}C_0'T_0^{-1/2}$ is less than $r$ if and only if $rT_0\pm C_0'$ are both positive definite, by the spectral theorem and congruence. The norm is unchanged by reversing the order or negating one whole side.

For $N=17,33,65$ the verifier proves this criterion for $r=1/5$ throughout $\varepsilon\in[8043,8044]/10^5$ and for $r=3/10$ at $\varepsilon=1/8$. Compute (25) at the two endpoints, using monotonicity and outward rounding to units $10^{-12}$ to enclose each entry. Denote the lower-endpoint matrices by $T_-,C_-$ and upper ones by $T_+,C_+$. Subtract from the diagonal of $rT_-\pm C_-$ the row sums of the nonnegative matrix $E=r(T_+-T_-)+(C_+-C_-)$. This lower bounds the desired quadratic form, since for a symmetric error with entries bounded in absolute value by $E_{ij}$ we use $2|x_ix_j|\le x_i^2+x_j^2$. Successively eliminate the first row and column with pivot $v$ and remaining column $u$, replacing the trailing block $B$ by $B-uu^\top/v$. Every pivot is strictly positive, which proves positivity by completing the square $v(z+u^\top x/v)^2$. These bounds concern the spectral law. The integrated counterexamples at the same sizes in Section 7.3 are exact for **both** laws.

### 13.3. Verification boundary

The accompanying exact verifier recomputes the interval signs, exponent identities, Schur tests, rational witnesses and finite game examples, including changed inputs that must be rejected at named checks. The board examples and compressed replays use prescribed valid transitions to test the accounting. They do not compute a minimax policy for a huge horizon. The rectangular checks exercise the coloring and ordered tags, conditional marking, both counts of coupons, interval rounding, clipped potential, correction thresholds, and the algebra of the shape and scale factors. The universal statements, including minimax, uniform pressure, concentration and summability over all shapes, follow from the proofs above. The separate floating-point diagnostic is illustrative and is never read by the exact verifier.

