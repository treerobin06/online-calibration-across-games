# A fractional Gaussian upper bound for all word laws

## Statement

For a finite probability tree on \([n]\), write \(a_v,b_v\) for the
conditional probabilities that every later letter is, respectively,
strictly greater or strictly less than the current one, given its entire
entry history. Both include the empty suffix. Write \(r_v\) for its reach
probability, and
\[
 M_q(n)=\sup\sum_v r_v(a_v b_v)^q,\qquad D_s(n)=M_{1+s/2}(n).
\]
For every \(q\ge1\) and integer \(n\ge1\),
\[
 \boxed{\quad M_q(n)\le n^{H_q},\qquad
 H_q=\tfrac12-\frac{\arcsin(1-1/q)}{\pi}.\quad}                 \tag{1}
\]
In particular let \(s_G\) be the unique root in \((0,1/2)\) of
\[
 \cos(\pi s_G)=s_G/(2+s_G).
\]
The sides are strictly decreasing and strictly increasing on this interval,
with opposite inequalities at the two ends. Then
\[
 s_*\le s_G<0.442060315901416,\qquad
 g_*\le(1+s_G)/(2+s_G)<0.590509704658594 < 3/5.                 \tag{2}
\]
Here \(s_*\) and \(g_*\) use the word criterion in the manuscript, lines
322–347. No bound from the existing entropy certificate is used.

The proof uses an auxiliary path on the **space** of letters. It is
independent of the probability tree. The sign of the power in its spectral
density is positive. The analytic phase argument is adapted from the
supplied `ref_w4/FLUX_PROOF.md`, §5, which uses the opposite power for a
lower-bound process. Here the role of the two half fields is to upper-bound
the cost of an insertion.

## 1. A deterministic accounting inequality

For \(n\ge3\), let \(X_1,\ldots,X_{n-1}\) be real, integrable auxiliary
increments, each centered, with \(\mathbb E (X_i)_+=c>0\) independent of
\(i\). Write \(S_1=0,\ S_j=\sum_{i<j}X_i\). Average over the auxiliary
law and integrate a vertical shift \(w\) against Lebesgue measure on the
line. Set \(Y_j=w+S_j\). A positive run means a maximal nonempty interval
of consecutive letters with \(Y_j>0\). A completed run has a nonpositive
neighbor on both sides in \([n]\).

A column \(i\in\{2,\ldots,n-1\}\) has a threshold \(t_i\in[0,\infty]\).
A finite threshold blocks heights \(Y_i\ge t_i\) within a positive run.
Initially no column blocks anything. Let \(C\) be the integrated expected
number of completed runs meeting no block. Define
\[
 P=(n-2)c-C .
\]
The integrated expected number of runs starting at any particular
interior \(i\) is \(\mathbb E (X_{i-1})_+=c\), and for a run ending there it
is \(\mathbb E(-X_i)_+=c\). This proves finiteness. With empty barriers
the difference between the count of these starts and the count of
completed runs is at most one, and can be nonzero only where the path
takes both positive and nonpositive values. Thus initially
\[
 0\le P_0\le \mathbb E(\max S_j-\min S_j).                     \tag{3}
\]

Give the finite thresholds signs ordered with every plus strictly to the
left of every minus. A plus bills the integrated mass of runs in which it
is the **first** block from the left and there is a nonpositive neighbor
preceding the run. A minus bills the last block from the left and requires
a nonpositive neighbor following the run. The sum of bills is at most
\(P\). Indeed, cut between columns \(k,k+1\), with \(1\le k\le n-1\),
separating the signs. Pointwise count interior starts at or left of \(k\)
and interior ends to its right. Each plus bill uses a distinct start
and each minus bill a distinct end. An unblocked completed run uses at
least one of these two resources, disjoint from all bills. A run with
both a plus and a minus bill uses two resources. Integrating gives
\(C+\text{bills}\le(n-2)c\). This proof includes either empty side.

At a free column \(i\) and a fixed height \(y>0\), express all heights as
\(y+S_j-S_i\). Let \(E_L(y)\) mean that walking left from \(i\) one reaches
a nonpositive height before leaving the alphabet, with no block on
the intervening positive segment. Define \(E_R(y)\) in reverse. These
are events of \((X_j)_{j<i}\) and \((X_j)_{j\ge i}\), respectively. Write
\[
 f(y)=\Pr(E_L(y)),\quad h(y)=\Pr(E_R(y)),\quad
 A(t)=\int_t^\infty f(y)\,dy,\quad B(t)=\int_t^\infty h(y)\,dy .
\]
These integrals are finite by the start and end bounds. Both are
continuous in \(t\ge0\), tend to zero, and \(A(0),B(0)\ge c\) by an
immediate nonpositive neighbor. Inserting the threshold \(t\) at \(i\)
bills \(A(t)\) if plus, \(B(t)\) if minus. Its increase in \(P\) is
exactly
\[
 J(t)=\int_t^\infty\Pr(E_L(y)\cap E_R(y))\,dy .                 \tag{4}
\]
In fact exactly the previous unblocked completed runs crossing \(i\)
at heights at least \(t\) disappear. For each sample the change of
variable \(y=w+S_i\) is a translation of Lebesgue measure. Tonelli applies
to all the nonnegative counts and integrals. Removing thresholds can
only decrease \(P\).

## 2. A general word bound from the insertion estimate

Suppose the auxiliary law satisfies, for every free column and all
fixed configurations and thresholds,
\[
 J(t)\le C_0(A(t)B(t))^p,\qquad 1/2<p\le1,                      \tag{5}
\]
with \(c,C_0,p\) uniform in \(n\). Put \(Q=p/(2p-1)\) and take a constant
\(0<\lambda\le c\) small enough that \(C_0\lambda^{2p-1}\le1\).

Follow a path of the **original** tree. At each reached letter erase every
earlier plus unless strictly smaller than the current letter and every
earlier minus unless strictly larger. At a positive-probability entry
let \(d\) be the chance of immediate termination, and \(u,v\) the chances
of a nonempty strictly higher or strictly lower suffix. Thus
\(d+u+v\le1\) and \(ab=(d+u)(d+v)\le d+uv\).
Write \(x=uv\). If \(x=0\) do nothing. Otherwise the column is interior
and free. Choose the threshold at entry by
\[
 \sqrt{A(t)B(t)}=\lambda x^{1/(2(2p-1))}.
\]
This is possible by continuity and the bounds at zero and infinity.
An insertion costs at most \(C_0\lambda^{2p} x^Q\le\lambda x^Q\).
Label the threshold plus if the next letter is larger, minus if smaller,
and discard it on equality or termination. This bookkeeping does not
modify what the generator sees. All thresholds used for its calculation
are fixed by the current history and the word law.

The labels stay ordered. While a plus at \(i\) survives, every later letter
is strictly greater than \(i\). All earlier blocks to its left were plus,
stay present, and no block to its left can be added. Consequently its
left bill is frozen at the value calculated at insertion. The reflected
argument applies to a minus. Terminal survival therefore pays, in
conditional expectation at the entry,
\[
 u A(t)+v B(t)\ge 2\sqrt{xA(t)B(t)}=2\lambda x^Q.
\]
By the cut inequality the terminal bills cost at most
\(P_0+\lambda\sum x^Q\) on each path. Taking expectations gives
\(\lambda\mathbb E\sum x^Q\le P_0\). For any \(q\ge Q\), the derivative
bound for \(z^q\) on \([0,1]\) gives
\((ab)^q\le x^q+qd\le x^Q+qd\), and \(\mathbb E\sum d\le1\). Hence
\[
                         M_q(n)\le q+P_0/\lambda.                 \tag{6}
\]
All sums over tree entries are finite. This argument needs neither
a length cap nor an assumption on the entry signals.

## 3. A fractional Gaussian path

Fix \(0<\varepsilon<1/2\), \(H=1/2-\varepsilon\). Use centered Gaussian
increments with covariance matrix \(T\) given by
\[
 a^T T b=\int \overline{\widehat a(\theta)}\widehat b(\theta)
                w(\theta)\,\frac{d\theta}{2\pi},\quad
 \widehat a=\sum_j a_j e^{ij\theta},\quad
 w=|1-e^{i\theta}|^{2\varepsilon},\quad -\pi<\theta\le\pi .
\]
The matrix is real and positive definite since \(w>0\) almost everywhere.
The common variance gives a positive \(c\) independent of \(n\).
For a sum of \(l\ge1\) consecutive increments the variance is at most
\[
 C_\varepsilon\int_0^\pi \min(l^2,\theta^{-2})\theta^{2\varepsilon}\,d\theta\le C'_\varepsilon l^{2H}
\]
by the geometric sum and splitting at \(1/l\). The union bound for
the Gaussian tails of all \(S_j\), integrated above
\(C_\varepsilon n^H\sqrt{\log(2n)}\), gives
\[
 P_0\le C'_\varepsilon n^H\sqrt{\log(2n)}.                          \tag{7}
\]
Equivalently apply the exponential moment bound to the maximum of the
\(2n\) signed partial sums.

**Two sides at a cut.** If \(a\) is supported strictly to the left
of \(b\), then \(\overline{\widehat a}\widehat b\) has only strictly
positive frequencies. Its integral against \((1-e^{i\theta})^{2\varepsilon}\)
vanishes. To see this, use \((1-r e^{i\theta})^{2\varepsilon}\) for
\(0<r<1\), the Taylor series in the unit disk, and bounded convergence
as \(r\uparrow1\). The ratio of that boundary value to \(w\) has modulus
one and argument bounded by \(\pi\varepsilon\) away from the zero point.
For \(|z|=1,\ |\arg z|\le\pi\varepsilon\), one has
\(|1-z\cos(\pi\varepsilon)|\le\sin(\pi\varepsilon)\). Subtract the
vanishing integral times \(\cos(\pi\varepsilon)\) and apply
Cauchy–Schwarz. This gives
\[
 |a^T T b|\le \rho\sqrt{a^T T a}\sqrt{b^T T b},\qquad
 \rho=\sin(\pi\varepsilon)<1 .                                     \tag{8}
\]
Thus after whitening each side separately, the cross covariance has
operator norm at most \(\rho\).

**Gaussian event inequality.** For whitened Gaussian sides \(U,V\)
and events \(E,F\) of the respective sides,
\[
 \Pr(U\in E,V\in F)\le[\Pr(U\in E)\Pr(V\in F)]^{1/(1+\rho)}.        \tag{9}
\]
Here is a direct proof. For bounded smooth positive functions \(g,k\)
bounded below by a positive constant and with bounded derivatives, let
\(r=1+\rho\), and use the standard heat semigroup to form
\(u(t,x)=(P_{1-t}g^r(x))^{1/r}\), and \(v\) from \(k\). Along a joint
Brownian motion with constant instantaneous covariance equal to the
block covariance of \((U,V)\), the drift of \(u\) is \(-(r-1)|\nabla u|^2/(2u)\) by the
heat equation for \(u^r\). The drift of \(uv\) is bounded above by
\[
 -\tfrac{\rho}{2}\left((v/u)|\nabla u|^2+(u/v)|\nabla v|^2\right)
    +\rho |\nabla u||\nabla v|\le0 .
\]
The stochastic integrals have mean zero by bounded derivatives.
Compare expectations at times zero and one. Heat-smooth the two event
indicators and add positive constants tending to zero. The events here
are finite Boolean combinations of affine inequalities, with boundaries
of Gaussian measure zero. Bounded convergence gives (9) for these
events. The same proof works for arbitrary Borel events by approximation
in the two marginal Gaussian measures.

**Height shifts.** Each coordinate vector \(e_j\) satisfies
\[
 e_j^T T^{-1} e_j\le C_\varepsilon:=\int w^{-1}\,d\theta/(2\pi)<\infty
\]
by \(|a_j|^2\le C_\varepsilon a^T T a\), a weighted Cauchy–Schwarz
inequality. With height \(y\) fixed at \(i\), raising it by \(b\in[0,1]\)
and adding \(b\) to \(X_{i-1}\) keeps all heights strictly to the left
unchanged. Thus the translated Gaussian with mean \(b e_{i-1}\) assigns
probability \(f(y)\) to \(E_L(y+b)\). For \(0<\delta<1\), Hölder with
exponents \(1/\delta,1/(1-\delta)\) and the Gaussian likelihood ratio
give
\[
 f(y)\le \exp((1/\delta-1)C_\varepsilon/2) f(y+b)^{1-\delta}.
\]
Indeed the \(L^r\) norm of the likelihood ratio for shift \(d\) is
\(\exp((r-1)d^T T^{-1} d/2)\). Use \(-b e_i\) on the right. Raising
to power \(1/(1-\delta)\), integrating in \(b\) over a unit interval
and using monotonicity of the integrated tails proves, for \(y\ge t\)
with \(y>0\),
\[
 f(y)\le C_{\varepsilon,\delta} A(t)^{1-\delta},\qquad
 h(y)\le C_{\varepsilon,\delta} B(t)^{1-\delta}.                    \tag{10}
\]
This does not require either density to be monotone.

**Insertion exponent.** Set \(p_0=1/(1+\rho)>1/2\). Combining (4),
(9), (10) and Cauchy–Schwarz gives
\[
 J(t)\le\int_t^\infty(fh)^{p_0}
 \le C_{\varepsilon,\delta}
 (AB)^{(1-\delta)(p_0-1/2)}\int_t^\infty\sqrt{fh}
 \le C_{\varepsilon,\delta}(AB)^p,
 \quad p=\tfrac12+(1-\delta)(p_0-\tfrac12).
\]
For any fixed \(q>1/(1-\rho)=p_0/(2p_0-1)\) one can take
\(\delta>0\) small enough that \(Q=p/(2p-1)\le q\).
Equations (6) and (7) now give \(M_q(n)\le
C_{q,\varepsilon}n^H\sqrt{\log(2n)}\) uniformly over all finite trees.

## 4. Removing constants and taking the boundary

At each visited letter of a fixed tree substitute a fresh copy of a
second tree, ordered lexicographically. Reveal entry histories only
when each entry is reached, preserving all earlier observations, and
advance the outer tree even on empty emissions. Conditional on a reached
inner letter, the conjunction of the corresponding inner and outer
strict events has probability equal to the product by independence.
This conjunction suffices for the combined strict event. Summing proves
\(M_q(nm)\ge M_q(n)M_q(m)\) and a fixed score \(Z\) gives a score at
least \(Z^k\) on \(n^k\). Take \(k\)-th roots in the preceding bound
and send \(k\to\infty\) for fixed \(q,\varepsilon,n\). It follows that
\(M_q(n)\le n^{1/2-\varepsilon}\). For \(q>1\) let \(\varepsilon\)
increase to \(\arcsin(1-1/q)/\pi\). Constants were removed first and need
not be uniform in this limit. At \(q=1\) use the bilinear proof, or let
\(q\downarrow1\) for each fixed finite tree and then take the supremum.
For \(n\in\{1,2\}\) every letter is an endpoint, so the product is
at most its conditional stopping probability, and a one-letter tree
attains one. This proves (1), and substituting
\(q=1+s_G/2\) proves (2).
