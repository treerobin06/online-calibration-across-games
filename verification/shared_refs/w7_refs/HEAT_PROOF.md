# A two-sided killed-walk potential for the bilinear record pressure

## Theorem

Write \(c_m=4^{-m}\binom{2m}{m}\). Every finite probability tree on
\([n]\), with arbitrary entry signals, repeated ranks and optional stopping,
satisfies, for \(n\ge2\) and \(m=n-2\),
\[
 Z_0\le \frac23(2m+3)c_{m+1}.
\]
In particular \(D_0(n)\le\sqrt n\) directly.
We use strict comparisons in both directions.

## One spatial chain

There is one column for each interior letter. Heights are in \((0,\infty)\)
with Lebesgue measure. Use the symmetric substochastic transition
\[
 K(s,t)=\tfrac12 e^{-|s-t|},\qquad h(t)=\tfrac12 e^{-t},\qquad K1=1-h.
\]
The density injected or absorbed in a column is \(h\), of mass \(1/2\).
A barrier at that column passes heights below its threshold and deletes
the tail. Write \(B_i=1_{(0,t_i)}\) for this multiplier, with \(t_i\in[0,\infty]\), initially \(t_i=\infty\). Set
\[
 L_i=h+K(B_{i-1}L_{i-1}),\qquad R_i=h+K(B_{i+1}R_{i+1}),
\]
starting with \(L_1=R_m=h\). These incoming densities are bounded by one
by induction and are integrable since the total injection is finite.
For any such density \(f\),
\[
 f(t)\le\overline f(t):=\int_t^\infty f(u)\,du .
\]
Indeed the inequality holds for \(h\), and for each kernel column
\(K(s,\cdot)\) since \(K(s,t+v)\ge e^{-v}K(s,t)\) for \(v\ge0\).
All integrals here are nonnegative or finite sums of finite integrals.

Count the mass \(C\) of completed paths, injected at some \(i\) and
absorbed at some \(j\ge i\) after passing all barriers from \(i\) to
\(j\), inclusive. The weight of such a path is the product of its
initial and final \(h\), all intervening \(K\)'s and all visited \(B\)'s,
integrated over its heights. Paths of one column are included. Put
\[
 P=m/2-C,\qquad C=\sum_{i=1}^m\int h B_i L_i .
\]
Removing a barrier can only decrease \(P\). Inserting one on a free
column with threshold \(t\) increases \(P\) by exactly the mass of
completed paths through its deleted heights,
\[
 \int_t^\infty L_i R_i
 \le \tfrac12\int_t^\infty (L_i\overline R_i+\overline L_i R_i)
 =\tfrac12\overline L_i(t)\overline R_i(t).
 \tag{1}
\]
The factorization follows by splitting each completed path at the one
height in that column, with no barrier factor there before insertion.

## Payment at a cut

Label every live barrier either plus or minus, all plus barriers strictly
left of all minus barriers. A plus barrier bills its left incoming tail
\(\overline L_i(t_i)\), a minus barrier its right incoming tail
\(\overline R_i(t_i)\). Their total bill is at most \(P\).

To verify this, cut between columns \(k\) and \(k+1\) separating signs.
Let \(U=B_kL_k\), \(V=B_{k+1}R_{k+1}\), using zero on an empty side.
The injections in the left part equal completed paths wholly there,
its plus bills and the spill \(\int KU\). This follows by summing the
left-to-right recursion, since at each step the post-barrier mass splits
into absorption against \(h\) and transport by \(K\). The reverse
identity in the right part uses symmetry, with spill \(\int KV\).
Completed paths crossing the cut weigh \(\langle V,KU\rangle\).
Hence \(P\) minus both sets of bills equals
\[
 \int KU+\int KV-\langle V,KU\rangle\ge0
\]
because \(V\le1\). This includes either end cut and the empty chain.

## From a law to a changing array

Ignore zero-probability entries. At a reached letter \(x\), erase each earlier plus unless it is strictly
below \(x\), and each earlier minus unless strictly above \(x\).
If \(d\) is the immediate stop probability, write \(u,v\) for the
conditional probabilities of **nonempty** strictly higher and strictly
lower suffixes. Thus
\[
 ab=(d+u)(d+v)\le d+uv,\qquad d+u+v\le1.
\]
When \(uv>0\) the letter is interior and its column is free. Choose
\(t\) with \(\overline L_i(t)\overline R_i(t)=uv\), possible by
continuity, decay at infinity and the two injections of mass \(1/2\).
Insert the barrier. Label it plus if the next letter is higher, minus
if lower, and discard it immediately in case of equality or termination.
The geometry and threshold were fixed at entry, before this lookahead.
No barrier is needed when \(uv=0\).

The motion preserves the cut property. As long as a plus barrier at
\(x\) lives, all later letters exceed \(x\). Earlier plus barriers
to its left therefore persist and no new barrier is inserted to its
left. Its left incoming density never changes. The reversed statement
holds for a minus. Thus its actual surviving bill has conditional
expectation
\[
 u\overline L_i(t)+v\overline R_i(t)\ge2uv
\]
at insertion, by the product equation. A barrier survives exactly on the
corresponding nonempty strict event. This accounting uses a branch label
for the proof only. The tree and its entry information are unchanged.

On each path the final bill is at most the final \(P\), hence at most
\(P_0+\tfrac12\sum uv\) by (1). Taking expectations and using
\(\mathbb E\sum d\le1\) gives
\[
 Z_0\le1+\mathbb E\sum uv\le 1+\tfrac23 P_0.
 \tag{2}
\]

## The initial budget

With no barriers and a fictitious next column,
\[
 P_0=\int K L_m=\int L_{m+1}-1/2
\]
by the left spill identity, with \(L_0=0\). In the empty chain every bill and \(P_0\) vanish. For \(0<z<1\) put
\(G=\sum_{j\ge1}z^{j-1} L_j\). The pointwise sum is bounded by
\(1/(1-z)\) and its integral is finite since \(\int L_j\le j/2\).
It solves \(G=h/(1-z)+zKG\), uniquely among bounded functions by
contraction. Writing \(a=\sqrt{1-z}\), direct integration gives
\[
 K(e^{-a\cdot})(t)=\frac{e^{-at}}{1-a^2}-\frac{e^{-t}}{2(1-a)},\qquad
 G(t)=\frac{1-a}{z(1-z)}e^{-at}.
\]
Monotone convergence for the nonnegative series yields
\[
 \sum_{j\ge1} z^j\int L_j=(1-z)^{-3/2}-(1-z)^{-1}.
\]
Consequently \(\int L_j=(2j+1)c_j-1\) by the binomial series and
\(P_0=(2m+3)c_{m+1}-3/2\), including \(m=0\).
Substitution in (2) proves the theorem. In fact \(c_j\le1/\sqrt{3j+1}\)
by induction from \(c_{j+1}/c_j=(2j+1)/(2j+2)\), since \((3j+1)(2j+2)^2-(3j+4)(2j+1)^2=j\).
Thus the displayed bound itself is strictly below \(\sqrt n\) for every
\(n\ge2\), as \(4(2n-1)^2<9n(3n-2)\). No asymptotic slack is necessary.
