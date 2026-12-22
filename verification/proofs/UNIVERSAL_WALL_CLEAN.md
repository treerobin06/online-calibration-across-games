# A cross-length obstruction for arbitrary continuous CDFs

Let \(k>0\) and write \(q=\beta-1/(2k)\). First dispose of \(\beta\le1/2\):
then \(q<1/2\). If \(q\ge0\), the transfer exponent is
\(1/(1+q)>2/3>605432/10^6>3/5\). If \(q<0\), the transfer gives only
the trivial exponent bound 1; no reciprocal formula is used. For the rest
of the CDF argument suppose \(\beta>1/2\). Assume the two orientations of a continuous
volume law \(M^k F(A/M)\) admit every update in Noarov's Lemma 5.5 with
growth \(b^{k\beta}\). Write \(F_1=F\) and \(F_2(t)=1-F(1-t)\). Both are
continuous CDFs on the unit interval with no endpoint atoms. The maps may
depend on orientation, \(D\) and \(b\). No regularity of the maps is needed.
Taking \(D=M\) and the whole interval forces \(\beta\le1\).

At differentiability points put \(f_i=F_i'/k\),
\(H_i=F_i-xf_i\), \(L_i=F_i+(1-x)f_i\).
In particular \(H_i(1-u)=1-L_{3-i}(u)\).
Normalize \(D=1\), write \(r=1/M\), \(x=A/M\) and
\(K_b=(\widetilde A-A)/(b-1)\in[0,1]\). Subtract the old cumulative
volume multiplied by \(b^{k\beta}\) from the new cumulative volume at the
updated endpoint. The result is nonnegative and nondecreasing in \(A\) at fixed
\(M\). Indeed, growth on every subinterval gives monotonicity, and its value
at zero is nonnegative. Divide by \(k M^k(b-1)\). At each differentiability
point, the resulting expression is
\[
  r[H_i(x)+K_b f_i(x)]-\beta F_i(x)+o(1).
\]
The error goes to zero as \(b\downarrow1\) even for oscillating choices of
the maps, since \(K_b\) is bounded. At \(x=r\in(0,1)\) we obtain
\[
  D_i(r):=rL_i(r)-\beta F_i(r)\ge0.
\]
This also forces \(f_i(y)>0\) at every differentiability point with
\(0<y<\beta\) and \(F_i(y)>0\).

Fix \(u\in(1/2,1)\) where both CDFs are differentiable. Put \(x=1-u\)
and \(e_i=\max(0,L_i(u)-1)\). For almost every \(r\in(1/2,u)\),
\[
 D_i(r)\ge (\beta-r)e_{3-i}.                                      \tag{1}
\]
This is automatic for \(r\ge\beta\) or \(e_{3-i}=0\). Otherwise
\(H_i(x)<0\) and \(F_i(x)>0\), because a differentiable nonnegative
function that vanishes at an interior point has derivative zero there.
Use the same absolute endpoint \(A=x/r\) at the shorter length
\(M'=1/\beta\). Its coordinate \(y=\beta x/r\) lies in \((x,\beta)\).
For almost every \(r\) it is a differentiability point with positive
\(f_i(y)\). Nonnegativity at the shorter length implies
\(\liminf K_b(M',A)\ge y\). Order in the length variable now gives
the same bound at \(M=1/r\). Thus the normalized residual at \(x\) has
lower limit at least \((r-\beta)H_i(x)\). The residual at \(r\) is at least
as large and has upper limit at most \(D_i(r)\), proving (1).

Set \(R(r)=(2r)^{k\beta}[2(1-r)]^{k(1-\beta)}\). Inequality (1)
means that \((F_i(r)+e_{3-i})/R(r)\) is nondecreasing on \([1/2,u]\).
Indeed the absolutely continuous part of its distributional derivative
is nonnegative by (1), and the singular part equals the positive singular
part of \(dF_i\) times \(1/R\). The derivative from the left at \(u\)
exists and is nonnegative, so (1) holds at \(u\) too. We get
\[
 \beta R(u)(F_i(1/2)+e_{3-i})
 \le \beta(F_i(u)+e_{3-i})
 \le u(L_i(u)+e_{3-i})\le u(1+e_i+e_{3-i}).
\]
Sum the two inequalities and cancel \(1+e_1+e_2\). By density of common
differentiability points, **every** \(u\in[1/2,1)\) satisfies
\[
 \boxed{\ \beta (2u)^{k\beta}[2(1-u)]^{k(1-\beta)}\le 2u.\ }          \tag{2}
\]

**Transfer domain.** The nontrivial transfer uses \(q\ge0\), equivalently
\(2k\beta\ge1\) because \(k>0\). In this branch \(1+q>0\), as required
to invert an inequality. The latter condition is weaker: for example
\(k=2/3,\ \beta=3/5\) gives \(q=-3/20\), so the denominator is positive
but the transfer condition fails. For \(q<0\) the only bound supplied here
is the trivial exponent 1, even if the reciprocal is defined. No statement
about optimality over all algorithms is intended.

**Uniform numerical obstruction.** Put \(g=605432/10^6\),
\(p=1/g-1\), and \(u=70273/100000\). For the branch \(q\ge0\),
we prove \(q<p\). Indeed substituting \(\beta=q+1/(2k)\) in the
logarithm of (2), left side divided by right side, gives
\[
 D(k,q)=k[q\log(2u)+(1-q)\log(2(1-u))]
       +\log(q+1/(2k))-\tfrac12\log(4u(1-u))\le0 .
\]
At fixed \(k\), its derivative in \(q\) is
\(k\log(u/(1-u))+1/(q+1/(2k))>0\) on this branch. It is enough to
contradict (2) at \(q=p\). The test value need not itself be feasible.

Write \(A=p\log(2u)+(1-p)\log(2(1-u))\),
\(h(k)=\log(p+1/(2k))\). Since \(p>0\),
\(h''(k)=(4pk+1)/(k^2(2pk+1)^2)>0\). Its tangent at
\(s=198691/50000\) gives \(D(k,p)\ge S k+I\), where
\[
 S=A-1/[s(2ps+1)],\qquad
 I=h(s)-\tfrac12\log(4u(1-u))+1/(2ps+1).
\]
The exact rational enclosures in `verify_wall_clean.py` give
\(S>16946/10^{12}\) and \(I>100158/10^{12}\).
For positive input \(v\), take \(z=(v-1)/(v+1)\), so \(|z|<1\).
The sum \(2\sum_{j=0}^{31} z^{2j+1}/(2j+1)\) encloses \(\log v\)
within absolute error \(2|z|^{65}/[65(1-z^2)]\) by the geometric tail
of the arctanh series. All weights in \(A\) are nonnegative; the
subtracted log in \(I\) uses its upper endpoint for the lower bound.
Thus \(D(k,p)>0\) for every real \(k>0\), contradicting (2) whenever
\(q\ge p\). This proves \(q<10^6/605432-1\); the trivial
\(\beta\le1/2\) branch also satisfies this inequality, as does \(q<0\).
Only in the transfer branch do we conclude that its exponent
\(1/(1+q)>605432/10^6>3/5\); the trivial bound 1 is also larger.
This is a limitation on the exponent upper bound this volume-law transfer
can certify, not a lower bound on the underlying game's optimal exponent.

The obstruction covers both orientations, including non-symmetric and
singular continuous laws. It does not apply to updates required only on
reachable states, nonadditive length budgets, or extra state carried by
a rank beyond its scalar endpoint.
