# Exact obstruction audit for logarithmic-factor cuts

## 1. Baseline and scope

The unconditional four-game comparison establishes
\[
F_T\ge cT^{g_*}L^{-3(1-g_*)},
\qquad
V_T\le CT^{g_*}L^{2-g_*},
\]
so the unconditional polylogarithmic ratio exponent is
\[
(2-g_*)+3(1-g_*)=5-4g_*.
\]
With the certified lower bound \(g_*>24216785303321/41731742120121\), this ratio exponent is strictly below \(111791569387321/41731742120121<2.678814\).
The exact verifier `verify_v42_log.py` recomputes these identities in exact rational `Fraction` arithmetic and audits why three natural algebraic routes to a sharper logarithmic exponent fail without additional structural input.

## 2. Route 1: coupling the two copies

The pressure extraction in the frozen proof selects among \(J=O(L)\) depth/
type groups.  The relevant scalar information is only a unit mass split.  For
any integer \(J\ge2\), take
\[
 k_1=\cdots=k_J=1/J.
\]
Then
\[
\sum_{i=1}^J k_i=1,
\qquad
\sum_{i=1}^J k_i^2=1/J.
\]
This is a legal equality pattern for the selection and type-count bounds; it
is not an asserted extremal pressure tree.

For one selected group, the independent-copy/type-matching estimate in the
frozen proof has the form
\[
  \mathbb E Z\ \ge\ c\,k_i^2(R')^2/J.                 \tag{R1}
\]
Under the uniform pattern, \(k_i^2/J=J^{-3}\).  The exact values checked for
\(J=2,4,8,16,32,64\) include
\[
\begin{array}{c|c|c|c}
J&k_i&\sum_i k_i^2&k_i^2/J\\ \hline
2&1/2&1/2&1/8\\
4&1/4&1/4&1/64\\
8&1/8&1/8&1/512\\
16&1/16&1/16&1/4096\\
32&1/32&1/32&1/32768\\
64&1/64&1/64&1/262144
\end{array}
\]
A shared-depth construction would *formally* replace the last factor by
\(\sum_i k_i^2=J^{-1}\), which is why the proposed cut looks attractive.
But that replacement is not implied by (R1): it requires a new coupling that
preserves both opposite guards and the hidden continuation law while avoiding
type mismatch.  The existing pressure estimate contains no such joint
information.  Consequently the exact arithmetic certifies the obstruction to
a proof based only on the displayed scalar inequalities; it does not claim
that a new pressure-tree theorem is impossible.

If only one of the three pre-root \(J^{-1}\) losses were removed, the formal
ratio exponent would be \(4-3g_*\).  Removing two would give
\(3-2g_*\).  Neither implication follows from (R1).

## 3. Route 2: the power-one predictable-word equivalence

Theorem 1 of the supplied `v4_f5` proof states, for the class index \(k\),
\[
 G_k\le b_kH_k^G,
 \qquad
 S_k^G\le b_{k+1}H_k^G,
 \qquad
 H_k^G\le c_k L S_k^G\le c_k L G_{k+1}.       \tag{R2}
\]
For \(k=2\), (R2) ends at \(G_3\).  It is not a same-dimensional binary
bound.  The following exact logical model demonstrates the gap, without
pretending that these assigned numbers are game values.  For each integer
\(L\in\{2,4,8,16\}\), set
\[
 G_2=1,\quad G_3=L^2,\quad S_2=G_3,\quad H_2=S_2.
\]
With constants at least one, every direction in (R2) is satisfied, while
\[
H_2/G_2=L^2.
\]
Thus (R2) alone cannot imply \(H_2=O(L)G_2\), let alone remove the upper
logarithm from the binary \(V_2/F_2\) transfer.  This is a logical
countermodel to the proposed inference, not a counterexample to the actual
calibration game.  A same-dimensional binary map, with its measurability and
simultaneity checks, would be a new theorem and is not in the supplied
references.

## 4. Route 3: width/tail summation

The upper transfer has dyadic widths \(h_\ell=2^{-\ell}\).  The pressure
bound contributes a factor proportional to \(h_\ell^{-s_*}\), while the
charge in the width layer contributes \(h_\ell^{s_*}\).  In the absence of
an additional decay hypothesis, the exact layer contribution is
\[
 h_\ell^{s_*}h_\ell^{-s_*}=1.
\]
The verifier instantiates this identity with the allowed endpoint \(s=1\),
where it is literal integer/Fraction arithmetic:
\[
\sum_{\ell=0}^{L-1}2^{-\ell}(2^\ell)=L,
\qquad L=2,4,8,16,32.
\]
Hence the width sum is not a geometric series.  To replace it by \(O(1)\),
one would need a proved extra factor \(h_\ell^\delta\) with \(\delta>0\), or a
joint cross-width charging argument.  Neither is present in U4.  The tail
and opening terms have the same issue: a cancellation cannot be recorded
without a new pathwise charge or a new martingale estimate.

## 5. Exact verdict and checks

The run proves only these finite algebraic facts:

* the route-1 scalar pattern saturates \(J^{-3}\) in (R1);
* Theorem 1's route-2 chain admits an exact dimension-shift logical model with
  \(H_2/G_2=L^2\); and
* the route-3 dyadic layer sum is exactly \(L\) absent extra decay.

These facts block the proposed proof shortcuts, but they do not prove that the
true ratio must grow, nor do they disprove a substantially new theorem.  The
honest status is `` for this wave and `NO_PROMOTION` beyond
the frozen U4 ceiling.

`verify_v42_log.py` uses no inexact numeric literals or `float` conversion and
contains no assertion statements.  It checks all three routes, the exponent
identities, and 27 deliberately false claims.  It was run cold as both
`python3 -B verify_v42_log.py` and `python3 -B -O verify_v42_log.py`, both with
exit code 0.  The negative controls include invalid policies, false \(J^{-2}\)
and \(O(1)\) claims, a false same-dimensional transfer, malformed source
constructs, and incorrect quoted exponent arithmetic.

This is a rigorous obstruction audit, not a new asymptotic proof.
