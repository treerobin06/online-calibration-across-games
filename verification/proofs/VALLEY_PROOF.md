# An explicit matching lower bound

Let \(H\ge1\) be an integer, \(n=2H+1\), and number the ranks
\(0,\ldots,2H\), adding one for the manuscript convention. There is a
finite tree with
\[
 Z_0=\tfrac12+\tfrac12(2H+1)\binom{2H}{H}4^{-H}.                \tag{V}
\]
In particular \(e_1\ge1/2\). The construction uses a different initial
condition and stopping rule for the slide walk of Noarov, §6.2 (the
supplied `ref/noarov_sec6.txt`, Algorithm 4 and Lemma 6.4). We give the
counting argument, including the terminal step, below.

## Tree

Use the residual height profile \(h_j=\min(j,2H-j)\) and current peak
\(i=H\). At each step emit the current rank. If \(h_i=0\), stop. Otherwise
lower \(h_i\) by two, then toss a fresh fair coin and follow the strictly
ascending slope in the chosen direction to the next peak, allowing an
endpoint peak. Repeat. Adjacent heights always differ by one, and the
profile stays at least \(-1\). A peak cannot be negative. Endpoints retain
height zero. Indeed, after lowering a positive peak the first neighbor
on either side is higher, so the move is well-defined. A nonterminal
step reduces \(\sum_j(h_j+1)\) by two, so there is a deterministic finite
length bound. Only the final letter scores the empty suffix.

## Directional probabilities

At a nonterminal peak \(i\), put \(d=h_i\). Start an independent simple
symmetric walk at height \(d\), moving in space one column at a time to
the right. Let \(G\) be the probability of reaching height zero before
exceeding the profile, requiring all visited **positive** heights to be at
most the pre-step \(h_j\). Define \(F\) to the left by reflection. Both
experiments end by the respective endpoint. A zero of the height walk
can occur only at an even rank where \(h_j\ge0\).

The conditional chance that every later emitted rank is larger is \(G\).
Here are details. Its first coin must go right, exactly matching the
necessary first step down to \(d-1\) of the auxiliary height walk.
Continue the slide walk fictitiously without stopping until the current
rank is again \(\le i\), forcing an inward choice at a boundary. In this
continuation all peaks, including endpoint peaks, may be lowered by two,
even when nonpositive. Signs on the edges are the successive differences
of the residual profile. A rightward crossing leaves each crossed edge
with slope \(+1\), and a leftward crossing leaves slope \(-1\). For any
interior peak lowered at \(j\), the slope at edge \(j\) increases by two
and the slope at edge \(j-1\) decreases by two. At endpoints only the
existing edge changes.

For \(k>i\), let \(N_k\) count visits to \(k\) during this excursion.
Every prefix before return has \(N_{i+1}\le1\), since the edge from
\(i\) has slope \(+1\) immediately after departure and can lose at most
two before the next visit to \(i\). Also \(N_{k+1}\le N_k+1\) by the
slope constraint, so the return takes finitely many steps. At return
\(N_{i+1}=1\). More generally, after crossing any edge \((k,k+1)\)
rightwards, exactly one visit to \(k+1\) must occur before crossing it
back. By the first crossing back the slope is \(-1\), down from \(+1\) just
after the outward crossing. Only a departure from \(k+1\) could have
changed it in the meantime.
Thus if \(N_k=0\) then every farther count vanishes.

For \(i<k<2H\) with \(N_k>0\), the final slope \(\zeta_k\) on
\((k,k+1)\) is \(+1\) for a left choice on the last visit to \(k\) and
\(-1\) for a right choice. Indeed a left choice leaves slope \(+1\),
and reaching \(k\) or farther again would force another visit to \(k\).
A right choice forces one more visit to \(k+1\) and a crossing back,
landing strictly below \(k\), with no later return to \(k\) or farther.
This proves
\[
 N_{k+1}=N_k+\tfrac12(h_{k+1}-h_k-\zeta_k).
\]
To justify the fair signs, give each interior site its own independent
list of departure coins. The recurrence starts with \(N_{i+1}=1\);
\(N_k\) is known using only lists from smaller sites above \(i\).
Its last coin, if needed, is therefore a fresh fair sign.

As long as the count has not vanished, put \(y_k=h_k-2N_k+2\). This
starts at \(d-1\) and has successive increments \(\zeta_k\), through the
first zero count, which corresponds to \(y_k=h_k+2\). At positive counts
\(y_k\) is the height immediately before the last departure from \(k\).
A visit at height zero before the return occurs exactly when the height
walk hits zero before a vanishing count. In one direction a zero visit
implies a last height at most zero somewhere, so a unit-step walk from
\(d-1\) has hit zero. In the other direction a zero last height is itself
such a visit. A first zero count yields \(h_k+2\ge1\), and at the right
endpoint a positive count gives \(y_k\le0\). The actual process stops at
its first zero-height visit, agreeing with the fictitious process up to
then. This proves the claim, and reflection proves the other conditional
probability \(F\). Thus the step scores \(FG\).

## A discrete count with equality

Independently sample unit symmetric slopes between all consecutive
columns, and sum over **all even integer vertical shifts** at column
zero with counting measure. Write \(Y_j\) for the resulting height, whose
parity is that of \(j\). As in the auxiliary cut argument, use maximal
positive runs with a nonpositive neighbor on either side for completion.
Each interior odd column has integrated expected start and end count
\(1/2\) each, and the counts vanish at even columns. Indeed a start
requires height one and the preceding step up, and for each slope list
there is exactly one shift giving height one at an odd column. The cut
budget is therefore \(H/2\) for every cut.

Place a block at a previously lowered peak \(j\) forbidding heights
strictly above its post-step height. Label it plus on a right move and
minus on a left move. At the next arrival erase exactly the incompatible
earlier signs, including a sign at the same rank. There is no block at
the current peak. All interior local minima of the residual profile
are marked. Initially there are none. Lowering a peak creates just one
new minimum there and may destroy neighboring minima. On travelling to
the next peak any erased earlier mark lies on the new strictly increasing
slope in the direction of travel or at its final peak, so no current
minimum is erased. As a result
\[
 h_j=\min_{k\ \mathrm{marked\ or\ endpoint}} (h_k+|j-k|).
\]
In fact descent from any point ends at such a minimum or endpoint, and
the reverse inequality follows from the unit slopes.

A completed run is unblocked exactly when \(Y_j\le h_j\) at all its
positive points. If \(Y_j>h_j\), parity gives an excess of at least two.
Following a descending slope of the profile to a minimum or endpoint,
the auxiliary height remains at least two above the profile, hence
positive. The endpoint is impossible for a completed run. At the
minimum there is a block. The same reasoning holds on either side of a
current peak, when inspecting positive points strictly on that side,
since a descending slope there cannot reach the peak.

Write \(C\) for the integrated expected number of unblocked completed
runs and \(P=H/2-C\). At a positive peak, lowering its height removes
exactly the formerly unblocked completed runs through height \(d\)
there. No other height is newly forbidden by parity. Integrated mass
at height \(d\) is one and the two halves of the slope list are
independent, so \(P\) increases by exactly \(FG\). The subsequent
erasures do not change \(C\), by the profile characterization.

The new plus bill, counting the first block seen from a start on its
left or at the same column, is exactly \(F\). Only height \(d\) can pay
it. A higher height is impossible because the descending slope to the
left would find an earlier block or a positive endpoint, inconsistent
with a preceding nonpositive neighbor. In the same way a minus bill
is \(G\). As in the cut proof each bill remains unchanged while its mark
survives. The conditional expected **terminal** bill of this insertion
is consequently \(2FG\).

At termination the peak has height zero. Both neighbors that exist
have height \(-1\), and are marked minima. Every run counted by a start
on the left of the terminal peak is either blocked there or completed
before reaching that peak. The corresponding statement holds from the
right. Since the peak is at an even column there is no start or end
there. Thus the cut accounting has no surplus even at a terminal endpoint.
The final \(P\) equals the total bill. Taking expectations shows
\[
 2\mathbb E\sum FG=P_0+\mathbb E\sum FG.
\]

Initially a completed positive excursion of length \(2k\) between its
two zero neighbors can start at any of \(H+1-k\) even base positions.
Its mass is \(4^{-k}\binom{2k-2}{k-1}/k\), by deleting the first and
last steps and applying reflection to nonnegative unit paths of length
\(2k-2\). Therefore, with \(c_k=\binom{2k}{k}4^{-k}\),
\[
 P_0=\frac H2-\sum_{k=1}^H (H+1-k)\frac{\binom{2k-2}{k-1}}{k4^k}
 =\frac12\sum_{k=1}^H c_k
 =\frac{(2H+1)c_H-1}{2}.
\]
The summand without the linear factor is \((c_{k-1}-c_k)/2\);
the last identity telescopes by the ratio of successive \(c_k\).
Adding the terminal unit proves (V). For \(H\ge1\), the bound
\(c_H\ge1/(2\sqrt H)\) follows by induction after squaring the ratio.
Embedding the preceding odd alphabet handles even \(n\) for the
asymptotic lower bound. No optimality assumption on this family was used.
