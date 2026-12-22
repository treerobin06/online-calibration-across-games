# W10u Gaussian poly-bit audit

## Verdict and scope

**`STOP_GATE_UNMET` for the requested headline.** The read-only Gaussian
reference does give an exact pressure exponent, and the copied forecaster is a
fully executable exact-rational candidate.  What is *not* proved by the
supplied material is that this particular state machine is the finite-policy
output of the Gaussian pressure bound.  The gap is algorithmic, not numerical.
No Noarov theorem is used as a black box below.

The implementation and all checks are in this directory only:

* `forecaster_05905.py`
* `verify_polybit_05905.py`
* `REPORT.md`
* `RESULT.json`

## What the Gaussian certificate actually implies

For a finite arrival tree, the manuscript defines

\[
 D_s(n)=\sup_T\sum_v q_v(p_v^+p_v^-)^{1+s/2}.
\]

The Gaussian reference defines the same quantity as `M_q(n)` with
\(q=1+s/2\), and proves

\[
 M_q(n)\le n^{H_q},\qquad
 H_q=\frac12-\frac1\pi\arcsin(1-1/q).
\]

Thus the scalar condition needed for `D_s(n) <= n^s` is
\(H_{1+s/2}\le s\).  At equality,

\[
 \arcsin\!\left(\frac{s}{2+s}\right)=\pi(1/2-s),
 \quad\text{equivalently}\quad
 \cos(\pi s)=\frac{s}{2+s}.
\]

The frozen endpoint audit brackets the root by

\[
 442060315901415/10^{15}<s_G<442060315901417/10^{15},
\]

and exact rational monotonicity gives

\[
 g(s_G)=\frac{1+s_G}{2+s_G}
 < 590509704658594/10^{15}<591/1000<3/5.
\]

This is a valid **pressure** comparison.  It says nothing yet about how to
compute the forecaster that the upper transfer existentially obtains.

## Complete finite-horizon reduction that is available

Fix a horizon `T`.  Rounding every distinct price in a finite policy tree to a
shared fraction with denominator at most `T` gives a finite dictionary.  For a
fixed outcome string, each bucket contribution is affine between the two
bracketing fractions and merging equal-price buckets cannot increase the
norm.  Hence a finite minimax/LP over the full policy histories exists.  The
Gaussian pressure bound can be inserted into the *analytic* upper-transfer
inequalities, yielding the conditional statement

\[
 V_T\le C T^{g(s_G)}(1+\lceil\log_2T\rceil)^{2-g(s_G)}.
\]

This is a finite-horizon existence statement.  It is not an algorithmic
reduction: the policy tree has exponentially many histories, and the supplied
proof gives no polynomial-bit separation oracle, no polynomial-size table, and
no way to evaluate its Gaussian conditional survival integrals from an online
state.

The Gaussian insertion itself chooses a threshold from

\[
 \sqrt{A(t)B(t)}=\lambda x^{1/(2(2p-1))},
\]

where `A` and `B` are continuous Gaussian event tails.  Continuity proves the
threshold exists, but no finite rational tail truncation, certified error
budget, or entry-measurable state is supplied.  Replacing that threshold by an
arbitrary dyadic midpoint changes the bill and is not covered by the proof.

The copied source has no Gaussian covariance, tail state, `s_G`, or pressure
oracle.  It therefore cannot be called the output of this reduction merely by
changing a scalar exponent.

## Exact candidate update

`Forecaster.predict()` maintains signed bucket balances `R[p]` and proposal
debts `D[p]`.

1. Buckets with `R[p]>1` and `R[p]<-1` define reusable boundary prices.
2. If the boundaries leave an open interval, `Grid.query((L+U)/2)` inserts a
   dyadic proposal in an anytime trie and returns a rational price.
3. If no singleton bucket is available, `score()` computes two nonnegative
   rational weights from `R`, `D`, and `t`; `ticks()` rounds their normalized
   ratio to an integer lottery with denominator
   `Q = 2^(2 floor(log2 t))`.
4. `draw(getrandbits)` consumes exactly `2 floor(log2 t)` private bits and
   returns one offered price.  The opponent callback in `play()` runs before
   this draw.
5. `finish(p,y)` updates only the sampled bucket:
   `R[p] <- R[p] + y - p`, and resets or increments `D[p]` exactly.

All arithmetic in the source is `int` or `fractions.Fraction`.  The verifier
rejects float literals, random imports, and `assert` nodes in the source.

## Exact polynomial bit/space/time ledger

Let `t <= T`, `k=floor(log2 t)`, and let the active phase base be `B=2^b`.
For `B>2`, the table has

\[
 S_B=(2b+2)^B
\]

raw states.  `chosen_B` advances only when the previous phase's conservative
bound fails, so the active table satisfies `S_B <=` the phase counter.  A table
entry stores an integer state index, an exponent in `[-b,b]`, and a successor
index, each with `O(log T)` bits.  Direct base-`E` indexing is available, so no
unit-cost real-number or hash assumption is needed for this bound.

At a grid depth `d`, a non-returning descent has
`M > B^(2d)`; since `M <= t`, `d < (log_B t)/2`.  Therefore a query visits
`O(log T)` nodes and each node touches `O(B)=O(log T)` side entries.  A
conservative scan of all active table rows instead of a hash lookup costs at
most `S_B <= T`; consequently a safe per-round bound is
`O(T log^c T)` bit operations for a fixed horizon, for a fixed constant `c`.
The actual source uses a dictionary lookup and is no slower than this scan
bound in the accounting model.

Building one table uses at most `O(S_B^2 B^2)` integer comparisons and
successor operations.  Summing over the dyadic phases and charging
`O(log T)`-bit operands gives the explicit safe total bound

\[
 O(T^2\log^5(2T))\quad\text{bit operations through horizon }T.
\]

The trie has at most one node per proposal-prefix, hence
`O(T log^2(2T))` words; cached phase tables and `R,D` dictionaries fit in the
same polynomial envelope.  Every stored price has denominator at most
`2B^d`, and every balance is a sum of at most `T` copies of one such price, so
their numerators and denominators have `O(log T)` bits.  The private random-bit
budget is exact:

\[
 2\lfloor\log_2 t\rfloor\text{ bits at round }t,
 \qquad \sum_{t\le T}2\lfloor\log_2t\rfloor=O(T\log T).
\]

These are properties of the candidate implementation, not a proof that its
ledger is bounded by `T^{g(s_G)}`.

## Empirical receipt

`verify_polybit_05905.py` uses only `Fraction` arithmetic and explicit
`check(...)` calls (zero Python `assert` statements).  It performs:

* 384 exact rounding cases and phase-table shape/budget checks;
* three deterministic 6,000-round streams (18,000 explicit rounds total),
  with independent bucket-ledger reconstruction, private draw ordering,
  exact bit-length bounds, and dyadic lottery checks;
* 19 independent negative controls, all rejected;
* byte-identical normal and optimized interpreter outputs.

Commands:

```text
PYTHONDONTWRITEBYTECODE=1 python3 -B verify_polybit_05905.py
PYTHONDONTWRITEBYTECODE=1 python3 -B -O verify_polybit_05905.py
cmp -s run_normal.log run_optimized.log
```

Both modes return `RC=0`; the emitted result is intentionally
`STOP_GATE_UNMET`, not a fabricated `g_G` forecaster claim.  The missing item
is a finite, entry-measurable Gaussian-policy oracle (or a new proof that the
existing state machine satisfies the Gaussian pressure accounting).
