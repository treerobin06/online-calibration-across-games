# Wave 26 P2 binary word bound

**STRICT_IMPROVEMENT.** The all-size word bound in Theorem 6 of
`PROOFS.md` gives
\[
 g_*\le \frac{31975523574641397}{54149023574641397}
 \le 0.590509698306284843278298 < 0.5905097 < g_G .
\]
The decimal rounds upwards. This improves the Gaussian benchmark by
about \(6.35\cdot10^{-9}\). It does not reach 0.5905, 0.5900 or 0.588.
This is a mathematical proof with an exact arithmetic certificate.
The previous Lean result remains the formalized bound.

The proof uses the tree criterion in the question. Section 17.1 first
bounds \(M_{1.221030157951}(n)\) by \(n^{.44206027390142}\).
Interpolation gives \(s=9802023574641397/22173500000000000\)
with \(M_{1+s/2}(n)\le n^s\) for every size.

## What changed in the argument

1. A law on the alphabet is obtained by changing fractional Gaussian
   heights by a small integral of scaled tents. The coefficient of
   each tent is a smoothed third angular harmonic of two contrasts
   from three sites. This preserves the span estimate.
2. At each cut, a change of variables removes all maps supported on
   just one side, leaving cost proportional to the logarithmic number
   of scales. The Gaussian entropy deficit controls every mode except
   a slowly varying balanced shift. A signed cubic integral on this
   remaining two-dimensional input has a certified positive payoff
   after averaging. This proves (40) uniformly for sufficiently
   rare events of the new law.
3. The excursion argument only charges entries in a short window
   of suffix probabilities. At these entries the threshold product
   is small enough to charge a factor \(n^{0.000000042}\) more
   per surviving bill. Two neighboring Gaussian word bounds handle
   the complement. The gain does not require a stronger Gaussian
   inequality for arbitrary events.

Section 12 gives a second, qualitative proof using common interval
eligibility marks. The numerical fraction comes solely from the
quantitative transport argument of Sections 13–21.

## Earlier obstructions and their limits

The supplied W17 result takes an infimum over arbitrary barrier
configurations for the spectral density
\(|1-e^{i\theta}|^{1-2H}\), for all \(0<H<1/2\). It does not
assert failure for every individual threshold. It leaves reachability
explicitly open. The W25 result tests all Gaussian events. In this
track, Sections 1–6 derive the range obstruction even from hard
first crossings in arbitrary unequal-variance finite Gaussian arrays
in the indicated power range. Section 8 gives a single configuration
that defeats all new height selectors simultaneously, for the two
spectra including ordinary fractional Gaussian noise and
\(q<1/(1-\cos(\pi H))\). Its online corollary has explicit
continuity and locality assumptions. Section 11 covers independent
common scales including integrable fractional Student laws. None
of these theorems covers the nonlinear law in (42).

## Finite diagnostics

The first runs used CPU dynamic programming, Gaussian finite matrices
and explicit finite word-tree searches. The following numbers record
different tests. The valley estimates are averages for a specified
family using \(n-1\) letters. The pool is a restricted search, and
the last column is the top canonical correlation of two equal arms of
length \(n/2-1\) with fractional Gaussian increments at \(H=.4420603\).

| n | Valley at q=1.22 | Valley at q=1.22103 | Standard error at q=1.22103 | Extended pool at q=1.22103 | Cut correlation |
|---:|---:|---:|---:|---:|---:|
| 4 | 1.184284 | 1.184021 | 0 | 1.203580 | .077180 |
| 8 | 1.410165 | 1.409472 | .000262 | 1.427432 | .097487 |
| 16 | 1.695241 | 1.693893 | .000519 | 1.672704 | .109405 |
| 32 | 2.062478 | 2.060148 | .001176 | 1.903470 | .118071 |
| 64 | 2.527641 | 2.523886 | .002972 | 2.135570 | .124931 |
| 128 | 3.146803 | 3.140928 | .007395 | 2.329061 | .130598 |

The first three sizes use 300,000 trials per size, then 150,000,
50,000 and 16,000. At size 4 the valley score is deterministic.
The two powers use the same paths. At 128 the log score divided by
log size at the second power is .23588. It has no interpretation
as an asymptotic upper bound. The contact proxy at 128 is .127799
against the canonical correlation .130598. The finite behavior of
these diagnostics alone cannot resolve the exponent question.

For the **unrestricted** tree supremum, Sections 9–10 prove
the following enclosures.

| q | \(M_q(4)\) | \(M_q(8)\) |
|---:|---:|---:|
| 1.22 | [1.20393435350690, 1.20393435350699] | [1.42991617195902, 1.437681854] |
| 1.22103 | [1.20357973883180, 1.20357973883189] | [1.42914744854616, 1.437681854] |

At four letters (18) gives the exact variational value. At eight
letters a sparse Fenchel certificate of 36,049 states pairs with
an explicit tree. The grid error is charged to suffix records,
without assuming a bound on the tree depth. Exact optima at
16, 32, 64 and 128 remain unknown here.

## Reproduction and scope

Run from this directory with Python 3.11 or later and only the
standard library for the verification.

```sh
python3 -B verify_w26_p2.py
python3 -B -O verify_w26_p2.py
sha256sum -c SHA256SUMS
```

All numbers in the verifier are fractions or fixed-denominator
integers. The code reads the five certificate files and recomputes
the moment tests and signed sums. Section 19 uses 57 Bernstein
rectangles including internal nodes. Section 20 checks 1680 exterior
cells, and Section 21 checks 1005 pressure nodes. The verifier
also checks 545,813 positive envelope pairs for the finite dual,
and rejects 36 in-memory negative controls. The analytic reductions
and limiting arguments require mathematical review. The verifier
does not formalize them.

The files in `diagnostics/` include the floating point exploratory
programs and data, separate from the proof arithmetic. The subfolders
`parts/` and `scratch/` contain local drafts and exploratory material
and are unnecessary for verification. The standalone proof and the
certificate files at the root are authoritative.
