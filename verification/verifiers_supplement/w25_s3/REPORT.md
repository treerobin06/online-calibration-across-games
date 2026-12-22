# Wave 25, scout 3: the ternary row-factorized bottleneck

**OBSTRUCTION_THEOREM. No improved K=3 forecasting exponent is claimed.**
The retained W17 power is strictly between 0.710295264105953 and
0.710295264105954. The rational upper endpoint is
355147632052977/500000000000000; its difference from the *rounded*
0.710296 is 367947023/500000000000000. New gain over W17: zero.
There is no new general-K bound.

## The four mechanisms

| Candidate | Numerical or structural test | Conclusion |
|---|---|---|
| Independent moments, aspect ratios | At the diagonal shape n comparable to M^{1-x}, x in (0.086098068,0.086098069), the function (1-3x)H_p+2px is globally minimized at the W17 q. | Different q values on different axes, tolerances, or fibers do not lower the worst power of the specified positive certificate. An algorithm that proves a diagonal shape unreachable is outside this result. |
| Triangular, simplicial or hexagonal geometry | On the actual ternary triangular grid a sweep of integer levels x+2y reproduces a scalar tree on *all three* barycentric lines simultaneously, at N designated cells per entry. | The effective factor of one transverse length is necessary for raw joint pressure. Changing fixed directions or constant factors is not a dimension saving. Not a no-go for all hexagonal tilings or non-line tests. |
| Hierarchical sign or descend | At each designated prefix the entire two-sided test on one line equals that on each other line, even on the same future realization. The finite example gives expected pressure 103/96 on four scalar ranks and 103/24 on the designated triangular-grid entries. | Multiplying marginal probabilities as though independent is false; choosing a line based only on the current prefix cannot suppress these copies. A new conditioned, action-dependent alphabet may still help. |
| Reserve and list costs | The positive feasible array in Proof B survives all allowed row inequalities at once, respects per-label caps, and balances reserve M/D against finest directional price n delta at D comparable to M^{2x}. | Reducing the power requires an additional constraint on actual histories, an altered reserve mechanism or stronger scalar input. Joint realizability of this array is not presumed. |

## Where the number comes from

W17 (25a) specializes to 2q=1+3h, cos(pi h)=1-1/q. At the bad scale
the scalar count-power per residual subword is h+x, less than the
available alphabet power 1-3x; the physical cap therefore does not
save a power. At D=M^{2x} the separate base and axis invoices both
have exponent 2+h in M. Balancing against T/M gives 1-1/(3+h).
To reach 0.709, 0.705 or 0.700 this template would need h below
127/291, 23/59 or 1/3 respectively. The current h is strictly larger
than all three. Coarse constants or log savings are not improvements
in the requested power.

The work adds an actual-word two-sided sharp pressure comparison in
terms of the *true* scalar M_q, and a separate primal optimality argument
for W17's specified row-count/reserve relaxation, even when its scalar
moments and directional tolerances are not fixed in advance. It does not
claim Gaussian sharpness, a new calibration lower bound, or optimality
of all policies on rectangles or on simplices. W24 rules out the
particular whole-component Gaussian cut account; we did not extrapolate
that fact to arbitrary local insertion events.

## Reproduction and provenance

Dedicated Devices environment: yao-gpu01-apostle-annal-9e-icloud; uname
hostname: yao-gpu01. All generated files and the isolated local Git work
tree are inside
`<repo-relative>`.
The directory was empty at entry and contained no SPEC.md. No other
repository or cluster was modified. No GPU, SSH, online source or model
service was needed. The two supplied mathematical references were read
only and were checked again by both verifier invocations:

- `<repo-relative>`: `16b9076016c724801ccdb438cb0fb2c9138fdd655174019213b9bfe670abe961`
- `<repo-relative>`: `78f349d52df370be2a3d8ad7dbdd34a66c282a270a69e65ba46d0612edf59e15`

Run from the output directory:

    python3 -B verify_k3_upper_new.py
    python3 -B -O verify_k3_upper_new.py
    cmp VERIFY.normal.log VERIFY.optimized.log
    sha256sum -c SHA256SUMS

Both verifier processes returned 0; the saved logs were byte-identical
with SHA-256 `092b8ef36aa2ef82455f6a4eade5f3687eb31c1a68808e5c021e15e4815d0960`.
The verifier encloses the root with the alternating Machin/arctangent
and cosine sums (W17 §13), uses integer square-root outward rounding for
the saddle derivative, checks both caps, and runs the annotated finite
window example against the *actual* grid-letter prefixes and all future
branches. It also replays reserve/axis crossover at six tolerances with
the two exact moments (p,H_p)=(1,1/2),(2,1/3), including singleton
saturation. All 22 negative controls must fail at their named checks.
Inputs in RESULT.json representing decimals are strings. All numerical
verification uses integers or rational arithmetic, without binary floats
or optimization-sensitive assertions. The finite audit does not prove
the all-N or all-p statements: those are proved analytically in PROOFS.md.
