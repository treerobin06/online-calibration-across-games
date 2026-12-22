# Wave-25 Scout 4: a sharp obstruction for the all-events Gaussian comparison

**Verdict: OBSTRUCTION_THEOREM.** The nonstationary Gaussian covariance search cannot lower the asymptotic exponent of the comparison in GAUSSIAN_PROOF.md, equations (8)–(9). This is a limitation of that proof method; it is not a lower bound on word-tree pressure or a universal no-go for Gaussian first-crossing-only proofs.

For m=n−1 increments, d=tr(T)/m, uniform canonical cut norm ≤ρ, and R² the maximum variance of any consecutive interval, our finite inequality is

    R² ≥ (1−ρ)/[9(1+ρ)2^(1+α)] · d · m^(1−α),     α=2 asin(ρ)/π.

This covers arbitrary PSD triangular arrays and arbitrary diagonals, without assuming all subintervals already have a uniform scaling exponent. Nonpositive lower variance bounds cannot be hidden in normalization: the original minorization needs a positive λ. With unequal positive diagonal, the direct global cut budget obeys 1+P₀/λ ≥ R/min_j sd(X_j). The exponent is sharp, by the fractional stationary construction. In particular the accounting using the all-events cut comparison cannot move the intersection s_G∈(0.442060315901415,0.442060315901416) or g_G∈(0.590509704658592,0.590509704658594). No numerical improvement to g_* is claimed. A proof with other accounting or inequalities for only reachable first crossings is open.

The stationarizing idea is explicitly anticipated in MISSION_A_CARBON.md:70. A naive truncated translation average of one finite covariance need not be exactly Toeplitz and control of its whole range does not give scale-by-scale power bounds. PROOFS.md supplies an independent-block extension, an exact covariance average, an analytic sector certificate from the cut norm, and a finite Poisson lower/Abel upper bound. It also checks normalization for heterogeneous variances. We do not claim priority beyond what these references establish.

## Gaussian experiments

Each n is the number of letters; m=n−1. At q=122103/100000, ρ=22103/122103≈0.181019303375. Minimized the maximum interval variance over dense symmetric matrices with diagonal ≥1 and all prefix/suffix PSD comparisons. We used a smooth log-sum-exp maximum, cut log determinant barriers, and full projected gradient descent with feasibility backtracking (3 stages, 55 accepted steps each). A fractional stationary starting ray was enlarged within the feasible cone before adding an unequal diagonal. The recorded best *primal* iterate need not be optimal. No dual certificate, finite-size fit or MC inference is used for the theorem.

| n | stationary fractional R² | best dense R², rational witness | max cut norm (floating) | diagonal min..max (floating) |
|--:|--:|--:|--:|--:|
|4|2.730793|1794787/800000|0.1810070833|1..1|
|8|5.844795|144911039/31250000|0.1810121176|1..1.024401|
|16|11.527417|4508396849/500000000|0.1810169455|1..1.031393|
|32|21.959633|85748221/5000000|0.1810159047|1..1.033140|
|64|41.163858|32171339209/1000000000|0.1810160231|1..1.034333|

Each matrix improves the *finite* fractional witness at that n. The sqrt(log n) slack between diameter and expected Gaussian range is subpower; a small finite R² is not a certificate on word pressure. The exact checker verifies every cut after independently rounding the primal covariance to denominator 10⁹. It factors in rational fixed point and checks strict diagonal dominance of the residual, so no eigenvalue tolerance is needed. The PSD checks count 2+6+14+30+62=114; matrix T itself is a convex combination of the cut certificate and its block diagonal.

## Non-Gaussian tests

For every n=4,…,32, the finite DP enumerated height/maximum/last-sign probabilities of independent negatively coupled sign pairs (r=1/5). At q=1.01,1.10,1.22103,1.30,1.50 the point comparison passed at the required power respectively **no, no, yes, yes, yes**. The exact point threshold for this law is 1−log₄(6/5)≈0.8684827971; at q=1.22103 only 0.8467262111 is needed. But a hard threshold t=1−h gives A=B=h/2, J=3h/10. This rules out the required integrated comparison at every q on the grid (indeed every p>1/2), already on four letters. At n=4,8,16,32 the exact initial P₀ values are 9/20, 2127/2000, 38301207/20000000, 1243533080282283/400000000000000. Additional checks multiply all increments by a common Pareto(3) radius, producing a finite-variance, continuous-marginal heavy-tail example with identical normalized increment correlations: now A=B=1/(4t²), J=3/(20t²) for t≥1, so the same integrated obstruction persists. These are exact tests of two candidates, not an optimum over non-Gaussian paths.

## Reproduction and evidence

Run from this directory with ordinary Python 3:
1. `python3 -B experiments.py` (NumPy only; BLAS threads pinned to 1) and `python3 -B pack_witnesses.py` reproduce the five dense matrices, 29 discrete plus 29 continuous-marginal results, and rounded primal witnesses.
2. `python3 -B verify_w25_s4.py` and `python3 -B -O verify_w25_s4.py` use only the standard library, fractions and denominator-cleared integers. They verify 114 exact LMIs, maximum interval sums, the phase-average identity, 16 sign rectangles, the critical root enclosure, 15 endpoint scales for each family, all 29 DP sizes in both families, and negative controls. They check exact finite witnesses, not the infinite-dimensional analytic argument.
3. `cmp verify.normal.log verify.optimized.log`; `sha256sum -c SHA256SUMS`. The floating-point candidates were also generated twice and compared byte for byte on compute-node.

Only the assigned w17 PROOFS.md and the seven files in shared_refs/w13_q1plus_refs were used as project references. The exact hashes are in REFERENCES.sha256. GAUSSIAN_PROOF.md:38–108,149–253 distinguishes normalization, all-events comparison and height shifts; w17 PROOFS.md:24–44,335–348 distinguishes a spectral-law first-crossing obstruction from universal claims. HEAT and VALLEY cover q=1; FLUX and OPUS_B_LOWER_IDEAS concern lower constructions; MISSION_A/D are proposals/commentary, not assumed theorems. No missing ANGLE.md was used as a premise, and no unlisted track was accessed for it. All output is confined to the specified, initially empty, non-Git directory on the official compute-node device. No remote jobs or GPU were needed.
