# Formal Verification Library: Online Calibration Across Games and Dimensions

This independent Lean 4.19.0 library formalizes **675 public kernel-checked theorems** (`674` entries audited in `VerifyAxioms.lean`: `673` public theorems + `1` inductive predicate `OneExponent.Multiclass.TraceSpec`, plus `2` structural trace lemmas `TraceSpec.stopped_only_last` and `TraceSpec.prefix`; `0 sorry`, standard axioms `propext`, `Classical.choice`, `Quot.sound` only). It covers the four-game ordering ($F_T \le B_T = O_T \le V_T$), the filtered-word pressure threshold $s_*$, direct finite bounds, rational certificate arithmetic, and an **unconditional end-to-end proof** of the ternary fractional lower bound $F_3(T) \ge 2^{-19}T^{5/8}$ (`ternary_five_eighths_lower`), from which `binary_vs_ternary_separation` derives $V_T = o(F_3(T))$ given the paper's binary upper-transfer premise `UpperBound sStar` and certified cap $g(s_*) \le 605391/1000000$. The library does not import external certificate verdicts as axioms.

## Reproduce

Run from this directory with Bash, Python 3, and Elan (`leanprover/lean4:v4.19.0`, Mathlib `v4.19.0` commit `c44e0c8ee63ca166450922a373c7409c5d26b00b`):

~~~bash
export PATH="$HOME/.elan/bin:$PATH"
./verify.sh
~~~

The verifier scans all `.lean` files across all `OneExponent.*` namespaces for forbidden constructs (`sorry`, `admit`, `axiom`, `native_decide`, `ofReduceBool`, `unsafe`, `implemented_by`), checks exact coverage against `VerifyAxioms.lean`, builds all targets via `lake build`, verifies every `#print axioms` receipt in `AXIOMS.log` uses only `{propext, Classical.choice, Quot.sound}`, and verifies both negative controls fail with unsolved goal `⊢ False`. See `AXIOM_AUDIT_RECEIPT.txt` for the archived 674-entry axiom audit receipt.

## What is proved

| Result | Lean entry point | Scope |
| --- | --- | --- |
| Exact-price loss and shared Farey rounding | `farey_affine`, `farey_mean`, `round_policy` | Every fixed string. One rounding decision per distinct price in the whole tree. |
| Game comparison | `four_game_sandwich`, `game_value_bounds` | Unconditional $F_T\le B_T=O_T\le V_T$ for every horizon. For $T>0$ all values lie between $1/2$ and $T$. |
| Pressure and fixed point | `rate_limit`, `d_lipschitz`, `star_minimum`, `violation_iff` | Finite trees with no common length limit. The supremum need not be attained. |
| Interior threshold | `d_zero_strict`, `star_growth_interval` | Unconditional $0<s_*<1$ and $1/2<g(s_*)<2/3$. The quadratic potential gives the upper bound. The hidden coin gives $g(s_*)>7/13$ by `three_letter_growth`. |
| Pure request rounding | `issued_causal`, `rounded_interval`, `pure_label_cost` | Sparse proposals, simultaneous interval estimates and opening costs on a surviving suffix. |
| Separated-block lemma | `separated_presample`, `separated_blocks` | A single presampled law forces $\xi m\,\mathbb E K/384$ against all fractional policies given directional protection and enough rounds. |
| Direct finite bounds | `midpoint_lower_games`, `adaptive_two_thirds` | For $T\ge 1$, $T^{10/19}/(384\cdot 2^{10})\le F_T$ and $V_T\le 3T^{2/3}$. These need no transfer or certificate premise. |
| Theorem 1 | `theorem_one_bounds`, `theorem_one`, `from_transfers` | Quantitative comparison and common logarithmic rate conditional on the two transfer implications below. |
| One-sided corollaries | `adaptive_littleO`, `adaptive_littleO_of_pass`, `violation_forces_growth` | The first two require an upper transfer and a cap or universal test. The third requires a lower transfer and a finite violation. |
| Sharp bracket | `certified_growth`, `g_bracket` | Requires a lower violation and an upper pass, or the corresponding scalar comparisons. The comparisons of fixed rational endpoints, widths and decimals are unconditional arithmetic. |

### Game semantics

A deterministic plan assigns a real price in $[0,1]$ to every time and strict outcome prefix. Freezing a forecaster's private tape lets it reconstruct its own past prices. A tape is a probability measure on these plans. Exact-price loss is Borel and integrable under every such measure. A pure opponent maps plans to binary strings. Its measurable fibers and agreement on earlier outcomes and prices enforce simultaneous play. The supremum is over pure opponents. A mixture cannot exceed that supremum. The model allows discontinuous losses at collisions.

The fractional policy can use a common finite support because there are finitely many prefixes. The known-law value optimizes over all laws of binary strings and the pure plans available to a forecaster told that law. For fixed strings the dictionary consists of the fractions with denominator at most $T$. At the empty horizon there are no nodes and the dictionary convention uses denominator one. Mean-preserving rounding preserves internal decisions. Marginalization and Jensen's inequality apply to the resulting finite lotteries. Separating the convex payoff set from an open box gives finite minimax with arbitrary positive slack. The adaptive minimax reduction keeps the historical prices visible to the opponent.

### Pressure and finite transfers

A word has stop, emit and binary mix constructors. Real probabilities permit arbitrary finite branching. A mix above an emission is revealed at entry. A mix strictly below it is hidden. Empty suffixes satisfy both directions. The arrival ledger expands the recursion into reach weights and conditional probabilities. The hidden and revealed experiments have entry products $1/4$ and $0$, respectively, and total scores $5/4$ and $1$. The proofs include the Cauchy record estimate, lexicographic composition with empty inner words, Hölder interpolation and convergence over all alphabet sizes.

The strict interiority argument in [the companion note](note/main.pdf) is an additional proof. At zero exponent the ternary partition gives
$16388\log D_0(3^k)\le(16388\log 3-1/24)k+6$.
The leaf entropy coefficient is $8192=4\cdot2048$. The logarithmic coefficient is $2\cdot8192+4$. These loose constants suffice for strict sublinearity. They do not certify the sharper upper endpoint.

The separated-block argument uses a backward potential for each price. Future survival weights account for the independent fill bit. Subtracting a fraction of the current norm telescopes local gains. The capacity bound uses the maximum number of visits over the finite tree. Directional promises are required at every emission, including any zero-weight branches retained in the representation. The midpoint example halves an ordered interval eight times per digit and uses fresh copies at every hit. The public-grid upper bound discretizes conditional means and controls centered second moments under arbitrary priors on reply vectors.

### Where the proof stops

Write $L=1+\lceil\log_2 T\rceil$, $\ell=1+\log_2 L$ and $g=g(s_*)$. The two assumptions in [MainEquivalence.lean](OneExponent/MainEquivalence.lean) have the following quantifiers.

* `UpperBound sStar` supplies some positive $C$ with $V_T\le C T^g L^{2-g}$ eventually.
* `LowerBound sStar` supplies, for every $\varepsilon>0$, a positive $c_\varepsilon$ with $c_\varepsilon T^g/(L^3\ell^{3+\varepsilon})\le F_T$ eventually.

The word-side premises for `from_transfers` follow from `star_pass` and `near_violations`. The limit uses the true ceiling and both logarithmic factors. The ratio theorem gives $V_T/F_T\le K L^{5-g}\ell^{3+\varepsilon}$ eventually under the same two assumptions. The little-o result needs only the upper assumption and $g\le15999/25999$ or a pass at $5999/10000$.

The library leaves open the full weak-to-strict transformation, coupon and hidden-rank construction, continuous maximal estimate, and sharp removal and concentration argument in Appendix B. Appendix C still needs the weighted product counting construction, chronological second moment, capping, selection of favorable scales and bootstrap at the critical power. The multitype lift and its report constraints in Appendix D, and the certified shifted hierarchy and subdivision proof in Appendices E and F, remain outside the formal proof. The exact-rational verifier checks the finite certificates. It does not establish either asymptotic transfer, construct a Lean violation or discharge a Lean universal pass. The numerical comparisons do not verify bibliographic attribution or priority.

## Companion data and reproduction

The paper reference is the frozen copy of *One Exponent for Binary Online Calibration* with SHA-256 `2acb75dc3b6ff4763e1171ebc17bc28d1a66729e30f2ad82c630ed1985988af9`. The companion verifier has SHA-256 `fd9b72519e9481677bc1439e69d9fbdea1bf1d6215780abb6ae7f5052bb7bb9d`. The audit specification is `CONSOLIDATED_SURGERY_SPEC.md` in the parent directory. The companion verifier is external to this package. Use its explicit frozen input when the audit workspace is available.

~~~bash
export PATH="$HOME/.elan/bin:$PATH"
python3.12 -B -u ../verify_one_exponent.py \
  ../../../paper/gf1-spr-l1-calibration/audits/frozen_pre_craftv62_20261221/main.tex
~~~

The replay checks the lower certificate's twelve states, 39 slots, 40 terminal outcomes, 9,084 slot corners, 744 geometry obligations and 7,068 backward evaluations. It also checks the upper certificate's 6,826 leaves up to depth 25. All ten tamper controls must be rejected. The independent note has its own arithmetic check and cold typesetting command.

~~~bash
export PATH="$HOME/.elan/bin:$PATH"
python3 -B verify_note.py
./build-note.sh
~~~

The latter needs the installed TeX distribution, Craft style sources, `pdf-craft-audit` and `paper-zero-defect-gate`. It creates a fresh build under `.lake/evidence` and produces `note/main.pdf`. This is a companion proof note. The manuscript is outside the build.

On the audit host the discovery tool passes `--dir` to an optional benchmark checker that takes a positional directory argument. Its report retains that subcommand's status. The build driver also calls the original benchmark checker directly with the positional note directory when the repository is available. The note contains no benchmark data. The mathematical checks use the two dedicated verifiers described above.

## Theorem index

Every name below belongs to namespace `OneExponent`. Line numbers refer to the frozen manuscript. The comparison baselines and the revealed-coin correction also use section 1 of the audit specification. Supporting lemmas are grouped by the paper argument they implement. Additional proofs are identified separately.

There are **408 named theorems** across 36 files with proofs. [CoreInequalities.lean](OneExponent/CoreInequalities.lean) and [OneExponent.lean](OneExponent.lean) are import modules. [VerifyAxioms.lean](VerifyAxioms.lean) requests a receipt for each theorem.

### Games and finite minimax

* [PriceLedger.lean](OneExponent/PriceLedger.lean) — Introduction 38–62 and Appendix A 455–474. Exact buckets, triangle inequality and dry-then-wet price splitting.
  [`bucket_counts`](OneExponent/PriceLedger.lean#L27), [`error_extend`](OneExponent/PriceLedger.lean#L35), [`error_bounds`](OneExponent/PriceLedger.lean#L45), [`collision_identity`](OneExponent/PriceLedger.lean#L63), [`collision_le`](OneExponent/PriceLedger.lean#L76), [`dry_wet_same`](OneExponent/PriceLedger.lean#L92), [`dry_wet_split`](OneExponent/PriceLedger.lean#L97).

* [Lottery.lean](OneExponent/Lottery.lean) — Appendix A 474. Finite randomization, expectation and absolute-value Jensen.
  [`avg_const`](OneExponent/Lottery.lean#L20), [`avg_map`](OneExponent/Lottery.lean#L25), [`avg_mono`](OneExponent/Lottery.lean#L31), [`avg_le`](OneExponent/Lottery.lean#L39), [`le_avg`](OneExponent/Lottery.lean#L42), [`avg_finset`](OneExponent/Lottery.lean#L45), [`avg_mul`](OneExponent/Lottery.lean#L51), [`avg_abs`](OneExponent/Lottery.lean#L57).

* [Farey.lean](OneExponent/Farey.lean) — Section 2 and Appendix A 474. Dictionary, affine gap, bracket, shared rounding and policy reduction.
  [`mem_farey`](OneExponent/Farey.lean#L13), [`farey_affine`](OneExponent/Farey.lean#L20), [`grid_mem`](OneExponent/Farey.lean#L42), [`zero_grid`](OneExponent/Farey.lean#L44), [`bracket`](OneExponent/Farey.lean#L47), [`farey_mean`](OneExponent/Farey.lean#L83), [`shared_rounding`](OneExponent/Farey.lean#L90), [`round_policy`](OneExponent/Farey.lean#L119).

* [Fractional.lean](OneExponent/Fractional.lean) — Section 2 lines 63–73 and Appendix A 455–474. Prefix marginalization and the known-law game.
  [`marginal_bucket`](OneExponent/Fractional.lean#L34), [`marginal_jensen`](OneExponent/Fractional.lean#L44), [`ev_mono`](OneExponent/Fractional.lean#L62), [`ev_const`](OneExponent/Fractional.lean#L65), [`ev_avg`](OneExponent/Fractional.lean#L68), [`fractional_upper`](OneExponent/Fractional.lean#L87), [`bayes_lower`](OneExponent/Fractional.lean#L95), [`grid_bayes_lower`](OneExponent/Fractional.lean#L108).

* [FourGames.lean · GameFoundations](OneExponent/FourGames.lean) — Appendix A 455–474. Supporting measurability argument, symmetry of the last prefix and positive values.
  [`error_per_visit`](OneExponent/FourGames.lean#L20), [`loss_measurable`](OneExponent/FourGames.lean#L36), [`loss_integrable`](OneExponent/FourGames.lean#L57), [`fractional_law_lower`](OneExponent/FourGames.lean#L65), [`same_entry`](OneExponent/FourGames.lean#L74), [`last_round_cost`](OneExponent/FourGames.lean#L84), [`fractional_half`](OneExponent/FourGames.lean#L98).

* [SeparationWeights.lean](OneExponent/SeparationWeights.lean) — Appendix A 474. Separation of mixed payoffs from a strict box and normalization of a nonnegative functional.
  [`convex_box`](OneExponent/SeparationWeights.lean#L18), [`open_box`](OneExponent/SeparationWeights.lean#L28), [`convex_payoff`](OneExponent/SeparationWeights.lean#L33), [`separation_law`](OneExponent/SeparationWeights.lean#L40).

* [FiniteMinimax.lean](OneExponent/FiniteMinimax.lean) — Appendix A 474. Open-set Hahn–Banach separation in Mathlib gives the finite minimax comparison.
  [`finite_minimax`](OneExponent/FiniteMinimax.lean#L8), [`grid_minimax`](OneExponent/FiniteMinimax.lean#L22), [`fractional_le_bayes`](OneExponent/FiniteMinimax.lean#L28).

* [FourGames.lean · FourGames](OneExponent/FourGames.lean) — Appendix A 455–474. Tape integration, pure opponents and all three comparisons.
  [`adaptive_integrable`](OneExponent/FourGames.lean#L146), [`adaptive_le_horizon`](OneExponent/FourGames.lean#L156), [`lottery_measure`](OneExponent/FourGames.lean#L162), [`oblivious_upper`](OneExponent/FourGames.lean#L182), [`oblivious_le_bayes`](OneExponent/FourGames.lean#L190), [`bayes_le_oblivious`](OneExponent/FourGames.lean#L203), [`oblivious_le_adaptive`](OneExponent/FourGames.lean#L226), [`fractional_le_oblivious`](OneExponent/FourGames.lean#L237), [`four_game_sandwich`](OneExponent/FourGames.lean#L240), [`game_value_bounds`](OneExponent/FourGames.lean#L245).

### Pressure, alphabet growth and the critical parameter

* [Prelude.lean](OneExponent/Prelude.lean) — Section 2 lines 82–96. The rational and real growth transform and its strict monotonicity.
  [`g_strictMono`](OneExponent/Prelude.lean#L14), [`g_real_strictMono`](OneExponent/Prelude.lean#L21), [`g_cast`](OneExponent/Prelude.lean#L28).

* [WordTree.lean](OneExponent/WordTree.lean) — Section 2 lines 74–125 and Appendix A 476–480. Entry ledger, record budget, singleton and coin experiments.
  [`score_ledger`](OneExponent/WordTree.lean#L47), [`Z_ledger`](OneExponent/WordTree.lean#L56), [`surv_bounds`](OneExponent/WordTree.lean#L60), [`product_bounds`](OneExponent/WordTree.lean#L71), [`Z_nonneg`](OneExponent/WordTree.lean#L76), [`Z_antitone`](OneExponent/WordTree.lean#L85), [`reserve_nonneg`](OneExponent/WordTree.lean#L99), [`reserve_step`](OneExponent/WordTree.lean#L102), [`record_budget`](OneExponent/WordTree.lean#L117), [`cauchy_arrival`](OneExponent/WordTree.lean#L131), [`Z_record`](OneExponent/WordTree.lean#L134), [`Z_bound`](OneExponent/WordTree.lean#L137), [`Z_le_D`](OneExponent/WordTree.lean#L140), [`D_bound`](OneExponent/WordTree.lean#L147), [`D_nonneg`](OneExponent/WordTree.lean#L149), [`single_letter`](OneExponent/WordTree.lean#L152), [`one_le_D`](OneExponent/WordTree.lean#L155), [`D_antitone`](OneExponent/WordTree.lean#L158), [`hidden_product`](OneExponent/WordTree.lean#L166), [`revealed_product`](OneExponent/WordTree.lean#L169), [`hidden_score`](OneExponent/WordTree.lean#L172), [`revealed_score`](OneExponent/WordTree.lean#L176), [`three_letter_lower`](OneExponent/WordTree.lean#L179).

* [Composition.lean](OneExponent/Composition.lean) — Appendix A 476–480. Relabeling, lexicographic substitution and supermultiplicativity.
  [`Z_emit`](OneExponent/Composition.lean#L9), [`Z_mix`](OneExponent/Composition.lean#L12), [`surv_relabel`](OneExponent/Composition.lean#L20), [`Z_relabel`](OneExponent/Composition.lean#L27), [`D_alphabet`](OneExponent/Composition.lean#L34), [`digit_across`](OneExponent/Composition.lean#L45), [`digit_within`](OneExponent/Composition.lean#L51), [`surv_block`](OneExponent/Composition.lean#L65), [`surv_certain`](OneExponent/Composition.lean#L72), [`surv_substitute`](OneExponent/Composition.lean#L78), [`product_block`](OneExponent/Composition.lean#L94), [`Z_block`](OneExponent/Composition.lean#L105), [`Z_substitute`](OneExponent/Composition.lean#L122), [`D_mul_le`](OneExponent/Composition.lean#L134), [`D_supermultiplicative`](OneExponent/Composition.lean#L140).

* [Interpolation.lean](OneExponent/Interpolation.lean) — Appendix A 476–480. Normalized Young inequality and Hölder interpolation.
  [`holder_term`](OneExponent/Interpolation.lean#L10), [`holder_tree`](OneExponent/Interpolation.lean#L23), [`D_holder`](OneExponent/Interpolation.lean#L38).

* [PressureLimit.lean](OneExponent/PressureLimit.lean) — Appendix A 476–480. The power comparison, full limit and one-sided Lipschitz estimate.
  [`alphabet_log_pos`](OneExponent/PressureLimit.lean#L16), [`D_pos`](OneExponent/PressureLimit.lean#L19), [`rate_bounds`](OneExponent/PressureLimit.lean#L22), [`rate_bdd`](OneExponent/PressureLimit.lean#L28), [`rate_le_d`](OneExponent/PressureLimit.lean#L34), [`d_bounds`](OneExponent/PressureLimit.lean#L37), [`D_power`](OneExponent/PressureLimit.lean#L41), [`rate_power_lower`](OneExponent/PressureLimit.lean#L49), [`log_nat_atTop`](OneExponent/PressureLimit.lean#L70), [`rate_limit`](OneExponent/PressureLimit.lean#L73), [`d_antitone`](OneExponent/PressureLimit.lean#L87), [`rate_holder`](OneExponent/PressureLimit.lean#L94), [`d_diff`](OneExponent/PressureLimit.lean#L107), [`d_lipschitz`](OneExponent/PressureLimit.lean#L119), [`d_continuous`](OneExponent/PressureLimit.lean#L131).

* [WordPressure.lean](OneExponent/WordPressure.lean) — Appendix A 455–480. Unique positive fixed point, minimum pass, finite violations and the conditional endpoint bracket. The strict upper endpoint uses the next group.
  [`d_zero_lower`](OneExponent/WordPressure.lean#L13), [`d_zero_pos`](OneExponent/WordPressure.lean#L20), [`fixed_exists`](OneExponent/WordPressure.lean#L24), [`star_mem`](OneExponent/WordPressure.lean#L34), [`star_fixed`](OneExponent/WordPressure.lean#L35), [`star_pos`](OneExponent/WordPressure.lean#L37), [`star_unique`](OneExponent/WordPressure.lean#L44), [`pass_iff_d`](OneExponent/WordPressure.lean#L49), [`pass_iff`](OneExponent/WordPressure.lean#L61), [`star_pass`](OneExponent/WordPressure.lean#L70), [`star_minimum`](OneExponent/WordPressure.lean#L72), [`violation_iff`](OneExponent/WordPressure.lean#L75), [`exponent_witness`](OneExponent/WordPressure.lean#L86), [`near_violations`](OneExponent/WordPressure.lean#L90), [`star_growth_lower`](OneExponent/WordPressure.lean#L96), [`star_lt_one`](OneExponent/WordPressure.lean#L101), [`star_growth_interval`](OneExponent/WordPressure.lean#L104), [`certified_growth`](OneExponent/WordPressure.lean#L109).

* [HiddenBound.lean](OneExponent/HiddenBound.lean) — Additional quantitative check of the example at section 2 lines 114–125. A direct violation at one sixth gives a growth exponent strictly above seven thirteenths.
  [`hidden_all`](OneExponent/HiddenBound.lean#L8), [`hidden_violation`](OneExponent/HiddenBound.lean#L15), [`three_letter_growth`](OneExponent/HiddenBound.lean#L29).

### Additional strict-interiority proof

* [EntropyGap.lean](OneExponent/EntropyGap.lean) — Companion note, signed markers. Supporting entropy inequalities for the alternative to the numerical bound in Appendix E 820–951.
  [`massLog_scale`](OneExponent/EntropyGap.lean#L13), [`massLog_tangent`](OneExponent/EntropyGap.lean#L22), [`massLog_convex`](OneExponent/EntropyGap.lean#L33), [`sqrt_cost`](OneExponent/EntropyGap.lean#L48), [`unit_kl_gap`](OneExponent/EntropyGap.lean#L56), [`entropy_normalize`](OneExponent/EntropyGap.lean#L74), [`weighted_gap`](OneExponent/EntropyGap.lean#L81), [`entropy_uniform_gap`](OneExponent/EntropyGap.lean#L112).

* [TernaryCharge.lean](OneExponent/TernaryCharge.lean) — Companion note, local numerator and insertion. Child entropy, the two pivot regimes and terminal charge.
  [`triEntropy_parts`](OneExponent/TernaryCharge.lean#L19), [`cross_bound`](OneExponent/TernaryCharge.lean#L25), [`charge_derivative_floor`](OneExponent/TernaryCharge.lean#L33), [`charge_insert`](OneExponent/TernaryCharge.lean#L44), [`charge_terminal`](OneExponent/TernaryCharge.lean#L74), [`charge_scale`](OneExponent/TernaryCharge.lean#L95).

* [TernaryCurvature.lean](OneExponent/TernaryCurvature.lean) — Companion note, posterior averaging. Normalized perturbations, entropy gain and homogeneous subadditivity for a common pivot.
  [`perspective_jump`](OneExponent/TernaryCurvature.lean#L11), [`charge_expansion`](OneExponent/TernaryCurvature.lean#L19), [`curvature_lower`](OneExponent/TernaryCurvature.lean#L31), [`charge_jump`](OneExponent/TernaryCurvature.lean#L39), [`entropy_jump`](OneExponent/TernaryCurvature.lean#L61), [`side_delta`](OneExponent/TernaryCurvature.lean#L77), [`energy_add`](OneExponent/TernaryCurvature.lean#L89).

* [TernaryNode.lean](OneExponent/TernaryNode.lean) — Companion note, ordered cut. Invariance under child permutations, alignment, pure children and mixed nodes.
  [`good_total`](OneExponent/TernaryNode.lean#L24), [`good_add`](OneExponent/TernaryNode.lean#L26), [`good_scale`](OneExponent/TernaryNode.lean#L29), [`splits_coherent`](OneExponent/TernaryNode.lean#L32), [`charge_pivot`](OneExponent/TernaryNode.lean#L37), [`charge_swap`](OneExponent/TernaryNode.lean#L45), [`charge_cycle`](OneExponent/TernaryNode.lean#L49), [`energy_swap`](OneExponent/TernaryNode.lean#L53), [`energy_cycle`](OneExponent/TernaryNode.lean#L58), [`aligned_pure`](OneExponent/TernaryNode.lean#L63), [`energy_aligned`](OneExponent/TernaryNode.lean#L66), [`split_scale`](OneExponent/TernaryNode.lean#L79), [`split_insert`](OneExponent/TernaryNode.lean#L99), [`split_terminal`](OneExponent/TernaryNode.lean#L105), [`split_pure`](OneExponent/TernaryNode.lean#L111).

* [Hierarchy.lean](OneExponent/Hierarchy.lean) — Companion note, learning and convexity. A complete ternary tree, aggregated signed mass and conditional mixing.
  [`potential_succ`](OneExponent/Hierarchy.lean#L27), [`aggregate_good`](OneExponent/Hierarchy.lean#L34), [`aggregate_plus`](OneExponent/Hierarchy.lean#L39), [`aggregate_minus`](OneExponent/Hierarchy.lean#L47), [`aggregate_add`](OneExponent/Hierarchy.lean#L56), [`aggregate_scale`](OneExponent/Hierarchy.lean#L62), [`cut_scale`](OneExponent/Hierarchy.lean#L68), [`energy_scale`](OneExponent/Hierarchy.lean#L75), [`node_aligned`](OneExponent/Hierarchy.lean#L83), [`energy_subadditive`](OneExponent/Hierarchy.lean#L107), [`potential_mix`](OneExponent/Hierarchy.lean#L117).

* [MarkerInsertion.lean](OneExponent/MarkerInsertion.lean) — Companion note, charging each level. A vacant position changes only the ancestor path.
  [`unchanged_blocks`](OneExponent/MarkerInsertion.lean#L12), [`insert_path`](OneExponent/MarkerInsertion.lean#L26), [`aggregate_zero`](OneExponent/MarkerInsertion.lean#L69), [`potential_zero`](OneExponent/MarkerInsertion.lean#L74).

* [Terminal.lean](OneExponent/Terminal.lean) — Companion note, terminal budget. Off-cut excess, the disjoint sibling masses and the bound at the root.
  [`excess_swap`](OneExponent/Terminal.lean#L15), [`excess_cycle`](OneExponent/Terminal.lean#L20), [`excess_succ`](OneExponent/Terminal.lean#L25), [`excess_leaf`](OneExponent/Terminal.lean#L35), [`excess_outside`](OneExponent/Terminal.lean#L41), [`terminal_excess`](OneExponent/Terminal.lean#L60), [`potential_terminal`](OneExponent/Terminal.lean#L88).

* [Posterior.lean](OneExponent/Posterior.lean) — Companion note, conditional marker process. Survival signals, the vacancy invariant, equal-sign insertion and the expected budget.
  [`empty_marks`](OneExponent/Posterior.lean#L26), [`posterior_zero`](OneExponent/Posterior.lean#L29), [`posterior_stop`](OneExponent/Posterior.lean#L33), [`posterior_cut`](OneExponent/Posterior.lean#L37), [`posterior_mix`](OneExponent/Posterior.lean#L48), [`next_admissible`](OneExponent/Posterior.lean#L53), [`vacant_cut`](OneExponent/Posterior.lean#L80), [`posterior_insert`](OneExponent/Posterior.lean#L89), [`marker_account`](OneExponent/Posterior.lean#L103), [`tree_budget`](OneExponent/Posterior.lean#L138).

* [StrictSublinear.lean](OneExponent/StrictSublinear.lean) — Companion note, final logarithmic inequality. The supremum over words and the subsequence of powers of three imply d(0) < 1.
  [`reward_lower`](OneExponent/StrictSublinear.lean#L12), [`log_word_ceiling`](OneExponent/StrictSublinear.lean#L27), [`log_D_ceiling`](OneExponent/StrictSublinear.lean#L41), [`d_zero_strict`](OneExponent/StrictSublinear.lean#L52).

### Upper transfer and a direct public-grid example

* [UpperTransfer.lean](OneExponent/UpperTransfer.lean) — Appendix B 487–522. Balanced marks, overflow, modulo-eight buffers, the power and finite-average steps of U3, debt factors and the dyadic surcharge.
  [`balanced_censoring`](OneExponent/UpperTransfer.lean#L11), [`fair_mark`](OneExponent/UpperTransfer.lean#L22), [`overflow_budget`](OneExponent/UpperTransfer.lean#L33), [`modulo_eight_separation`](OneExponent/UpperTransfer.lean#L43), [`hardy_exponent`](OneExponent/UpperTransfer.lean#L51), [`hardy_average_product`](OneExponent/UpperTransfer.lean#L64), [`hardy_dominates`](OneExponent/UpperTransfer.lean#L75), [`exponential_debt`](OneExponent/UpperTransfer.lean#L83), [`reflected_debt`](OneExponent/UpperTransfer.lean#L92), [`pure_rounding_surcharge`](OneExponent/UpperTransfer.lean#L109), [`surcharge_sum`](OneExponent/UpperTransfer.lean#L111), [`dyadic_surcharge`](OneExponent/UpperTransfer.lean#L116).

* [DebtRounding.lean](OneExponent/DebtRounding.lean) — Appendix B 522. Mass truncation, deterministic causal selection, interval counts and conversion of a signed-label opening charge.
  [`keep_range`](OneExponent/DebtRounding.lean#L20), [`keep_half`](OneExponent/DebtRounding.lean#L27), [`retained_law`](OneExponent/DebtRounding.lean#L44), [`supported_choice`](OneExponent/DebtRounding.lean#L61), [`debt_one_label`](OneExponent/DebtRounding.lean#L83), [`pure_step`](OneExponent/DebtRounding.lean#L103), [`debt_prefix`](OneExponent/DebtRounding.lean#L126), [`issued_causal`](OneExponent/DebtRounding.lean#L133), [`issued_supported`](OneExponent/DebtRounding.lean#L137), [`debt_energy`](OneExponent/DebtRounding.lean#L140), [`debt_nonneg`](OneExponent/DebtRounding.lean#L149), [`debt_log`](OneExponent/DebtRounding.lean#L154), [`rounded_interval`](OneExponent/DebtRounding.lean#L162), [`pure_label_cost`](OneExponent/DebtRounding.lean#L175).

* [FiniteUpper.lean · AdaptiveMinimax](OneExponent/FiniteUpper.lean) — Appendix B 524. Finite reply vectors on a fixed family of actual plans and elimination of the prior.
  [`adaptive_upper`](OneExponent/FiniteUpper.lean#L20), [`adaptive_minimax`](OneExponent/FiniteUpper.lean#L32).

* [FiniteUpper.lean · ConditionalMean](OneExponent/FiniteUpper.lean) — Appendix B 524. Prefix causality, conditioning on finite cells and centering on zero-mass or positive-mass cells.
  [`prefix_entry`](OneExponent/FiniteUpper.lean#L57), [`entry_prefix`](OneExponent/FiniteUpper.lean#L64), [`opponent_prefix`](OneExponent/FiniteUpper.lean#L69), [`cell_bounds`](OneExponent/FiniteUpper.lean#L90), [`conditional_total`](OneExponent/FiniteUpper.lean#L109), [`conditional_centered`](OneExponent/FiniteUpper.lean#L117).

* [FiniteUpper.lean · OnlineVariance](OneExponent/FiniteUpper.lean) — Additional grid proof using Appendix B 524. The current mean can be chosen before the reply, with a unit bound on expected squared-error growth.
  [`reply_prefix`](OneExponent/FiniteUpper.lean#L156), [`before_same`](OneExponent/FiniteUpper.lean#L165), [`before_padded`](OneExponent/FiniteUpper.lean#L178), [`before_succ`](OneExponent/FiniteUpper.lean#L187), [`unit_residual`](OneExponent/FiniteUpper.lean#L198), [`energy_update`](OneExponent/FiniteUpper.lean#L204), [`mean_plan_step`](OneExponent/FiniteUpper.lean#L226), [`mean_plan`](OneExponent/FiniteUpper.lean#L259).

* [FiniteUpper.lean · GridError](OneExponent/FiniteUpper.lean) — Additional grid proof. Exact-price conversion via a quadratic bound and a fixed uniform mesh.
  [`absolute_quadratic`](OneExponent/FiniteUpper.lean#L280), [`centered_bucket`](OneExponent/FiniteUpper.lean#L287), [`ledger_estimate`](OneExponent/FiniteUpper.lean#L300), [`mesh_injective`](OneExponent/FiniteUpper.lean#L343), [`mesh_error`](OneExponent/FiniteUpper.lean#L349).

* [FiniteUpper.lean · FiniteUpper](OneExponent/FiniteUpper.lean) — Additional grid proof. Expected affine costs, finite minimax and the explicit two-thirds upper bound.
  [`ev_affine`](OneExponent/FiniteUpper.lean#L367), [`adaptive_mesh`](OneExponent/FiniteUpper.lean#L373), [`mesh_scale`](OneExponent/FiniteUpper.lean#L386), [`adaptive_two_thirds`](OneExponent/FiniteUpper.lean#L399).

### Lower transfer and a direct protected-word example

* [LowerTransfer.lean](OneExponent/LowerTransfer.lean) — Appendix C 532–551 and 617–628. Signed increments, cumulants, the split at one eighth, positive counting slack, exact power identity and skip capacity.
  [`separated_block_identity`](OneExponent/LowerTransfer.lean#L9), [`separated_increment`](OneExponent/LowerTransfer.lean#L17), [`near_charge`](OneExponent/LowerTransfer.lean#L22), [`bernoulli_fourth_cumulant`](OneExponent/LowerTransfer.lean#L32), [`bernoulli_variance`](OneExponent/LowerTransfer.lean#L37), [`bernoulli_fourth_cumulant_nonpos`](OneExponent/LowerTransfer.lean#L43), [`tight_constant_bound`](OneExponent/LowerTransfer.lean#L50), [`block_gain`](OneExponent/LowerTransfer.lean#L56), [`separated_constant`](OneExponent/LowerTransfer.lean#L62), [`counting_law_margin`](OneExponent/LowerTransfer.lean#L65), [`counting_law_identity`](OneExponent/LowerTransfer.lean#L71), [`witness_slack`](OneExponent/LowerTransfer.lean#L79), [`exponent_identity`](OneExponent/LowerTransfer.lean#L103), [`skip_capacity`](OneExponent/LowerTransfer.lean#L121), [`skip_horizon`](OneExponent/LowerTransfer.lean#L123).

* [VisitGain.lean · BlockTrials](OneExponent/VisitGain.lean) — Appendix C 532–536. Finite product experiments, quartic lower estimate and exact moments for the sum of centered Bernoulli trials.
  [`avg_bind`](OneExponent/VisitGain.lean#L24), [`all_bind`](OneExponent/VisitGain.lean#L30), [`all_map`](OneExponent/VisitGain.lean#L36), [`all_mono`](OneExponent/VisitGain.lean#L42), [`avg_le_all`](OneExponent/VisitGain.lean#L48), [`avg_add`](OneExponent/VisitGain.lean#L57), [`avg_sub`](OneExponent/VisitGain.lean#L63), [`avg_div`](OneExponent/VisitGain.lean#L69), [`avg_sq`](OneExponent/VisitGain.lean#L73), [`abs_quartic`](OneExponent/VisitGain.lean#L86), [`abs_from_moments`](OneExponent/VisitGain.lean#L94), [`trials_length`](OneExponent/VisitGain.lean#L113), [`trials_avg`](OneExponent/VisitGain.lean#L122), [`block_moments`](OneExponent/VisitGain.lean#L134), [`block_noise_lower`](OneExponent/VisitGain.lean#L162).

* [VisitGain.lean · Predictable](OneExponent/VisitGain.lean) — Appendix C 536. Orthogonality and variance for arbitrary predictable stakes in the block.
  [`stake_nonneg`](OneExponent/VisitGain.lean#L194), [`gain_split`](OneExponent/VisitGain.lean#L199), [`gain_append`](OneExponent/VisitGain.lean#L205), [`gain_one`](OneExponent/VisitGain.lean#L213), [`stake_length`](OneExponent/VisitGain.lean#L220), [`avg_length`](OneExponent/VisitGain.lean#L227), [`fair_gain`](OneExponent/VisitGain.lean#L235), [`expected_gain`](OneExponent/VisitGain.lean#L243), [`centered_shift`](OneExponent/VisitGain.lean#L248), [`predictable_second`](OneExponent/VisitGain.lean#L253), [`stake_sq_le`](OneExponent/VisitGain.lean#L265), [`far_noise_upper`](OneExponent/VisitGain.lean#L274).

* [VisitGain.lean · VisitGain](OneExponent/VisitGain.lean) — Appendix C 536. Pooling prices, estimating near and far contributions and deriving the per-visit oriented gain.
  [`pooled_range`](OneExponent/VisitGain.lean#L302), [`gain_pool`](OneExponent/VisitGain.lean#L307), [`stake_pool`](OneExponent/VisitGain.lean#L315), [`pool_all`](OneExponent/VisitGain.lean#L323), [`near_price_sum`](OneExponent/VisitGain.lean#L331), [`avg_neg`](OneExponent/VisitGain.lean#L346), [`far_price_sum`](OneExponent/VisitGain.lean#L350), [`pool_partition`](OneExponent/VisitGain.lean#L369), [`visit_estimates`](OneExponent/VisitGain.lean#L377), [`visit_gain`](OneExponent/VisitGain.lean#L413).

* [SeparatedBlocks.lean · SeparationPotential](OneExponent/SeparatedBlocks.lean) — Appendix C 532–536. Equivalent backward proof of the fill-side charge inequality for one bucket.
  [`account_parts`](OneExponent/SeparatedBlocks.lean#L27), [`survival_weaken`](OneExponent/SeparatedBlocks.lean#L43), [`potential_mix_word`](OneExponent/SeparatedBlocks.lean#L61), [`account_average`](OneExponent/SeparatedBlocks.lean#L73), [`account_step`](OneExponent/SeparatedBlocks.lean#L78).

* [SeparatedBlocks.lean · BlockStep](OneExponent/SeparatedBlocks.lean) — Appendix C 532–536. Summation over buckets, the expected one-visit increase and the repeated fair fill bit.
  [`settle_append`](OneExponent/SeparatedBlocks.lean#L146), [`visit_account`](OneExponent/SeparatedBlocks.lean#L152), [`visit_increase`](OneExponent/SeparatedBlocks.lean#L184), [`all_dry_nonpos`](OneExponent/SeparatedBlocks.lean#L204), [`all_wet_nonneg`](OneExponent/SeparatedBlocks.lean#L213), [`fill_budget`](OneExponent/SeparatedBlocks.lean#L225).

* [SeparatedBlocks.lean · ForecastEncoding](OneExponent/SeparatedBlocks.lean) — Appendix C 532–536. Conversion between list histories and finite policy nodes, with equality of the actual final ledgers.
  [`nodeBits_injective`](OneExponent/SeparatedBlocks.lean#L255), [`forecast_node`](OneExponent/SeparatedBlocks.lean#L271), [`gain_bits`](OneExponent/SeparatedBlocks.lean#L275), [`forecast_bill`](OneExponent/SeparatedBlocks.lean#L288), [`readBits_exact`](OneExponent/SeparatedBlocks.lean#L296), [`lottery_fractional_lower`](OneExponent/SeparatedBlocks.lean#L303).

* [SeparatedBlocks.lean · SeparatedBlocks](OneExponent/SeparatedBlocks.lean) — Appendix C 532–536. The generator, its exact capacity bound, induction over the filtered word and the separated-block theorem. The square-root example uses a single visit.
  [`visits_ledger`](OneExponent/SeparatedBlocks.lean#L325), [`visit_length`](OneExponent/SeparatedBlocks.lean#L335), [`visit_law_budget`](OneExponent/SeparatedBlocks.lean#L353), [`avg_on_support`](OneExponent/SeparatedBlocks.lean#L385), [`separated_presample`](OneExponent/SeparatedBlocks.lean#L395), [`separated_blocks`](OneExponent/SeparatedBlocks.lean#L414), [`fractional_sqrt`](OneExponent/SeparatedBlocks.lean#L442).

* [FiniteLower.lean · ProtectedWords](OneExponent/FiniteLower.lean) — Appendix C 538–551. Embedding in the middle half of the price interval and propagation of uniform directional promises.
  [`mean_grid_band`](OneExponent/FiniteLower.lean#L26), [`mean_grid_gap`](OneExponent/FiniteLower.lean#L32), [`grid_protected`](OneExponent/FiniteLower.lean#L40), [`directional_lower`](OneExponent/FiniteLower.lean#L50), [`direction_block`](OneExponent/FiniteLower.lean#L54), [`direction_substitute`](OneExponent/FiniteLower.lean#L75), [`counts_block`](OneExponent/FiniteLower.lean#L82), [`counts_substitute`](OneExponent/FiniteLower.lean#L96).

* [FiniteLower.lean · Midpoint](OneExponent/FiniteLower.lean) — Additional application of Appendix C. A balanced midpoint word, strict suffix directions and exact nested visit counts.
  [`midpoint_range`](OneExponent/FiniteLower.lean#L128), [`midpoint_directions`](OneExponent/FiniteLower.lean#L144), [`midpoint_counts`](OneExponent/FiniteLower.lean#L169), [`nested_directions`](OneExponent/FiniteLower.lean#L189), [`nested_counts`](OneExponent/FiniteLower.lean#L198).

* [FiniteLower.lean · FiniteLower](OneExponent/FiniteLower.lean) — Additional application of Appendix C. Geometric horizons and the all-horizons lower bound by the preceding power.
  [`lower_on_powers`](OneExponent/FiniteLower.lean#L217), [`power_rounding`](OneExponent/FiniteLower.lean#L228), [`midpoint_lower`](OneExponent/FiniteLower.lean#L238), [`midpoint_lower_games`](OneExponent/FiniteLower.lean#L245).

### Certificate inequalities and scalar endpoints

* [JensenBoost.lean](OneExponent/JensenBoost.lean) — Section 5 and Appendix D 636–754. Convex protection powers, tangent remainder and weighted Jensen with the lower row floor 1.0006869. The separate concave width comparison in G7 is outside this result.
  [`protection_convex`](OneExponent/JensenBoost.lean#L14), [`tangent_lower`](OneExponent/JensenBoost.lean#L19), [`quadratic_tangent`](OneExponent/JensenBoost.lean#L30), [`weighted_jensen`](OneExponent/JensenBoost.lean#L44), [`power_discount`](OneExponent/JensenBoost.lean#L69), [`weighted_jensen_boost`](OneExponent/JensenBoost.lean#L83), [`boosted_exponent`](OneExponent/JensenBoost.lean#L86), [`row_boost`](OneExponent/JensenBoost.lean#L88).

* [Entropy.lean](OneExponent/Entropy.lean) — Appendix E 853–867. Support-sensitive finite KL decomposition, mutual information and the nonnegative remainder.
  [`mixture_total`](OneExponent/Entropy.lean#L23), [`mixture_nonneg`](OneExponent/Entropy.lean#L30), [`mixture_positive`](OneExponent/Entropy.lean#L35), [`kl_nonnegative`](OneExponent/Entropy.lean#L42), [`kl_edge_decomposition`](OneExponent/Entropy.lean#L58), [`kl_mixture_telescoping`](OneExponent/Entropy.lean#L72), [`kl_information_budget`](OneExponent/Entropy.lean#L94).

* [Insertion.lean](OneExponent/Insertion.lean) — Appendix E 885–909 and Appendix F 1007–1023. Euler identity and Fréchet differentiation of equal-sign insertion for a positive total mass.
  [`euler_homogeneous`](OneExponent/Insertion.lean#L18), [`euler_homogeneous_insertion`](OneExponent/Insertion.lean#L32).

* [RationalBounds.lean](OneExponent/RationalBounds.lean) — Section 7 lines 393–430 and audit specification section 1, items 1, 2 and 5. Fixed rational endpoints, monotone bracket, outward rounding, width, gap and Chen and Zou comparisons.
  [`g_lo_exact`](OneExponent/RationalBounds.lean#L11), [`g_hi_exact`](OneExponent/RationalBounds.lean#L14), [`four_sevenths_lt_g_lo`](OneExponent/RationalBounds.lean#L17), [`g_hi_lt_eight_thirteenths`](OneExponent/RationalBounds.lean#L21), [`eight_thirteenths_lt_five_eighths`](OneExponent/RationalBounds.lean#L25), [`g_bracket`](OneExponent/RationalBounds.lean#L27), [`decimal_lower_glo`](OneExponent/RationalBounds.lean#L38), [`decimal_upper_ghi`](OneExponent/RationalBounds.lean#L42), [`decimal_lower_slo`](OneExponent/RationalBounds.lean#L46), [`exact_width`](OneExponent/RationalBounds.lean#L49), [`width_bound`](OneExponent/RationalBounds.lean#L53), [`upper_gap`](OneExponent/RationalBounds.lean#L57), [`width_reduction_chen`](OneExponent/RationalBounds.lean#L61), [`width_reduction_zou`](OneExponent/RationalBounds.lean#L65), [`ours_below_zou_upper`](OneExponent/RationalBounds.lean#L69), [`ours_above_zou_lower`](OneExponent/RationalBounds.lean#L73).

### Theorem 1 and corollaries

* [LogScale.lean](OneExponent/LogScale.lean) — Section 2 and Appendix A 455–472. Positivity of the two logarithmic losses, exact scale limit, squeezing and conversion to little-o.
  [`L_one`](OneExponent/LogScale.lean#L13), [`L_pos`](OneExponent/LogScale.lean#L14), [`ell_one`](OneExponent/LogScale.lean#L15), [`ell_pos`](OneExponent/LogScale.lean#L17), [`log_constant_zero`](OneExponent/LogScale.lean#L19), [`log_rate_domination`](OneExponent/LogScale.lean#L22), [`log_L_zero`](OneExponent/LogScale.lean#L37), [`log_ell_zero`](OneExponent/LogScale.lean#L53), [`scale_pos`](OneExponent/LogScale.lean#L65), [`log_scale_limit`](OneExponent/LogScale.lean#L70), [`rate_by_squeeze`](OneExponent/LogScale.lean#L87), [`rate_littleO`](OneExponent/LogScale.lean#L98).

* [MainEquivalence.lean](OneExponent/MainEquivalence.lean) — Section 2 and Appendix A 455–472. Conditional common exponent, eventual finite sandwich, ratio bound and the two one-sided implications.
  [`upper_scale`](OneExponent/MainEquivalence.lean#L26), [`lower_scale`](OneExponent/MainEquivalence.lean#L31), [`game_limit`](OneExponent/MainEquivalence.lean#L41), [`theorem_one`](OneExponent/MainEquivalence.lean#L51), [`from_transfers`](OneExponent/MainEquivalence.lean#L61), [`theorem_one_bounds`](OneExponent/MainEquivalence.lean#L70), [`V_eventually_positive`](OneExponent/MainEquivalence.lean#L84), [`adaptation_ratio`](OneExponent/MainEquivalence.lean#L90), [`upper_littleO`](OneExponent/MainEquivalence.lean#L110), [`adaptive_littleO`](OneExponent/MainEquivalence.lean#L123), [`adaptive_littleO_of_pass`](OneExponent/MainEquivalence.lean#L127), [`violation_forces_growth`](OneExponent/MainEquivalence.lean#L134).
