# Human signoff for the independent Lean supplement

This checklist is external to the paper and its proof note. The boxes below require author review. Machine results and a clean PDF do not record that review.

## Mathematical scope

- [ ] Check the source hashes and read the theorem index in `README.md` against the frozen mathematical reference.
- [ ] Confirm that simultaneous play means the opponent sees earlier prices and outcomes. Check the distinction between a private forecast tape and mass booked directly into a price ledger.
- [ ] Inspect `hidden_score` and `revealed_score`. Both terminal letters contribute through their arrival probabilities. The revealed experiment has total pressure one.
- [ ] Review the ordered cut and posterior conditioning in the strict-interiority proof. The ternary potential supplies a qualitative bound independent of the sharper numerical certificate.
- [ ] Review the presampled law, the maximum number of visits and the entry-wise hypotheses in `separated_blocks`. Interpret the explicit midpoint and public-grid rates as independent benchmarks.
- [ ] Inspect `theorem_one` with its two quantified transfer assumptions. Check `adaptive_littleO` separately for the upper bound and the exponent cap.
- [ ] Review the two external certificate arguments. The checked arithmetic by itself supplies neither `Violation` nor `Pass` in Lean.

## Reproduction and release

- [ ] Validate `SHA256SUMS` from the artifact root. Replay `./verify.sh` with the pinned toolchain and inspect `AXIOMS.log` together with both failing controls.
- [ ] Check the original companion verifier against the explicit frozen input in the README. Revalidate its input hash if that file changes.
- [ ] Review Fig. 1 and the verification table at print size. The PDF in `note/` is a separate proof note. No manuscript text has been installed.
- [ ] Review the disclosure, authorship, double-blind metadata and venue requirements before any submission. Keep this checklist out of the submitted PDF.
- [ ] Require the repository's unmodified `scripts/check.sh` to pass before integration. No merge or submission is authorized by this checklist.

## Suggested manuscript wording

The accompanying Lean 4 development proves the four-game comparison, the strict interiority of the pressure threshold, and the common growth exponent conditional on both quantitative transfer bounds. It also proves the separated-block lemma and selected transfer estimates, while an independent exact-rational Python verifier checks the finite numerical certificates.
