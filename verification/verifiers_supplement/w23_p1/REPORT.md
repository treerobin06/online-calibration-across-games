# Wave-23 P1 result

## Verdict

STRICT_IMPROVEMENT for the exact-bucket multiclass vector-\ell_1 game.

\[
 g_*(3) \ge \frac{842870}{1300547}
 = 0.648088842617760065572409\ldots .
\]

This is strictly above the banked M_SELF value \(367154/586571\) by
\(16902065532/762863154337\), and strictly above \(9/14\) by
\(95257/18207658\). It also exceeds the table comparator
\(112349125321/175633644525\). The proof does not claim \(g_*(3)>0.65\).

For \(K\ge4\), the construction gives \(2/3\). For \(K\ge87\), let
\(A=K-1\), \(j=\lfloor\log_2(3A)\rfloor\), and
\(d'=j+3A/2^j-4\). The certified rational power is
\((d'+5)/(d'+10)\), with a uniform all-horizon constant on this branch.

## Mathematical deliverables

- PROOFS.md contains the self-contained game definition, filtration, first-split repair charge, finite-word construction, ternary endpoint calculation, and the large-alphabet recursion.
- verify_k3_lower_new.py and certificate.json use exact Fraction arithmetic. The checker has 93 genuine function-calling negative controls.
- shadow/tex/main.pdf is the cold ICML-style PDF. The body is eight pages and the full file is 24 pages including references and proof appendix.
- shadow/tex/main.tex includes the synchronized Craft-V6 paper_table_style.tex as the final preamble input and the synchronized TikZ style. The PDF keeps the official anonymous affiliation placeholder because ICML Tier-0 rejects a real affiliation in a double-blind draft. HUMAN_SIGNOFF_CHECKLIST.md records the Camera-Ready replacement with Shanghai Jiao Tong University and is outside the TeX directory.

## Reproduction evidence

From the workspace root

~~~text
python3 -B verify_k3_lower_new.py certificate.json
python3 -B -O verify_k3_lower_new.py certificate.json
bash shadow/build.sh --render-qa-strips
/data/users/researcher/craft-audit-ro/bin/pdf-craft-audit shadow/tex/main.pdf --gate --gate-l65 --venue icml --tex-dir shadow/tex --audit-figures shadow/tex/figures
/data/users/researcher/craft-audit-ro/bin/paper-zero-defect-gate discover shadow/tex --venue icml --tier0-only
~~~

The normal and optimized verifier stdout files are byte-identical. The verifier AST audit found zero float literals, zero float() calls, zero assert statements and one exact division helper using Fraction/Fraction. strace found zero write, truncate, rename or unlink syscalls from the verifier process.

The final cold build returned RC=0. pdf-craft-audit --gate --gate-l65 returned RC=0, and paper-zero-defect-gate discover --tier0-only returned RC=0. The final audit found zero severe overfull boxes, zero undefined references or citations, and zero figure geometry violations. The audit still reports non-blocking widow and underfull-vbox polish warnings, which come from the official ICML page flow and appendix transition.

## Scope and caveats

The forcing law is oblivious. It samples a finite schedule independently of the forecaster and then samples outcomes conditionally independently with the scheduled means. The proof permits disclosure of the current mean and its generating prefix while keeping future continuation choices hidden. It proves every fixed power strictly below the displayed liminf lower power with a positive all-horizon constant. It does not claim an endpoint constant.

The no-return ceiling \(9/14\) and the \(223/343\) ceiling apply to the displayed rate formula and the specified signed-string codes. They are structural diagnostics for this construction family, not upper bounds on the minimax game. Historical priority and submission readiness remain human decisions.
