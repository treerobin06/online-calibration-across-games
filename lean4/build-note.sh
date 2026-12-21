#!/usr/bin/env bash
set -euo pipefail
export PATH="$HOME/.elan/bin:$HOME/bin:$PATH"
cd "$(dirname "$0")"
root=$PWD
tex="$root/note"
mkdir -p "$root/.lake/tmp" "$root/.lake/evidence"
export TMPDIR="$root/.lake/tmp" PYTHONDONTWRITEBYTECODE=1
run=$(mktemp -d "$root/.lake/evidence/note-XXXXXXXX")
export TEXMFVAR="$run/texmf-var"
echo "Cold build in $run"
pdf-craft-audit --sync-styles "$tex" > "$run/styles.json"
for pass in 1 2 3; do
  pdf-craft-audit --tex-only --tex-dir "$tex" --venue "ICML 2027" \
    --strip-ammo --normalize-disclosure > "$run/preflight-$pass.log"
  python3 -B verify_note.py > "$run/numeric-$pass.log"
  (cd "$tex" && pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error \
      -output-directory="$run" main.tex) > "$run/latex-$pass.log" 2>&1 || {
    tail -30 "$run/latex-$pass.log" >&2
    exit 1
  }
done
if grep -Ei 'Overfull|undefined|multiply defined|Rerun to get' "$run/main.log"; then
  echo 'TeX check failed.' >&2
  exit 1
fi
cp "$run/main.pdf" "$tex/main.pdf"
# The discovery tool looks beside the PDF for the genuine TeX log.
if [[ -e "$tex/main.log" || -L "$tex/main.log" ]]; then
  mv "$tex/main.log" "$run/preexisting-main.log"
fi
restore_tex_log() {
  if [[ -f "$tex/main.log" ]]; then mv "$tex/main.log" "$run/discovery-main.log"; fi
  if [[ -e "$run/preexisting-main.log" || -L "$run/preexisting-main.log" ]]; then
    mv "$run/preexisting-main.log" "$tex/main.log"
  fi
}
trap restore_tex_log EXIT
cp "$run/main.log" "$tex/main.log"
status=0
pdf-craft-audit "$tex/main.pdf" --gate --gate-l65 --venue "ICML 2027" --tex-dir "$tex" \
  --audit-lean "$root" --export-skeleton "$run/skeleton.md" \
  --render-qa-strips "$run/strips" > "$run/craft.log" 2>&1 || status=$?
paper-zero-defect-gate discover "$tex" --venue "ICML 2027" --tier0-only \
  --lean-dir "$root" --out-dir "$run/defects" > "$run/tier0.log" 2>&1 || status=$?
# Preserve the discovery report, including any failure in its optional
# benchmark invocation. Also run the repository verifier with its documented
# positional directory argument when the checkout is available.
bench="$root/../../../scripts/verify_bench_hygiene.py"
if [[ -f "$bench" ]]; then
  python3 -B "$bench" "$tex" --json > "$run/bench-direct.json" || status=$?
fi
python3 -B - > "$run/l5b.json" <<'PYTHON' || status=$?
import json, sys
from pathlib import Path
sys.path.insert(0, str(Path.home()/'.agent-context/tools'))
from calibrated_l7 import _run_l7_prose_preflight, _compact_prose_gate_summary
pdf=Path("note/main.pdf").resolve()
result=_compact_prose_gate_summary(_run_l7_prose_preflight(pdf, source_pdf=pdf, venue='ICML 2027'))
print(json.dumps(result,ensure_ascii=False,indent=2))
if not result['available'] or result['skipped'] or result['hard_fail'] or result['warn']:
    sys.exit(1)
PYTHON
grep -E 'PASS|FAIL|HARD|WARN|L5B|gate|lean' "$run/craft.log" | tail -18 || true
tail -12 "$run/tier0.log"
echo "Note checks RC=$status"
exit "$status"
