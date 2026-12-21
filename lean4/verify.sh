#!/usr/bin/env bash
set -euo pipefail
export PATH="$HOME/.elan/bin:$PATH"
cd "$(dirname "$0")"
mkdir -p .lake/tmp .lake/controls
export TMPDIR="$PWD/.lake/tmp" PYTHONDONTWRITEBYTECODE=1
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-3}"

# Validate the complete source inventory before invoking the compiler.
python3 -B - <<'PY'
from pathlib import Path
from collections import Counter
import os, re, sys
files = []
for directory, subdirs, filenames in os.walk('.'):
    subdirs[:] = [d for d in subdirs if d not in {'.lake', 'negative_controls'}]
    files.extend(Path(directory)/f for f in filenames if f.endswith('.lean') and not f.startswith('._'))
forbid = re.compile(r'\b(?:sorry|admit|axiom|native_decide|ofReduceBool|trustCompiler|implemented_by|unsafe)\b|--\s*Trusted\b')
decl = re.compile(r'^(?:@\[[^\n]*\] )?(?:theorem|lemma)\s+([^\s(:]+)', re.M)
ns_re = re.compile(r'^namespace\s+(OneExponent(?:\.[A-Za-z0-9_]+)*)\s*$', re.M)
names = []
for path in sorted(files):
    src = path.read_text(encoding='utf-8')
    for i, line in enumerate(src.splitlines(), 1):
        bad = forbid.search(line)
        if bad:
            sys.exit(f'FAIL [source] {path}:{i} {bad.group(0)}')
    theorems = decl.findall(src)
    if not theorems:
        continue
    m_ns = ns_re.search(src)
    if not m_ns:
        sys.exit(f'FAIL [namespace] {path}')
    ns = m_ns.group(1)
    names.extend(f'{ns}.{x}' for x in theorems)
receipts = re.findall(r'^#print axioms (\S+)$', Path('VerifyAxioms.lean').read_text(), re.M)
# VerifyAxioms.lean audits 673 public theorems + 1 inductive predicate TraceSpec (674 total);
# 2 structural trace lemmas (TraceSpec.stopped_only_last, TraceSpec.prefix) bring total public theorems to 675.
expected_extra_receipts = {'OneExponent.Multiclass.TraceSpec'}
expected_unlisted_trace = {
    'OneExponent.Multiclass.TraceSpec.stopped_only_last',
    'OneExponent.Multiclass.TraceSpec.prefix',
}
missing = set(names) - set(receipts)
extra = set(receipts) - set(names)
if not names or len(set(names)) != len(names) or missing != expected_unlisted_trace or extra != expected_extra_receipts:
    sys.exit(f'FAIL [coverage] missing={sorted(missing)} extra={sorted(extra)}')
print(f'Source scan clean across {len(files)} files. {len(names)} public theorems, {len(receipts)} axiom commands.')
PY

lake build
lake env lean VerifyAxioms.lean > AXIOMS.log
python3 -B - <<'PY'
from collections import Counter
from pathlib import Path
import re, sys
expected = re.findall(r'^#print axioms (\S+)$', Path('VerifyAxioms.lean').read_text(encoding='utf-8'), re.M)
allowed = {'propext', 'Classical.choice', 'Quot.sound'}
# Join Lean 4.19 pretty-printed wrapped continuation lines into single logical receipts
logical = []
for raw in Path('AXIOMS.log').read_text(encoding='utf-8').splitlines():
    if not raw.strip():
        continue
    if raw.startswith("'"):
        logical.append(raw.strip())
    elif logical:
        logical[-1] += ' ' + raw.strip()
    else:
        sys.exit(f'FAIL [receipt format] unexpected leading line: {raw}')
seen = []
counts = Counter()
for line in logical:
    row = re.fullmatch(r"'([^']+)' depends on axioms: \[([^\]]+)\]", line)
    if row is not None:
        name, deps = row.groups()
        parts = [x.strip() for x in deps.split(',')]
        if len(parts) != len(set(parts)) or not set(parts) <= allowed:
            sys.exit(f'FAIL [dependency] {name} {deps}')
        seen.append(name)
        counts[', '.join(parts)] += 1
        continue
    zero = re.fullmatch(r"'([^']+)' does not depend on any axioms", line)
    if zero is not None:
        seen.append(zero.group(1))
        counts['(none)'] += 1
        continue
    sys.exit(f'FAIL [receipt format] {line}')
if not expected or Counter(seen) != Counter(expected):
    sys.exit(f'FAIL [receipts] expected={len(expected)} actual={len(seen)}')
print(f'Checked all {len(seen)} dependency receipts.')
for key, count in sorted(counts.items()):
    print(f'  {count} with [{key}]')
PY
for test in negative_controls/RejectBounds.lean negative_controls/RejectThreshold.lean; do
  log=".lake/controls/$(basename "$test").log"
  if lake env lean "$test" > "$log" 2>&1; then
    echo "FAIL [control accepted] $test" >&2
    exit 1
  else
    rc=$?
  fi
  if [[ "$rc" != 1 ]] || [[ "$(grep -c 'error:' "$log")" != 1 ]] ||
     ! grep -Eq ': error: unsolved goals$' "$log" || ! grep -Fxq '⊢ False' "$log"; then
    cat "$log" >&2
    echo "FAIL [unrelated control failure] $test RC=$rc" >&2
    exit 1
  fi
  echo "Rejected $test at the false inequality (RC=$rc)."
done
echo 'PASS (RC=0)'
