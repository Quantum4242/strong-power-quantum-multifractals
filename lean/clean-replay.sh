#!/usr/bin/env bash
# Clean source replay: Linux x86_64, pinned Lean/Mathlib and signed Matveev.
set -euo pipefail
src="$(cd "$(dirname "$0")" && pwd)"
work="${LEAN_REPLAY_WORK:-$(mktemp -d)}"
mkdir -p "$work"
work="$(realpath "$work")"
project="$(mktemp -d "$work/project-XXXXXX")"
ext="$(mktemp -d "$work/matveev-XXXXXX")"
cd "$work"
bash "$src/bootstrap-pinned.sh"
export PATH="$work/LeanCycleToolchain/lean-4.36.0-linux/bin:$PATH"
cp "$src/"*.lean "$src/SOURCE-SHA256.txt" "$src/replay-dag.py" "$project/"
cd "$project"
sha256sum -c SOURCE-SHA256.txt
cd "$work/CycleMathlib"
mapfile -t imports < <(grep -h '^import Mathlib' "$project/"*.lean | awk '{print $2}' | sort -u)
lake exe cache get "${imports[@]}"
git clone --depth 1 --branch v0.1.0 https://github.com/jcobosmeta/lean-matveev-theorem "$ext"
test "$(git -C "$ext" rev-parse HEAD)" = 4ecdc9f1dc6bac40a7f61ca41f620b176704e550
grep -Fx 'leanprover/lean4:v4.36.0' "$ext/lean-toolchain"
python3 - "$ext/lake-manifest.json" <<'PY'
import json,sys
p=next(p for p in json.load(open(sys.argv[1]))['packages'] if p['name']=='mathlib')
assert p['rev']=='fc4f59e577feb1a4956671bc04ac18aaaf8cd842',p
PY
mkdir -p "$ext/.lake/packages"
for pkg in "$work/CycleMathlib/.lake/packages/"*; do ln -s "$pkg" "$ext/.lake/packages/$(basename "$pkg")"; done
ln -s "$work/CycleMathlib" "$ext/.lake/packages/mathlib"
mapfile -t extimports < <(grep -RhE '^(public |private )?import Mathlib' "$ext/Matveev" "$ext/Matveev.lean" | sed -E 's/^(public |private )?import ([^ ]+).*/\2/' | sort -u)
lake exe cache get "${extimports[@]}"
cd "$ext"
lake build Matveev.StatementSigned
cat > ExternalAudit.lean <<'LEAN'
import Matveev.StatementSigned
#print axioms Matveev.matveev_real_signed
#print axioms Matveev.matveev_real
LEAN
lake env lean ExternalAudit.lean | tee "$project/matveev-signed-audit.log"
lake env leanchecker Matveev.StatementSigned
python3 - "$project/matveev-signed-audit.log" <<'PY'
import re,sys
s=open(sys.argv[1]).read()
reports=re.findall(r'depends on axioms: \[([^]]*)\]',s)
assert len(reports)==2,s
for r in reports:
    assert set(x.strip() for x in r.split(',') if x.strip()) <= {'propext','Classical.choice','choice','Quot.sound'},r
print('PASS pinned external signed Matveev dependency')
PY
cd "$work/CycleMathlib"
export MATVEEV_LEAN_PATH="$ext/.lake/build/lib/lean"
export PROJECT="$project"
mapfile -t mods < <(awk 'NF==2 {sub(/\.lean$/,"",$2); print $2}' "$project/SOURCE-SHA256.txt")
test "${#mods[@]}" = 332
lake env bash -c 'set -euo pipefail; export LEAN_PATH="$PROJECT:$MATVEEV_LEAN_PATH:$LEAN_PATH"; cd "$PROJECT"; python3 replay-dag.py "$@"' _ "${mods[@]}" | tee "$project/project-replay.log"
python3 - "$project/project-replay.log" "$project/SOURCE-SHA256.txt" <<'PY'
import re,sys
text=open(sys.argv[1]).read()
mods={l.split()[1].removesuffix(".lean") for l in open(sys.argv[2]) if l.strip()}
builds=re.findall(r'^BUILD (\w+)$',text,re.M)
checks=re.findall(r'^CHECK (\w+)$',text,re.M)
assert len(builds)==len(checks)==len(mods)==332 and set(builds)==set(checks)==mods
expected={'propext','choice','Classical.choice','Quot.sound'}
reports=re.findall(r'depends on axioms: \[([^]]*)\]',text)
assert len(reports)==1299, len(reports)
for report in reports:
    assert set(filter(None,(x.strip() for x in report.split(',')))) <= expected, report
assert 'sorryAx' not in text
print(f'PASS {len(reports)} explicit axiom reports; no nonstandard axioms')
PY
printf 'Clean replay logs: %s\n' "$project"
