#!/usr/bin/env bash
# Actual independent source build and genuine export under bubblewrap; then
# stock Comparator official exported-input mode with exact original module
# names and independently verified input manifests. Never disables sandbox.
set -euo pipefail
if [[ "$#" -lt 1 || "$#" -gt 2 ]]; then echo "Usage: $0 reconstructed-root [threads]" >&2; exit 2; fi
root="$(realpath "$1")"; threads="${2:-4}"
tool="$(realpath "${LEAN_TOOLCHAIN_PATH:-$HOME/.elan/toolchains/leanprover--lean4---v4.37.1}")"
cache="$(realpath "${MATHLIB_CACHE:?Set MATHLIB_CACHE to the existing pinned Lake package cache directory}")"
mkdir -p "$root/receipts"
test "$(id -u)" != 0
test -x "$tool/bin/leanexport"
bwrap --ro-bind / / --unshare-all --die-with-parent -- /bin/true
# Exact stock primitive list in Lake/CLI/Check.lean of pinned toolchain.
mapfile -t names < <(cut -f1 "$root/targets.tsv")
names+=(propext Classical.choice Quot.sound Quot Quot.mk Quot.lift Quot.ind Nat.add Nat.sub Nat.mul Nat.pow Nat.gcd Nat.div Nat.mod Nat.beq Nat.ble Nat.land Nat.lor Nat.xor Nat.shiftLeft Nat.shiftRight String.ofList Char.ofNat List eagerReduce Nat String String.mk Char optParam autoParam semiOutParam outParam)
printf '%s\n' "${names[@]}" > "$root/receipts/export-targets.txt"
sha256sum "$tool/bin/lake" "$tool/bin/lean" "$tool/bin/leanexport" "$tool/src/lean/lake/Lake/CLI/Check.lean" > "$root/receipts/toolchain-pins.sha256"
for label in challenge solution; do
 project="$root/$label"; rec="$root/receipts/$label"
 mkdir -p "$rec"; cd "$project"
 sha256sum -c "$root/$label-SOURCES.sha256" > "$rec/pin-preflight.log"
 test ! -d .lake/build
 mkdir -p .lake/packages
 python - "$cache" <<'PY' > "$rec/package-preflight.log"
from pathlib import Path
import json,os,sys,subprocess
cache=Path(sys.argv[1])
for pkg in json.loads(Path('lake-manifest.json').read_text())['packages']:
 src=cache/pkg['name'];actual=subprocess.check_output(['git','-C',str(src),'rev-parse','HEAD'],text=True).strip()
 assert actual==pkg['rev'],(pkg['name'],actual,pkg['rev'])
 dst=Path('.lake/packages')/pkg['name']
 if not dst.exists():os.symlink(src,dst)
 assert dst.resolve()==src.resolve()
 print(pkg['name'],actual)
PY
 # Bind only the explicitly selected pinned package roots back read-only.
 # This also supports a conventional package cache under masked /home or /tmp.
 package_ro=(--ro-bind "$cache" "$cache")
 while IFS= read -r path; do package_ro+=(--ro-bind "$path" "$path"); done < <(python - "$cache" <<'PACKAGES'
import json,sys
from pathlib import Path
for p in json.loads(Path('lake-manifest.json').read_text())['packages']:
 print((Path(sys.argv[1])/p['name']).resolve())
PACKAGES
)
 # Match stock sandbox isolation: read-only host, hidden home/root/tmp,
 # isolated network, only the project .lake writable, package cache read-only.
 sandbox=(bwrap --ro-bind / / --tmpfs /home --tmpfs /root --tmpfs /run/user --tmpfs /tmp --dir /tmp/home
   --dev /dev --proc /proc --clearenv --tmpfs /run --tmpfs /var
   --ro-bind "$project" "$project" --ro-bind "$tool" "$tool"
   --bind "$project/.lake" "$project/.lake" "${package_ro[@]}"
   --setenv HOME /tmp/home --setenv PATH "$tool/bin:/usr/bin:/bin"
   --setenv LEAN_ABORT_ON_PANIC 1 --setenv LEAN_NUM_THREADS "$threads"
   --unshare-all --die-with-parent --new-session --chdir "$project" --)
 "${sandbox[@]}" /bin/sh -c 'findmnt -no OPTIONS -T "$1"; findmnt -no OPTIONS -T "$2"; findmnt -no OPTIONS -T "$3"; test "$(findmnt -no FSTYPE -T /home)" = tmpfs' -- "$project/.lake" "$cache" "$project" > "$rec/mount-preflight.log"
 grep -q '^rw,' "$rec/mount-preflight.log"; test "$(grep -c '^ro,' "$rec/mount-preflight.log")" -ge 2
 date -u +%FT%TZ > "$rec/start.utc"
 "${sandbox[@]}" "$tool/bin/lake" env /usr/bin/env > "$rec/lake-env.log" 2>&1
 mapfile -t imports < "$root/$label-mathlib-imports.txt"
 "${sandbox[@]}" "$tool/bin/lake" build --no-build "${imports[@]}" > "$rec/dependency-preflight.log" 2>&1
 test ! -d .lake/build
 module=Challenge; [[ "$label" == solution ]] && module=Solution
 "${sandbox[@]}" "$tool/bin/lake" build "$module" > "$rec/build.log" 2>&1
 # Reject all warnings except exact expected target proof-hole warnings.
 python - "$label" "$root/target-holes.json" "$rec/build.log" <<'PY'
import sys,json,re
from pathlib import Path
label,holes,log=sys.argv[1:];s=Path(log).read_text()
warnings=list(dict.fromkeys(x for x in s.splitlines() if 'warning:' in x))
if label=='solution':assert not warnings,warnings[:5]
else:
 expected=json.loads(Path(holes).read_text())
 assert len(warnings)==len(expected),(len(warnings),len(expected),warnings[:4])
 for w in warnings:assert 'declaration uses `sorry`' in w,w
 for h in expected:assert any(h['module']+'.lean:' in w for w in warnings),h
print(label,len(warnings),'expected warnings only')
PY
 date -u +%FT%TZ > "$rec/build-end.utc"
 # Export the newly built source under the same sandbox and exact package env.
 "${sandbox[@]}" "$tool/bin/lake" env "$tool/bin/leanexport" "$module" -- "${names[@]}" > "$root/$label.export" 2> "$rec/export.stderr"
 date -u +%FT%TZ > "$rec/end.utc"
 sha256sum -c "$root/$label-SOURCES.sha256" > "$rec/pin-postflight.log"
 sha256sum "$root/$label.export" > "$rec/EXPORT.sha256"
 python - "$cache" <<'PY' > "$rec/package-postflight.log"
from pathlib import Path
import json,sys,subprocess
for p in json.loads(Path('lake-manifest.json').read_text())['packages']:
 src=Path(sys.argv[1])/p['name'];rev=subprocess.check_output(['git','-C',str(src),'rev-parse','HEAD'],text=True).strip()
 assert rev==p['rev']
 print(p['name'],rev)
PY
 cmp "$rec/package-preflight.log" "$rec/package-postflight.log"
done
# Official stock export inputs; both build/export stages happened above,
# independently, source-only and sandboxed. Stock runs statement equality,
# transitive axioms and default Lean kernel in its own genuine sandbox.
cd "$root"; unset COMPARATOR_BWRAP
export TMPDIR="$root/receipts/tmp"
mkdir -p "$TMPDIR"
export LEAN_NUM_THREADS="$threads"
date -u +%FT%TZ > "$root/receipts/comparator-start.utc"
set +e
"$tool/bin/lake" comparator --config "$root/comparator.json" --challenge-from-export "$root/challenge.export" --solution-from-export "$root/solution.export" --json > "$root/receipts/comparator-verdict.json" 2> "$root/receipts/comparator.stderr"
rc=$?
set -e
date -u +%FT%TZ > "$root/receipts/comparator-end.utc"
printf '%s\n' "$rc" > "$root/receipts/comparator.exit"
python - "$root" "$rc" <<'PY'
import sys,json,hashlib
from pathlib import Path
p=Path(sys.argv[1]);r=p/'receipts';rc=int(sys.argv[2]);v=json.loads((r/'comparator-verdict.json').read_text());cfg=json.loads((p/'comparator.json').read_text())
report=v['report'];assert rc==0 and v['sandboxed'] and v['judgement']=='accepted',v
assert report['config']['theorem_names']==cfg['theorem_names']
assert report['kernel_reports']['Lean default']['judgement']=='success'
for k in ('compare_statements','check_axioms'):assert report[k]['judgement']=='success',report[k]
def sha(f):return hashlib.sha256(f.read_bytes()).hexdigest()
receipt={'mode':'official stock export-input; preceding independent sandboxed source builds and genuine bundled exports','judgement':'accepted','sandboxed':True,'kernel':'success','exit':rc,'targets':cfg['theorem_names'],'source_manifests':{m:sha(p/f'{m}-SOURCES.sha256') for m in ('challenge','solution')},'exports':{m:sha(p/f'{m}.export') for m in ('challenge','solution')},'verdict_sha256':sha(r/'comparator-verdict.json'),'target_holes_sha256':sha(p/'target-holes.json'),'stock_stage_report':{k:x.get('judgement') for k,x in report.items() if isinstance(x,dict)}}
(r/'FINAL-RECEIPT.json').write_text(json.dumps(receipt,indent=2)+'\n')
print('PASS',len(cfg['theorem_names']),'exact runtime selectors, stock sandboxed equality/axioms/default kernel')
PY
