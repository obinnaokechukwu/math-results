#!/usr/bin/env python3
"""Reconstruct exact independent original-path source-only Challenge/Solution.
Only stored theorem-proof-hole files differ from the surrounding committed
Lean source. All source/config bytes match accepted manifests.
"""
import argparse,hashlib,shutil,json
from pathlib import Path
here=Path(__file__).resolve().parent
ap=argparse.ArgumentParser(description=__doc__)
ap.add_argument('destination',type=Path,help='new directory for isolated Challenge and Solution projects')
ap.add_argument('--source',type=Path,default=here.parents[1],help='committed paper Lean source directory')
a=ap.parse_args();src=a.source.resolve();dst=a.destination.resolve()
if dst.exists():raise SystemExit('Destination already exists; choose a fresh path.')
def sha(f):return hashlib.sha256(f.read_bytes()).hexdigest()
def pins(f):
 d={}
 for line in f.read_text().splitlines():
  h,r=line.split(None,1);r=r.strip().removeprefix('./')
  assert not r.startswith('/') and '..' not in Path(r).parts and r not in d,r
  d[r]=h
 return d
source=pins(here/'solution-source-pins.sha256')
for rel,h in source.items():
 f=src/rel
 if not f.is_file() or sha(f)!=h:raise SystemExit(f'Committed solution source pin mismatch: {rel}')
for rel,h in pins(here/'math53-full-solution-parity.sha256').items():
 if not (src/rel).is_file() or sha(src/rel)!=h:raise SystemExit(f'Prior accepted math53 solution parity mismatch: {rel}')
for rel,h in pins(here/'math53-accepted-challenge.sha256').items():
 f=src/'scripts/math53-original'/rel if rel=='Challenge.lean' or rel.startswith('ChallengeData/') else src/rel
 if not f.is_file() or sha(f)!=h:raise SystemExit(f'Prior accepted math53 Challenge/config parity mismatch: {rel}')
hole_mods={h['module'] for h in json.loads((here/'target-holes.json').read_text())}
holepaths={f'SharpSparseBases/{m}.lean' for m in hole_mods}
dst.mkdir(parents=True)
for label in ('challenge','solution'):
 target=dst/label;target.mkdir()
 manifest=pins(here/f'{label}-SOURCES.sha256')
 for rel,h in manifest.items():
  if rel.startswith('SharpSparseBases/') and rel.endswith('.lean'):
   if label=='challenge' and rel in holepaths:f=here/'challenge-holes'/rel
   else:f=src/rel
  else:f=here/'config'/rel
  if not f.is_file() or sha(f)!=h:raise SystemExit(f'{label} source/config pin mismatch: {rel}')
  out=target/rel;out.parent.mkdir(parents=True,exist_ok=True);shutil.copyfile(f,out)
  if sha(out)!=h:raise SystemExit(f'Reconstructed {label} pin mismatch: {rel}')
 actual={str(f.relative_to(target)) for f in target.rglob('*') if f.is_file()}
 assert actual==set(manifest),(label,'wrong file inventory')
 print(label,len(actual),'exact source/config files reconstructed')
for f in ('targets.tsv','comparator.json','target-holes.json','solution-source-pins.sha256',
          'challenge-SOURCES.sha256','solution-SOURCES.sha256','challenge-mathlib-imports.txt','solution-mathlib-imports.txt',
          'math53-full-solution-parity.sha256','math53-source-parity.sha256','math53-accepted-challenge.sha256'):
 shutil.copyfile(here/f,dst/f)
print('Exact original-path Challenge and Solution source-only reconstruction complete.')
