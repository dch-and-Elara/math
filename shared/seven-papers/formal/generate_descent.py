"""Transcribe, without elimination, the audited local quotient bytes to Lean."""
import json,hashlib, argparse
from pathlib import Path
root=Path(__file__).resolve().parent
p=argparse.ArgumentParser()
p.add_argument('input',nargs='?',type=Path,default=root/'Inputs'/'descent.json')
p.add_argument('--check',action='store_true')
args=p.parse_args()
raw=args.input.read_bytes()
data=json.loads(raw)
out=['import Tower.Eliminate','','namespace Seven.Tower.Matrix','',
  '-- descent.json sha256 '+hashlib.sha256(raw).hexdigest(),
  '-- Local quotient coordinates are packed in disjoint eight-bit blocks,',
  '-- least significant first. Each column is one global generator.','']
for curve in ('J','B'):
    for j,(twist,run) in enumerate(data[curve]['runs'].items()):
        n=len(run['columns'])
        tables=[r['quotient'] for r in run['local']]
        assert all(len(t)==n and all(0<=x<=255 for x in t) for t in tables)
        cols=[sum(b<<(8*i) for i,b in enumerate(t)) for t in zip(*tables)]
        name=f'{curve}{j}'
        dim=run['dim']
        out += [f"-- {curve} twist {twist}, places "+', '.join(str(r['place']) for r in run['local']),
          f'def {name} : List Nat := ['+',\n  '.join(hex(c) for c in cols)+']',
          f'theorem {name}_solutions : ways {name} 0 = 2^{dim} := by',
          f'  rw [elimination {n} {name} rfl]',
          '  rfl',
          f'#print axioms {name}_solutions','']
out+=['end Seven.Tower.Matrix','']
dest=root/'Tower'/'Matrices.lean'
s='\n'.join(out)
if args.check:
    if dest.read_text(encoding='utf8') != s: raise ValueError('matrix mismatch')
    print('all matrices match the local quotient bytes')
else:dest.write_bytes(s.encode('utf8'))
