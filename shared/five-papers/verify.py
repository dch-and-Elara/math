"""Rebuild five independent projects, check signatures, audit axioms and replay every proof module.
Requires Python 3.10+, Git, elan, Lean and Lake. See README.md for environment setup.
"""
import argparse
import csv
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
PAPERS = dict(enumerate(['hadamard-powers', 'multislice-words', 'matching-entropy',
                         'orthogonality-colorings', 'read-once-entropy'], 21))

def require(test, message):
    if not test:
        raise RuntimeError(message)

def read(path):
    return path.read_text(encoding='utf-8-sig')

def rows(path):
    return list(csv.DictReader(read(path).splitlines(), delimiter='\t', quoting=csv.QUOTE_NONE))

def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def lean_paths(src, deps):
    def pins(folder):
        return {p['name']: p['rev'] for p in json.loads(read(folder / 'lake-manifest.json'))['packages']}
    expected = pins(src)
    if deps is None:
        subprocess.run(['lake', 'exe', 'cache', 'get'], cwd=src, check=True)
        deps = src
    require(expected == pins(deps), 'Pinned dependency revisions differ')
    paths = [deps / '.lake' / 'packages' / n / '.lake/build/lib/lean' for n in expected]
    require((paths[0] / 'Mathlib.olean').is_file(), 'Missing mathlib build')
    return paths

def verify(number, deps, work, objects=None):
    project = ROOT / PAPERS[number]
    src = project / 'formal'
    reference = project / 'verification'
    build = rows(reference / 'build.tsv')
    require(len(build) == len({r['module'] for r in build}), 'Duplicate build entries')
    paths = lean_paths(src, deps)
    env = {k:v for k,v in os.environ.items() if not k.startswith('LEAN_')}
    env.update(LEAN_PATH=os.pathsep.join(map(str, [work, *paths])), LEAN_NUM_THREADS='1')
    (work / 'logs').mkdir(exist_ok=True)
    version = subprocess.check_output(['lean', '--version'], env=env, cwd=src, text=True).strip()
    require('version 4.37.1,' in version, version)
    print(number, version, flush=True)
    # The replay and audit programs use relative paths in the isolated copy.
    for f in [*src.glob('*.lean'), *(src / 'Article').rglob('*.lean'), src / 'lean-toolchain']:
        dest = work / f.relative_to(src)
        dest.parent.mkdir(exist_ok=True, parents=True)
        dest.write_bytes(f.read_bytes())
    if (src / 'PORT.tsv').exists():
        (work / 'PORT.tsv').write_bytes((src / 'PORT.tsv').read_bytes())
    flags = ['-Dbackward.isDefEq.respectTransparency=false'] if number == 23 else []
    def lean(label, args, negative=False):
        p = subprocess.run(['lean', '-j1', *flags, *args], cwd=work, env=env,
                           stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        text = p.stdout.decode('utf8').replace('\r\n','\n')
        (work / 'logs' / (label+'.txt')).write_text(text, encoding='utf8')
        if negative:
            require(p.returncode == 1 and 'type mismatch' in text.lower() and
                    text.count('error') == 1, text[-1200:])
        else:
            require(not p.returncode and 'sorryAx' not in text and 'declaration uses' not in text,
                    label + '\n' + text[-1600:])
        return text
    expected = {'.'.join(p.relative_to(work).with_suffix('').parts) for p in work.rglob('*.lean')}
    require(expected == {row['module'] for row in build}, 'Source inventory differs')
    for row in build:
        name = row['module']
        path = Path(*name.split('.')).with_suffix('.lean')
        require(digest(work / path) == row['source SHA256'], name + ' source changed')
        print(number, name, flush=True)
        obj = path.with_suffix('.olean')
        if objects is not None and name != 'Audit':
            require(digest(objects / obj) == row['olean SHA256'], name + ' object changed')
            (work / obj).write_bytes((objects / obj).read_bytes())
        else:
            lean(name, ['-o', obj, path])
    audit = lean('all', [HERE / 'CheckAll.lean'])
    modules = read(work / 'logs/modules.txt').splitlines()
    require(set(modules) == expected - {'Audit'} and len(modules) == len(set(modules)), 'Module coverage')
    replay = lean('kernel', ['--run', HERE / 'Replay.lean', 'logs/modules.txt'])
    for label, text in [('all', audit), ('kernel', replay)]:
        prior = read(reference / (label+'.txt')).split('exit=0 elapsed=')[0]
        require(text.strip() == prior.strip(), label + ' differs from the archived transcript')
    require('GENERATED 0 executable companions' in replay, 'Skipped companions')
    types = {t['name']: t['type'] for t in rows(work / 'logs/index.tsv')}
    targets = rows(reference / 'statements.tsv')
    require(all(types.get(t['declaration']) == t['type'] for t in targets), 'Type mismatch')
    names = sorted(set(t['declaration'] for t in targets))
    require(names and all(re.fullmatch(r'[\w.]+',n) for n in names), 'Bad target list')
    (work / 'Signatures.lean').write_text('import Article\n' + ''.join(
        '#check '+n+'\n#print axioms '+n+'\n' for n in names), encoding='utf8')
    lean('signatures', ['Signatures.lean'])
    (work / 'Negative.lean').write_bytes((src / 'Negative.lean.in').read_bytes())
    lean('negative', ['Negative.lean'], negative=True)
    print(number, replay.strip().splitlines()[-1], len(names), 'named checks, negative control passed', flush=True)

if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('papers', nargs='*', type=int, metavar='NUMBER')
    parser.add_argument('--deps', type=Path, help='Trusted Lake project with the same locked dependency versions and built packages')
    parser.add_argument('--out', type=Path, help='Keep results and objects under a new directory for each paper')
    parser.add_argument('--objects', type=Path, help='Optional exact objects for ONE paper. Check hashes and recompile Audit before replay.')
    args = parser.parse_args()
    require(not args.objects or len(args.papers) == 1, 'Provide a single paper number with --objects')
    obj = args.objects.resolve() if args.objects else None
    for i in args.papers or list(PAPERS):
        require(i in PAPERS, 'Use a paper number from 21 through 25')
        lib = args.deps.resolve() if args.deps else None
        if args.out:
            target = args.out.resolve() / str(i)
            target.mkdir(parents=True)
            verify(i, lib, target, obj)
        else:
            with tempfile.TemporaryDirectory(prefix='replay-') as temp:
                verify(i, lib, Path(temp), obj)
