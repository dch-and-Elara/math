"""Cross-check release records and actual Lean source bytes. Standard library only."""
from pathlib import Path
from hashlib import sha256
from collections import defaultdict
import json
ROOT = Path(__file__).resolve().parent
V = ROOT / "verification"
F = ROOT / "formal"

def read(name):
    return json.loads((V / name).read_bytes())

def check(ok, msg):
    if not ok:
        raise SystemExit("FAILED " + str(msg))

def main():
    record = read("replay.json")
    modules = record["files"]
    axioms = read("axioms.json")
    counts = read("counts.json")
    order = (V / "Modules.txt").read_text(encoding="utf8").splitlines()
    lines = (V / "Audit.txt").read_text(encoding="utf8").splitlines()
    replay = (V / "Replay.txt").read_text(encoding="utf8").splitlines()
    transcripts = (V / "Build.txt").read_bytes()
    log_index = read("logs.json")
    bymod = axioms["byModule"]
    allowed = {"Classical.choice", "Quot.sound", "propext"}
    check(allowed == set(axioms["allowed"]), "allowed axioms")
    check(set(order) == set(modules) == set(bymod) == set(log_index), "module coverage")
    check(len(order) == len(modules) == 1128, "module count")
    check({p.relative_to(F).as_posix() for p in F.rglob("*.lean") if ".lake" not in p.parts}
          == {r["path"] for r in modules.values()} | {"AllAudit.lean","Replay.lean"}, "source inventory")
    check([x["rev"] for x in json.loads((F/"lake-manifest.json").read_bytes())["packages"]
           if x["name"]=="mathlib"] == [record["mathlib"]], "mathlib pin")
    seen = set()
    groups = defaultdict(lambda: [0,0,0])
    audit = []
    total = 0
    extra = defaultdict(int)
    checked = []
    for line in replay:
        words = line.split()
        if words[:2] == ["COMPILER","COMPANION"]:
            check(words[2] in modules,line)
            extra[words[2]] += 1
        elif words[:1] == ["REPLAYED"]:
            checked.append((words[1],int(words[2])))
    expected = []
    for m in order:
        r = modules[m]
        source = (F / r["path"]).read_bytes()
        check(sha256(source).hexdigest() == r["sha256"], m)
        height = source.count(b"\n") + int(bool(source) and not source.endswith(b"\n"))
        check(height == r["lines"],m)
        check(r["passed"] and r["exit"]==0,m)
        a,b = log_index[m]
        check(sha256(transcripts[a:b]).hexdigest() == r["log_sha256"],m)
        check(set(r["imports"]).intersection(modules).issubset(seen), m)
        seen.add(m)
        for name, ax in bymod[m].items():
            check(set(ax).issubset(allowed),name)
        n = len(bymod[m])
        for g in (r["group"],"Total"):
            groups[g][0] += 1
            groups[g][1] += height
            groups[g][2] += n
        total += r["constants"]
        audit.append(f"MODULE {m} {r['constants']} {n}")
        expected.append((m,r["constants"]-extra[m]))
    check(dict(groups) == counts,groups)
    check(audit == (V / "Counts.txt").read_text(encoding="utf8").splitlines(), "counts")
    check([x for x in lines if x.startswith("MODULE ")] == audit,"audit")
    check(lines[-1] == f"AXIOM AUDIT FINISHED {len(order)} modules {total} declarations {groups['Total'][2]} theorems", "audit footer")
    check(checked == expected, "kernel inventory")
    check(replay[-2:] == [f"GENERATED {sum(extra.values())} executable companions",
        f"KERNEL REPLAY FINISHED {len(order)} modules {total-sum(extra.values())} declarations"], "replay footer")
    for name,(m,signature) in read("types.json").items():
        check(m in modules and signature, name)
    print(lines[-1])
    print(*replay[-2:],sep="\n")
    print("Checked recorded evidence and source hashes. No compilation performed.")

if __name__ == "__main__":
    main()
