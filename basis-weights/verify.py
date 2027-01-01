"""Integrity checks and optional build for the accompanying Lean project."""
from pathlib import Path
import argparse
import hashlib
import subprocess

root = Path(__file__).resolve().parent
formal = root / "formal"
records = root / "verification"


def digest(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()


def read(p):
    return p.read_text(encoding="utf-8-sig").strip()


def check_files():
    paths = set()
    for line in read(root / "SHA256SUMS.txt").splitlines():
        expected, name = line.split("  ", 1)
        if name in paths or expected != digest(root / name):
            raise SystemExit("Manifest check failed for " + name)
        paths.add(name)
    modules = read(records / "Modules.txt").splitlines()
    sources = {name.replace(".", "/") + ".lean" for name in modules}
    if len(modules) != 212 or len(sources) != 212:
        raise SystemExit("Incorrect module list")
    recorded = {}
    for line in read(records / "Build.txt").splitlines():
        if line.startswith("COMPILED "):
            _, name, h = line.split()
            recorded[name.replace(".", "/") + ".lean"] = h
    if sources != set(recorded):
        raise SystemExit("The build and replay lists differ")
    for name, expected in recorded.items():
        if expected != digest(formal / name):
            raise SystemExit("Release source mismatch for " + name)
    files = sources | {"Verify.lean", "Replay.lean"}
    if any("formal/" + p not in paths for p in files):
        raise SystemExit("Unlisted Lean source")
    actual = {p.relative_to(formal).as_posix() for p in formal.rglob("*.lean")
              if not any(part.startswith(".") for part in p.relative_to(formal).parts)}
    if actual != files:
        raise SystemExit("Source coverage mismatch: " + str(sorted(actual ^ files)))
    audit = [row.split() for row in read(records / "Audit.txt").splitlines()
             if row.startswith("CHECKED ")]
    replay = [row.split() for row in read(records / "Replay.txt").splitlines()
              if row.startswith("REPLAYED ")]
    if [row[1] for row in audit] != modules or [row[1:] for row in replay] != [
            row[1:3] for row in audit]:
        raise SystemExit("Module order or declaration counts differ between audit and replay")
    if sum(int(row[2]) for row in audit) != 2354 or sum(int(row[3]) for row in audit) != 1983:
        raise SystemExit("Unexpected number of declarations or theorem records")
    print(f"Verified {len(paths)} file hashes and {len(sources)} module sources.", flush=True)


def run_audit(name, args, prefixes):
    out = subprocess.run(["lake", "env", "lean", "-j1"] + args,
                         cwd=formal, stdout=subprocess.PIPE, check=True)
    log = out.stdout.decode("utf-8-sig").strip()
    (root / ("local-" + name + ".txt")).write_text(log + "\n", encoding="utf-8")
    def relevant(s):
        return [t for t in s.splitlines() if t.startswith(prefixes)]
    if relevant(log) != relevant(read(records / (name + ".txt"))):
        raise SystemExit(name + " differs from the release. Inspect local-" + name + ".txt")
    print(name + " module counts and summary match.", flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--hash-only", action="store_true", help="Run offline integrity checks only")
    args = parser.parse_args()
    check_files()
    if not args.hash_only:
        subprocess.run(["lake", "exe", "cache", "get"], cwd=formal, check=True)
        subprocess.run(["lake", "build", "Extension"], cwd=formal, check=True)
        run_audit("Audit", ["Verify.lean"], ("CHECKED ", "AXIOM AUDIT FINISHED "))
        run_audit("Replay", ["--run", "Replay.lean", "../verification/Modules.txt"],
                  ("REPLAYED ", "COMPILER COMPANION ", "GENERATED ", "KERNEL REPLAY FINISHED "))
