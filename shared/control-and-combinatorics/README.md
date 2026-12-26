# Lean verification for Papers 11–13

[Gaussian control](../../gaussian-control/README.md) · [Basis weights](../../basis-weights/README.md) · [Common forests](../../common-forests/README.md)

[Statements.lean](formal/Statements.lean) restates the conclusions with their input assumptions. Lean checks the proofs through the [combined import](formal/Journal.lean). The two combinatorics papers also have a [joint entry point](formal/Complete.lean).

## Reproduce the checks

Use PowerShell 7 on Windows with Git and the pinned Lean toolchain available on PATH. From the repository root, run

```powershell
pwsh -NoProfile -File ./shared/control-and-combinatorics/formal/Verify.ps1
```

The script checks Lean 4.37.1 and the [Mathlib revision](formal/lake-manifest.json), fetches missing dependency caches and compiles the project one module at a time. The [serial build](formal/Serial.ps1) uses a separate output directory and checks hashes of sources, dependencies and objects before reuse. Use `-SerialDir` with a new absolute directory for a clean project build. Use `-UseLake` for a Lake build or `-CompleteOnly` for the two combinatorics papers.

## Recorded results

| Check | Scope | Record |
| --- | --- | --- |
| [Transitive axiom audit](formal/Audit.lean) and statement checks | 477 project modules and 8,981 stored declarations | [Full log](verification/Journal.txt) |
| [Kernel replay](formal/Replay.lean) | 8,967 logical declarations in those modules | [Replay log](verification/Kernel.txt) |
| [Combinatorics audit](formal/AuditComplete.lean) | 51 modules and 1,847 stored declarations | [Subset log](verification/Complete.txt) |
| [Declaration inventory](formal/Counts.lean) | 6,542 theorem declarations among 8,981 records | [Per-module counts](verification/Counts.txt) |

Only `propext`, `Quot.sound` and `Classical.choice` are allowed as transitive axioms. The replay starts with the external libraries loaded, checks that the project is absent from that environment, then calls `Lean.Kernel.Environment.replay` in dependency order. The log lists 14 compiler-generated executable companions separately. These belong to the declaration inventory and are excluded from logical replay. The kernel and external libraries are trusted. Each theorem count includes auxiliary lemmas.

The [build record](verification/Build.txt) pairs the SHA-256 of each module source with that of its original compiled object. The [file manifest](SHA256SUMS.txt) covers the distributed sources, scripts and records. The original proof and typesetting inputs retain their byte sequences, including line endings. Compiled objects are regenerated locally. To reproduce the inventory after a Lake build, run `lake env lean Counts.lean` inside [formal](formal/).

See the [AI contribution disclosure](../../AI_DISCLOSURE.md).
