# Lean proofs for Paper 13 v2 and Papers 15–20

[Repository](../../README.md) · [188 selected theorem statements](verification/Statements.md) · [All module counts](verification/Counts.txt) · [Bibliography](../../papers-13v2-15-20.bib)

Lean 4.37.1 and Mathlib 4.37.1. The [manifest](formal/lake-manifest.json) pins Mathlib to `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`. Each paper link leads to its hypotheses, PDF, editable source and theorem index. Group codes identify the seven disjoint build inventories in [replay.json](verification/replay.json).

| Paper | Group | Modules | Physical lines | Declarations | Theorems | Statements |
| --- | --- | ---: | ---: | ---: | ---: | --- |
| [13 v2 · Common forests v2](../../common-forests/v2/README.md) | 03 | 48 | 6,231 | 1,823 | 1,300 | [Types](verification/Statements.md#paper-13-v2-03) |
| [15 · Ising reconstruction](../../ising-reconstruction/README.md) | 01 | 50 | 6,551 | 1,075 | 840 | [Types](verification/Statements.md#paper-15-01) |
| [16 · Zero-error coding](../../zero-error-width/README.md) | 02 | 108 | 11,895 | 1,693 | 1,216 | [Types](verification/Statements.md#paper-16-02) |
| [17 · Affine rigidity](../../affine-rigidity/README.md) | 04 | 82 | 10,860 | 1,308 | 1,103 | [Types](verification/Statements.md#paper-17-04) |
| [18 · Analog network coding](../../analog-index-coding/README.md) | 05 | 320 | 40,445 | 5,036 | 3,298 | [Types](verification/Statements.md#paper-18-05) |
| [19 · Noncommutative graphs](../../noncommutative-graphs/README.md) | 06 | 18 | 2,428 | 381 | 293 | [Types](verification/Statements.md#paper-19-06) |
| [20 · Rank-zero tower](../../rank-zero-tower/README.md) | R01 | 502 | 56,763 | 16,273 | 10,266 | [Types](verification/Statements.md#paper-20-r01) |
| **Total** | | **1,128** | **135,173** | **27,589** | **18,316** | |

Paper 13 v2 includes 22 [first-edition modules](formal/ForestBase/) and 26 further modules. The first edition remains in [the earlier project](../control-and-combinatorics/README.md). The 1,128 proof modules exclude two verification programs. Counting both programs gives 1,130 tracked Lean files and 135,282 physical lines in this directory.

## Recorded results

1. **Source builds.** All 1,128 files were compiled in their respective groups with exit status zero. [Build.txt](verification/Build.txt) retains the compiler output, including 173 warnings. The [byte offsets](verification/logs.json) locate each raw transcript, using half-open intervals. The [build record](verification/replay.json) gives imports, source hashes, object hashes, transcript hashes and timing. Compiled objects are local build products. The recorded object hashes describe the original build environment.
2. **Dependencies.** [AllAudit.lean](formal/AllAudit.lean) imports all 16 roots. The [audit](verification/Audit.txt) checks every project declaration for project axioms and transitive dependencies outside `Classical.choice`, `Quot.sound` and `propext`. All 27,589 declarations passed. [Theorem records](verification/axioms.json) list the dependencies by module and declaration name.
3. **Kernel replay.** [Replay.lean](formal/Replay.lean) starts with the imported external environment and rejects any project module already present. It checks the order of [the module list](verification/Modules.txt), replays 27,509 declarations in the Lean kernel and verifies their presence. [The transcript](verification/Replay.txt) separately names 80 unsafe or partial compiler companions omitted by kernel replay. They are included in the declaration inventory.
4. **Scope.** A theorem with an explicit hypothesis is checked as an implication. External results used in the analysis, geometry, quantum information and arithmetic are identified in the manuscripts and signatures. The audit alone supplies no proof of those inputs. Start with [the printed types](verification/Statements.md) and follow each source link for the precise definitions. In particular, see the [zero-dimensional network endpoint](formal/Network/ZeroInfoBoundary.lean) and the [arithmetic interface](formal/Tower/End.lean).

## Reproduction

Run the following from this directory to check the recorded evidence, source hashes and dependency order with Python 3.

```sh
python verify_record.py
```

To build the proofs, use an elan installation with the pinned Lean toolchain. The following commands run from the same directory. Lake downloads the pinned dependencies on first use.

```sh
cd formal
lake exe cache get
lake build
lake env lean -j1 AllAudit.lean
lake env lean -j1 --run Replay.lean ../verification/Modules.txt
```

The [Lake file](formal/lakefile.toml) sets two library roots. `ForestBase` uses its own source directory for the reused graph modules. `Seven` includes the remaining groups. The recorded source builds used isolated group output directories, followed by a combined audit and kernel replay on the resulting objects. The arithmetic generators are auxiliary tools. No regeneration of proof sources is required.

[Release hashes](SHA256SUMS.txt) · [AI contribution disclosure](../../AI_DISCLOSURE.md)
