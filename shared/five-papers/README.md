# Papers 21–25 · Lean verification

These five projects have separate import roots named `Article`. Build each in its own environment. Each project includes its Lean sources, toolchain file, Lake manifest and verification records. The two checking programs in this directory are shared across the five projects.

| Paper | Modules | Named checks | Declarations | Theorems | Record |
| --- | ---: | ---: | ---: | ---: | --- |
| [21 · Classification and stability for consecutive Hadamard powers](../../hadamard-powers/README.md) | 62 | 77 | 764 | 606 | [Replay](../../hadamard-powers/verification/kernel.txt) |
| [22 · Minimum words on multislices over arbitrary abelian groups](../../multislice-words/README.md) | 93 | 59 | 1,317 | 932 | [Replay](../../multislice-words/verification/kernel.txt) |
| [23 · A six-vertex extremal principle for perfect-matching entropy](../../matching-entropy/README.md) | 100 | 43 | 2,002 | 1,504 | [Replay](../../matching-entropy/verification/kernel.txt) |
| [24 · Dimension divisibility for optimal quantum colorings of orthogonality graphs](../../orthogonality-colorings/README.md) | 23 | 38 | 387 | 309 | [Replay](../../orthogonality-colorings/verification/kernel.txt) |
| [25 · Sharp local Fourier entropy loss in read-once Boolean formulas](../../read-once-entropy/README.md) | 28 | 60 | 538 | 364 | [Replay](../../read-once-entropy/verification/kernel.txt) |
| **Total** | **306** | **277** | **5,008** | **3,715** | [Summary](verification.json) |

The counts are module records. Paper 23 has three repeated generated declarations, giving 1,999 distinct names among 2,002 records and 1,501 distinct theorem names among 1,504 theorem records. No deduplication across projects is intended. The 306 proof modules exclude the five separate `Audit.lean` files and both checking programs. The [repository inventory](../../README.md#lean-source-inventory) includes all seven of those files.

## Reproduce from source

Use Python 3.10 or later, Git and [elan](https://github.com/leanprover/elan) with Lean 4.37.1. Run from the repository root with a writable checkout. The first run fetches pinned packages and the mathlib cache. Allow space for the dependencies. To reuse one dependency checkout across all five papers, run

```sh
cd hadamard-powers/formal
lake exe cache get
cd ../..
python shared/five-papers/verify.py --deps hadamard-powers/formal
```

For just one paper, run `python shared/five-papers/verify.py 23`. Add `--out /path/to/new-results` to keep generated sources, objects and logs in a fresh numbered subdirectory per paper. With no paper number the verifier processes all five sequentially. Use `--deps` only with a trusted project and compiled dependencies. The script compares manifest revisions. It does not authenticate an external dependency cache.

[verify.py](verify.py) checks source hashes, compiles each module in recorded order and separately compiles the audit file. The verifier runs [CheckAll.lean](CheckAll.lean) on the imported project modules, checks transitive axioms, and uses [Replay.lean](Replay.lean) to replay the declarations with Lean's kernel against the imported foundations. The module list, replay transcript and named types are checked against the archived records. The verifier also checks that each deliberately altered goal fails with a type mismatch. This tests the statement boundary. It does not prove the negation of the altered goal.

## Verification record

Each paper's `verification/build.tsv` records the original source build, including source and object hashes. For the release check we reused the matching trusted project objects, recompiled each `Audit.lean`, reran the axiom audit, kernel replay, named checks and negative control, and compared the audit and replay outputs. All five passed. To repeat this mode for one paper, pass `--objects /path/to/trusted/objects` with the corresponding module hierarchy and exact hashes. The default builds project sources afresh. Compiled objects are excluded from the repository.

The only permitted axiom dependencies are `propext`, `Classical.choice` and `Quot.sound`. The replay covers the indicated project modules and imports the pinned library. It does not reprove the library, establish novelty or mechanically check that English prose captures every formal hypothesis. Consult the individual theorem indexes and signature tables for scope.

## Typesetting and citation

Run `tectonic paper.tex` inside the relevant `paper/` directory. [BibTeX](../../papers-21-25.bib) cites the GitHub preprints. [AI disclosure](../../AI_DISCLOSURE.md)
