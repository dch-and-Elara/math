# Dimension divisibility for optimal quantum colorings of orthogonality graphs

Chuhang Ding · Peking University · 1 January 2027 · Preprint 24

[Paper (3 pages)](paper/paper.pdf) · [LaTeX](paper/paper.tex) · [BibTeX](../papers-21-25.bib) · [Theorem index](THEOREMS.md)

For $n$ divisible by four and at least 12, a projective quantum coloring of the orthogonality graph with $n$ colors exists in positive dimension $D$ exactly when $n$ divides $D$. Equality in the spectral bound forces a decomposition into equal-dimensional blocks.

## Scope

The model uses finite-dimensional complex Hermitian projections summing to the identity at each vertex. Zero projections are permitted. The dimension statement applies to this model and to the specified range of graph orders.

## Lean verification

The [project](formal/) uses Lean 4.37.1. Start with [Article.lean](formal/Article.lean) or the independent statement checks in [Audit.lean](formal/Audit.lean). The [signature table](verification/statements.tsv) lists 38 distinct names in 13 topic groups. Proofs may differ from the paper's arguments.

The [axiom audit](verification/all.txt) and [kernel replay](verification/kernel.txt) cover 23 proof modules and 387 declaration records, including 309 theorem records. The audit allows only `propext`, `Classical.choice` and `Quot.sound`. The [negative control](verification/negative.txt) records the intended rejection of an altered goal.

From the repository root run `python shared/five-papers/verify.py 24`. See the [reproduction guide](../shared/five-papers/README.md) for dependency setup, object reuse and the scope of the checks.

[Source and object hashes](verification/build.tsv) · [Signature checks](verification/signatures.txt) · [AI disclosure](../AI_DISCLOSURE.md)
