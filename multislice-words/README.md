# Minimum words on multislices over arbitrary abelian groups

Chuhang Ding · Peking University · 1 January 2027 · Preprint 22

[Paper (9 pages)](paper/paper.pdf) · [LaTeX](paper/paper.tex) · [BibTeX](../papers-21-25.bib) · [Theorem index](THEOREMS.md)

Three nested codes on a fixed multislice have the same minimum nonzero support size, the product of the factorials of the block sizes. We classify equality over arbitrary abelian groups, including the extra cases arising from elements of order two.

## Scope

Coefficients in the support and equality statements belong to an additive abelian group. The separate result on permutation-matrix polynomials and hook checks specifies its own ring hypotheses. The classification concerns minimum nonzero words.

## Lean verification

The [project](formal/) uses Lean 4.37.1. Start with [Article.lean](formal/Article.lean) or the independent statement checks in [Audit.lean](formal/Audit.lean). The [signature table](verification/statements.tsv) lists 59 distinct names in 16 topic groups. Proofs may differ from the paper's arguments.

The [axiom audit](verification/all.txt) and [kernel replay](verification/kernel.txt) cover 93 proof modules and 1,317 declaration records, including 932 theorem records. The audit allows only `propext`, `Classical.choice` and `Quot.sound`. The [negative control](verification/negative.txt) records the intended rejection of an altered goal.

From the repository root run `python shared/five-papers/verify.py 22`. See the [reproduction guide](../shared/five-papers/README.md) for dependency setup, object reuse and the scope of the checks.

[Source and object hashes](verification/build.tsv) · [Signature checks](verification/signatures.txt) · [AI disclosure](../AI_DISCLOSURE.md)
