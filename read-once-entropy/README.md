# Sharp local Fourier entropy loss in read-once Boolean formulas

Chuhang Ding · Peking University · 1 January 2027 · Preprint 25

[Paper (4 pages)](paper/paper.pdf) · [LaTeX](paper/paper.tex) · [BibTeX](../papers-21-25.bib) · [Theorem index](THEOREMS.md)

On independent fair bits, the sharp local Fourier entropy loss per unit of influence is $\pi^2/2$ in natural units. Finite read-once formulas approach this supremum without attaining it. The argument also bounds the global entropy-to-influence ratio. Its optimal global value is a separate question.

## Scope

The formula uses disjoint inputs at sibling gates. The envelope is sharp in the closure of the attainable endpoint and ratio triples. The global inequality is restricted to read-once AND, OR and NOT formulas.

## Lean verification

The [project](formal/) uses Lean 4.37.1. Start with [Article.lean](formal/Article.lean) or the independent statement checks in [Audit.lean](formal/Audit.lean). The [signature table](verification/statements.tsv) lists 60 distinct names in 15 topic groups. Proofs may differ from the paper's arguments.

The [axiom audit](verification/all.txt) and [kernel replay](verification/kernel.txt) cover 28 proof modules and 538 declaration records, including 364 theorem records. The audit allows only `propext`, `Classical.choice` and `Quot.sound`. The [negative control](verification/negative.txt) records the intended rejection of an altered goal.

From the repository root run `python shared/five-papers/verify.py 25`. See the [reproduction guide](../shared/five-papers/README.md) for dependency setup, object reuse and the scope of the checks.

[Source and object hashes](verification/build.tsv) · [Signature checks](verification/signatures.txt) · [AI disclosure](../AI_DISCLOSURE.md)
