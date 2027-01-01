# Classification and stability for consecutive Hadamard powers

Chuhang Ding · Peking University · 1 January 2027 · Preprint 21

[Paper (13 pages)](paper/paper.pdf) · [LaTeX](paper/paper.tex) · [BibTeX](../papers-21-25.bib) · [Theorem index](THEOREMS.md)

For a dephased matrix of order $2q$, simultaneous Hadamard conditions on the first $q-1$ entrywise powers force a cyclic seed of multiplicity two or a twist on one admissible rectangle. Such twists require even $q$. The paper gives quantitative recovery estimates and a finite criterion for the optimal stability exponent.

## Scope

The arrays are labelled and dephased in the classification. Gauge changes are handled separately. The description allows the seed set to be empty. It does not settle seed existence for every order.

## Lean verification

The [project](formal/) uses Lean 4.37.1. Start with [Article.lean](formal/Article.lean) or the independent statement checks in [Audit.lean](formal/Audit.lean). The [signature table](verification/statements.tsv) lists 77 distinct names in 23 topic groups. Proofs may differ from the paper's arguments.

The [axiom audit](verification/all.txt) and [kernel replay](verification/kernel.txt) cover 62 proof modules and 764 declaration records, including 606 theorem records. The audit allows only `propext`, `Classical.choice` and `Quot.sound`. The [negative control](verification/negative.txt) records the intended rejection of an altered goal.

From the repository root run `python shared/five-papers/verify.py 21`. See the [reproduction guide](../shared/five-papers/README.md) for dependency setup, object reuse and the scope of the checks.

[Source and object hashes](verification/build.tsv) · [Signature checks](verification/signatures.txt) · [AI disclosure](../AI_DISCLOSURE.md)
