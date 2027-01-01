# A six-vertex extremal principle for perfect-matching entropy

Chuhang Ding · Peking University · 1 January 2027 · Preprint 23

[Paper (6 pages)](paper/paper.pdf) · [LaTeX](paper/paper.tex) · [BibTeX](../papers-21-25.bib) · [Theorem index](THEOREMS.md)

The best universal rooted entropy coefficient for perfect matchings on loopless labelled multigraphs is attained on the simple graph $K_6$. We prove the upper bound $4607/3072$. The exact coefficient remains open.

## Scope

Edge marginals must come from a probability distribution on perfect matchings. The universal bound allows parallel edges with distinct labels. The compact extremal problem uses the simple complete graph on six vertices. The project includes the required OddWheel modules.

## Lean verification

The [project](formal/) uses Lean 4.37.1. Start with [Article.lean](formal/Article.lean) or the independent statement checks in [Audit.lean](formal/Audit.lean). The [signature table](verification/statements.tsv) lists 43 distinct names in 17 topic groups. Proofs may differ from the paper's arguments.

The [axiom audit](verification/all.txt) and [kernel replay](verification/kernel.txt) cover 100 proof modules and 2,002 declaration records, including 1,504 theorem records. The audit allows only `propext`, `Classical.choice` and `Quot.sound`. The [negative control](verification/negative.txt) records the intended rejection of an altered goal.

From the repository root run `python shared/five-papers/verify.py 23`. See the [reproduction guide](../shared/five-papers/README.md) for dependency setup, object reuse and the scope of the checks.

[Source and object hashes](verification/build.tsv) · [Signature checks](verification/signatures.txt) · [AI disclosure](../AI_DISCLOSURE.md)
