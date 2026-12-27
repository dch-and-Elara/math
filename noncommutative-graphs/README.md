# Entanglement Assistance and Intersection Bounds for Noncommutative Graphs

Chuhang Ding · Peking University · Paper 19 · 27 December 2026

[PDF](paper/paper.pdf) · [Source](paper/paper.tex) · [Lean statements](../shared/seven-papers/verification/Statements.md#paper-19-06) · [Verification](../shared/seven-papers/README.md) · [BibTeX](../papers-13v2-15-20.bib)

At every tensor power $n$ a family of noncommutative graphs has unassisted independence number one and generalized assisted independence number $d^n$. A second construction gives two amplified Lovász numbers equal to two and an intersection value equal to $d$.

The first construction has $d\ge 3$. The generalized assisted asymptotic rate is $\log_2 d$. The ordinary assisted rate has upper bound $\log_2(5/2)$ and its exact value remains open here. The comparison inputs are identified in the paper. The intersection example works for every $d\ge 5$.

## Theorem index

- [`Quantum.near_rates_of_DSW`](../shared/seven-papers/formal/Quantum/Main.lean)
- [`Quantum.intersection_exact`](../shared/seven-papers/formal/Quantum/Intersection.lean)

## Reproduction

Run `tectonic paper.tex` in the [paper](paper/) directory to typeset the manuscript. The shared Lean 4.37.1 build assigns 18 modules, 2,428 physical lines and 293 Lean theorem declarations to this paper. See the [build and audit instructions](../shared/seven-papers/README.md#reproduction) and [AI contribution disclosure](../AI_DISCLOSURE.md).
