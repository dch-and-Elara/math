# Common forest covers under two labellings of a simple graph

**[Version 2](v2/README.md) · [Revised PDF](v2/paper/paper.pdf)** adds the exact elongation threshold and a 30-edge graphic witness. [Lean and certificates](v2/README.md#theorem-index)

## First edition

Chuhang Ding · Peking University · 26 December 2026 · [DOI 10.5281/zenodo.25656139](https://doi.org/10.5281/zenodo.25656139)

[Paper (PDF)](paper/paper.pdf) · [Typst source](paper/paper.typ) · [Lean statements](../shared/control-and-combinatorics/formal/Statements.lean) · [Verification](../shared/control-and-combinatorics/README.md)

For each integer $k\ge2$ and $t>3k(k-1)/2$, two labellings of a single simple 2-connected graph on $6kt+4$ edges have individual covering number $k$, common covering number $k+1$, and common fractional covering number

$$\frac{3kt}{3t+k-1}.$$

The first example has 52 edges. Its two common optima are $3$ and $24/13$. The gap tends to $11/9$ when $t$ is the least admissible integer for each $k$.

## Theorem index

* [Theorem 1](../shared/control-and-combinatorics/formal/Design/Main.lean) provides `commonForestCover`, `commonForestGap` and `example52`. The [result structure](../shared/control-and-combinatorics/formal/Forests/Assembly.lean) records simplicity, connectivity, isomorphism and the exact optima.
* [Proposition 4](../shared/control-and-combinatorics/formal/Design/Spanning.lean) constructs a uniform list of common spanning trees. [Fractional covers](../shared/control-and-combinatorics/formal/Forests/Fractional.lean) allow arbitrary finite real-weight covers.
* [Lemma 6](../shared/control-and-combinatorics/formal/ExtendEars/Assembly.lean) treats general path lengths with $2L$ new labels. The application uses [two paths of length two](../shared/control-and-combinatorics/formal/Forests/Ears.lean).
* [The limiting gap](../shared/control-and-combinatorics/formal/Ordinary/Gap.lean) follows along the least-admissible sequence.

## Reproduction

Run `typst compile paper/paper.typ` from this directory to typeset the paper. The adjacent `style.typ` is the shared layout. The [Lean project](../shared/control-and-combinatorics/formal/) pins Lean and Mathlib 4.37.1. See the [full audit](../shared/control-and-combinatorics/verification/Journal.txt) and [AI contribution disclosure](../AI_DISCLOSURE.md).
