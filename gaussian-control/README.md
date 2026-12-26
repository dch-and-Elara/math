# Entanglement improves the fully Gaussian vector Witsenhausen problem

Chuhang Ding · Peking University · 26 December 2026 · [DOI 10.5281/zenodo.25655941](https://doi.org/10.5281/zenodo.25655941)

[Paper (PDF)](paper/paper.pdf) · [Typst source](paper/paper.typ) · [Lean statements](../shared/control-and-combinatorics/formal/Statements.lean) · [Verification](../shared/control-and-combinatorics/README.md)

In dimension four, fix a sufficiently large source standard deviation $\sigma$. For every sufficiently small positive effort weight $t$, the costs satisfy

$$J_{\mathrm{NS}} < J_{\mathrm Q} < J_{\mathrm C}.$$

The same pure state of Schmidt rank five witnesses the quantum advantage throughout this regime. The local measurements may depend on $\sigma$ and $t$. The comparison concerns optimal costs at positive effort weights. It leaves open whether the original scalar problem admits a quantum advantage.

## Theorem index

| Paper | Lean proof |
| --- | --- |
| Theorem 1, strict inequalities over all policies | [Full policy classes](../shared/control-and-combinatorics/formal/AllPolicies/Values.lean) and [finite moments from finite cost](../shared/control-and-combinatorics/formal/AllPolicies/Moments.lean) |
| Theorem 1, one pure state | [Fixed rank-five amplitude and tensor realization](../shared/control-and-combinatorics/formal/PureFive/Main.lean) |
| Theorem 2, classical coefficient and non-tensorization | [Spherical-code limit](../shared/control-and-combinatorics/formal/Gaussian/ClassicalAssembly.lean) and [comparison with independent scalar policies](../shared/control-and-combinatorics/formal/AxisGain/NonTensorization.lean) |
| Theorem 2, quantum and nonsignalling gains | [Steering lower bound](../shared/control-and-combinatorics/formal/SteeringGain/Lower.lean), [nonsignalling construction](../shared/control-and-combinatorics/formal/Gaussian/PhysicalLower.lean), [strict comparison for every dimension at least three](../shared/control-and-combinatorics/formal/HigherNS/Theorem2.lean) |
| Lemma 3 and the quantum upper bound | [Kernel estimate](../shared/control-and-combinatorics/formal/KernelBound/StrictBound.lean), [tracking cost](../shared/control-and-combinatorics/formal/QuantumCost/Readout.lean), [assembly](../shared/control-and-combinatorics/formal/QuantumCost/Assembly.lean) |
| Theorem 4, planar coefficient and strict comparison at a nonintegral angular quotient | [Quantum limit](../shared/control-and-combinatorics/formal/Gaussian/Main.lean) and [finite fractional packing](../shared/control-and-combinatorics/formal/PlanarNS/Comparison.lean) |

The [four-dimensional kissing-number proof](../shared/control-and-combinatorics/formal/ThreePoint/Kissing.lean) uses an integer certificate for a three-point bound. The [certificate notes](../shared/control-and-combinatorics/formal/ThreePoint/README.md) give the verification details in Chinese.

## Reproduction

Run `typst compile paper/paper.typ` from this directory to typeset the paper. The adjacent `style.typ` is the shared layout. The [Lean project](../shared/control-and-combinatorics/formal/) pins Lean and Mathlib 4.37.1. See the [full audit](../shared/control-and-combinatorics/verification/Journal.txt) and [AI contribution disclosure](../AI_DISCLOSURE.md).
