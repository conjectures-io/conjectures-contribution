# A codegree criterion for sparse halves

The target is the affirmative implication in [Erdos128.erdos_128](https://github.com/conjectures-io/conjectures-tasks/tree/2a58149e6edb0f1dc15b32391f8c29fdd85e9db3/pool/tier-1/erdos-128-formalized). Codegree counts the common neighbours of two distinct vertices.

In namespace `Contribution.SparseHalf`, `sparse_half_low_codegree` proves the target implication whenever **every codegree is strictly below 3n/100**. It keeps the odd-order convention 2|U| + 1 ≥ n. The contrapositive form `forced_fan` supplies a nonadjacent pair whose independent common neighbourhood has size at least ⌈3n/100⌉ in any triangle-free counterexample. A solver may start from this induced complete bipartite subgraph. The remaining high-codegree case is unresolved here.

`sparse_of_infeasible` gives an integer test at any common-neighbour cap c+1. Set m = ⌊n/2⌋, b = m(m−1) and t = 2(⌊n²/50⌋+1)(n−1). If t(t+cb) > (c+1)(n−1)b², the cap and triangle-freeness imply the existence of the required sparse set.

## Verified use

Append this example to a working copy of `sparsehalf.lean`. It makes the restricted hypothesis explicit.

```lean
open SimpleGraph

example (V : Type) [Fintype V] (G : SimpleGraph V)
    (large : ∀ S : Set V, 2 * S.ncard + 1 ≥ Fintype.card V →
      50 * (G.induce S).edgeSet.ncard > Fintype.card V ^ 2)
    (small : ∀ x y : V, x ≠ y →
      100 * (G.commonNeighbors x y).ncard < 3 * Fintype.card V) :
    ¬ G.CliqueFree 3 :=
  Contribution.SparseHalf.sparse_half_low_codegree small large
```

The proof combines induced-subset averaging at arbitrary sizes with an upper bound on two-edge walks from the codegree cap and triangle exclusion. It checks orders 34–199 by kernel arithmetic and proves the large-order estimate algebraically. Below 34 the stated cap forces codegree zero. No external graph enumeration is needed.

## Sources and scope

- Vasily Psykovsky, [Harmonic Sums of Cycle Lengths in Sparse Graphs, Version 1.0](https://doi.org/10.5281/zenodo.25189121), especially Section 2. Its expansion argument motivates counting two-edge paths with controlled collisions. The preprint concerns Erdős 65(ii). The cap-dependent sparse-half criterion and this implementation are separate work. None of the published modules or certificate is required here.
- [Razborov](https://arxiv.org/pdf/2104.09406), Theorems 3.4 and 3.8, gives earlier low-density and girth-five results. Our contribution is a self-contained finite Lean proof of a codegree obstruction. No new informal density range or historical priority is claimed. See also [Bispo, Mendonça and Mota](https://arxiv.org/abs/2612.17292) for a distinct minimum-degree hypothesis.
- The [Formal Conjectures authors](https://github.com/google-deepmind/formal-conjectures) supply the target and the [Mathlib contributors](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474) supply the imported mathematics. Averaging, double counting and Cauchy–Schwarz are classical. No existing Conjectures contribution is incorporated.

Prepared for Vasily Psykovsky with substantive AI assistance in the argument, Lean development, tests and writing. No independent human expert review is claimed. The original Lean file carries the Apache-2.0 notice. The licence text accompanies it.
