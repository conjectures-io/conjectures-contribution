# Sources

## Target

Erdős Problem 23 (`Erdos23.erdos_23`): can every triangle-free graph on 5n vertices be made
bipartite by deleting at most n² edges? Background: https://www.erdosproblems.com/23 and
OEIS A389646.

## What this contributes

Two general lemmas for any finite simple graph, in the form the target uses:

* `exists_bipartite_of_coloring`: a 2-colouring `c` gives a bipartite `H ≤ G` whose missing
  edges `G.edgeFinset \ H.edgeFinset` are exactly the edges `c` leaves monochromatic. This lets
  later work argue with colourings and land in the target's subgraph form.
* `exists_recolor`: recolouring one vertex `v` with the colour used by at most half of its
  neighbours gives `2 · #mono ≤ 2 · #(mono edges not at v) + deg v`.

These are the vertex step of the recursion a(n) ≤ a(n−1) + n/5 stated in OEIS A389646 (proof
attributed there to Martin Fuller). The other ingredient, the Andrásfai–Erdős–Sós bound that a
non-bipartite triangle-free graph has a vertex of degree at most 2n/5, is not included.

## What the proofs use

Mathlib only. No `sorry`; the axioms are exactly `propext`, `Classical.choice`, `Quot.sound`
(checked with `#print axioms`, Lean 4.34.1 with the Mathlib pinned by Formal Conjectures main).
