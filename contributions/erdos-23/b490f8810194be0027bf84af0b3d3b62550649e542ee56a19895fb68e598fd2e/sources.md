# Sources

## Target

Erdős Problem 23 (`Erdos23.erdos_23`): can every triangle-free graph on 5n vertices be made
bipartite by deleting at most n² edges? Background: https://www.erdosproblems.com/23 and
OEIS A389646.

## What this contributes

`exists_degree_le`: a finite simple graph that is triangle-free (`G.CliqueFree 3`) and not
bipartite has a vertex `v` with `5 · deg v ≤ 2 · |V|`. This is the degree bound of
B. Andrásfai, P. Erdős, V. T. Sós, "On the connection between chromatic number, maximal clique
and minimal degree of a graph", Discrete Math. 8 (1974), in the form needed for Erdős 23.

Together with contribution `366e8690…` (PR #211) (recolour one vertex for at most deg/2 new
monochromatic edges, and the colouring-to-bipartite-subgraph bridge) it supplies both
ingredients of the recursion a(n) ≤ a(n−1) + n/5 stated in OEIS A389646: delete a vertex of
degree ≤ 2n/5, make the rest bipartite, put the vertex back on its better side.

## Proof used

Take an odd closed walk of minimal length L (from `two_colorable_iff_forall_loop_even`).
L ≠ 1 (no loops) and L ≠ 3 (no triangles), so L ≥ 5. No vertex x is adjacent to three
positions a < b < c of the walk: the arcs b−a, c−b, L−c+a sum to the odd L, so one is odd,
and that arc plus the two edges to x is an odd closed walk shorter than L, unless the other
two arcs are both 1, which is a triangle. Hence every vertex sees at most two positions, so
∑_{i<L} deg(w_i) ≤ 2|V| by double counting, and some position has L · deg ≤ 2|V|.

Arcs are built from Mathlib's `Walk.drop` / `Walk.take`; the wraparound arc is an append.

## What the proof uses

Mathlib only. No `sorry`; the axioms are exactly `propext`, `Classical.choice`, `Quot.sound`
(checked with `#print axioms` against Lean 4.33.1 and the Mathlib revision pinned by this
repository's lean-source.json, with the audit-fixes patch applied).
