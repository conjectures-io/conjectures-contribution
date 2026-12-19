# Sources

## Target

Erdős Problem 23 (`Erdos23.erdos_23`): can every triangle-free graph on 5n vertices be made
bipartite by deleting at most n² edges? Background: https://www.erdosproblems.com/23 and
OEIS A389646.

## What this contributes

An end-to-end proof, in the target's form (bipartite `H ≤ G`, count of
`G.edgeFinset \ H.edgeFinset`), of the bound that the recursion a(n) ≤ a(n−1) + n/5 of
OEIS A389646 gives:

* `exists_bipartite_subgraph`: a triangle-free graph on N vertices has a bipartite `H ≤ G`
  with `10 · #deleted ≤ N(N+1)`.
* `erdos_23_recursion_bound`: with N = 5n, `2 · #deleted ≤ n(5n+1)`.

This is about 2.5 n², weaker than the conjectured n² and than the known 1.064 n²
(Balogh–Clemen–Lidický). It is a checked chain from the two classical ingredients to the
target's statement, for later sharper arguments to build on.

## Proof used

Induction over vertex subsets S, with G restricted to S. If the restriction is bipartite, a
proper 2-colouring costs nothing. Otherwise the Andrásfai–Erdős–Sós bound (B. Andrásfai,
P. Erdős, V. T. Sós, Discrete Math. 8 (1974)), here in a relative form where n counts only a set
containing all non-isolated vertices, gives v ∈ S with 5·deg ≤ 2|S|. Colour S \ {v} by
induction and give v the colour used by at most half its neighbours, adding at most deg/2
monochromatic edges. Then (|S|−1)|S| + 2|S| = |S|(|S|+1).

The file is self-contained. It repeats the vertex step and colouring bridge of contribution
`366e8690…` (PR #211) and the degree bound of `b490f881…` (PR #212), the latter generalised.

## What the proof uses

Mathlib only. No `sorry`; the axioms are exactly `propext`, `Classical.choice`, `Quot.sound`
(checked with `#print axioms` against Lean 4.33.1 and the Mathlib revision pinned by this
repository's lean-source.json, with the audit-fixes patch applied).
