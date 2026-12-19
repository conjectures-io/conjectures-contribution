# Sources and provenance: partial contribution to `erdos-982`

## Target

`Erdos982.erdos_982`, from
[`FormalConjectures/ErdosProblems/982.lean`](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/982.lean):
if `p : Fin n → ℝ²` with `3 ≤ n` is injective and `EuclideanGeometry.IsConvexPolygon p`, then some
vertex `i` satisfies `{ d : ℝ | ∃ j : Fin n, j ≠ i ∧ d = dist (p i) (p j) }.ncard ≥ n / 2`.
This is Erdős' 1946 conjecture; it is open.

## The obstacle this contribution attacks

The published lower bounds (Dumitrescu's `13n/36 - O(1)`; `(13/36 + 1/22701) n - O(1)` by
Nivasch, Pach, Pinchasi and Zerbib) all run through isosceles-triangle counting: a vertex seeing
few distances is the apex of many isosceles triangles, and a convex polygon spans few. Using that
route against the formal target needs three ingredients that are not in the pinned environment or
in the existing contribution `0401fbb1bb89`: the exact quadratic count of equal-distance pairs at a
vertex, the apex/base double count of isosceles triangles, and the fact that in a convex polygon a
pair of vertices has at most two apexes.

## The delta (what the file adds)

Namespace `Contribution.Erdos982TwoApex`, 51 declarations, all proved.

* **NPPZ Lemma 2 in exact form** (`exists_vertex`): some vertex has `4 n (n-1) ≤ 2 Z + 6 n K`,
  from the per-class inequality `C(a, 2) ≥ 2a - 3` (`four_card_le`, `vertex_bound`).
* **Apex/base double counting** (`sum_apexPairs`).
* **At most two apexes per pair in a convex polygon** (`card_apexSet_le_two`), from
  `collinear_of_dist_eq` (three points equidistant from `x ≠ y` lie on the perpendicular
  bisector) and `not_collinear_of_isConvexPolygon` (three distinct vertices are never collinear).
* **The reduction** (`exists_vertex_convex`): some vertex has `3 n (n-1) ≤ 2 B₂ + 6 n K`, i.e.
  `K ≥ (n-1)/2 - B₂/(3n)`, where `B₂` counts pairs with exactly two apexes and `K` is the target's
  own `Set.ncard`.
* **Isosceles-count criterion** (`ncard_ge_of_apexPairs_le`): the target's bound holds at any vertex
  that is the apex of at most `⌊(n-1)/2⌋` isosceles triangles.
* **Surplus ledger** (`ledger`, `exists_vertex_surplus`): `(n-1) + s₁ = 2K + L` exactly at every
  vertex, and a surplus bound outside a vertex set `H` gives a vertex with many distances.
* **Hub exclusion** (`exists_vertex_off'`, `dist_ne_of_mem_twoApexPairsOff`): the reduction with a
  vertex set `H` left out, where only pairs with both apexes outside `H` count twice.
* Corollaries: unconditional `(n-1)/3` (`exists_vertex_third`, a composition check) and a
  conditional `(5n-4)/12` under `B₂ ≤ n(n-2)/4` (`exists_vertex_of_B2_le`; that hypothesis is a
  conjecture and is **not** proved).
* Use sites with the reward theorem's binders: `erdos_982_reduction` and
  `erdos_982_of_exists_apexPairs_le`.

## Relation to prior contributions (parent `0401fbb1bb89`)

`distSet` / `ncard_eq_card_distSet` are the parent's `distFinset` / `ncard_eq_card_distFinset`, and
`two_mul_card_distSet_ge` is the parent's `half_le_card_distFinset`. They were developed
independently in the author's project and are restated here only because contributions cannot
import one another; they are **not claimed**. The parent is listed in `parents`. Everything else is
new relative to the parent: the parent's counting is linear (fibres of size at most `k`), while this
file adds the quadratic count, the double count, the two-apex geometry, the ledger and hub
exclusion.

## Novelty relative to the pinned environment

Checked against the pinned formal-conjectures base (`7d1a8c9`): its
`FormalConjecturesForMathlib/Geometry/2d.lean` defines `IsCcwConvexPolygon` and `IsConvexPolygon`
but contains no non-collinearity, apex or isosceles-counting lemma, and no declaration in the
repository shares a name with this file's declarations. The file uses formal-conjectures' own
convexity definitions by import (the author's original project had verbatim copies, now removed).
We are not aware of these counting statements in Mathlib.

## Verification

Compiled on 19 December 2026 against the workspace that this repository's CI uses: formal-conjectures at base `7d1a8c9` with the pinned audit patch (sha256 `82b0f491…`, from conjectures-tasks `2a58149`), Lean 4.33.1, Mathlib `0df444a` (`v4.33.1`). After `lake build FormalConjectures.ErdosProblems.«982»`, the file was checked with `lake env lean`. Result: **zero errors and zero warnings**. `#print axioms` on the headline theorems (`exists_vertex`, `card_apexSet_le_two`, `exists_vertex_convex`, `ncard_ge_of_apexPairs_le`, `exists_vertex_surplus`, `exists_vertex_off'`, `exists_vertex_of_B2_le`, `erdos_982_reduction`, `erdos_982_of_exists_apexPairs_le`) reports `[propext, Classical.choice, Quot.sound]` for each; the `#print` lines were appended to a temporary copy only.

Before porting, the same proofs compiled with no `sorry` and standard axioms only in the author's
Lean project (Lean 4.33.1, Mathlib `v4.33.1`). The port changed no proof line: it removed the local
copies of the two convexity definitions in favour of the imported ones, renamed three
non-collinearity lemmas so they no longer rely on dot notation into the `EuclideanGeometry`
namespace, removed two lemmas this file does not use, added `omit [DecidableEq α] in` before
`card_add_singletons` (an unused section variable), turned the section-level module docstrings
into ordinary comments, and added the two use sites.

## Prior publication and authorship

Author: Paul J. Lee ([ORCID 0009-0009-4808-6177](https://orcid.org/0009-0009-4808-6177)). These
results first appeared in the author's public repository
[Paulee314/erdos982](https://github.com/Paulee314/erdos982) (folder `partial-results-2026-12/lean`,
3 December 2026; code and write-up DOI
[10.5281/zenodo.24443675](https://doi.org/10.5281/zenodo.24443675)). The author has the right to
submit them.

## AI assistance disclosure

As the project's status report states, the author directed the work and made the decisions;
Anthropic's Claude models wrote the Lean formalisation, and other models (Anthropic, Google, xAI)
reviewed statements and code. For this submission Claude (Anthropic) ported the files to the
imported formal-conjectures definitions, assembled them into one self-contained file, wrote the
two use sites and drafted this note. The author is responsible for the content.

## References

* Erdős Problem 982: <https://www.erdosproblems.com/982>
* Formal statement: <https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/982.lean>
* G. Nivasch, J. Pach, R. Pinchasi and S. Zerbib, *The number of distinct distances from a vertex of
  a convex polygon*, J. Comput. Geom. 4 (2013), 1–12: <https://arxiv.org/abs/1207.1266>
* Parent contribution: <https://github.com/conjectures-io/conjectures-contribution/tree/main/contributions/erdos-982/0401fbb1bb896a856475a701e8bfdbe492e0ae430532d29bc00788bff509ee5f>
* Author's project and status report: <https://github.com/Paulee314/erdos982>
