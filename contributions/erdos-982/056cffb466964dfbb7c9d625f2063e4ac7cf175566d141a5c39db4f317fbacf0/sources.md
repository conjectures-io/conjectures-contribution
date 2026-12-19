# Sources and provenance: partial contribution to `erdos-982`

## Target

`Erdos982.erdos_982`, from
[`FormalConjectures/ErdosProblems/982.lean`](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/982.lean):
if `p : Fin n → ℝ²` with `3 ≤ n` is injective and `EuclideanGeometry.IsConvexPolygon p`, then some
vertex `i` satisfies `{ d : ℝ | ∃ j : Fin n, j ≠ i ∧ d = dist (p i) (p j) }.ncard ≥ n / 2`.
This is Erdős' 1946 conjecture; it is open.

## The obstacle this contribution attacks

The regular `n`-gon is the extremal example (each vertex sees exactly `⌊n/2⌋` distances). Polygons
near it are where distances nearly coincide, so any proof must control that zone. The parent
contribution `0401fbb1bb89` reduces the target, at a vertex, to "no three other vertices are
equidistant from it" (`erdos_982_of_forall_card_equidistFinset_le_two`), but supplies no geometric
class of polygons where that condition holds.

## The delta (what the file adds)

Namespace `Contribution.Erdos982StabilityZone`, 14 declarations, all proved.

* `key_sq`, `stability_coord`, `dist_lt_of_same_side`: two points equidistant from `a`, on the same
  side of the line `0a`, in the annulus `1 - ε ≤ ‖·‖ ≤ 1 + ε`, satisfy
  `(1 - ε) |x - y|² ≤ 8 ε (1 + ε)`.
* `no_three_equidistant`: in the annulus, three points pairwise at least `s` apart, with
  `8 ε (1 + ε) < s² (1 - ε)`, are never at one common distance from a fourth.
* `stability_zone` (in `ℂ`) and `ncard_ge_of_annulus` (in the target's plane
  `EuclideanSpace ℝ (Fin 2)`, transferred along the isometry `Complex.orthonormalBasisOneI.repr`):
  under those conditions **every** point sees at least `⌊n/2⌋` distinct distances, in the
  target's own `Set.ncard` form. No convexity and no injectivity hypothesis is used.
* `erdos_982_of_annulus`: the target's conclusion, with the reward theorem's binders, for every
  polygon in such an annulus.
* `annulus_params_satisfiable`: the parameter condition is satisfiable (`ε = 0`, `s = 1`).

The author's write-up states that tuned two-ring polygons show the constant `8` cannot be
improved; that sharpness claim is **not** formalised here. The annulus is centred at the origin
with radius `1`; normalising an arbitrary polygon by a similarity is not formalised here.

## Relation to prior contributions (parent `0401fbb1bb89`)

`distSet`, `ncard_eq_card_distSet` and `two_mul_card_distSet_ge` restate the parent's
`distFinset`, `ncard_eq_card_distFinset` and `half_le_card_distFinset` (via the same Mathlib lemma
`Finset.card_le_mul_card_image`), because contributions cannot import one another; they are **not
claimed**. The parent is listed in `parents`. The stability zone itself and its transfer to the
target's plane are new.

## Novelty relative to the pinned environment

The pinned formal-conjectures base (`7d1a8c9`) and the parent contain no result of this kind; no
declaration in formal-conjectures shares a name with this file's declarations. We are not aware of
this statement in Mathlib.

## Verification

Compiled on 19 December 2026 against the workspace that this repository's CI uses: formal-conjectures at base `7d1a8c9` with the pinned audit patch (sha256 `82b0f491…`, from conjectures-tasks `2a58149`), Lean 4.33.1, Mathlib `0df444a` (`v4.33.1`). After `lake build FormalConjectures.ErdosProblems.«982»`, the file was checked with `lake env lean`. Result: **zero errors and zero warnings**. `#print axioms` on `two_mul_card_distSet_ge`, `stability_zone`, `ncard_ge_of_annulus` and `erdos_982_of_annulus` reports `[propext, Classical.choice, Quot.sound]` for each; the `#print` lines were appended to a temporary copy only.

The section in `ℂ` is the author's published file, which compiled with no `sorry` and standard
axioms only under Lean 4.33.1 / Mathlib `v4.33.1`; the only change to it is that its two
`push_neg` calls became `push Not`, the replacement named in this Mathlib's deprecation notice. New in this submission: the restated
counting lemma `two_mul_card_distSet_ge` (proved through `Finset.card_le_mul_card_image` instead
of the author's ledger), the transfer `ncard_ge_of_annulus`, the use site and the parameter check.

## Prior publication and authorship

Author: Paul J. Lee ([ORCID 0009-0009-4808-6177](https://orcid.org/0009-0009-4808-6177)). The
stability zone first appeared in [Paulee314/erdos982](https://github.com/Paulee314/erdos982)
(`partial-results-2026-12/lean/Erdos982/Stability.lean`, 3 December 2026) and as the standalone
project [Paulee314/erdos982-lean](https://github.com/Paulee314/erdos982-lean), registered as
[PALOMAR-2026-12-03-000056](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-03-000056&version=1).
The author has the right to submit it.

## AI assistance disclosure

As the project's status report states, the author directed the work and made the decisions;
Anthropic's Claude models wrote the Lean formalisation, and other models (Anthropic, Google, xAI)
reviewed statements and code. For this submission Claude (Anthropic) wrote the transfer to
`EuclideanSpace ℝ (Fin 2)`, the restated counting lemma, the use site and the parameter check,
assembled the self-contained file and drafted this note. The author is responsible for the content.

## References

* Erdős Problem 982: <https://www.erdosproblems.com/982>
* Formal statement: <https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/982.lean>
* Parent contribution: <https://github.com/conjectures-io/conjectures-contribution/tree/main/contributions/erdos-982/0401fbb1bb896a856475a701e8bfdbe492e0ae430532d29bc00788bff509ee5f>
* Author's project and status report: <https://github.com/Paulee314/erdos982>
