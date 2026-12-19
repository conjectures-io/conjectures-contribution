import Mathlib
import FormalConjectures.ErdosProblems.«982»

/-!
# Erdős Problem 982: reduction to the number of pairs with two apexes

Target: `Erdos982.erdos_982`. If `p : Fin n → ℝ²` (`3 ≤ n`) is injective and
`EuclideanGeometry.IsConvexPolygon p`, then some vertex `i` satisfies
`{ d : ℝ | ∃ j : Fin n, j ≠ i ∧ d = dist (p i) (p j) }.ncard ≥ n / 2`.

## The obstacle

The published lower bounds on this problem (Dumitrescu's `13n/36 - O(1)`, and
`(13/36 + 1/22701) n - O(1)` by Nivasch, Pach, Pinchasi and Zerbib) all go through one
inequality: a vertex that sees few distances is the apex of many isosceles triangles, while a
convex polygon spans few isosceles triangles. Following that route in Lean needs three things that
are not in the pinned environment or in the existing contribution for this target: the exact
quadratic count of equal-distance pairs at a vertex, the double count of isosceles triangles by
apex and by base, and the geometric fact that in a convex polygon a pair of vertices has at most
two apexes. This file provides all three and assembles them into a bound on the target's own
`Set.ncard`.

## What is proved here

All counting is for points in any type with a distance; only the geometry section uses the plane.

* `four_card_le`, `vertex_bound`: a vertex with `K` distinct distances is the apex of at least
  `4 (n-1) - 6 K` ordered isosceles pairs (`C(a, 2) ≥ 2a - 3` for each class size `a`).
* `exists_vertex`: **NPPZ Lemma 2 in exact form**: some vertex has `4 n (n-1) ≤ 2 Z + 6 n K`,
  where `Z` counts isosceles triangles by apex.
* `sum_apexPairs`: isosceles triangles counted by apex equal those counted by base.
* `card_apexSet_le_two`: in a convex polygon every pair of vertices has at most two apexes, from
  `collinear_of_dist_eq` (the perpendicular bisector) and `not_collinear_of_isConvexPolygon`.
* `exists_vertex_convex`: **the reduction**: some vertex of a convex `n`-gon has
  `3 n (n-1) ≤ 2 B₂ + 6 n K`, i.e. `K ≥ (n-1)/2 - B₂/(3n)`, where `B₂` is the number of pairs
  with exactly two apexes (`#(twoApexPairs p) = 2 B₂`) and `K` is the target's own `Set.ncard`.
* `ncard_ge_of_apexPairs_le`: the target's bound holds at any vertex that is the apex of at most
  `⌊(n-1)/2⌋` isosceles triangles.
* `exists_vertex_third` (unconditional `(n-1)/3`, a check that the pieces compose) and
  `exists_vertex_of_B2_le` (conditional: `B₂ ≤ n(n-2)/4` would give `(5n-4)/12`; that hypothesis
  is **not** proved here).
* `ledger`: at every vertex `(n-1) + s₁ = 2K + L` exactly, where `s₁` counts the distances that
  occur once and `L` is the surplus `∑ (class size - 2)`; `exists_vertex_surplus` turns a bound on
  the total surplus outside a set of vertices `H` into a vertex with many distances.
* `exists_vertex_off'`: the reduction with a set `H` of "hub" vertices left out: only pairs with
  both apexes outside `H` count twice, and `dist_ne_of_mem_twoApexPairsOff` shows such a pair lies
  on no circle centred at a vertex of `H`.

A later solver can use declaration `exists_vertex_convex` to simplify obligation
`∃ (i : Fin n), { d : ℝ | ∃ j : Fin n, j ≠ i ∧ d = dist (p i) (p j) }.ncard ≥ n / 2` in target
`Erdos982.erdos_982` to an upper bound on the two-apex count `B₂`, and
`ncard_ge_of_apexPairs_le` to discharge it at any vertex with at most `⌊(n-1)/2⌋` isosceles
triangles; `exists_vertex_surplus` and `exists_vertex_off'` give the same handoff for a surplus
bound and for a bound with hub vertices excluded. The final section states the use sites
`erdos_982_reduction` and `erdos_982_of_exists_apexPairs_le` with the reward theorem's binders.

## Relation to the parent contribution

`distSet` and `ncard_eq_card_distSet` are the same objects as `distFinset` and
`ncard_eq_card_distFinset` in contribution `0401fbb1bb89`, and `two_mul_card_distSet_ge` is its
`half_le_card_distFinset`. They are restated because contributions cannot import one another, and
they are not claimed. Everything else is new relative to that contribution.

*References:*
- [erdosproblems.com/982](https://www.erdosproblems.com/982)
- G. Nivasch, J. Pach, R. Pinchasi and S. Zerbib, *The number of distinct distances from a vertex
  of a convex polygon*, J. Comput. Geom. 4 (2013),
  [arXiv:1207.1266](https://arxiv.org/abs/1207.1266).
- P. J. Lee, *Erdős Problem #982: partial results* (2026),
  [github.com/Paulee314/erdos982](https://github.com/Paulee314/erdos982).

Parts of this file were produced with Anthropic's Claude.
-/

namespace Contribution.Erdos982TwoApex

/-
## Erdős problem 982: the counting reduction

Pure counting, valid for any points with a distance function. No geometry is used here.

* `four_card_le`: a set of `m` points split into `K` distance classes carries at least
  `4m - 6K` ordered equidistant pairs (`C(a,2) ≥ 2a - 3` for each class size `a`).
* `exists_vertex`: summing over apexes, some point sees `K` distances with
  `4 n (n-1) ≤ 2 Z + 6 n K`, where `Z` is the number of isosceles triangles counted by apex.
  This is Lemma 2 of Nivasch, Pach, Pinchasi and Zerbib (2013) in exact form.
* `exists_vertex_of_two_apex`: if every pair of points has at most two apexes, then
  `3 n (n-1) ≤ 2 B₂ + 6 n K`, i.e. `K ≥ (n-1)/2 - B₂/(3n)`, where `B₂` is the number of
  pairs with exactly two apexes.

Everything is stated with ordered pairs, so `apexPairs` counts each isosceles triangle twice and
`twoApexPairs` has cardinality `2 * B₂`.
-/

section Counting

open Finset

section Fiber

variable {α β : Type*} [DecidableEq α] [DecidableEq β]

/-- Ordered pairs of distinct elements of `s` on which `f` takes the same value. -/
def eqPairs (s : Finset α) (f : α → β) : Finset (α × α) :=
  (s ×ˢ s).filter fun x => x.1 ≠ x.2 ∧ f x.1 = f x.2

/-- `m (m - 1) ≥ 4 m - 6` for natural numbers, i.e. `C(m,2) ≥ 2 m - 3`. -/
theorem four_mul_le (m : ℕ) : 4 * m ≤ m * m - m + 6 := by
  have h1 : m ≤ m * m := Nat.le_mul_self m
  have h2 : 5 * m ≤ m * m + 6 := by
    rcases Nat.lt_or_ge m 4 with h | h
    · interval_cases m <;> norm_num
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
      nlinarith [Nat.zero_le k, Nat.zero_le (k * k)]
  omega

/-- `m (m - 1) ≥ 2 m - 2` for natural numbers, i.e. `C(m,2) ≥ m - 1`. -/
theorem two_mul_le (m : ℕ) : 2 * m ≤ m * m - m + 2 := by
  have h1 : m ≤ m * m := Nat.le_mul_self m
  have h2 : 3 * m ≤ m * m + 2 := by
    rcases Nat.lt_or_ge m 3 with h | h
    · interval_cases m <;> norm_num
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
      nlinarith [Nat.zero_le k, Nat.zero_le (k * k)]
  omega

/-- Fibre count: if `c m ≤ m (m - 1) + d` for every class size `m`, then
`c #s ≤ #(eqPairs s f) + d #(s.image f)`. -/
theorem card_le_of_fiber (c d : ℕ) (hcd : ∀ m : ℕ, c * m ≤ m * m - m + d)
    (s : Finset α) (f : α → β) :
    c * #s ≤ #(eqPairs s f) + d * #(s.image f) := by
  have h1 : #s = ∑ b ∈ s.image f, #(s.filter fun a => f a = b) :=
    Finset.card_eq_sum_card_fiberwise fun a ha =>
      Finset.mem_coe.2 (Finset.mem_image_of_mem f (Finset.mem_coe.1 ha))
  have h2 : #(eqPairs s f) = ∑ b ∈ s.image f, #((eqPairs s f).filter fun x => f x.1 = b) :=
    Finset.card_eq_sum_card_fiberwise fun x hx => by
      have hx' : x ∈ eqPairs s f := Finset.mem_coe.1 hx
      rw [eqPairs, Finset.mem_filter, Finset.mem_product] at hx'
      exact Finset.mem_coe.2 (Finset.mem_image_of_mem f hx'.1.1)
  have h3 : ∀ b, ((eqPairs s f).filter fun x => f x.1 = b) = (s.filter fun a => f a = b).offDiag := by
    intro b
    ext ⟨x, y⟩
    rw [eqPairs, Finset.mem_filter, Finset.mem_filter, Finset.mem_product, Finset.mem_offDiag,
      Finset.mem_filter, Finset.mem_filter]
    constructor
    · rintro ⟨⟨⟨hx, hy⟩, hne, hxy⟩, hb⟩
      exact ⟨⟨hx, hb⟩, ⟨hy, hxy.symm.trans hb⟩, hne⟩
    · rintro ⟨⟨hx, hb⟩, ⟨hy, hb'⟩, hne⟩
      exact ⟨⟨⟨hx, hy⟩, hne, hb.trans hb'.symm⟩, hb⟩
  calc c * #s = ∑ b ∈ s.image f, c * #(s.filter fun a => f a = b) := by
        rw [← Finset.mul_sum, ← h1]
    _ ≤ ∑ b ∈ s.image f, (#((eqPairs s f).filter fun x => f x.1 = b) + d) := by
        apply Finset.sum_le_sum
        intro b _
        rw [h3 b, Finset.offDiag_card]
        exact hcd _
    _ = #(eqPairs s f) + d * #(s.image f) := by
        rw [Finset.sum_add_distrib, ← h2, Finset.sum_const, smul_eq_mul, mul_comm]

/-- A set of `#s` elements with `#(s.image f)` values of `f` has at least
`4 #s - 6 #(s.image f)` ordered pairs of distinct elements with equal values. -/
theorem four_card_le (s : Finset α) (f : α → β) :
    4 * #s ≤ #(eqPairs s f) + 6 * #(s.image f) :=
  card_le_of_fiber 4 6 four_mul_le s f

/-- The same with `C(m,2) ≥ m - 1`: at least `2 #s - 2 #(s.image f)` ordered pairs. -/
theorem two_card_le (s : Finset α) (f : α → β) :
    2 * #s ≤ #(eqPairs s f) + 2 * #(s.image f) :=
  card_le_of_fiber 2 2 two_mul_le s f

end Fiber

section Points

variable {X : Type*} [Dist X] {n : ℕ}

/-- The distinct distances from `p i` to the other points. This is the same `Finset` as
`distFinset` in parent contribution `0401fbb1bb89`, restated because contributions cannot import
one another; it is not claimed. -/
noncomputable def distSet (p : Fin n → X) (i : Fin n) : Finset ℝ :=
  (univ.erase i).image fun j => dist (p i) (p j)

/-- Ordered pairs `(j, k)` of distinct indices, both different from `i`, with
`dist (p i) (p j) = dist (p i) (p k)`. Each isosceles triangle with apex `i` is counted twice. -/
noncomputable def apexPairs (p : Fin n → X) (i : Fin n) : Finset (Fin n × Fin n) :=
  eqPairs (univ.erase i) fun j => dist (p i) (p j)

/-- The apexes of the pair `{j, k}`: indices `i ≠ j, k` with `p i` equidistant from `p j`, `p k`. -/
noncomputable def apexSet (p : Fin n → X) (j k : Fin n) : Finset (Fin n) :=
  univ.filter fun i => j ≠ i ∧ k ≠ i ∧ dist (p i) (p j) = dist (p i) (p k)

/-- Ordered pairs `(j, k)`, `j ≠ k`, with exactly two apexes. Its cardinality is `2 * B₂`. -/
noncomputable def twoApexPairs (p : Fin n → X) : Finset (Fin n × Fin n) :=
  (univ : Finset (Fin n)).offDiag.filter fun x => #(apexSet p x.1 x.2) = 2

/-- `distSet` is the set used in the statement of Erdős problem 982 (the parent's
`ncard_eq_card_distFinset`, restated; not claimed). -/
theorem ncard_eq_card_distSet (p : Fin n → X) (i : Fin n) :
    {d : ℝ | ∃ j : Fin n, j ≠ i ∧ d = dist (p i) (p j)}.ncard = #(distSet p i) := by
  have h : {d : ℝ | ∃ j : Fin n, j ≠ i ∧ d = dist (p i) (p j)} = ↑(distSet p i) := by
    ext d
    constructor
    · rintro ⟨j, hj, rfl⟩
      exact Finset.mem_coe.2
        (Finset.mem_image.2 ⟨j, Finset.mem_erase.2 ⟨hj, Finset.mem_univ j⟩, rfl⟩)
    · intro hd
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hd)
      exact ⟨j, (Finset.mem_erase.1 hj).1, rfl⟩
  rw [h, Set.ncard_coe_finset]

/-- At one apex: `4 (n - 1) ≤ 2 Z_i + 6 K_i`. -/
theorem vertex_bound (p : Fin n → X) (i : Fin n) :
    4 * (n - 1) ≤ #(apexPairs p i) + 6 * #(distSet p i) := by
  have h := four_card_le (univ.erase i) fun j => dist (p i) (p j)
  have hc : #((univ : Finset (Fin n)).erase i) = n - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
  rw [hc] at h
  exact h

/-- At one apex: `2 (n - 1) ≤ 2 Z_i + 2 K_i`, i.e. `K_i ≥ n - 1 - Z_i`. -/
theorem vertex_bound_two (p : Fin n → X) (i : Fin n) :
    2 * (n - 1) ≤ #(apexPairs p i) + 2 * #(distSet p i) := by
  have h := two_card_le (univ.erase i) fun j => dist (p i) (p j)
  have hc : #((univ : Finset (Fin n)).erase i) = n - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
  rw [hc] at h
  exact h

/-- **Conjecture T implies Erdős 982 (pure counting).** If the point `p i` is the apex of at most
`⌊(n-1)/2⌋` isosceles triangles (`#(apexPairs p i) = 2 Z_i`), then it sees at least `⌊n/2⌋`
distinct distances. The conclusion is written exactly as in the statement of problem 982. -/
theorem ncard_ge_of_apexPairs_le (p : Fin n → X) (i : Fin n)
    (hT : #(apexPairs p i) ≤ 2 * ((n - 1) / 2)) :
    {d : ℝ | ∃ j : Fin n, j ≠ i ∧ d = dist (p i) (p j)}.ncard ≥ n / 2 := by
  rw [ncard_eq_card_distSet]
  have h := vertex_bound_two p i
  omega

/-- **NPPZ Lemma 2, exact form.** Some point sees `K` distances with `4 n (n-1) ≤ 2 Z + 6 n K`. -/
theorem exists_vertex (hn : 0 < n) (p : Fin n → X) :
    ∃ i, 4 * n * (n - 1) ≤ (∑ j, #(apexPairs p j)) + 6 * n * #(distSet p i) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨i, -, hi⟩ :=
    Finset.exists_max_image univ (fun j => #(distSet p j)) Finset.univ_nonempty
  refine ⟨i, ?_⟩
  have h1 : ∑ _j : Fin n, 4 * (n - 1) ≤ ∑ j, (#(apexPairs p j) + 6 * #(distSet p j)) :=
    Finset.sum_le_sum fun j _ => vertex_bound p j
  have h2 : ∑ j, #(distSet p j) ≤ n * #(distSet p i) := by
    have h := Finset.sum_le_card_nsmul univ (fun j => #(distSet p j)) #(distSet p i)
      fun j hj => hi j hj
    rwa [Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, Finset.sum_add_distrib,
    ← Finset.mul_sum] at h1
  calc 4 * n * (n - 1) = n * (4 * (n - 1)) := by ring
    _ ≤ (∑ j, #(apexPairs p j)) + 6 * ∑ j, #(distSet p j) := h1
    _ ≤ (∑ j, #(apexPairs p j)) + 6 * (n * #(distSet p i)) :=
        Nat.add_le_add_left (Nat.mul_le_mul_left 6 h2) _
    _ = (∑ j, #(apexPairs p j)) + 6 * n * #(distSet p i) := by rw [mul_assoc]

theorem mem_apexPairs_iff (p : Fin n → X) (i : Fin n) (x : Fin n × Fin n) :
    x ∈ apexPairs p i ↔ x.1 ≠ x.2 ∧ i ∈ apexSet p x.1 x.2 := by
  rw [apexPairs, eqPairs, apexSet, Finset.mem_filter, Finset.mem_product, Finset.mem_erase,
    Finset.mem_erase, Finset.mem_filter]
  simp only [Finset.mem_univ, and_true, true_and]
  tauto

/-- Double counting: isosceles triangles by apex equal isosceles triangles by base. -/
theorem sum_apexPairs (p : Fin n → X) :
    ∑ i, #(apexPairs p i) = ∑ x ∈ (univ : Finset (Fin n)).offDiag, #(apexSet p x.1 x.2) := by
  have hL : ∀ i, #(apexPairs p i) =
      ∑ x ∈ (univ : Finset (Fin n)).offDiag, if i ∈ apexSet p x.1 x.2 then 1 else 0 := by
    intro i
    rw [← Finset.card_filter]
    congr 1
    ext x
    rw [mem_apexPairs_iff, Finset.mem_filter, Finset.mem_offDiag]
    simp only [Finset.mem_univ, true_and]
  have hR : ∀ x : Fin n × Fin n, #(apexSet p x.1 x.2) =
      ∑ i, if i ∈ apexSet p x.1 x.2 then 1 else 0 := by
    intro x
    rw [← Finset.card_filter]
    congr 1
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  calc ∑ i, #(apexPairs p i)
      = ∑ i, ∑ x ∈ (univ : Finset (Fin n)).offDiag, if i ∈ apexSet p x.1 x.2 then 1 else 0 :=
        Finset.sum_congr rfl fun i _ => hL i
    _ = ∑ x ∈ (univ : Finset (Fin n)).offDiag, ∑ i, if i ∈ apexSet p x.1 x.2 then 1 else 0 :=
        Finset.sum_comm
    _ = ∑ x ∈ (univ : Finset (Fin n)).offDiag, #(apexSet p x.1 x.2) :=
        Finset.sum_congr rfl fun x _ => (hR x).symm

/-- If every pair has at most two apexes then `2 Z ≤ n (n - 1) + 2 B₂`. -/
theorem sum_apexPairs_le (p : Fin n → X) (h : ∀ j k, j ≠ k → #(apexSet p j k) ≤ 2) :
    ∑ i, #(apexPairs p i) ≤ n * (n - 1) + #(twoApexPairs p) := by
  rw [sum_apexPairs]
  have hterm : ∀ x ∈ (univ : Finset (Fin n)).offDiag,
      #(apexSet p x.1 x.2) ≤ 1 + if #(apexSet p x.1 x.2) = 2 then 1 else 0 := by
    intro x hx
    have h2 := h x.1 x.2 (Finset.mem_offDiag.1 hx).2.2
    split_ifs with h3 <;> omega
  calc ∑ x ∈ (univ : Finset (Fin n)).offDiag, #(apexSet p x.1 x.2)
      ≤ ∑ x ∈ (univ : Finset (Fin n)).offDiag,
          (1 + if #(apexSet p x.1 x.2) = 2 then 1 else 0) := Finset.sum_le_sum hterm
    _ = n * (n - 1) + #(twoApexPairs p) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one, Finset.offDiag_card,
          Finset.card_univ, Fintype.card_fin, Nat.mul_sub_one, twoApexPairs, Finset.card_filter]

/-- **Counting reduction.** If every pair of points has at most two apexes, some point sees `K`
distinct distances with `3 n (n-1) ≤ 2 B₂ + 6 n K`, i.e. `K ≥ (n-1)/2 - B₂/(3n)`. -/
theorem exists_vertex_of_two_apex (hn : 0 < n) (p : Fin n → X)
    (h : ∀ j k, j ≠ k → #(apexSet p j k) ≤ 2) :
    ∃ i, 3 * n * (n - 1) ≤ #(twoApexPairs p) + 6 * n * #(distSet p i) := by
  obtain ⟨i, hi⟩ := exists_vertex hn p
  have h2 := sum_apexPairs_le p h
  refine ⟨i, ?_⟩
  have e : 4 * n * (n - 1) = 3 * n * (n - 1) + n * (n - 1) := by ring
  omega

/-- The same, with the distance count written as in the statement of Erdős problem 982. -/
theorem exists_vertex_of_two_apex' (hn : 0 < n) (p : Fin n → X)
    (h : ∀ j k, j ≠ k → #(apexSet p j k) ≤ 2) :
    ∃ i, 3 * n * (n - 1) ≤ #(twoApexPairs p) +
      6 * n * {d : ℝ | ∃ j : Fin n, j ≠ i ∧ d = dist (p i) (p j)}.ncard := by
  obtain ⟨i, hi⟩ := exists_vertex_of_two_apex hn p h
  exact ⟨i, by rw [ncard_eq_card_distSet]; exact hi⟩

end Points

end Counting

/-
## Erdős problem 982: the surplus ledger

Pure counting, as above. For a point `p i` split the other `n - 1` points into classes by
their distance to `p i`. Write `s₁` for the number of classes of size one (`oneOffSet`) and
`L = ∑ (size - 2)` over the classes of size at least three (`surplus`; natural subtraction makes the
smaller classes contribute zero). Then, exactly,

* `ledger`: `(n - 1) + s₁ = 2 K + L`, where `K = #(distSet p i)`;
* `surplus_bound`: `n - 1 ≤ 2 K + L`;
* `exists_vertex_surplus`: for any set `H` of indices that is not everything, some `i ∉ H` has
  `(n - h)(n - 1) ≤ 2 (n - h) K_i + ∑_{j ∉ H} L_j`. So a bound `o(n²)` on the total surplus outside
  `H` gives a vertex with `n/2 - o(n)` distinct distances;
* `two_mul_card_distSet_ge`: if no three other points are equidistant from `p i` then
  `n - 1 ≤ 2 K` (Erdős's original observation).
-/

section Ledger

open Finset

section Fiber

variable {α β : Type*} [DecidableEq α] [DecidableEq β]

/-- `m + [m = 1] = 2 + (m - 2)` for a positive natural number `m`. -/
theorem ledger_pointwise (m : ℕ) (hm : 1 ≤ m) : m + (if m = 1 then 1 else 0) = 2 + (m - 2) := by
  split_ifs with h <;> omega

omit [DecidableEq α] in
/-- Fibre form of the ledger: the number of elements plus the number of fibres of size one equals
twice the number of fibres plus the total of `(size - 2)` over the fibres. -/
theorem card_add_singletons (s : Finset α) (f : α → β) :
    #s + #((s.image f).filter fun b => #(s.filter fun a => f a = b) = 1)
      = 2 * #(s.image f) + ∑ b ∈ s.image f, (#(s.filter fun a => f a = b) - 2) := by
  have h1 : #s = ∑ b ∈ s.image f, #(s.filter fun a => f a = b) :=
    Finset.card_eq_sum_card_fiberwise fun a ha =>
      Finset.mem_coe.2 (Finset.mem_image_of_mem f (Finset.mem_coe.1 ha))
  have h3 : ∀ b ∈ s.image f,
      #(s.filter fun a => f a = b) + (if #(s.filter fun a => f a = b) = 1 then 1 else 0)
        = 2 + (#(s.filter fun a => f a = b) - 2) := by
    intro b hb
    obtain ⟨a, ha, hab⟩ := Finset.mem_image.1 hb
    exact ledger_pointwise _ (Finset.card_pos.2 ⟨a, Finset.mem_filter.2 ⟨ha, hab⟩⟩)
  calc #s + #((s.image f).filter fun b => #(s.filter fun a => f a = b) = 1)
      = ∑ b ∈ s.image f, #(s.filter fun a => f a = b)
          + ∑ b ∈ s.image f, (if #(s.filter fun a => f a = b) = 1 then 1 else 0) := by
        rw [← h1, Finset.card_filter]
    _ = ∑ b ∈ s.image f, (2 + (#(s.filter fun a => f a = b) - 2)) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl h3
    _ = 2 * #(s.image f) + ∑ b ∈ s.image f, (#(s.filter fun a => f a = b) - 2) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_comm]

end Fiber

section Points

variable {X : Type*} [Dist X] {n : ℕ}

/-- The distances from `p i` that occur exactly once. -/
noncomputable def oneOffSet (p : Fin n → X) (i : Fin n) : Finset ℝ :=
  (distSet p i).filter fun r => #((univ.erase i).filter fun j => dist (p i) (p j) = r) = 1

/-- The surplus at `p i`: over the distances `r` from `p i`, the number of points at distance `r`
minus two (zero when at most two points are at distance `r`). -/
noncomputable def surplus (p : Fin n → X) (i : Fin n) : ℕ :=
  ∑ r ∈ distSet p i, (#((univ.erase i).filter fun j => dist (p i) (p j) = r) - 2)

/-- **The ledger.** `(n - 1) + s₁ = 2 K + L` at every point. -/
theorem ledger (p : Fin n → X) (i : Fin n) :
    (n - 1) + #(oneOffSet p i) = 2 * #(distSet p i) + surplus p i := by
  have h := card_add_singletons (univ.erase i) fun j => dist (p i) (p j)
  have hc : #((univ : Finset (Fin n)).erase i) = n - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
  rw [hc] at h
  exact h

/-- `n - 1 ≤ 2 K + L`: a point with surplus `L` sees at least `(n - 1 - L)/2` distances. -/
theorem surplus_bound (p : Fin n → X) (i : Fin n) :
    n - 1 ≤ 2 * #(distSet p i) + surplus p i := by
  have h := ledger p i
  omega

/-- If no three other points are equidistant from `p i`, the surplus at `p i` is zero. -/
theorem surplus_eq_zero (p : Fin n → X) (i : Fin n)
    (h : ∀ r, #((univ.erase i).filter fun j => dist (p i) (p j) = r) ≤ 2) : surplus p i = 0 := by
  unfold surplus
  apply Finset.sum_eq_zero
  intro r _
  have := h r
  omega

/-- Erdős's observation: a point with no three other points equidistant from it sees at least
`(n - 1)/2` distinct distances. This is the `L = 0` case of the ledger; the parent contribution
proves the same bound as `half_le_card_distFinset`. -/
theorem two_mul_card_distSet_ge (p : Fin n → X) (i : Fin n)
    (h : ∀ r, #((univ.erase i).filter fun j => dist (p i) (p j) = r) ≤ 2) :
    n - 1 ≤ 2 * #(distSet p i) := by
  have h1 := surplus_bound p i
  rw [surplus_eq_zero p i h] at h1
  exact h1

/-- **Surplus reduction with a set `H` left out.** If `H` is not everything, some point outside `H`
sees `K` distinct distances with `(n - h)(n - 1) ≤ 2 (n - h) K + ∑_{j ∉ H} L_j`, `h = #H`. -/
theorem exists_vertex_surplus (p : Fin n → X) (H : Finset (Fin n)) (hH : (Hᶜ).Nonempty) :
    ∃ i, i ∉ H ∧ (n - #H) * (n - 1) ≤
      2 * (n - #H) * #(distSet p i) + ∑ j ∈ Hᶜ, surplus p j := by
  obtain ⟨i, hiH, hi⟩ := Finset.exists_max_image Hᶜ (fun j => #(distSet p j)) hH
  refine ⟨i, Finset.mem_compl.1 hiH, ?_⟩
  have hc : #(Hᶜ) = n - #H := by rw [Finset.card_compl, Fintype.card_fin]
  have h1 : ∑ _j ∈ Hᶜ, (n - 1) ≤ ∑ j ∈ Hᶜ, (2 * #(distSet p j) + surplus p j) :=
    Finset.sum_le_sum fun j _ => surplus_bound p j
  have h2 : ∑ j ∈ Hᶜ, #(distSet p j) ≤ (n - #H) * #(distSet p i) := by
    have h := Finset.sum_le_card_nsmul Hᶜ (fun j => #(distSet p j)) #(distSet p i)
      fun j hj => hi j hj
    rwa [hc, smul_eq_mul] at h
  rw [Finset.sum_const, hc, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum] at h1
  calc (n - #H) * (n - 1) ≤ 2 * ∑ j ∈ Hᶜ, #(distSet p j) + ∑ j ∈ Hᶜ, surplus p j := h1
    _ ≤ 2 * ((n - #H) * #(distSet p i)) + ∑ j ∈ Hᶜ, surplus p j :=
        Nat.add_le_add_right (Nat.mul_le_mul_left 2 h2) _
    _ = 2 * (n - #H) * #(distSet p i) + ∑ j ∈ Hᶜ, surplus p j := by ring

end Points

end Ledger

/-
## Erdős problem 982: the counting reduction with a set of vertices left out ("hub exclusion")

Pure counting, as above. Sum the per-vertex bound `4 (n-1) ≤ 2 Z_i + 6 K_i` over the
vertices outside a set `H` only. A pair then contributes the number of its apexes outside `H`, so
only pairs with two apexes, both outside `H`, count twice:

* `exists_vertex_off`: if every pair has at most two apexes, some vertex outside `H` sees `K`
  distances with `4 (n-h)(n-1) ≤ n (n-1) + 2 B₂' + 6 (n-h) K`, where `h = #H` and `B₂'` is the
  number of pairs with exactly two apexes, neither in `H`
  (`twoApexPairsOff` has cardinality `2 B₂'`). That is `(n-h)(2(n-1) - 3K) ≤ C(n,2) + B₂'`.
* `dist_ne_of_mem_twoApexPairsOff`: a pair counted in `B₂'` is not equidistant from any point of
  `H`. In particular it does not lie on a circle centred at a point of `H`.
-/

section HubExclusion

open Finset

section Hub

variable {X : Type*} [Dist X] {n : ℕ}

/-- Ordered pairs `(j, k)`, `j ≠ k`, with exactly two apexes, neither of them in `H`. -/
noncomputable def twoApexPairsOff (p : Fin n → X) (H : Finset (Fin n)) : Finset (Fin n × Fin n) :=
  (univ : Finset (Fin n)).offDiag.filter fun x =>
    #(apexSet p x.1 x.2) = 2 ∧ Disjoint (apexSet p x.1 x.2) H

theorem twoApexPairsOff_subset (p : Fin n → X) (H : Finset (Fin n)) :
    twoApexPairsOff p H ⊆ twoApexPairs p := by
  intro x hx
  rw [twoApexPairsOff, Finset.mem_filter] at hx
  rw [twoApexPairs, Finset.mem_filter]
  exact ⟨hx.1, hx.2.1⟩

theorem twoApexPairsOff_empty (p : Fin n → X) : twoApexPairsOff p ∅ = twoApexPairs p := by
  ext x
  rw [twoApexPairsOff, twoApexPairs, Finset.mem_filter, Finset.mem_filter]
  simp

/-- A point equidistant from `p x` and `p y` (and different from both) is an apex of the pair. -/
theorem mem_apexSet_of_dist_eq (p : Fin n → X) {o x y : Fin n} (hx : x ≠ o) (hy : y ≠ o)
    (hd : dist (p o) (p x) = dist (p o) (p y)) : o ∈ apexSet p x y := by
  rw [apexSet, Finset.mem_filter]
  exact ⟨Finset.mem_univ _, hx, hy, hd⟩

/-- A pair counted in `twoApexPairsOff p H` is not equidistant from any point of `H`: it does not
lie on a circle centred at a point of `H`. -/
theorem dist_ne_of_mem_twoApexPairsOff (p : Fin n → X) (H : Finset (Fin n)) {x : Fin n × Fin n}
    (hx : x ∈ twoApexPairsOff p H) {o : Fin n} (ho : o ∈ H) (h1 : x.1 ≠ o) (h2 : x.2 ≠ o) :
    dist (p o) (p x.1) ≠ dist (p o) (p x.2) := by
  intro hd
  rw [twoApexPairsOff, Finset.mem_filter] at hx
  exact Finset.disjoint_left.1 hx.2.2 (mem_apexSet_of_dist_eq p h1 h2 hd) ho

/-- Double counting over the apexes outside `H`. -/
theorem sum_apexPairs_off (p : Fin n → X) (H : Finset (Fin n)) :
    ∑ i ∈ Hᶜ, #(apexPairs p i) =
      ∑ x ∈ (univ : Finset (Fin n)).offDiag, #(apexSet p x.1 x.2 \ H) := by
  have hL : ∀ i, #(apexPairs p i) =
      ∑ x ∈ (univ : Finset (Fin n)).offDiag, if i ∈ apexSet p x.1 x.2 then 1 else 0 := by
    intro i
    rw [← Finset.card_filter]
    congr 1
    ext x
    rw [mem_apexPairs_iff, Finset.mem_filter, Finset.mem_offDiag]
    simp only [Finset.mem_univ, true_and]
  have hR : ∀ x : Fin n × Fin n, #(apexSet p x.1 x.2 \ H) =
      ∑ i ∈ Hᶜ, if i ∈ apexSet p x.1 x.2 then 1 else 0 := by
    intro x
    rw [← Finset.card_filter]
    congr 1
    ext i
    simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_compl]
    tauto
  calc ∑ i ∈ Hᶜ, #(apexPairs p i)
      = ∑ i ∈ Hᶜ, ∑ x ∈ (univ : Finset (Fin n)).offDiag,
          if i ∈ apexSet p x.1 x.2 then 1 else 0 :=
        Finset.sum_congr rfl fun i _ => hL i
    _ = ∑ x ∈ (univ : Finset (Fin n)).offDiag, ∑ i ∈ Hᶜ,
          if i ∈ apexSet p x.1 x.2 then 1 else 0 :=
        Finset.sum_comm
    _ = ∑ x ∈ (univ : Finset (Fin n)).offDiag, #(apexSet p x.1 x.2 \ H) :=
        Finset.sum_congr rfl fun x _ => (hR x).symm

/-- A pair with at most two apexes has at most one apex outside `H`, unless it has exactly two
apexes and neither is in `H`. -/
theorem card_apexSet_sdiff_le (p : Fin n → X) (H : Finset (Fin n)) (x : Fin n × Fin n)
    (h2 : #(apexSet p x.1 x.2) ≤ 2) :
    #(apexSet p x.1 x.2 \ H) ≤
      1 + if #(apexSet p x.1 x.2) = 2 ∧ Disjoint (apexSet p x.1 x.2) H then 1 else 0 := by
  have hle : #(apexSet p x.1 x.2 \ H) ≤ #(apexSet p x.1 x.2) :=
    Finset.card_le_card Finset.sdiff_subset
  split_ifs with h3
  · omega
  · by_contra hc
    apply h3
    have hs : apexSet p x.1 x.2 \ H = apexSet p x.1 x.2 :=
      Finset.eq_of_subset_of_card_le Finset.sdiff_subset (by omega)
    exact ⟨by omega, Finset.sdiff_eq_self_iff_disjoint.1 hs⟩

/-- If every pair has at most two apexes then the isosceles triangles with apex outside `H`
number at most `n (n - 1) + 2 B₂'` (ordered count). -/
theorem sum_apexPairs_off_le (p : Fin n → X) (H : Finset (Fin n))
    (h : ∀ j k, j ≠ k → #(apexSet p j k) ≤ 2) :
    ∑ i ∈ Hᶜ, #(apexPairs p i) ≤ n * (n - 1) + #(twoApexPairsOff p H) := by
  rw [sum_apexPairs_off]
  calc ∑ x ∈ (univ : Finset (Fin n)).offDiag, #(apexSet p x.1 x.2 \ H)
      ≤ ∑ x ∈ (univ : Finset (Fin n)).offDiag,
          (1 + if #(apexSet p x.1 x.2) = 2 ∧ Disjoint (apexSet p x.1 x.2) H then 1 else 0) :=
        Finset.sum_le_sum fun x hx =>
          card_apexSet_sdiff_le p H x (h x.1 x.2 (Finset.mem_offDiag.1 hx).2.2)
    _ = n * (n - 1) + #(twoApexPairsOff p H) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one, Finset.offDiag_card,
          Finset.card_univ, Fintype.card_fin, Nat.mul_sub_one, twoApexPairsOff, Finset.card_filter]

/-- **Counting reduction with a set `H` left out.** If every pair of points has at most two
apexes and `H` is not everything, some point outside `H` sees `K` distinct distances with
`4 (n-h)(n-1) ≤ n (n-1) + 2 B₂' + 6 (n-h) K`, where `h = #H` and `B₂'` counts the pairs with
exactly two apexes, neither in `H`. Equivalently `(n-h)(2(n-1) - 3K) ≤ C(n,2) + B₂'`. -/
theorem exists_vertex_off (p : Fin n → X) (H : Finset (Fin n)) (hH : (Hᶜ).Nonempty)
    (h : ∀ j k, j ≠ k → #(apexSet p j k) ≤ 2) :
    ∃ i, i ∉ H ∧ 4 * (n - #H) * (n - 1) ≤
      n * (n - 1) + #(twoApexPairsOff p H) + 6 * (n - #H) * #(distSet p i) := by
  obtain ⟨i, hiH, hi⟩ := Finset.exists_max_image Hᶜ (fun j => #(distSet p j)) hH
  refine ⟨i, Finset.mem_compl.1 hiH, ?_⟩
  have hc : #(Hᶜ) = n - #H := by rw [Finset.card_compl, Fintype.card_fin]
  have h1 : ∑ _j ∈ Hᶜ, 4 * (n - 1) ≤ ∑ j ∈ Hᶜ, (#(apexPairs p j) + 6 * #(distSet p j)) :=
    Finset.sum_le_sum fun j _ => vertex_bound p j
  have h2 : ∑ j ∈ Hᶜ, #(distSet p j) ≤ (n - #H) * #(distSet p i) := by
    have h := Finset.sum_le_card_nsmul Hᶜ (fun j => #(distSet p j)) #(distSet p i)
      fun j hj => hi j hj
    rwa [hc, smul_eq_mul] at h
  rw [Finset.sum_const, hc, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum] at h1
  have h3 := sum_apexPairs_off_le p H h
  calc 4 * (n - #H) * (n - 1) = (n - #H) * (4 * (n - 1)) := by ring
    _ ≤ (∑ j ∈ Hᶜ, #(apexPairs p j)) + 6 * ∑ j ∈ Hᶜ, #(distSet p j) := h1
    _ ≤ (n * (n - 1) + #(twoApexPairsOff p H)) + 6 * ((n - #H) * #(distSet p i)) :=
        Nat.add_le_add h3 (Nat.mul_le_mul_left 6 h2)
    _ = n * (n - 1) + #(twoApexPairsOff p H) + 6 * (n - #H) * #(distSet p i) := by ring

/-- The same, with the distance count written as in the statement of Erdős problem 982. -/
theorem exists_vertex_off' (p : Fin n → X) (H : Finset (Fin n)) (hH : (Hᶜ).Nonempty)
    (h : ∀ j k, j ≠ k → #(apexSet p j k) ≤ 2) :
    ∃ i, i ∉ H ∧ 4 * (n - #H) * (n - 1) ≤ n * (n - 1) + #(twoApexPairsOff p H) +
      6 * (n - #H) * {d : ℝ | ∃ j : Fin n, j ≠ i ∧ d = dist (p i) (p j)}.ncard := by
  obtain ⟨i, hiH, hi⟩ := exists_vertex_off p H hH h
  exact ⟨i, hiH, by rw [ncard_eq_card_distSet]; exact hi⟩

end Hub

end HubExclusion

/-
## The geometric input: at most two apexes per pair

The convexity notions are formal-conjectures' own `EuclideanGeometry.IsCcwConvexPolygon` and
`EuclideanGeometry.IsConvexPolygon`, imported, so everything applies to `Erdos982.erdos_982`
directly.

* `collinear_of_dist_eq`: in the plane, three points equidistant from `x ≠ y` are collinear (they
  lie on the perpendicular bisector of `xy`).
* `not_collinear_of_isConvexPolygon`: three distinct vertices of a convex polygon are never
  collinear (a collinear triple has oriented-angle sign `0`, not `1`).
* `card_apexSet_le_two`: hence every pair of vertices has at most two apexes.
* `exists_vertex_convex`: **in every convex `n`-gon some vertex sees `K` distinct distances with
  `3 n (n-1) ≤ 2 B₂ + 6 n K`**, i.e. `K ≥ (n-1)/2 - B₂/(3n)`.
-/

section Geometry

open Finset EuclideanGeometry

variable {V P : Type*} {n : ℕ}

variable [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P] [NormedAddTorsor V P]

section Plane

variable [Fact (Module.finrank ℝ V = 2)]

omit [MetricSpace P] [NormedAddTorsor V P] in
theorem finiteDimensional_of_fact : FiniteDimensional ℝ V :=
  FiniteDimensional.of_fact_finrank_eq_two

/-- In the plane, three points equidistant from two distinct points `x`, `y` are collinear. -/
theorem collinear_of_dist_eq {x y a b c : P} (hxy : x ≠ y)
    (ha : dist a x = dist a y) (hb : dist b x = dist b y) (hc : dist c x = dist c y) :
    Collinear ℝ ({a, b, c} : Set P) := by
  have : FiniteDimensional ℝ V := finiteDimensional_of_fact
  have hmem : ∀ z : P, dist z x = dist z y → z ∈ AffineSubspace.perpBisector x y :=
    fun z hz => AffineSubspace.mem_perpBisector_iff_dist_eq.2 hz
  have hsub : ({a, b, c} : Set P) ⊆ (AffineSubspace.perpBisector x y : Set P) := by
    intro z hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl | rfl
    · exact hmem _ ha
    · exact hmem _ hb
    · exact hmem _ hc
  have hdir : Module.finrank ℝ (AffineSubspace.perpBisector x y).direction = 1 := by
    rw [AffineSubspace.direction_perpBisector]
    have : Fact (Module.finrank ℝ V = 1 + 1) := ⟨(Fact.out : Module.finrank ℝ V = 2)⟩
    exact Submodule.finrank_orthogonal_span_singleton (vsub_ne_zero.2 hxy.symm)
  have hle : vectorSpan ℝ ({a, b, c} : Set P) ≤ (AffineSubspace.perpBisector x y).direction :=
    vectorSpan_mono ℝ hsub
  have h1 : Module.finrank ℝ (vectorSpan ℝ ({a, b, c} : Set P)) ≤ 1 := by
    rw [← hdir]
    exact Submodule.finrank_mono hle
  exact collinear_iff_finrank_le_one.2 h1

end Plane

section Polygon

variable [Module.Oriented ℝ V (Fin 2)] [Fact (Module.finrank ℝ V = 2)] {p : Fin n → P}

theorem not_collinear_of_isCcwConvexPolygon (hp : IsCcwConvexPolygon p) {i j k : Fin n}
    (hij : i < j) (hjk : j < k) : ¬ Collinear ℝ ({p i, p j, p k} : Set P) := by
  intro hc
  have h := hp hij hjk
  have h0 : (∡ (p i) (p j) (p k)).sign = 0 := by
    rw [Real.Angle.sign_eq_zero_iff]
    exact EuclideanGeometry.oangle_eq_zero_or_eq_pi_iff_collinear.2 hc
  rw [h0] at h
  exact absurd h (by decide)

theorem not_collinear_of_ne_of_isCcwConvexPolygon (hp : IsCcwConvexPolygon p) {a b c : Fin n}
    (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) : ¬ Collinear ℝ ({p a, p b, p c} : Set P) := by
  have key : ∀ {i j k : Fin n}, i < j → j < k → ∀ s : Set P, s = {p i, p j, p k} →
      ¬ Collinear ℝ s := by
    intro i j k hij hjk s hs
    rw [hs]
    exact not_collinear_of_isCcwConvexPolygon hp hij hjk
  rcases lt_or_gt_of_ne hab with h1 | h1 <;> rcases lt_or_gt_of_ne hbc with h2 | h2 <;>
    rcases lt_or_gt_of_ne hac with h3 | h3
  · exact key h1 h2 _ rfl
  · exact absurd (h1.trans h2) (lt_asymm h3)
  · exact key h3 h2 _
      (by ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto)
  · exact key h3 h1 _
      (by ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto)
  · exact key h1 h3 _
      (by ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto)
  · exact key h2 h3 _
      (by ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto)
  · exact absurd (h2.trans h1) (lt_asymm h3)
  · exact key h2 h1 _
      (by ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto)

/-- Three distinct vertices of a convex polygon are never collinear. -/
theorem not_collinear_of_isConvexPolygon (hp : IsConvexPolygon p) {a b c : Fin n}
    (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) : ¬ Collinear ℝ ({p a, p b, p c} : Set P) := by
  rcases hp with hp | hp
  · exact not_collinear_of_ne_of_isCcwConvexPolygon hp hab hbc hac
  · have h := not_collinear_of_ne_of_isCcwConvexPolygon hp (a := -a) (b := -b) (c := -c)
      (neg_injective.ne hab) (neg_injective.ne hbc) (neg_injective.ne hac)
    simpa only [neg_neg] using h

/-- In a convex polygon, every pair of vertices has at most two apexes. -/
theorem card_apexSet_le_two (hp : IsConvexPolygon p) (hinj : Function.Injective p)
    {j k : Fin n} (hjk : j ≠ k) : #(apexSet p j k) ≤ 2 := by
  by_contra hcon
  obtain ⟨a, b, c, ha, hb, hc, hab, hac, hbc⟩ := Finset.two_lt_card_iff.1 (not_le.1 hcon)
  have ha' := (Finset.mem_filter.1 ha).2.2.2
  have hb' := (Finset.mem_filter.1 hb).2.2.2
  have hc' := (Finset.mem_filter.1 hc).2.2.2
  exact not_collinear_of_isConvexPolygon hp hab hbc hac
    (collinear_of_dist_eq (hinj.ne hjk) ha' hb' hc')

/-- **Reduction for convex polygons.** Some vertex of a convex `n`-gon sees `K` distinct distances
with `3 n (n-1) ≤ 2 B₂ + 6 n K`, where `B₂ = #(twoApexPairs p) / 2` is the number of pairs of
vertices with exactly two apexes. Equivalently `K ≥ (n-1)/2 - B₂/(3n)`. -/
theorem exists_vertex_convex (hn : 0 < n) (hp : IsConvexPolygon p) (hinj : Function.Injective p) :
    ∃ i, 3 * n * (n - 1) ≤ #(twoApexPairs p) +
      6 * n * {d : ℝ | ∃ j : Fin n, j ≠ i ∧ d = dist (p i) (p j)}.ncard :=
  exists_vertex_of_two_apex' hn p fun _ _ hjk => card_apexSet_le_two hp hinj hjk

end Polygon

end Geometry

/-
## Erdős problem 982: what the reduction gives

* `exists_vertex_third` (unconditional): some vertex of a convex `n`-gon sees at least `(n-1)/3`
  distinct distances. This is the classical bound; it is here as a sanity check of the pipeline.
* `exists_vertex_of_B2_le` (conditional): if the number `B₂` of pairs with two apexes satisfies
  `B₂ ≤ n (n-2) / 4`, some vertex sees at least `(5n-4)/12` distinct distances.
  The hypothesis is the project's conjecture `B₂ ≤ n(n-2)/4`; it is NOT proved.
-/

section Corollaries

open Finset EuclideanGeometry

/-- There are at most `n (n-1)` ordered pairs with two apexes (there are only that many pairs). -/
theorem card_twoApexPairs_le {X : Type*} [Dist X] {n : ℕ} (p : Fin n → X) :
    #(twoApexPairs p) ≤ n * (n - 1) := by
  have h := Finset.card_filter_le ((univ : Finset (Fin n)).offDiag)
    fun x => #(apexSet p x.1 x.2) = 2
  rw [Finset.offDiag_card, Finset.card_univ, Fintype.card_fin, ← Nat.mul_sub_one] at h
  exact h

variable {V P : Type*} {n : ℕ}

variable [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P] [NormedAddTorsor V P]

variable [Module.Oriented ℝ V (Fin 2)] [Fact (Module.finrank ℝ V = 2)] {p : Fin n → P}

/-- **Unconditional.** Some vertex of a convex `n`-gon sees at least `(n-1)/3` distinct distances. -/
theorem exists_vertex_third (hn : 0 < n) (hp : IsConvexPolygon p) (hinj : Function.Injective p) :
    ∃ i, n - 1 ≤ 3 * {d : ℝ | ∃ j : Fin n, j ≠ i ∧ d = dist (p i) (p j)}.ncard := by
  obtain ⟨i, hi⟩ := exists_vertex_convex hn hp hinj
  refine ⟨i, ?_⟩
  generalize {d : ℝ | ∃ j : Fin n, j ≠ i ∧ d = dist (p i) (p j)}.ncard = K at hi ⊢
  have hB := card_twoApexPairs_le p
  have e1 : 3 * n * (n - 1) = n * (n - 1) + n * (2 * (n - 1)) := by ring
  have e2 : n * (6 * K) = 6 * n * K := by ring
  have h1 : n * (2 * (n - 1)) ≤ n * (6 * K) := by omega
  have h2 := Nat.le_of_mul_le_mul_left h1 hn
  omega

/-- **Conditional on the conjecture `B₂ ≤ n (n-2) / 4`.** Then some vertex of a convex `n`-gon
sees at least `(5n-4)/12` distinct distances. (`#(twoApexPairs p) = 2 B₂`.) -/
theorem exists_vertex_of_B2_le (hn : 2 ≤ n) (hp : IsConvexPolygon p) (hinj : Function.Injective p)
    (hB : 2 * #(twoApexPairs p) ≤ n * (n - 2)) :
    ∃ i, 5 * n ≤ 12 * {d : ℝ | ∃ j : Fin n, j ≠ i ∧ d = dist (p i) (p j)}.ncard + 4 := by
  obtain ⟨i, hi⟩ := exists_vertex_convex (by omega) hp hinj
  refine ⟨i, ?_⟩
  generalize {d : ℝ | ∃ j : Fin n, j ≠ i ∧ d = dist (p i) (p j)}.ncard = K at hi ⊢
  have e1 : n * (6 * (n - 1)) = 2 * (3 * n * (n - 1)) := by ring
  have e2 : n * ((n - 2) + 12 * K) = n * (n - 2) + 2 * (6 * n * K) := by ring
  have h1 : n * (6 * (n - 1)) ≤ n * ((n - 2) + 12 * K) := by omega
  have h2 := Nat.le_of_mul_le_mul_left h1 (by omega : 0 < n)
  omega

end Corollaries

/-
## Use sites, with the binders of `Erdos982.erdos_982`
-/

section UseSites

open Finset EuclideanGeometry

/-- **Use site 1: the reduction for the reward theorem's polygon.** For `p : Fin n → ℝ²` with
the hypotheses of `Erdos982.erdos_982`, some vertex sees `K` distinct distances with
`3 n (n - 1) ≤ 2 B₂ + 6 n K`, the distance count written exactly as in the target. -/
theorem erdos_982_reduction (n : ℕ) (hn : 3 ≤ n) (p : Fin n → EuclideanSpace ℝ (Fin 2))
    (hp : Function.Injective p) (hp' : IsConvexPolygon p) :
    ∃ i : Fin n, 3 * n * (n - 1) ≤ #(twoApexPairs p) +
      6 * n * {d : ℝ | ∃ j : Fin n, j ≠ i ∧ d = dist (p i) (p j)}.ncard :=
  exists_vertex_convex (by omega) hp' hp

/-- **Use site 2: closing the target at a vertex with few isosceles triangles.** If some vertex
of `p : Fin n → ℝ²` is the apex of at most `⌊(n - 1)/2⌋` isosceles triangles, the conclusion of
`Erdos982.erdos_982` holds. No convexity is needed. -/
theorem erdos_982_of_exists_apexPairs_le (n : ℕ) (p : Fin n → EuclideanSpace ℝ (Fin 2))
    (h : ∃ i, #(apexPairs p i) ≤ 2 * ((n - 1) / 2)) :
    ∃ i : Fin n, {d : ℝ | ∃ j : Fin n, j ≠ i ∧ d = dist (p i) (p j)}.ncard ≥ n / 2 := by
  obtain ⟨i, hi⟩ := h
  exact ⟨i, ncard_ge_of_apexPairs_le p i hi⟩

end UseSites

end Contribution.Erdos982TwoApex
