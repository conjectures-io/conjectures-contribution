import Mathlib
import FormalConjectures.ErdosProblems.«982»

/-!
# Erdős Problem 982: polygons near a circle satisfy the bound at every vertex

Target: `Erdos982.erdos_982`. If `p : Fin n → ℝ²` (`3 ≤ n`) is injective and
`EuclideanGeometry.IsConvexPolygon p`, then some vertex `i` satisfies
`{ d : ℝ | ∃ j : Fin n, j ≠ i ∧ d = dist (p i) (p j) }.ncard ≥ n / 2`.

## The obstacle

The regular `n`-gon is the extremal example: each vertex sees exactly `⌊n/2⌋` distances. Polygons
close to it are where many distances nearly coincide, so any proof of the conjecture has to control
that zone, and a counting argument alone does not. This file settles a neighbourhood of the circle
outright.

## What is proved here

* `key_sq`, `stability_coord`: two points equidistant from `a`, on the same side of the line
  through `0` and `a`, inside the annulus `1 - ε ≤ ‖·‖ ≤ 1 + ε`, satisfy
  `(1 - ε) |x - y|² ≤ 8 ε (1 + ε)`.
* `no_three_equidistant`: in that annulus, three points pairwise at least `s` apart, with
  `8 ε (1 + ε) < s² (1 - ε)`, are never at one common distance from a fourth point.
* `stability_zone` (points of `ℂ`) and `ncard_ge_of_annulus` (points of the target's plane
  `EuclideanSpace ℝ (Fin 2)`, via the isometry `Complex.orthonormalBasisOneI.repr`): under those
  conditions **every** point sees at least `⌊n/2⌋` distinct distances, with the count written
  exactly as in the target. Neither convexity nor injectivity is used.
* `erdos_982_of_annulus`: the target's conclusion, stated with the reward theorem's binders, for
  every polygon whose vertices lie in such an annulus.
* `annulus_params_satisfiable`: the parameter condition can be met (`ε = 0`, `s = 1`); with
  `ε = 0` it reads `0 < s²`, so points on the unit circle with positive separation, such as the
  vertices of a regular polygon, satisfy every hypothesis.

The author's write-up states that tuned two-ring polygons (vertices alternating between two
concentric circles) show the constant `8` cannot be improved; that sharpness claim is not
formalised here.

A later solver can use declaration `ncard_ge_of_annulus` (or `erdos_982_of_annulus`) to discharge
obligation `∃ (i : Fin n), { d : ℝ | ∃ j : Fin n, j ≠ i ∧ d = dist (p i) (p j) }.ncard ≥ n / 2`
in target `Erdos982.erdos_982` for every polygon whose vertices lie in the annulus
`1 - ε ≤ ‖p i‖ ≤ 1 + ε` with pairwise separation `s` and `8 ε (1 + ε) < s² (1 - ε)`, so that
a proof only has to treat polygons outside that zone. The annulus is centred at the origin with
radius `1`; distance counts are invariant under similarities, but that normalisation is not
formalised here.

## Relation to the parent contribution

`distSet`, `ncard_eq_card_distSet` and `two_mul_card_distSet_ge` restate `distFinset`,
`ncard_eq_card_distFinset` and `half_le_card_distFinset` of contribution `0401fbb1bb89` (through
the same Mathlib lemma `Finset.card_le_mul_card_image`), because contributions cannot import one
another; they are not claimed. The parent's `erdos_982_of_forall_card_equidistFinset_le_two`
reduces the target to a vertex with no three equidistant others; this file supplies a geometric
class of polygons in which that condition holds at every vertex.

*References:*
- [erdosproblems.com/982](https://www.erdosproblems.com/982)
- P. J. Lee, *Erdős Problem #982: a stability zone around the circle* (2026),
  [github.com/Paulee314/erdos982-lean](https://github.com/Paulee314/erdos982-lean),
  registered as PALOMAR-2026-12-03-000056
  (<https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-03-000056&version=1>).

Parts of this file were produced with Anthropic's Claude.
-/

namespace Contribution.Erdos982StabilityZone

/-
## Distance sets (restated from the parent contribution; not claimed)
-/

section DistanceSets

open Finset

variable {X : Type*} [Dist X] {n : ℕ}

/-- The distinct distances from `p i` to the other points: the parent contribution's
`distFinset`, restated because contributions cannot import one another (not claimed). -/
noncomputable def distSet (p : Fin n → X) (i : Fin n) : Finset ℝ :=
  (univ.erase i).image fun j => dist (p i) (p j)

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

/-- If no three other points are equidistant from `p i`, then `n - 1 ≤ 2 #(distSet p i)`. This
is the parent's `half_le_card_distFinset`, restated through the same Mathlib lemma
`Finset.card_le_mul_card_image`; not claimed. -/
theorem two_mul_card_distSet_ge (p : Fin n → X) (i : Fin n)
    (h : ∀ r, #((univ.erase i).filter fun j => dist (p i) (p j) = r) ≤ 2) :
    n - 1 ≤ 2 * #(distSet p i) := by
  have h1 : #((univ : Finset (Fin n)).erase i) = n - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
  rw [← h1]
  unfold distSet
  exact Finset.card_le_mul_card_image _ 2 fun b _ => h b

end DistanceSets

/-
## The stability zone (points of `ℂ`)

Points in the annulus `1 - ε ≤ ‖p‖ ≤ 1 + ε` with pairwise distances at least `s`: if
`8 ε (1 + ε) < s² (1 - ε)`, no point has three others at one distance, so every point sees at
least `(n - 1)/2` distinct distances. Convexity is not used.
-/

section Stability

open Finset

/-- Two plane vectors of the same squared length `R`, on the same side of the first axis. -/
theorem key_sq {p₁ q₁ p₂ q₂ R : ℝ} (h₁ : p₁ ^ 2 + q₁ ^ 2 = R) (h₂ : p₂ ^ 2 + q₂ ^ 2 = R)
    (hq : 0 ≤ q₁ * q₂) :
    ((p₁ - p₂) ^ 2 + (q₁ - q₂) ^ 2) ^ 2 ≤ 4 * R * (p₁ - p₂) ^ 2 := by
  have hM : (p₁ - p₂) ^ 2 + (q₁ - q₂) ^ 2 = 2 * (R - p₁ * p₂ - q₁ * q₂) := by
    linear_combination h₁ + h₂
  have hM0 : 0 ≤ R - p₁ * p₂ - q₁ * q₂ := by
    nlinarith [sq_nonneg (p₁ - p₂), sq_nonneg (q₁ - q₂)]
  have hqq : (q₁ * q₂) ^ 2 = (R - p₁ ^ 2) * (R - p₂ ^ 2) := by
    have e1 : q₁ ^ 2 = R - p₁ ^ 2 := by linarith
    have e2 : q₂ ^ 2 = R - p₂ ^ 2 := by linarith
    rw [mul_pow, e1, e2]
  have hid : (R - p₁ * p₂ - q₁ * q₂) * (R - p₁ * p₂ + q₁ * q₂) = R * (p₁ - p₂) ^ 2 := by
    linear_combination (-1 : ℝ) * hqq
  have hMY : 0 ≤ (R - p₁ * p₂ - q₁ * q₂) * (q₁ * q₂) := mul_nonneg hM0 hq
  rw [hM]
  nlinarith [hid, hMY]

/-- Coordinate form of the stability lemma. -/
theorem stability_coord {a₁ a₂ x₁ x₂ y₁ y₂ ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1)
    (ha : (1 - ε) ^ 2 ≤ a₁ ^ 2 + a₂ ^ 2) (ha' : a₁ ^ 2 + a₂ ^ 2 ≤ (1 + ε) ^ 2)
    (hx : (1 - ε) ^ 2 ≤ x₁ ^ 2 + x₂ ^ 2) (hx' : x₁ ^ 2 + x₂ ^ 2 ≤ (1 + ε) ^ 2)
    (hy : (1 - ε) ^ 2 ≤ y₁ ^ 2 + y₂ ^ 2) (hy' : y₁ ^ 2 + y₂ ^ 2 ≤ (1 + ε) ^ 2)
    (heq : (x₁ - a₁) ^ 2 + (x₂ - a₂) ^ 2 = (y₁ - a₁) ^ 2 + (y₂ - a₂) ^ 2)
    (hside : 0 ≤ (a₁ * (x₂ - a₂) - a₂ * (x₁ - a₁)) * (a₁ * (y₂ - a₂) - a₂ * (y₁ - a₁))) :
    (1 - ε) * ((x₁ - y₁) ^ 2 + (x₂ - y₂) ^ 2) ≤ 8 * ε * (1 + ε) := by
  have h1ε : 0 < 1 - ε := by linarith
  have hNpos : 0 < a₁ ^ 2 + a₂ ^ 2 := lt_of_lt_of_le (pow_pos h1ε 2) ha
  have hW0 : 0 ≤ (x₁ - y₁) ^ 2 + (x₂ - y₂) ^ 2 := by positivity
  have hD0 : 0 ≤ (x₁ - a₁) ^ 2 + (x₂ - a₂) ^ 2 := by positivity
  have hD : (x₁ - a₁) ^ 2 + (x₂ - a₂) ^ 2 ≤ 4 * (1 + ε) ^ 2 := by
    have e : (x₁ - a₁) ^ 2 + (x₂ - a₂) ^ 2
        = 2 * (x₁ ^ 2 + x₂ ^ 2) + 2 * (a₁ ^ 2 + a₂ ^ 2) - ((x₁ + a₁) ^ 2 + (x₂ + a₂) ^ 2) := by ring
    have h0 : 0 ≤ (x₁ + a₁) ^ 2 + (x₂ + a₂) ^ 2 := by positivity
    linarith
  have hS : ((x₁ ^ 2 + x₂ ^ 2) - (y₁ ^ 2 + y₂ ^ 2)) ^ 2 ≤ (4 * ε) ^ 2 := by
    have e4 : (1 + ε) ^ 2 - (1 - ε) ^ 2 = 4 * ε := by ring
    have h1 : (x₁ ^ 2 + x₂ ^ 2) - (y₁ ^ 2 + y₂ ^ 2) ≤ 4 * ε := by linarith
    have h2 : -(4 * ε) ≤ (x₁ ^ 2 + x₂ ^ 2) - (y₁ ^ 2 + y₂ ^ 2) := by linarith
    exact sq_le_sq' h2 h1
  have hk := key_sq (p₁ := a₁ * (x₁ - a₁) + a₂ * (x₂ - a₂)) (q₁ := a₁ * (x₂ - a₂) - a₂ * (x₁ - a₁))
    (p₂ := a₁ * (y₁ - a₁) + a₂ * (y₂ - a₂)) (q₂ := a₁ * (y₂ - a₂) - a₂ * (y₁ - a₁))
    (R := (a₁ ^ 2 + a₂ ^ 2) * ((x₁ - a₁) ^ 2 + (x₂ - a₂) ^ 2)) (by ring) (by rw [heq]; ring) hside
  have e1 : (a₁ * (x₁ - a₁) + a₂ * (x₂ - a₂) - (a₁ * (y₁ - a₁) + a₂ * (y₂ - a₂))) ^ 2
      + (a₁ * (x₂ - a₂) - a₂ * (x₁ - a₁) - (a₁ * (y₂ - a₂) - a₂ * (y₁ - a₁))) ^ 2
      = (a₁ ^ 2 + a₂ ^ 2) * ((x₁ - y₁) ^ 2 + (x₂ - y₂) ^ 2) := by ring
  have e2 : 4 * (a₁ * (x₁ - a₁) + a₂ * (x₂ - a₂) - (a₁ * (y₁ - a₁) + a₂ * (y₂ - a₂))) ^ 2
      = ((x₁ ^ 2 + x₂ ^ 2) - (y₁ ^ 2 + y₂ ^ 2)) ^ 2 := by
    have e3 : 2 * (a₁ * (x₁ - a₁) + a₂ * (x₂ - a₂) - (a₁ * (y₁ - a₁) + a₂ * (y₂ - a₂)))
        = (x₁ ^ 2 + x₂ ^ 2) - (y₁ ^ 2 + y₂ ^ 2) := by
      linear_combination (-1 : ℝ) * heq
    rw [← e3]; ring
  rw [e1] at hk
  have hk2 : ((a₁ ^ 2 + a₂ ^ 2) * ((x₁ - y₁) ^ 2 + (x₂ - y₂) ^ 2)) ^ 2
      ≤ (a₁ ^ 2 + a₂ ^ 2) * (((x₁ - a₁) ^ 2 + (x₂ - a₂) ^ 2) * ((x₁ ^ 2 + x₂ ^ 2) - (y₁ ^ 2 + y₂ ^ 2)) ^ 2) := by
    calc ((a₁ ^ 2 + a₂ ^ 2) * ((x₁ - y₁) ^ 2 + (x₂ - y₂) ^ 2)) ^ 2
        ≤ 4 * ((a₁ ^ 2 + a₂ ^ 2) * ((x₁ - a₁) ^ 2 + (x₂ - a₂) ^ 2))
            * (a₁ * (x₁ - a₁) + a₂ * (x₂ - a₂) - (a₁ * (y₁ - a₁) + a₂ * (y₂ - a₂))) ^ 2 := hk
      _ = (a₁ ^ 2 + a₂ ^ 2) * (((x₁ - a₁) ^ 2 + (x₂ - a₂) ^ 2)
            * (4 * (a₁ * (x₁ - a₁) + a₂ * (x₂ - a₂) - (a₁ * (y₁ - a₁) + a₂ * (y₂ - a₂))) ^ 2)) := by ring
      _ = _ := by rw [e2]
  -- cancel one factor N
  have hk3 : (a₁ ^ 2 + a₂ ^ 2) * ((x₁ - y₁) ^ 2 + (x₂ - y₂) ^ 2) ^ 2
      ≤ ((x₁ - a₁) ^ 2 + (x₂ - a₂) ^ 2) * ((x₁ ^ 2 + x₂ ^ 2) - (y₁ ^ 2 + y₂ ^ 2)) ^ 2 := by
    have h : (a₁ ^ 2 + a₂ ^ 2) * ((a₁ ^ 2 + a₂ ^ 2) * ((x₁ - y₁) ^ 2 + (x₂ - y₂) ^ 2) ^ 2)
        ≤ (a₁ ^ 2 + a₂ ^ 2) * (((x₁ - a₁) ^ 2 + (x₂ - a₂) ^ 2) * ((x₁ ^ 2 + x₂ ^ 2) - (y₁ ^ 2 + y₂ ^ 2)) ^ 2) := by
      calc (a₁ ^ 2 + a₂ ^ 2) * ((a₁ ^ 2 + a₂ ^ 2) * ((x₁ - y₁) ^ 2 + (x₂ - y₂) ^ 2) ^ 2)
          = ((a₁ ^ 2 + a₂ ^ 2) * ((x₁ - y₁) ^ 2 + (x₂ - y₂) ^ 2)) ^ 2 := by ring
        _ ≤ _ := hk2
    exact le_of_mul_le_mul_left h hNpos
  have h3 : (1 - ε) ^ 2 * ((x₁ - y₁) ^ 2 + (x₂ - y₂) ^ 2) ^ 2
      ≤ (a₁ ^ 2 + a₂ ^ 2) * ((x₁ - y₁) ^ 2 + (x₂ - y₂) ^ 2) ^ 2 :=
    mul_le_mul_of_nonneg_right ha (sq_nonneg _)
  have h4 : ((x₁ - a₁) ^ 2 + (x₂ - a₂) ^ 2) * ((x₁ ^ 2 + x₂ ^ 2) - (y₁ ^ 2 + y₂ ^ 2)) ^ 2
      ≤ 4 * (1 + ε) ^ 2 * (4 * ε) ^ 2 :=
    calc ((x₁ - a₁) ^ 2 + (x₂ - a₂) ^ 2) * ((x₁ ^ 2 + x₂ ^ 2) - (y₁ ^ 2 + y₂ ^ 2)) ^ 2
        ≤ ((x₁ - a₁) ^ 2 + (x₂ - a₂) ^ 2) * (4 * ε) ^ 2 := mul_le_mul_of_nonneg_left hS hD0
      _ ≤ 4 * (1 + ε) ^ 2 * (4 * ε) ^ 2 := mul_le_mul_of_nonneg_right hD (sq_nonneg _)
  have h5 : ((1 - ε) * ((x₁ - y₁) ^ 2 + (x₂ - y₂) ^ 2)) ^ 2 ≤ (8 * ε * (1 + ε)) ^ 2 := by
    calc ((1 - ε) * ((x₁ - y₁) ^ 2 + (x₂ - y₂) ^ 2)) ^ 2
        = (1 - ε) ^ 2 * ((x₁ - y₁) ^ 2 + (x₂ - y₂) ^ 2) ^ 2 := by ring
      _ ≤ (a₁ ^ 2 + a₂ ^ 2) * ((x₁ - y₁) ^ 2 + (x₂ - y₂) ^ 2) ^ 2 := h3
      _ ≤ ((x₁ - a₁) ^ 2 + (x₂ - a₂) ^ 2) * ((x₁ ^ 2 + x₂ ^ 2) - (y₁ ^ 2 + y₂ ^ 2)) ^ 2 := hk3
      _ ≤ 4 * (1 + ε) ^ 2 * (4 * ε) ^ 2 := h4
      _ = (8 * ε * (1 + ε)) ^ 2 := by ring
  have h6 : 0 ≤ 8 * ε * (1 + ε) := by positivity
  exact (abs_le_of_sq_le_sq' h5 h6).2

/-- Of three real numbers, two have a non-negative product. -/
theorem exists_mul_nonneg (u v w : ℝ) : 0 ≤ u * v ∨ 0 ≤ u * w ∨ 0 ≤ v * w := by
  rcases le_total 0 u with hu | hu <;> rcases le_total 0 v with hv | hv <;>
    rcases le_total 0 w with hw | hw
  · exact Or.inl (mul_nonneg hu hv)
  · exact Or.inl (mul_nonneg hu hv)
  · exact Or.inr (Or.inl (mul_nonneg hu hw))
  · exact Or.inr (Or.inr (by nlinarith [mul_nonneg (neg_nonneg.2 hv) (neg_nonneg.2 hw)]))
  · exact Or.inr (Or.inr (mul_nonneg hv hw))
  · exact Or.inr (Or.inl (by nlinarith [mul_nonneg (neg_nonneg.2 hu) (neg_nonneg.2 hw)]))
  · exact Or.inl (by nlinarith [mul_nonneg (neg_nonneg.2 hu) (neg_nonneg.2 hv)])
  · exact Or.inl (by nlinarith [mul_nonneg (neg_nonneg.2 hu) (neg_nonneg.2 hv)])

theorem sq_dist_complex (z w : ℂ) : dist z w ^ 2 = (z.re - w.re) ^ 2 + (z.im - w.im) ^ 2 := by
  rw [Complex.dist_eq, Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im]; ring

theorem sq_norm_complex (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]; ring

/-- In the annulus, two points equidistant from `a` on the same side of the line `0a` are close. -/
theorem dist_lt_of_same_side {a x y : ℂ} {ε s : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1) (hs0 : 0 ≤ s)
    (hs : 8 * ε * (1 + ε) < s ^ 2 * (1 - ε))
    (ha : 1 - ε ≤ ‖a‖ ∧ ‖a‖ ≤ 1 + ε) (hx : 1 - ε ≤ ‖x‖ ∧ ‖x‖ ≤ 1 + ε) (hy : 1 - ε ≤ ‖y‖ ∧ ‖y‖ ≤ 1 + ε)
    (heq : dist a x = dist a y)
    (hside : 0 ≤ (a.re * (x.im - a.im) - a.im * (x.re - a.re)) * (a.re * (y.im - a.im) - a.im * (y.re - a.re))) :
    dist x y < s := by
  have h1ε : 0 ≤ 1 - ε := by linarith
  have sqb : ∀ z : ℂ, 1 - ε ≤ ‖z‖ ∧ ‖z‖ ≤ 1 + ε →
      (1 - ε) ^ 2 ≤ z.re ^ 2 + z.im ^ 2 ∧ z.re ^ 2 + z.im ^ 2 ≤ (1 + ε) ^ 2 := by
    intro z hz
    rw [← sq_norm_complex]
    exact ⟨pow_le_pow_left₀ h1ε hz.1 2, pow_le_pow_left₀ (norm_nonneg z) hz.2 2⟩
  have heq' : (x.re - a.re) ^ 2 + (x.im - a.im) ^ 2 = (y.re - a.re) ^ 2 + (y.im - a.im) ^ 2 := by
    have h := congrArg (fun t => t ^ 2) heq
    simp only [sq_dist_complex] at h
    linear_combination h
  have hmain := stability_coord hε0 hε1 (sqb a ha).1 (sqb a ha).2 (sqb x hx).1 (sqb x hx).2
    (sqb y hy).1 (sqb y hy).2 heq' hside
  rw [← sq_dist_complex] at hmain
  by_contra hcon
  push Not at hcon
  have hsq : s ^ 2 ≤ dist x y ^ 2 := pow_le_pow_left₀ hs0 hcon 2
  nlinarith [mul_le_mul_of_nonneg_left hsq h1ε]

/-- **Stability zone, four points.** In the annulus `1 - ε ≤ ‖p‖ ≤ 1 + ε`, if `x`, `y`, `z` are pairwise
at least `s` apart and `8 ε (1 + ε) < s² (1 - ε)`, they are not all at the same distance from `a`. -/
theorem no_three_equidistant {a x y z : ℂ} {ε s : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1) (hs0 : 0 ≤ s)
    (hs : 8 * ε * (1 + ε) < s ^ 2 * (1 - ε))
    (ha : 1 - ε ≤ ‖a‖ ∧ ‖a‖ ≤ 1 + ε) (hx : 1 - ε ≤ ‖x‖ ∧ ‖x‖ ≤ 1 + ε) (hy : 1 - ε ≤ ‖y‖ ∧ ‖y‖ ≤ 1 + ε)
    (hz : 1 - ε ≤ ‖z‖ ∧ ‖z‖ ≤ 1 + ε)
    (hxy : s ≤ dist x y) (hxz : s ≤ dist x z) (hyz : s ≤ dist y z) :
    ¬(dist a x = dist a y ∧ dist a y = dist a z) := by
  rintro ⟨h1, h2⟩
  rcases exists_mul_nonneg (a.re * (x.im - a.im) - a.im * (x.re - a.re))
    (a.re * (y.im - a.im) - a.im * (y.re - a.re)) (a.re * (z.im - a.im) - a.im * (z.re - a.re)) with h | h | h
  · exact absurd (dist_lt_of_same_side hε0 hε1 hs0 hs ha hx hy h1 h) (not_lt.2 hxy)
  · exact absurd (dist_lt_of_same_side hε0 hε1 hs0 hs ha hx hz (h1.trans h2) h) (not_lt.2 hxz)
  · exact absurd (dist_lt_of_same_side hε0 hε1 hs0 hs ha hy hz h2 h) (not_lt.2 hyz)

/-- **Stability zone.** Points `p : Fin n → ℂ` in the annulus `1 - ε ≤ ‖p i‖ ≤ 1 + ε`, pairwise at least
`s` apart, with `8 ε (1 + ε) < s² (1 - ε)`: every point sees at least `(n - 1)/2` distinct distances. -/
theorem stability_zone {n : ℕ} (p : Fin n → ℂ) {ε s : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1) (hs0 : 0 ≤ s)
    (hs : 8 * ε * (1 + ε) < s ^ 2 * (1 - ε))
    (hann : ∀ i, 1 - ε ≤ ‖p i‖ ∧ ‖p i‖ ≤ 1 + ε)
    (hsep : ∀ i j, i ≠ j → s ≤ dist (p i) (p j)) (i : Fin n) :
    n - 1 ≤ 2 * #(distSet p i) := by
  apply two_mul_card_distSet_ge
  intro r
  by_contra hcon
  push Not at hcon
  obtain ⟨j, k, l, hj, hk, hl, hjk, hjl, hkl⟩ := Finset.two_lt_card_iff.1 hcon
  rw [Finset.mem_filter] at hj hk hl
  exact no_three_equidistant hε0 hε1 hs0 hs (hann i) (hann j) (hann k) (hann l)
    (hsep j k hjk) (hsep j l hjl) (hsep k l hkl) ⟨hj.2.trans hk.2.symm, hk.2.trans hl.2.symm⟩

end Stability

/-
## Transfer to the plane of the target, and the use site
-/

section Plane

/-- **Stability zone in the plane of the target.** `stability_zone` transferred along the isometry
`ℝ² ≃ ℂ` given by `Complex.orthonormalBasisOneI`. Points of `EuclideanSpace ℝ (Fin 2)` in the
annulus `1 - ε ≤ ‖q i‖ ≤ 1 + ε`, pairwise at least `s` apart, with `8 ε (1 + ε) < s² (1 - ε)`:
**every** point sees at least `⌊n/2⌋` distinct distances, written exactly as in
`Erdos982.erdos_982`. Convexity and injectivity are not used. -/
theorem ncard_ge_of_annulus {n : ℕ} (q : Fin n → EuclideanSpace ℝ (Fin 2)) {ε s : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε < 1) (hs0 : 0 ≤ s) (hs : 8 * ε * (1 + ε) < s ^ 2 * (1 - ε))
    (hann : ∀ i, 1 - ε ≤ ‖q i‖ ∧ ‖q i‖ ≤ 1 + ε)
    (hsep : ∀ i j, i ≠ j → s ≤ dist (q i) (q j)) (i : Fin n) :
    {d : ℝ | ∃ j : Fin n, j ≠ i ∧ d = dist (q i) (q j)}.ncard ≥ n / 2 := by
  have hd : ∀ k l, dist (Complex.orthonormalBasisOneI.repr.symm (q k))
      (Complex.orthonormalBasisOneI.repr.symm (q l)) = dist (q k) (q l) :=
    fun k l => (Complex.orthonormalBasisOneI.repr.symm).dist_map (q k) (q l)
  have hnorm : ∀ k, ‖Complex.orthonormalBasisOneI.repr.symm (q k)‖ = ‖q k‖ :=
    fun k => (Complex.orthonormalBasisOneI.repr.symm).norm_map (q k)
  have h := stability_zone (fun k => Complex.orthonormalBasisOneI.repr.symm (q k))
    hε0 hε1 hs0 hs (fun k => by simpa only [hnorm] using hann k)
    (fun k l hkl => by simpa only [hd] using hsep k l hkl) i
  have hset : {d : ℝ | ∃ j : Fin n, j ≠ i ∧ d = dist (q i) (q j)} =
      {d : ℝ | ∃ j : Fin n, j ≠ i ∧ d = dist (Complex.orthonormalBasisOneI.repr.symm (q i))
        (Complex.orthonormalBasisOneI.repr.symm (q j))} := by
    ext d
    simp only [Set.mem_ofPred_eq, hd]
  rw [hset, ncard_eq_card_distSet (fun k => Complex.orthonormalBasisOneI.repr.symm (q k)) i]
  omega

/-- **Use site: the target for polygons in the stability zone.** With the binders of
`Erdos982.erdos_982`: a polygon whose vertices lie in the annulus with the separation condition
satisfies the target's conclusion. The bound holds at every vertex; vertex `0` is exhibited. -/
theorem erdos_982_of_annulus (n : ℕ) (hn : 3 ≤ n) (p : Fin n → EuclideanSpace ℝ (Fin 2))
    (_hp : Function.Injective p) (_hp' : EuclideanGeometry.IsConvexPolygon p) {ε s : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε < 1) (hs0 : 0 ≤ s) (hs : 8 * ε * (1 + ε) < s ^ 2 * (1 - ε))
    (hann : ∀ i, 1 - ε ≤ ‖p i‖ ∧ ‖p i‖ ≤ 1 + ε)
    (hsep : ∀ i j, i ≠ j → s ≤ dist (p i) (p j)) :
    ∃ i : Fin n, {d : ℝ | ∃ j : Fin n, j ≠ i ∧ d = dist (p i) (p j)}.ncard ≥ n / 2 :=
  ⟨⟨0, by omega⟩, ncard_ge_of_annulus p hε0 hε1 hs0 hs hann hsep _⟩

/-- The parameter condition is satisfiable (`ε = 0`, `s = 1`). With `ε = 0` the annulus is the
unit circle and the condition reads `0 < s²`, so points on the unit circle with positive
separation, such as the vertices of a regular polygon, satisfy every hypothesis of
`ncard_ge_of_annulus`. -/
theorem annulus_params_satisfiable :
    ∃ ε s : ℝ, 0 ≤ ε ∧ ε < 1 ∧ 0 ≤ s ∧ 8 * ε * (1 + ε) < s ^ 2 * (1 - ε) :=
  ⟨0, 1, le_rfl, by norm_num, by norm_num, by norm_num⟩

end Plane

end Contribution.Erdos982StabilityZone
