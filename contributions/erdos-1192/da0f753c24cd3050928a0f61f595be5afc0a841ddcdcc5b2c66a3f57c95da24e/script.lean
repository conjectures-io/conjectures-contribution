import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.FieldTheory.Finiteness
import Mathlib.Tactic
import FormalConjectures.ErdosProblems.«1192»
import Mathlib
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Topology.Sequences

/-!
# Finite lifting and weak quadratic tails for Erdős problem 1192

Vandermonde lifts retain distinct coverage and control lower-order collision
counts. Modular dilation gives an exact mixed-collision identity. Finite tail
bounds support the written weak-quadratic bound for the infinite basis. Further
results bound Fourier energy under projection and give finite criteria for the
official target with ordered representations.
-/

/- A restricted additive basis lifts by lines in independent Vandermonde directions. -/

namespace Contribution.Erdos1192

open scoped BigOperators

variable {G K : Type*} [AddCommMonoid G] [Field K] {r : ℕ}

/-- Every target is a sum of exactly `r` elements with pairwise distinct base points. -/
def IsRestrictedBasis (A : Set G) (r : ℕ) : Prop :=
  ∀ x : G, ∃ a : Fin r → A, Function.Injective a ∧ ∑ i, (a i).1 = x

/-- The row-vector coefficients of a Vandermonde matrix give all moments uniquely. -/
theorem momentMap_bijective (t : Fin r → K) (ht : Function.Injective t) :
    Function.Bijective (fun c : Fin r → K => fun j : Fin r =>
      ∑ i, c i * t i ^ (j : ℕ)) := by
  have h : IsUnit (Matrix.vandermonde t) :=
    (Matrix.vandermonde t).isUnit_iff_isUnit_det.mpr
      (isUnit_iff_ne_zero.mpr (Matrix.det_vandermonde_ne_zero_iff.mpr ht))
  exact ⟨Matrix.vecMul_injective_iff_isUnit.mpr h, Matrix.vecMul_surjective_iff_isUnit.mpr h⟩

/-- At most `r` distinct directions are linearly independent in `r` coordinates. -/
theorem momentMap_injective_of_le {d : ℕ} (hdr : d ≤ r)
    (t : Fin d → K) (ht : Function.Injective t) :
    Function.Injective (fun c : Fin d → K => fun j : Fin r =>
      ∑ i, c i * t i ^ (j : ℕ)) := by
  intro c c' h
  apply (momentMap_bijective t ht).injective
  funext j
  exact congrFun h (Fin.castLE hdr j)

/-- Any number of distinct directions at least the target dimension spans every fiber. -/
theorem momentMap_surjective_add (s : ℕ) (t : Fin (r + s) → K)
    (ht : Function.Injective t) :
    Function.Surjective (fun c : Fin (r + s) → K => fun j : Fin r =>
      ∑ i, c i * t i ^ (j : ℕ)) := by
  intro y
  obtain ⟨c, hc⟩ := (momentMap_bijective (fun i : Fin r => t (i.castAdd s))
    (ht.comp (Fin.castAdd_injective r s))).surjective y
  refine ⟨Fin.addCases c (fun _ => 0), ?_⟩
  funext j
  simpa [Fin.sum_univ_add] using congrFun hc j

/-- Attach to each base point its line in the power-vector direction of its label. -/
def vandermondeLift (A : Set G) (t : A → K) (r : ℕ) : Set (G × (Fin r → K)) :=
  {y | ∃ a : A, ∃ c : K, y = (a.1, fun j : Fin r => c * t a ^ (j : ℕ))}

/-- Every distinct representation downstairs extends to a representation of each fiber target. -/
theorem isRestrictedBasis_vandermondeLift {A : Set G} (hA : IsRestrictedBasis A r)
    (t : A → K) (ht : Function.Injective t) :
    IsRestrictedBasis (vandermondeLift A t r) r := by
  rintro ⟨x, y⟩
  obtain ⟨a, ha, hsum⟩ := hA x
  obtain ⟨c, hc⟩ := (momentMap_bijective (t ∘ a) (ht.comp ha)).surjective y
  let b : Fin r → vandermondeLift A t r := fun i =>
    ⟨((a i).1, fun j => c i * t (a i) ^ (j : ℕ)), a i, c i, rfl⟩
  refine ⟨b, ?_, ?_⟩
  · intro i j h
    exact ha (Subtype.ext (congrArg (fun v : vandermondeLift A t r => v.1.1) h))
  · apply Prod.ext
    · simpa [b, Prod.fst_sum] using hsum
    · funext j
      simpa [b, Prod.snd_sum, Finset.sum_apply] using congrFun hc j

/-- The prime-field specialization used in finite additive basis constructions. -/
theorem isRestrictedBasis_primeLift {p : ℕ} [Fact p.Prime] {A : Set G}
    (hA : IsRestrictedBasis A r) (t : A ↪ ZMod p) :
    IsRestrictedBasis (vandermondeLift A t r) r :=
  isRestrictedBasis_vandermondeLift hA t t.injective

end Contribution.Erdos1192

/-
# Counting collisions in finite moments

For a fixed pair of base tuples in the line lift, equal lifted sums give a
homogeneous system on the two lists of scalar coefficients. Repetitions among
the base labels are allowed. Its rank is the lesser of the moment count and
the number of distinct labels. This gives an exact fiber size over finite fields.
-/

namespace Contribution.Erdos1192

open scoped BigOperators Matrix

variable {K I : Type*} [Field K] [Fintype I]

/-- The columns of the moment matrix are power vectors indexed by the slots. -/
def momentMatrix (t : I → K) (r : ℕ) : Matrix (Fin r) I K :=
  fun j i => t i ^ (j : ℕ)

/-- Repeated labels contribute just one independent direction until rank saturation. -/
theorem rank_momentMatrix (t : I → K) (r : ℕ) :
    (momentMatrix t r).rank = min r (Nat.card (Set.range t)) := by
  classical
  let _ := Fintype.ofFinite (Set.range t)
  let d := Nat.card (Set.range t)
  let k := min r d
  let B : Matrix (Fin r) (Set.range t) K := fun j v => v.1 ^ (j : ℕ)
  apply le_antisymm
  · apply le_min
    · simpa using (momentMatrix t r).rank_le_card_height
    · have h := B.rank_submatrix_le id (Set.rangeFactorization t)
      exact h.trans (by simpa [Nat.card_eq_fintype_card] using B.rank_le_card_width)
  · have hkr : k ≤ r := min_le_left _ _
    have hkd : k ≤ Fintype.card (Set.range t) := by
      simpa only [k, d, Nat.card_eq_fintype_card] using min_le_right r (Fintype.card (Set.range t))
    let e : Fin k ↪ Set.range t :=
      (Fin.castLEEmb hkd).trans (Fintype.equivFin (Set.range t)).symm.toEmbedding
    let u : Fin k → K := fun i => (e i).1
    have hu : Function.Injective u := Subtype.val_injective.comp e.injective
    let pick : Fin k → I := fun i => Set.rangeSplitting t (e i)
    have hminor : (momentMatrix t r).submatrix (Fin.castLE hkr) pick =
        (Matrix.vandermonde u)ᵀ := by
      ext j i
      change t (Set.rangeSplitting t (e i)) ^ (j : ℕ) = (e i).1 ^ (j : ℕ)
      rw [Set.apply_rangeSplitting t (e i)]
    have hunit : IsUnit (Matrix.vandermonde u) :=
      (Matrix.vandermonde u).isUnit_iff_isUnit_det.mpr
        (isUnit_iff_ne_zero.mpr (Matrix.det_vandermonde_ne_zero_iff.mpr hu))
    have h := (momentMatrix t r).rank_submatrix_le (Fin.castLE hkr) pick
    simpa only [hminor, Matrix.rank_transpose, Matrix.rank_of_isUnit _ hunit,
      Fintype.card_fin] using h

/-- Count homogeneous moment equations with an arbitrary finite list of labels. -/
theorem card_zero_moments (t : I → K) (r : ℕ) [Finite K] :
    Nat.card {c : I → K // ∀ j : Fin r, ∑ i, t i ^ (j : ℕ) * c i = 0} =
      Nat.card K ^ (Fintype.card I - min r (Nat.card (Set.range t))) := by
  classical
  let A := momentMatrix t r
  let e : {c : I → K // ∀ j : Fin r, ∑ i, t i ^ (j : ℕ) * c i = 0} ≃
      LinearMap.ker A.mulVecLin := Equiv.subtypeEquivRight fun c => by
    change (∀ j, _) ↔ A.mulVecLin c = 0
    exact funext_iff.symm
  have h := A.mulVecLin.finrank_range_add_finrank_ker
  change A.rank + Module.finrank K (LinearMap.ker A.mulVecLin) = _ at h
  rw [Module.finrank_pi, rank_momentMatrix] at h
  rw [Nat.card_congr e, Module.natCard_eq_pow_finrank (K := K)]
  congr 1
  omega

/-- The ordered pairs of coefficient tuples giving equal lifted moments for two lists of labels. -/
abbrev EqualMomentPairs {r : ℕ} (a b : Fin r → K) :=
  {c : (Fin r → K) × (Fin r → K) // ∀ j : Fin r,
    ∑ i, a i ^ (j : ℕ) * c.1 i = ∑ i, b i ^ (j : ℕ) * c.2 i}

/-- A pair of base tuples with d distinct labels admits exactly q^(2r-min(r,d))
coefficient lifts of equal sum over a finite field of order q. -/
theorem card_equalMomentPairs {r : ℕ} (a b : Fin r → K) [Finite K] :
    Nat.card (EqualMomentPairs a b) = Nat.card K ^
      (2*r - min r (Nat.card (Set.range (Sum.elim a b)))) := by
  classical
  let t := Sum.elim a b
  let e : EqualMomentPairs a b ≃
      {c : Fin r ⊕ Fin r → K // ∀ j : Fin r, ∑ i, t i ^ (j : ℕ) * c i = 0} := {
    toFun := fun c => ⟨Sum.elim c.1.1 (fun i => -c.1.2 i), fun j => by
      simpa [t, Fintype.sum_sum_type, sub_eq_add_neg] using
        sub_eq_zero.mpr (c.2 j)⟩
    invFun := fun c => ⟨(fun i => c.1 (.inl i), fun i => -c.1 (.inr i)), fun j => by
      have h := c.2 j
      simp only [Fintype.sum_sum_type, t, Sum.elim_inl, Sum.elim_inr] at h
      simpa [← Finset.sum_neg_distrib] using eq_neg_of_add_eq_zero_left h⟩
    left_inv := by intro c; apply Subtype.ext; simp
    right_inv := by intro c; apply Subtype.ext; funext i; cases i <;> simp
  }
  rw [Nat.card_congr e, card_zero_moments]
  simp [t, two_mul]

/-- Ordered pairs of r-tuples with identical sums under a point parametrization. -/
abbrev EqualSumPairs {B G : Type*} [AddCommMonoid G] (g : B → G) (r : ℕ) :=
  {u : (Fin r → B) × (Fin r → B) // ∑ i, g (u.1 i) = ∑ i, g (u.2 i)}

/-- Attach a scalar multiple of the power vector to a base point. -/
def energyLiftPoint {B G : Type*} (g : B → G) (t : B → K) (r : ℕ) (u : B × K) :
    G × (Fin r → K) := (g u.1, fun j => t u.1 ^ (j : ℕ) * u.2)

/-- The zeroth moment recovers the scalar, so positive-order lifts of distinct base points
parametrize their image without multiplicity. -/
theorem energyLiftPoint_injective {B G : Type*} {g : B → G} (hg : Function.Injective g)
    (t : B → K) {r : ℕ} (hr : 0 < r) : Function.Injective (energyLiftPoint g t r) := by
  intro u v huv
  apply Prod.ext
  · exact hg (congrArg Prod.fst huv)
  · simpa [energyLiftPoint] using congrArg (fun z : G × (Fin r → K) => z.2 ⟨0, hr⟩) huv

/-- The energy of the parametrized lift is the sum of the exact fiber counts over
all collisions of base tuples. For an injective base parametrization and positive r, the
parametrization is injective, so this counts the energy of the lifted set. -/
theorem card_equalSums_lift {B G : Type*} [Fintype B] [AddCommMonoid G] [DecidableEq G]
    [Fintype K] (g : B → G) (t : B → K) (r : ℕ) :
    Nat.card (EqualSumPairs (energyLiftPoint g t r) r) =
      ∑ u : EqualSumPairs g r, Nat.card K ^
        (2*r - min r (Nat.card (Set.range (Sum.elim (t ∘ u.1.1) (t ∘ u.1.2))))) := by
  classical
  let e : EqualSumPairs (energyLiftPoint g t r) r ≃
      Σ u : EqualSumPairs g r, EqualMomentPairs (t ∘ u.1.1) (t ∘ u.1.2) := {
    toFun := fun v =>
      ⟨⟨(fun i => (v.1.1 i).1, fun i => (v.1.2 i).1), by
          simpa [Prod.fst_sum, energyLiftPoint] using congrArg Prod.fst v.2⟩,
       ⟨(fun i => (v.1.1 i).2, fun i => (v.1.2 i).2), fun j => by
          simpa [Prod.snd_sum, energyLiftPoint, Finset.sum_apply] using
            congrArg (fun a : G × (Fin r → K) => a.2 j) v.2⟩⟩
    invFun := fun z =>
      ⟨(fun i => (z.1.1.1 i, z.2.1.1 i), fun i => (z.1.1.2 i, z.2.1.2 i)), by
        apply Prod.ext
        · simpa [Prod.fst_sum, energyLiftPoint] using z.1.2
        · funext j
          simpa [Prod.snd_sum, energyLiftPoint, Finset.sum_apply] using z.2.2 j⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
  }
  rw [Nat.card_congr e, Nat.card_sigma]
  exact Finset.sum_congr rfl fun u _ => card_equalMomentPairs _ _

/-- Exact energy increment. A base collision with at least r distinct labels contributes
zero to the correction. Dividing by the new ambient group size gives the normalized
increment of the finite lifting construction. -/
theorem equalSums_lift_energy_increment {B G : Type*} [Fintype B] [AddCommMonoid G]
    [DecidableEq G] [Fintype K] (g : B → G) (t : B → K) (r : ℕ) :
    Nat.card (EqualSumPairs (energyLiftPoint g t r) r) = Nat.card K ^ r *
      (Nat.card (EqualSumPairs g r) + ∑ u : EqualSumPairs g r,
        (Nat.card K ^ (r - Nat.card (Set.range (Sum.elim (t ∘ u.1.1) (t ∘ u.1.2)))) - 1)) := by
  classical
  let d (u : EqualSumPairs g r) := Nat.card (Set.range (Sum.elim (t ∘ u.1.1) (t ∘ u.1.2)))
  rw [card_equalSums_lift]
  change ∑ u : EqualSumPairs g r, Nat.card K ^ (2*r - min r (d u)) = _
  calc
    _ = ∑ u : EqualSumPairs g r, Nat.card K ^ r * (1 + (Nat.card K ^ (r - d u) - 1)) := by
      apply Finset.sum_congr rfl
      intro u _
      have h : 0 < Nat.card K ^ (r - d u) := pow_pos Nat.card_pos _
      rw [show 1 + (Nat.card K ^ (r - d u) - 1) = Nat.card K ^ (r - d u) by omega, ← pow_add]
      congr 1
      omega
    _ = _ := by simp [← Finset.mul_sum, Finset.sum_add_distrib, d, Nat.card_eq_fintype_card]

/-- Encode a finite tuple with d distinct entries by a list of d values and a slot map. -/
theorem card_fixed_support_le {B : Type*} [Finite B] (d : ℕ) :
    Nat.card {f : I → B // Nat.card (Set.range f) = d} ≤
      Nat.card B ^ d * d ^ (Nat.card I) := by
  classical
  let S := {f : I → B // Nat.card (Set.range f) = d}
  let idx (f : S) : Set.range f.1 ≃ Fin d := Fintype.equivFinOfCardEq (by
    simpa only [← Nat.card_eq_fintype_card] using f.2)
  let code (f : S) : (Fin d → B) × (I → Fin d) :=
    (fun j => ((idx f).symm j).1, fun i => idx f (Set.rangeFactorization f.1 i))
  have decode (f : S) (i : I) : (code f).1 ((code f).2 i) = f.1 i := by
    simp [code, Set.rangeFactorization]
  have hinj : Function.Injective code := by
    intro f h he
    apply Subtype.ext
    funext i
    rw [← decode f i, he, decode]
  simpa only [Nat.card_prod, Nat.card_fun, Nat.card_fin] using
    Nat.card_le_card_of_injective code hinj

/-- Among equal-sum pairs, the number with exactly d distinct base points is at most
|B|^d times d^(2r), regardless of the group structure. -/
theorem card_equalSums_fixed_support_le {B G : Type*} [Finite B] [AddCommMonoid G]
    (g : B → G) (r d : ℕ) :
    Nat.card {u : EqualSumPairs g r // Nat.card (Set.range (Sum.elim u.1.1 u.1.2)) = d} ≤
      Nat.card B ^ d * d ^ (2*r) := by
  classical
  let code (u : {u : EqualSumPairs g r // Nat.card (Set.range (Sum.elim u.1.1 u.1.2)) = d}) :
      {f : Fin r ⊕ Fin r → B // Nat.card (Set.range f) = d} :=
    ⟨Sum.elim u.1.1.1 u.1.1.2, u.2⟩
  have hinj : Function.Injective code := by
    intro u v h
    apply Subtype.ext
    apply Subtype.ext
    apply Prod.ext
    · funext i
      exact congrArg (fun f => f.1 (.inl i)) h
    · funext i
      exact congrArg (fun f => f.1 (.inr i)) h
  have h := (Nat.card_le_card_of_injective code hinj).trans (card_fixed_support_le d)
  simpa [Nat.card_eq_fintype_card, two_mul] using h

/-- Finite upper bound for the energy growth of one lift, with the correction expressed
only in terms of the base size, field size and order. -/
theorem equalSums_lift_energy_le {B G : Type*} [Fintype B] [AddCommMonoid G] [DecidableEq G]
    [Fintype K] (g : B → G) (t : B → K) (ht : Function.Injective t) (r : ℕ) :
    Nat.card (EqualSumPairs (energyLiftPoint g t r) r) ≤ Nat.card K ^ r *
      (Nat.card (EqualSumPairs g r) + ∑ d ∈ Finset.range r,
        Nat.card B ^ d * d ^ (2*r) * (Nat.card K ^ (r-d) - 1)) := by
  classical
  let d (u : EqualSumPairs g r) := Nat.card (Set.range (Sum.elim u.1.1 u.1.2))
  let w (k : ℕ) := Nat.card K ^ (r-k) - 1
  have lab (u : EqualSumPairs g r) :
      Nat.card (Set.range (Sum.elim (t ∘ u.1.1) (t ∘ u.1.2))) = d u := by
    let f := Sum.elim u.1.1 u.1.2
    have hc : Sum.elim (t ∘ u.1.1) (t ∘ u.1.2) = t ∘ f := by funext i; cases i <;> rfl
    rw [hc, Set.range_comp]
    exact ht.injOn.ncard_image
  rw [equalSums_lift_energy_increment]
  apply Nat.mul_le_mul_left
  apply Nat.add_le_add_left
  simp_rw [lab]
  change ∑ u, w (d u) ≤ _
  have split (u : EqualSumPairs g r) : w (d u) =
      ∑ k ∈ Finset.range r, if d u = k then w k else 0 := by
    by_cases h : d u < r
    · simp [h]
    · simp [h, w, Nat.sub_eq_zero_of_le (by omega : r ≤ d u)]
  calc
    _ = ∑ k ∈ Finset.range r, ∑ u, if d u = k then w k else 0 := by
      conv_lhs => arg 2; ext u; rw [split u]
      rw [Finset.sum_comm]
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro k _
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      have h := card_equalSums_fixed_support_le g r k
      have hh : (Finset.univ.filter (fun u : EqualSumPairs g r => d u = k)).card ≤
          Nat.card B ^ k * k ^ (2*r) := by
        simpa only [Nat.card_eq_fintype_card, Fintype.card_subtype, d] using h
      exact Nat.mul_le_mul_right _ hh

/-- If the base size and field size are O(N), the energy increase before multiplying
by the field-size factor is bounded by an explicit constant times N^r. -/
theorem equalSums_lift_one_step {B G : Type*} [Fintype B] [AddCommMonoid G] [DecidableEq G]
    [Fintype K] (g : B → G) (t : B → K) (ht : Function.Injective t) (r N M C : ℕ)
    (hM : 0 < M) (hC : 0 < C) (hB : Nat.card B ≤ M*N) (hK : Nat.card K ≤ C*N) :
    Nat.card (EqualSumPairs (energyLiftPoint g t r) r) ≤ Nat.card K ^ r *
      (Nat.card (EqualSumPairs g r) + (r * (M^r * C^r * r^(2*r))) * N^r) := by
  apply (equalSums_lift_energy_le g t ht r).trans
  apply Nat.mul_le_mul_left
  apply Nat.add_le_add_left
  calc
    _ ≤ ∑ _d ∈ Finset.range r, (M^r * C^r * r^(2*r)) * N^r := by
      apply Finset.sum_le_sum
      intro d hd
      have hdr : d ≤ r := (Finset.mem_range.mp hd).le
      calc
        _ ≤ (M*N)^d * r^(2*r) * (C*N)^(r-d) := by
          apply Nat.mul_le_mul
          · exact Nat.mul_le_mul (Nat.pow_le_pow_left hB _) (Nat.pow_le_pow_left hdr _)
          · exact (Nat.sub_le _ _).trans (Nat.pow_le_pow_left hK _)
        _ = (M^d * C^(r-d) * r^(2*r)) * (N^d * N^(r-d)) := by rw [mul_pow, mul_pow]; ring
        _ ≤ _ := by
          rw [← pow_add, Nat.add_sub_of_le hdr]
          exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul
            (Nat.pow_le_pow_right hM hdr) (Nat.pow_le_pow_right hC (Nat.sub_le _ _))))
    _ = _ := by simp [Nat.mul_assoc]

end Contribution.Erdos1192

/- Ordered representation counts for Erdős problem 1192 and finite equal-sum energy. -/

namespace Contribution.Erdos1192

open scoped BigOperators

/-- Subtype-valued ordered representations on a finite integer set. -/
abbrev IntegerFiber (B : Finset ℕ) (r n : ℕ) :=
  {v : Fin r → B // ∑ i, (v i : ℕ) = n}

/-- The finite fiber counts exactly the ordered representations in the official problem. -/
theorem card_integerFiber (B : Finset ℕ) (r n : ℕ) :
    Nat.card (IntegerFiber B r n) = Erdos1192.f_r (↑B) r n := by
  change Nat.card _ = Nat.card {v : Fin r → ℕ // (∀ i, v i ∈ B) ∧ ∑ i, v i = n}
  apply Nat.card_congr
  exact {
    toFun := fun v => ⟨fun i => (v.1 i : ℕ), fun i => (v.1 i).2, v.2⟩
    invFun := fun v => ⟨fun i => ⟨v.1 i, v.2.1 i⟩, v.2.2⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }

/-- Truncating the basis above the target preserves every ordered representation. -/
theorem f_r_inter_Iic {A : Set ℕ} {n x : ℕ} (h : n ≤ x) (r : ℕ) :
    Erdos1192.f_r (A ∩ Set.Iic x) r n = Erdos1192.f_r A r n := by
  unfold Erdos1192.f_r
  congr 1
  ext v
  constructor
  · intro hv
    exact ⟨fun i => (hv.1 i).1, hv.2⟩
  · intro hv
    refine ⟨fun i => ⟨hv.1 i, ?_⟩, hv.2⟩
    have hvi : v i ≤ ∑ j, v j := Finset.single_le_sum (f := v) (by simp) (Finset.mem_univ i)
    exact hvi.trans (hv.2.le.trans h)

/-- On a bounded finite set the equal-sum count is the full square-sum of the official
representation function. -/
theorem card_integer_equalSums (B : Finset ℕ) (r X : ℕ) (hB : ∀ b ∈ B, b ≤ X) :
    Nat.card {u : (Fin r → B) × (Fin r → B) //
      ∑ i, (u.1 i : ℕ) = ∑ i, (u.2 i : ℕ)} =
      ∑ n ∈ Finset.range (r * X + 1), (Erdos1192.f_r (↑B) r n)^2 := by
  classical
  let bound (v : Fin r → B) : ∑ i, (v i : ℕ) < r * X + 1 := by
    apply Nat.lt_succ_of_le
    calc
      ∑ i, (v i : ℕ) ≤ ∑ _ : Fin r, X := Finset.sum_le_sum fun i _ => hB _ (v i).2
      _ = r * X := by simp
  let e : {u : (Fin r → B) × (Fin r → B) //
      ∑ i, (u.1 i : ℕ) = ∑ i, (u.2 i : ℕ)} ≃
      Σ n : Fin (r * X + 1), IntegerFiber B r n × IntegerFiber B r n := {
    toFun := fun u => ⟨⟨_, bound u.1.1⟩, ⟨u.1.1, rfl⟩, ⟨u.1.2, u.2.symm⟩⟩
    invFun := fun v => ⟨(v.2.1.1, v.2.2.1), v.2.1.2.trans v.2.2.2.symm⟩
    left_inv := fun _ => rfl
    right_inv := by
      rintro ⟨⟨n, hn⟩, ⟨v, hv⟩, ⟨w, hw⟩⟩
      change ∑ i, (v i : ℕ) = n at hv
      subst n
      rfl }
  rw [Nat.card_congr e, Nat.card_sigma, ← Fin.sum_univ_eq_sum_range]
  exact Finset.sum_congr rfl fun n _ => by rw [Nat.card_prod, card_integerFiber, pow_two]

/-- The finite portion of an arbitrary natural-number basis lying below a cutoff. -/
noncomputable def cutoffSet (A : Set ℕ) (x : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range (x + 1)).filter (· ∈ A)

/-- The square moment through x is bounded by the equal-sum energy of the basis
truncated at x, for the representation function used by the official target. -/
theorem partial_square_sum_le_cutoff_energy (A : Set ℕ) {r : ℕ} (hr : 1 ≤ r) (x : ℕ) :
    ∑ n ∈ Finset.range (x + 1), (Erdos1192.f_r A r n)^2 ≤
      Nat.card {u : (Fin r → cutoffSet A x) × (Fin r → cutoffSet A x) //
        ∑ i, (u.1 i : ℕ) = ∑ i, (u.2 i : ℕ)} := by
  classical
  have hset : (↑(cutoffSet A x) : Set ℕ) = A ∩ Set.Iic x := by
    ext n
    simp [cutoffSet, and_comm]
  have hB (b : ℕ) (hb : b ∈ cutoffSet A x) : b ≤ x := by
    change b ∈ (↑(cutoffSet A x) : Set ℕ) at hb
    rw [hset] at hb
    exact hb.2
  rw [card_integer_equalSums _ _ x hB, hset]
  calc
    _ = ∑ n ∈ Finset.range (x + 1), (Erdos1192.f_r (A ∩ Set.Iic x) r n)^2 :=
      Finset.sum_congr rfl fun n hn => by
        rw [f_r_inter_Iic (Nat.le_of_lt_succ (Finset.mem_range.mp hn))]
    _ ≤ _ := by
      apply Finset.sum_le_sum_of_subset
      apply Finset.range_mono
      simpa using Nat.succ_le_succ (Nat.le_mul_of_pos_left x hr)

end Contribution.Erdos1192

/- Spectral mass outside a projected finite abelian group. -/

namespace Contribution.Erdos1192.Projection

open scoped BigOperators ComplexConjugate

variable {G H : Type*} [AddCommGroup G] [Fintype G] [AddCommGroup H] [Fintype H]

/-- Unnormalized finite Fourier sum, with the positive sign convention. -/
def fourier (f : G → ℂ) (χ : AddChar G ℂ) : ℂ := ∑ x, f x * χ x

/-- Two characters evaluated on a difference give the diagonal kernel. -/
theorem dual_orthogonality [DecidableEq G] (a b : G) :
    ∑ χ : AddChar G ℂ, χ a * conj (χ b) = if a = b then (Fintype.card G : ℂ) else 0 := by
  simp_rw [← AddChar.inv_apply_eq_conj, ← div_eq_mul_inv, ← AddChar.map_sub_eq_div]
  simpa only [sub_eq_zero] using AddChar.sum_apply_eq_ite (a-b)

/-- Parseval for unnormalized sums on a finite abelian group. -/
theorem fourier_parseval (f : G → ℂ) :
    ∑ χ : AddChar G ℂ, Complex.normSq (fourier f χ) =
      Fintype.card G * ∑ x, Complex.normSq (f x) := by
  classical
  apply Complex.ofReal_injective
  push_cast
  simp only [← Complex.mul_conj, fourier, map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]
  calc
    _ = ∑ a : G, ∑ b : G, ∑ χ : AddChar G ℂ, f b * conj (f a) * (χ b * conj (χ a)) := by
      conv_lhs => rw [Finset.sum_comm]; arg 2; ext a; rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro b _
      apply Finset.sum_congr rfl
      intro χ _
      ring
    _ = _ := by
      simp_rw [← Finset.mul_sum, dual_orthogonality]
      simp [mul_comm, Finset.mul_sum]

/-- Finite Jensen on a chosen set of spectral modes. -/
theorem shell_jensen {ι : Type*} (s : Finset ι) (a : ι → ℝ)
    (ha : ∀ i ∈ s, 0 ≤ a i) (k : ℕ) :
    (∑ i ∈ s, a i)^(k+1) / (s.card : ℝ)^k ≤ ∑ i ∈ s, (a i)^(k+1) :=
  pow_sum_div_card_le_sum_pow ha k

/-- Iterated Fourier transform on a product. -/
def productFourier (f : G → H → ℂ) (η : AddChar H ℂ) (ξ : AddChar G ℂ) : ℂ :=
  fourier (fun g => fourier (f g) η) ξ

/-- Parseval for the product transform, using each factor once. -/
theorem product_parseval (f : G → H → ℂ) :
    ∑ η : AddChar H ℂ, ∑ ξ : AddChar G ℂ, Complex.normSq (productFourier f η ξ) =
      Fintype.card G * (Fintype.card H * ∑ g, ∑ h, Complex.normSq (f g h)) := by
  simp_rw [productFourier, fourier_parseval, ← Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  simp_rw [fourier_parseval, ← Finset.mul_sum]

/-- At the trivial new character the coefficients are exactly those of the projection. -/
theorem productFourier_zero (f : G → H → ℂ) (ξ : AddChar G ℂ) :
    productFourier f 0 ξ = fourier (fun g => ∑ h, f g h) ξ := by
  simp [productFourier, fourier]

/-- The nontrivial new-character shell retains its Parseval mass. -/
theorem shell_mass (f : G → H → ℂ) [DecidableEq (AddChar H ℂ)] :
    ∑ η ∈ Finset.univ.erase (0 : AddChar H ℂ),
        ∑ ξ : AddChar G ℂ, Complex.normSq (productFourier f η ξ) =
      Fintype.card G * ((Fintype.card H) * ∑ g, ∑ h, Complex.normSq (f g h) -
        ∑ g, Complex.normSq (∑ h, f g h)) := by
  have h := Finset.sum_erase_add (Finset.univ : Finset (AddChar H ℂ))
    (fun η => ∑ ξ : AddChar G ℂ, Complex.normSq (productFourier f η ξ)) (Finset.mem_univ 0)
  simp_rw [product_parseval, productFourier_zero, fourier_parseval] at h
  linarith

/-- The nonzero new modes force a lower bound for every even Fourier moment, with
no regularity hypothesis on the fibers. -/
theorem projection_shell_bound (f : G → H → ℂ) (k : ℕ) :
    (∑ ξ : AddChar G ℂ, Complex.normSq (fourier (fun g => ∑ h, f g h) ξ)^(k+1)) +
      (Fintype.card G * ((Fintype.card H) * ∑ g, ∑ h, Complex.normSq (f g h) -
        ∑ g, Complex.normSq (∑ h, f g h)))^(k+1) /
      (((Fintype.card H - 1 : ℕ) : ℝ) * Fintype.card G)^k ≤
    ∑ η : AddChar H ℂ, ∑ ξ : AddChar G ℂ, Complex.normSq (productFourier f η ξ)^(k+1) := by
  classical
  let s := (Finset.univ.erase (0 : AddChar H ℂ)) ×ˢ (Finset.univ : Finset (AddChar G ℂ))
  let a (u : AddChar H ℂ × AddChar G ℂ) := Complex.normSq (productFourier f u.1 u.2)
  have h := shell_jensen s a (fun u _ => Complex.normSq_nonneg _) k
  simp only [s, a, Finset.sum_product, Finset.card_product, Finset.card_erase_of_mem
    (Finset.mem_univ _), Finset.card_univ, AddChar.card_eq, Nat.cast_mul, shell_mass] at h
  have split := Finset.add_sum_erase (Finset.univ : Finset (AddChar H ℂ))
    (fun η => ∑ ξ : AddChar G ℂ, Complex.normSq (productFourier f η ξ)^(k+1)) (Finset.mem_univ 0)
  rw [← split]
  simp_rw [productFourier_zero]
  exact add_le_add le_rfl h

/-- Indicator specialization. The shell mass depends only on the list of fiber sizes. -/
theorem projection_finset_bound [DecidableEq H] (F : G → Finset H) (k : ℕ) :
    (∑ ξ : AddChar G ℂ, Complex.normSq (fourier (fun g => ((F g).card : ℂ)) ξ)^(k+1)) +
      (Fintype.card G * ((Fintype.card H) * ∑ g, ((F g).card : ℝ) -
        ∑ g, ((F g).card : ℝ)^2))^(k+1) /
      (((Fintype.card H - 1 : ℕ) : ℝ) * Fintype.card G)^k ≤
    ∑ η : AddChar H ℂ, ∑ ξ : AddChar G ℂ,
      Complex.normSq (productFourier (fun g h => if h ∈ F g then 1 else 0) η ξ)^(k+1) := by
  classical
  let f (g : G) (h : H) : ℂ := if h ∈ F g then 1 else 0
  have hsum (g : G) : ∑ h, f g h = ((F g).card : ℂ) := by simp [f]
  have hnorm (g : G) : ∑ h, Complex.normSq (f g h) = ((F g).card : ℝ) := by
    simp [f, apply_ite Complex.normSq]
  have hcard (g : G) : Complex.normSq ((F g).card : ℂ) = ((F g).card : ℝ)^2 := by
    simp [Complex.normSq_apply, pow_two]
  simpa only [hsum, hnorm, hcard] using projection_shell_bound f k

section Counts

variable {I : Type*} [Fintype I] [DecidableEq G] [DecidableEq H]

/-- Number of indices with a given pair of coordinates. -/
def binCount (x : I → G) (y : I → H) (g : G) (h : H) : ℕ :=
  ∑ i, if x i = g ∧ y i = h then 1 else 0

/-- Binning points before taking the Fourier transform gives the same exponential sum. -/
theorem fourier_binCount (x : I → G) (y : I → H) (η : AddChar H ℂ) (ξ : AddChar G ℂ) :
    productFourier (fun g h => (binCount x y g h : ℂ)) η ξ = ∑ i, η (y i) * ξ (x i) := by
  classical
  unfold productFourier fourier binCount
  push_cast
  simp_rw [Finset.sum_mul]
  conv_lhs =>
    arg 2; ext g; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  simp [ite_and, ite_mul]

/-- Exact ordinary ordered representation count in the product group. -/
def orderedCount (x : I → G) (y : I → H) (r : ℕ) (g : G) (h : H) : ℕ :=
  binCount (fun u : Fin r → I => ∑ j, x (u j)) (fun u => ∑ j, y (u j)) g h

private theorem character_sum {D J : Type*} [AddCommGroup D] (χ : AddChar D ℂ)
    (s : Finset J) (z : J → D) : χ (∑ j ∈ s, z j) = ∏ j ∈ s, χ (z j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih => simp [hj, χ.map_add_eq_mul, ih]

/-- Finite Fourier moments equal the mean-square counts of ordered sums, with
repetition, for any lists of points in a product group. -/
theorem fourier_ordered_energy (x : I → G) (y : I → H) (r : ℕ) :
    (∑ η : AddChar H ℂ, ∑ ξ : AddChar G ℂ,
      Complex.normSq (∑ i, η (y i) * ξ (x i))^r) =
    Fintype.card G * (Fintype.card H * ∑ g, ∑ h, ((orderedCount x y r g h : ℕ) : ℝ)^2) := by
  classical
  let f (g : G) (h : H) : ℂ := (orderedCount x y r g h : ℕ)
  have he (η : AddChar H ℂ) (ξ : AddChar G ℂ) :
      productFourier f η ξ = (∑ i, η (y i) * ξ (x i))^r := by
    rw [show productFourier f η ξ = _ from fourier_binCount _ _ η ξ]
    simp_rw [character_sum, ← Finset.prod_mul_distrib]
    rw [← Fintype.prod_sum (fun (_ : Fin r) (i : I) => η (y i) * ξ (x i))]
    simp
  have hn (g : G) (h : H) : Complex.normSq (f g h) = ((orderedCount x y r g h : ℕ) : ℝ)^2 := by
    simp [f, Complex.normSq_apply, pow_two]
  simpa only [he, map_pow, hn] using product_parseval f

/-- The lower bound in terms of actual ordered representation counts of a finite set. -/
theorem projection_ordered_energy_bound (F : G → Finset H) (k : ℕ) :
    (∑ ξ : AddChar G ℂ, Complex.normSq (fourier (fun g => ((F g).card : ℂ)) ξ)^(k+1)) +
      (Fintype.card G * ((Fintype.card H) * ∑ g, ((F g).card : ℝ) -
        ∑ g, ((F g).card : ℝ)^2))^(k+1) /
      (((Fintype.card H - 1 : ℕ) : ℝ) * Fintype.card G)^k ≤
    Fintype.card G * (Fintype.card H * ∑ g, ∑ h,
      ((orderedCount (fun v : Σ g : G, F g => v.1) (fun v => v.2.1) (k+1) g h : ℕ) : ℝ)^2) := by
  classical
  have he (η : AddChar H ℂ) (ξ : AddChar G ℂ) :
      productFourier (fun g h => if h ∈ F g then 1 else 0) η ξ =
        ∑ v : Σ g : G, F g, η v.2.1 * ξ v.1 := by
    simp [productFourier, fourier, Fintype.sum_sigma, Finset.sum_mul, ite_mul]
    exact Finset.sum_congr rfl fun g _ => (Finset.sum_attach (F g) (fun h => η h * ξ g)).symm
  have h := projection_finset_bound F k
  simp_rw [he] at h
  exact h.trans_eq (fourier_ordered_energy _ _ _)

/-- Ordered r-sum representation count for a finite collection of base points. -/
def baseCount (x : I → G) (r : ℕ) (g : G) : ℕ :=
  ∑ u : Fin r → I, if ∑ i, x (u i) = g then 1 else 0

/-- The same Fourier-energy identity on the base group alone. -/
theorem fourier_base_energy (x : I → G) (r : ℕ) :
    (∑ ξ : AddChar G ℂ, Complex.normSq (∑ i, ξ (x i))^r) =
    Fintype.card G * ∑ g, ((baseCount x r g : ℕ) : ℝ)^2 := by
  classical
  let f (g : G) : ℂ := baseCount x r g
  have he (ξ : AddChar G ℂ) : fourier f ξ = (∑ i, ξ (x i))^r := by
    unfold fourier f baseCount
    push_cast
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    simp [ite_mul]
    simp_rw [character_sum]
    rw [← Fintype.prod_sum (fun (_ : Fin r) (i : I) => ξ (x i))]
    simp
  have hn (g : G) : Complex.normSq (f g) = ((baseCount x r g : ℕ) : ℝ)^2 := by
    simp [f, Complex.normSq_apply, pow_two]
  simpa only [he, map_pow, hn] using fourier_parseval f

/-- Unequal fibers, allowing empty ones. The old energy counts the projected list with
multiplicity. The additional term depends only on the first two moments of the fiber sizes. -/
theorem irregular_projection_energy_bound (F : G → Finset H) (k : ℕ) :
    (Fintype.card G * ∑ g,
       ((baseCount (fun v : Σ g : G, F g => v.1) (k+1) g : ℕ) : ℝ)^2) +
      (Fintype.card G * ((Fintype.card H) * ∑ g, ((F g).card : ℝ) -
        ∑ g, ((F g).card : ℝ)^2))^(k+1) /
      (((Fintype.card H - 1 : ℕ) : ℝ) * Fintype.card G)^k ≤
    Fintype.card G * (Fintype.card H * ∑ g, ∑ h,
      ((orderedCount (fun v : Σ g : G, F g => v.1) (fun v => v.2.1) (k+1) g h : ℕ) : ℝ)^2) := by
  classical
  have hx (ξ : AddChar G ℂ) : fourier (fun g => ((F g).card : ℂ)) ξ =
      ∑ v : Σ g : G, F g, ξ v.1 := by
    simp [fourier, Fintype.sum_sigma]
  have h := projection_ordered_energy_bound F k
  simp_rw [hx, fourier_base_energy] at h
  exact h

/-- Every m-point fiber over its base yields a shell contribution independent of the
locations of the points. Both energies here count ordinary ordered representations. -/
theorem regular_projection_energy_bound (B : Finset G) (F : G → Finset H) (m k : ℕ)
    (hF : ∀ g, (F g).card = if g ∈ B then m else 0) :
    (m : ℝ)^(2*(k+1)) * (Fintype.card G * ∑ g, ((baseCount (fun b : B => b.1) (k+1) g : ℕ) : ℝ)^2)
      + (Fintype.card G * ((Fintype.card H) * (B.card * (m : ℝ)) - B.card * (m : ℝ)^2))^(k+1) /
        (((Fintype.card H - 1 : ℕ) : ℝ) * Fintype.card G)^k ≤
    Fintype.card G * (Fintype.card H * ∑ g, ∑ h,
      ((orderedCount (fun v : Σ g : G, F g => v.1) (fun v => v.2.1) (k+1) g h : ℕ) : ℝ)^2) := by
  classical
  have hx (ξ : AddChar G ℂ) : fourier (fun g => ((F g).card : ℂ)) ξ = (m : ℂ) * ∑ b : B, ξ b := by
    simp only [fourier, hF, Nat.cast_ite, Nat.cast_zero, ite_mul, zero_mul,
      Finset.sum_ite_mem, Finset.univ_inter, Finset.mul_sum]
    exact (Finset.sum_attach B (fun g => (m : ℂ) * ξ g)).symm
  have h1 : (∑ g, ((F g).card : ℝ)) = B.card * (m : ℝ) := by simp [hF]
  have h2 : (∑ g, ((F g).card : ℝ)^2) = B.card * (m : ℝ)^2 := by
    simp [hF, ite_pow]
  have he (ξ : AddChar G ℂ) : Complex.normSq (fourier (fun g => ((F g).card : ℂ)) ξ)^(k+1) =
      (m : ℝ)^(2*(k+1)) * Complex.normSq (∑ b : B, ξ b)^(k+1) := by
    rw [hx, map_mul, mul_pow, pow_mul]
    congr 2
    simp [Complex.normSq_apply, pow_two]
  have h := projection_ordered_energy_bound F k
  simp_rw [he, ← Finset.mul_sum, fourier_base_energy, h1, h2] at h
  exact h

end Counts

/-- Summing shell increments at nested projections gives a telescoping lower bound. -/
theorem projection_chain (energy increment : ℕ → ℝ)
    (h : ∀ j, energy j + increment j ≤ energy (j+1)) (n : ℕ) :
    energy 0 + ∑ j ∈ Finset.range n, increment j ≤ energy n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ← add_assoc]
    exact (add_le_add ih le_rfl).trans (h n)

end Contribution.Erdos1192.Projection

/- Local-to-global criteria for ordered additive bases of natural numbers.

Melvyn B. Nathanson used König's lemma to pass from finite additive bases to
infinite ones with representation-function constraints in "Generalized additive
bases, König's lemma, and the Erdős–Turán conjecture" (J. Number Theory, 2004,
https://doi.org/10.1016/j.jnt.2003.12.012). We use sequential compactness of
the binary membership sequences for the ordered prefix second moments of the
official Erdős 1192 formulation. -/

namespace Contribution.Erdos1192.Gluing

open Filter
open scoped Asymptotics BigOperators Topology

/-- The actual ordered second moment in Erdős 1192, with a real-valued bound. -/
noncomputable def moment (A : Set ℕ) (r X : ℕ) : ℝ :=
  ∑ n ∈ Finset.range (X+1), (Erdos1192.f_r A r n : ℝ)^2

private theorem component_le {r n : ℕ} (v : Fin r → ℕ) (hs : ∑ i, v i=n) (i : Fin r) :
    v i ≤ n := hs ▸ Finset.single_le_sum (f := v) (by simp) (Finset.mem_univ i)

/-- The first X+1 membership bits determine every representation count up to X. -/
theorem counts_local {A B : Set ℕ} (r X n : ℕ) (hn : n≤X)
    (h : ∀ m≤X, m∈A ↔ m∈B) : Erdos1192.f_r A r n = Erdos1192.f_r B r n := by
  unfold Erdos1192.f_r
  congr 1
  ext v
  constructor
  · rintro ⟨hv,hs⟩
    exact ⟨fun i => (h _ ((component_le v hs i).trans hn)).mp (hv i),hs⟩
  · rintro ⟨hv,hs⟩
    exact ⟨fun i => (h _ ((component_le v hs i).trans hn)).mpr (hv i),hs⟩

/-- The full prefix moment uses the same finite membership bits. -/
theorem moment_local {A B : Set ℕ} (r X : ℕ)
    (h : ∀ m≤X, m∈A ↔ m∈B) : moment A r X = moment B r X := by
  unfold moment
  apply Finset.sum_congr rfl
  intro n hn
  rw [counts_local r X n (by simpa using hn) h]

/-- Every sequence of finite witnesses has a set whose every initial segment
occurs among the witnesses at arbitrarily late horizons. -/
theorem recurring_prefix (B : ℕ → Finset ℕ) :
    ∃ A : Set ℕ, ∀ X H : ℕ, ∃ t≥H, ∀ n≤X, n∈A ↔ n∈B t := by
  classical
  let code : ℕ → (ℕ → Bool) := fun j n => decide (n∈B j)
  obtain ⟨a,φ,hφ,hlim⟩ := CompactSpace.tendsto_subseq code
  refine ⟨{n | a n=true}, ?_⟩
  intro X H
  have coord (n : ℕ) : ∀ᶠ j in atTop, code (φ j) n = a n := by
    have hc := (tendsto_pi_nhds.mp hlim) n
    rwa [nhds_discrete Bool,tendsto_pure] at hc
  have allcoords : ∀ᶠ j in atTop, ∀ n ∈ Finset.range (X+1), code (φ j) n=a n :=
    (Finset.eventually_all _).mpr (fun n _ => coord n)
  obtain ⟨j,hj,hc⟩ := ((eventually_ge_atTop H).and allcoords).exists
  refine ⟨φ j,hj.trans (hφ.id_le j),?_⟩
  intro n hn
  change a n=true ↔ n∈B (φ j)
  rw [← hc n (by simpa using hn)]
  simp [code]

/-- At every horizon all earlier coverage and moment inequalities must hold for
the same witness. This criterion applies to any prescribed real envelope G. -/
theorem finite_horizons_iff (r N : ℕ) (G : ℕ → ℝ) :
    (∃ A : Set ℕ, (∀ n≥N, 0 < Erdos1192.f_r A r n) ∧ (∀ x≥N, moment A r x≤G x)) ↔
    (∀ H : ℕ, ∃ B : Finset ℕ, B ⊆ Finset.range (H+1) ∧
        (∀ n, N≤n → n≤H → 0 < Erdos1192.f_r (↑B) r n) ∧
        (∀ x, N≤x → x≤H → moment (↑B) r x≤G x)) := by
  classical
  constructor
  · rintro ⟨A,hc,he⟩ H
    let B := (Finset.range (H+1)).filter (·∈A)
    have hB (m : ℕ) (hm : m≤H) : m∈(↑B : Set ℕ) ↔ m∈A := by simp [B,hm]
    refine ⟨B,Finset.filter_subset _ _,?_,?_⟩
    · intro n hn hnH
      rw [counts_local r H n hnH hB]
      exact hc n hn
    · intro x hx hxH
      rw [moment_local r x (fun m hm => hB m (hm.trans hxH))]
      exact he x hx
  · intro h
    choose B _ hc he using h
    obtain ⟨A,hA⟩ := recurring_prefix B
    refine ⟨A,?_,?_⟩
    · intro n hn
      obtain ⟨t,ht,htB⟩ := hA n n
      rw [counts_local r n n le_rfl (show ∀ m≤n, m∈A ↔ m∈(↑(B t):Set ℕ) from htB)]
      exact hc t n hn ht
    · intro x hx
      obtain ⟨t,ht,htB⟩ := hA x x
      rw [moment_local r x (show ∀ m≤x, m∈A ↔ m∈(↑(B t):Set ℕ) from htB)]
      exact he t x hx ht

private theorem moment_nonneg (A : Set ℕ) (r x : ℕ) : 0 ≤ moment A r x :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- Exact finite feasibility criterion for the eventual coverage and big-O
statement of the target at a fixed order r. The witnesses need not be nested. -/
theorem linear_target_iff_finite (r : ℕ) :
    (∃ A : Set ℕ, (∀ᶠ n in atTop, 0 < Erdos1192.f_r A r n) ∧
      (fun x : ℕ => moment A r x) =O[atTop] (fun x : ℕ => (x:ℝ))) ↔
    (∃ C : ℝ, 0<C ∧ ∃ N : ℕ, ∀ H : ℕ, ∃ B : Finset ℕ, B ⊆ Finset.range (H+1) ∧
      (∀ n, N≤n → n≤H → 0 < Erdos1192.f_r (↑B) r n) ∧
      (∀ x, N≤x → x≤H → moment (↑B) r x≤C*x)) := by
  constructor
  · rintro ⟨A,hcov,hbound⟩
    obtain ⟨C,hC,hO⟩ := hbound.exists_pos
    obtain ⟨N,hN⟩ := eventually_atTop.mp (hcov.and hO.bound)
    refine ⟨C,hC,N,(finite_horizons_iff r N (fun x => C*x)).mp ?_⟩
    refine ⟨A,fun n hn => (hN n hn).1,?_⟩
    intro x hx
    simpa [Real.norm_eq_abs,abs_of_nonneg (moment_nonneg A r x)] using (hN x hx).2
  · rintro ⟨C,_,N,h⟩
    obtain ⟨A,hcov,hm⟩ := (finite_horizons_iff r N (fun x => C*x)).mpr h
    refine ⟨A,eventually_atTop.mpr ⟨N,hcov⟩,Asymptotics.IsBigO.of_bound C ?_⟩
    filter_upwards [eventually_ge_atTop N] with x hx
    simpa [Real.norm_eq_abs,abs_of_nonneg (moment_nonneg A r x)] using hm x hx

/-- A union of finite natural-number stages, with overlap permitted. -/
def assembled (B : ℕ → Finset ℕ) : Set ℕ := {n | ∃ j, n∈B j}

/-- The finite union through the indicated stage, including that stage. -/
def through (B : ℕ → Finset ℕ) (j : ℕ) : Finset ℕ := (Finset.range (j+1)).biUnion B

private theorem count_mono {A D : Set ℕ} (h : A⊆D) (r n : ℕ) :
    Erdos1192.f_r A r n ≤ Erdos1192.f_r D r n := by
  unfold Erdos1192.f_r
  refine Set.ncard_le_ncard ?_ ?_
  · intro v hv
    exact ⟨fun i => h (hv.1 i),hv.2⟩
  apply (Set.Finite.pi' (fun _ : Fin r => Set.finite_Iic n)).subset
  exact fun v hv i => component_le v hv.2 i

/-- An r-fold cover of each dyadic interval by its own stage gives eventual
coverage by the official ordered representation function of the single union. -/
theorem dyadic_coverage (B : ℕ → Finset ℕ) (r j₀ : ℕ)
    (hcover : ∀ j≥j₀, ∀ n : ℕ, 2^j≤n → n<2^(j+1) → 0<Erdos1192.f_r (↑(B j)) r n) :
    ∀ n≥2^j₀, 0<Erdos1192.f_r (assembled B) r n := by
  intro n hn
  let j := Nat.log 2 n
  have hj : j₀≤j := Nat.le_log_of_pow_le (by decide) hn
  have hnpos : 0<n := lt_of_lt_of_le (by positivity) hn
  have hcov := hcover j hj n (Nat.pow_log_le_self 2 hnpos.ne') (Nat.lt_pow_succ_log_self (by decide) n)
  have hsub : (↑(B j) : Set ℕ) ⊆ assembled B := fun x hx => ⟨j,hx⟩
  exact lt_of_lt_of_le hcov (count_mono hsub r n)

/-- At the dyadic cutoff, all contributing stages are explicitly bounded by
the lower-support condition 2^j ≤ 2^c m for m in stage j. -/
theorem dyadic_moment_eq (B : ℕ → Finset ℕ) (r c k : ℕ)
    (hs : ∀ j, ∀ m∈B j, 2^j≤2^c*m) :
    moment (assembled B) r (2^k) = moment (↑(through B (k+c))) r (2^k) := by
  apply moment_local
  intro m hm
  constructor
  · rintro ⟨j,hj⟩
    have hpow : 2^j≤2^(k+c) := by
      calc
        _ ≤ 2^c*m := hs _ _ hj
        _ ≤ 2^c*2^k := Nat.mul_le_mul_left _ hm
        _ = _ := by rw [pow_add,mul_comm]
    have hjk : j≤k+c := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp hpow
    exact Finset.mem_biUnion.mpr ⟨j,by simpa using hjk,hj⟩
  · intro hm
    obtain ⟨j,_,hj⟩ := Finset.mem_biUnion.mp hm
    exact ⟨j,hj⟩

private theorem moment_mono (A : Set ℕ) (r : ℕ) {x y : ℕ} (h : x≤y) :
    moment A r x ≤ moment A r y :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.succ_le_succ h))
    (fun n _ _ => sq_nonneg (Erdos1192.f_r A r n : ℝ))

/-- For an arbitrary envelope on the cumulative finite energies, the same
bound at the next dyadic scale controls the actual infinite basis at x. -/
theorem dyadic_gluing (B : ℕ → Finset ℕ) (r c j₀ : ℕ) (M : ℕ → ℝ)
    (hs : ∀ j, ∀ m∈B j, 2^j≤2^c*m)
    (hcover : ∀ j≥j₀, ∀ n : ℕ, 2^j≤n → n<2^(j+1) → 0<Erdos1192.f_r (↑(B j)) r n)
    (hM : ∀ k≥j₀, moment (↑(through B (k+c))) r (2^k)≤M k) :
    (∀ᶠ n in atTop, 0<Erdos1192.f_r (assembled B) r n) ∧
    ∀ x≥2^j₀, moment (assembled B) r x ≤ M (Nat.log 2 x+1) := by
  refine ⟨eventually_atTop.mpr ⟨_,dyadic_coverage B r j₀ hcover⟩,?_⟩
  intro x hx
  let k := Nat.log 2 x+1
  have hk : j₀ ≤ Nat.log 2 x := Nat.le_log_of_pow_le (by decide) hx
  calc
    _ ≤ moment (assembled B) r (2^k) :=
      moment_mono _ _ (Nat.lt_pow_succ_log_self (by decide) x).le
    _ = _ := dyadic_moment_eq B r c k hs
    _ ≤ _ := hM k (by dsimp [k];omega)

/-- A nondecreasing nonnegative loss W is transported with only a factor two
and one doubling of its argument. This includes the logarithmic-logarithmic
loss of the block construction, and W=1 recovers the conjectured linear rate. -/
theorem weighted_gluing (B : ℕ → Finset ℕ) (r c j₀ : ℕ) (C : ℝ) (W : ℕ → ℝ)
    (hC : 0≤C) (hW : Monotone W) (hW₀ : ∀ n, 0≤W n)
    (hs : ∀ j, ∀ m∈B j, 2^j≤2^c*m)
    (hcover : ∀ j≥j₀, ∀ n : ℕ, 2^j≤n → n<2^(j+1) → 0<Erdos1192.f_r (↑(B j)) r n)
    (hM : ∀ k≥j₀, moment (↑(through B (k+c))) r (2^k)≤C*(2:ℝ)^k*W (2^k)) :
    (∀ᶠ n in atTop, 0<Erdos1192.f_r (assembled B) r n) ∧
    ∀ x≥2^j₀, moment (assembled B) r x ≤ (2*C)*x*W (2*x) := by
  obtain ⟨hc,hm⟩ := dyadic_gluing B r c j₀ (fun k => C*(2:ℝ)^k*W (2^k)) hs hcover hM
  refine ⟨hc,?_⟩
  intro x hx
  have hxpos : 0<x := lt_of_lt_of_le (by positivity) hx
  have hp : (2:ℕ)^(Nat.log 2 x+1) ≤ 2*x := by
    rw [pow_succ,mul_comm]
    exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self 2 hxpos.ne')
  have hp' : (2:ℝ)^(Nat.log 2 x+1) ≤ 2*(x:ℝ) := by exact_mod_cast hp
  calc
    _ ≤ _ := hm x hx
    _ ≤ C*(2*(x:ℝ))*W (2*x) := by
      exact mul_le_mul (mul_le_mul_of_nonneg_left hp' hC) (hW hp) (hW₀ _) (by positivity)
    _ = _ := by ring

end Contribution.Erdos1192.Gluing

/- Lower moments of the Vandermonde lift. The ambient lift has r coordinates;
the additive energy counts s-term sums, with s strictly smaller than r. -/

namespace Contribution.Erdos1192

open scoped BigOperators Matrix

variable {K : Type*} [Field K]

abbrev MixedOrderMomentPairs (r : ℕ) {s : ℕ} (a b : Fin s → K) :=
  {c : (Fin s → K) × (Fin s → K) // ∀ j : Fin r,
    ∑ i, a i ^ (j : ℕ) * c.1 i = ∑ i, b i ^ (j : ℕ) * c.2 i}

/-- Count equal r-coordinate lifts of two s-term tuples with arbitrary repeated labels. -/
theorem card_MixedOrderMomentPairs (r : ℕ) {s : ℕ} (a b : Fin s → K) [Finite K] :
    Nat.card (MixedOrderMomentPairs r a b) = Nat.card K ^
      (2*s - min r (Nat.card (Set.range (Sum.elim a b)))) := by
  classical
  let t := Sum.elim a b
  let e : MixedOrderMomentPairs r a b ≃
      {c : Fin s ⊕ Fin s → K // ∀ j : Fin r, ∑ i, t i ^ (j : ℕ) * c i = 0} := {
    toFun := fun c => ⟨Sum.elim c.1.1 (fun i => -c.1.2 i), fun j => by
      simpa [t, Fintype.sum_sum_type, sub_eq_add_neg] using
        sub_eq_zero.mpr (c.2 j)⟩
    invFun := fun c => ⟨(fun i => c.1 (.inl i), fun i => -c.1 (.inr i)), fun j => by
      have h := c.2 j
      simp only [Fintype.sum_sum_type, t, Sum.elim_inl, Sum.elim_inr] at h
      simpa [← Finset.sum_neg_distrib] using eq_neg_of_add_eq_zero_left h⟩
    left_inv := by intro c; apply Subtype.ext; simp
    right_inv := by intro c; apply Subtype.ext; funext i; cases i <;> simp
  }
  rw [Nat.card_congr e, card_zero_moments]
  simp [t, two_mul]


/-- Exact lower-order energy of the lift as a sum over base collisions. -/
theorem card_mixedOrder_lift {B G : Type*} [Fintype B] [AddCommMonoid G] [DecidableEq G]
    [Fintype K] (g : B → G) (t : B → K) (r s : ℕ) :
    Nat.card (EqualSumPairs (energyLiftPoint g t r) s) =
      ∑ u : EqualSumPairs g s, Nat.card K ^
        (2*s - min r (Nat.card (Set.range (Sum.elim (t ∘ u.1.1) (t ∘ u.1.2))))) := by
  classical
  let e : EqualSumPairs (energyLiftPoint g t r) s ≃
      Σ u : EqualSumPairs g s, MixedOrderMomentPairs r (t ∘ u.1.1) (t ∘ u.1.2) := {
    toFun := fun v =>
      ⟨⟨(fun i => (v.1.1 i).1, fun i => (v.1.2 i).1), by
          simpa [Prod.fst_sum, energyLiftPoint] using congrArg Prod.fst v.2⟩,
       ⟨(fun i => (v.1.1 i).2, fun i => (v.1.2 i).2), fun j => by
          simpa [Prod.snd_sum, energyLiftPoint, Finset.sum_apply] using
            congrArg (fun a : G × (Fin r → K) => a.2 j) v.2⟩⟩
    invFun := fun z =>
      ⟨(fun i => (z.1.1.1 i, z.2.1.1 i), fun i => (z.1.1.2 i, z.2.1.2 i)), by
        apply Prod.ext
        · simpa [Prod.fst_sum, energyLiftPoint] using z.1.2
        · funext j
          simpa [Prod.snd_sum, energyLiftPoint, Finset.sum_apply] using z.2.2 j⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
  }
  rw [Nat.card_congr e, Nat.card_sigma]
  exact Finset.sum_congr rfl fun u _ => card_MixedOrderMomentPairs r _ _


/-- The base energy contracts by the factor q after normalization.
The additional summands come only from supports of size at most s. -/
theorem lowerMoment_support_bound {B G : Type*} [Fintype B] [AddCommMonoid G]
    [DecidableEq G] [Fintype K] (g : B → G) (t : B → K) (ht : Function.Injective t)
    {r s : ℕ} (hs : 0 < s) (hr : s < r) :
    Nat.card (EqualSumPairs (energyLiftPoint g t r) s) ≤
      Nat.card (EqualSumPairs g s) * Nat.card K ^ (s-1) +
        Nat.card K ^ s * ∑ d ∈ Finset.range (s+1),
          Nat.card B ^ d * d ^ (2*s) * Nat.card K ^ (s-d) := by
  classical
  let d (u : EqualSumPairs g s) := Nat.card (Set.range (Sum.elim u.1.1 u.1.2))
  let q := Nat.card K
  have lab (u : EqualSumPairs g s) :
      Nat.card (Set.range (Sum.elim (t ∘ u.1.1) (t ∘ u.1.2))) = d u := by
    let f := Sum.elim u.1.1 u.1.2
    have hc : Sum.elim (t ∘ u.1.1) (t ∘ u.1.2) = t ∘ f := by funext i; cases i <;> rfl
    rw [hc, Set.range_comp]
    exact ht.injOn.ncard_image
  have piece (u : EqualSumPairs g s) :
      q^(2*s-min r (d u)) ≤ q^(s-1) +
        q^s * (∑ k ∈ Finset.range (s+1), if d u=k then q^(s-k) else 0) := by
    by_cases h : d u ≤ s
    · have h' : d u < s+1 := by omega
      simp [h']
      rw [← pow_add]
      have hsum : 2*s-min r (d u) = s+(s-d u) := by omega
      rw [hsum]
      omega
    · have hp : q ^ (2*s-min r (d u)) ≤ q^(s-1) :=
        Nat.pow_le_pow_right (show 0<q from Nat.card_pos) (by omega)
      exact hp.trans (Nat.le_add_right _ _)
  rw [card_mixedOrder_lift]
  simp_rw [lab]
  calc
    _ ≤ ∑ u : EqualSumPairs g s, (q^(s-1) + q^s *
          (∑ k ∈ Finset.range (s+1), if d u=k then q^(s-k) else 0)) :=
      Finset.sum_le_sum fun u _ => piece u
    _ = Nat.card (EqualSumPairs g s) * q^(s-1) + q^s *
        (∑ k ∈ Finset.range (s+1), ∑ u : EqualSumPairs g s,
          if d u=k then q^(s-k) else 0) := by
      rw [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_comm]
      simp [Nat.card_eq_fintype_card]
    _ ≤ _ := by
      apply Nat.add_le_add_left
      apply Nat.mul_le_mul_left
      apply Finset.sum_le_sum
      intro k _
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      have h := card_equalSums_fixed_support_le g s k
      have hh : (Finset.univ.filter (fun u : EqualSumPairs g s => d u = k)).card ≤
          Nat.card B ^ k * k ^ (2*s) := by
        simpa only [Nat.card_eq_fintype_card, Fintype.card_subtype, d] using h
      exact Nat.mul_le_mul_right _ hh

/-- An explicit uniform remainder valid for every ambient dimension above s. -/
theorem lowerMoment_one_step {B G : Type*} [Fintype B] [AddCommMonoid G]
    [DecidableEq G] [Fintype K] (g : B → G) (t : B → K) (ht : Function.Injective t)
    {r s : ℕ} (hs : 0 < s) (hr : s < r) (N M C : ℕ) (hM : 0 < M) (hC : 0 < C)
    (hB : Nat.card B ≤ M*N) (hK : Nat.card K ≤ C*N) :
    Nat.card (EqualSumPairs (energyLiftPoint g t r) s) ≤
      Nat.card (EqualSumPairs g s) * Nat.card K ^ (s-1) +
        ((s+1)*(M^s*C^s*s^(2*s))) * (N*Nat.card K)^s := by
  apply (lowerMoment_support_bound g t ht hs hr).trans
  apply Nat.add_le_add_left
  have hsum : (∑ d ∈ Finset.range (s+1),
      Nat.card B ^ d * d ^ (2*s) * Nat.card K ^ (s-d)) ≤
      ((s+1)*(M^s*C^s*s^(2*s))) * N^s := by
    calc
      _ ≤ ∑ _d ∈ Finset.range (s+1), (M^s * C^s * s^(2*s)) * N^s := by
        apply Finset.sum_le_sum
        intro d hd
        have hds : d ≤ s := Nat.le_of_lt_succ (Finset.mem_range.mp hd)
        calc
          _ ≤ (M*N)^d * s^(2*s) * (C*N)^(s-d) :=
            Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_left hB _) (Nat.pow_le_pow_left hds _))
              (Nat.pow_le_pow_left hK _)
          _ = (M^d * C^(s-d) * s^(2*s)) * (N^d * N^(s-d)) := by rw [mul_pow,mul_pow]; ring
          _ ≤ _ := by
            rw [← pow_add, Nat.add_sub_of_le hds]
            exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul
              (Nat.pow_le_pow_right hM hds) (Nat.pow_le_pow_right hC (Nat.sub_le _ _))))
      _ = _ := by simp [Nat.mul_assoc]
  calc
    _ ≤ Nat.card K ^ s * (((s+1)*(M^s*C^s*s^(2*s))) * N^s) :=
      Nat.mul_le_mul_left _ hsum
    _ = _ := by rw [mul_pow]; ring

/-- The normalized s-fold additive energy contracts by the inverse field size
up to a uniform additive constant. -/
theorem normalized_lowerMoment_contraction {B G : Type*} [Fintype B] [AddCommMonoid G]
    [DecidableEq G] [Fintype K] (g : B → G) (t : B → K) (ht : Function.Injective t)
    {r s : ℕ} (hs : 0 < s) (hr : s < r) (N M C : ℕ) (hN : 0 < N)
    (hM : 0 < M) (hC : 0 < C) (hB : Nat.card B ≤ M*N) (hK : Nat.card K ≤ C*N) :
    (Nat.card (EqualSumPairs (energyLiftPoint g t r) s) : ℝ) / ((N:ℝ)*Nat.card K)^s ≤
      (Nat.card (EqualSumPairs g s) : ℝ) / (N:ℝ)^s / Nat.card K +
        ((s:ℝ)+1)*(M^s*C^s*(s:ℝ)^(2*s)) := by
  let q : ℝ := Nat.card K
  let E : ℝ := Nat.card (EqualSumPairs g s)
  let D : ℝ := ((s:ℝ)+1)*(M^s*C^s*(s:ℝ)^(2*s))
  have hq : 0 < q := by dsimp [q]; exact_mod_cast (Nat.card_pos (α := K))
  have hn : (0:ℝ) < N := by exact_mod_cast hN
  have hp : q^s = q^(s-1)*q := by
    conv_lhs => rw [show s = (s-1)+1 by omega, pow_succ]
  change _ / ((N:ℝ)*q)^s ≤ E/(N:ℝ)^s/q+D
  apply (div_le_iff₀ (by positivity)).mpr
  calc
    _ ≤ E*q^(s-1)+D*((N:ℝ)*q)^s := by
      dsimp [E,q,D]
      exact_mod_cast lowerMoment_one_step g t ht hs hr N M C hM hC hB hK
    _ = _ := by
      rw [mul_pow, hp]
      field_simp

/-- Iteration of the normalized one-step bound stays bounded independently of
the number of lifts, since every field used has order at least two. -/
theorem uniform_lowerMoment_tower (energy q : ℕ → ℝ) (D : ℝ)
    (hE : ∀ j, 0 ≤ energy j) (hq : ∀ j, 2 ≤ q j)
    (hstep : ∀ j, energy (j+1) ≤ energy j / q j + D) (j : ℕ) :
    energy j ≤ max (energy 0) (2*D) := by
  induction j with
  | zero => exact le_max_left _ _
  | succ j ih =>
    have hdiv : energy j / q j ≤ energy j / 2 :=
      div_le_div_of_nonneg_left (hE j) (by norm_num) (hq j)
    have hD := le_max_right (energy 0) (2*D)
    linarith [hstep j]

end Contribution.Erdos1192

/- Exact correlation of two indexed families of differences under a uniformly
chosen nonzero field multiplier. For tuple differences the zero fibers are the
additive energies of the two sets. -/

namespace Contribution.Erdos1192.Dilation

open scoped BigOperators

variable {K I J : Type*} [Field K] [Fintype K] [DecidableEq K]

/-- Every pair of nonzero differences matches under exactly one multiplier.
A pair of zeros matches under every nonzero multiplier. -/
theorem count_matching_multipliers (x y : K) :
    (∑ a ∈ Finset.univ.erase (0:K), if a*x=y then 1 else 0 : ℕ) =
      (Fintype.card K - 1) * (if x=0 then 1 else 0) * (if y=0 then 1 else 0) +
        (if x=0 then 0 else 1) * (if y=0 then 0 else 1) := by
  by_cases hx : x=0
  · subst x
    by_cases hy : y=0 <;> simp [hy, eq_comm]
  · have h (a : K) : a*x=y ↔ a=y/x := (eq_div_iff hx).symm
    by_cases hy : y=0 <;> simp [h,hx,hy]

/-- The sum of the mixed collision counts over all nonzero dilations. To obtain
the uniform average, divide by the number q-1 of such dilations. Applied to
the modular differences of ordered new and old tuples, the first two zero
counts are exactly the respective energies. -/
theorem sum_mixed_collisions (S : Finset I) (T : Finset J) (f : I → K) (g : J → K) :
    (∑ a ∈ Finset.univ.erase (0:K), ∑ i ∈ S, ∑ j ∈ T,
      if a*(f i)=g j then 1 else 0 : ℕ) =
    (Fintype.card K - 1) * (∑ i ∈ S, if f i=0 then 1 else 0) *
        (∑ j ∈ T, if g j=0 then 1 else 0) +
      (∑ i ∈ S, if f i=0 then 0 else 1) * (∑ j ∈ T, if g j=0 then 0 else 1) := by
  classical
  calc
    _ = ∑ i ∈ S, ∑ j ∈ T, ∑ a ∈ Finset.univ.erase (0:K),
        if a*(f i)=g j then 1 else 0 := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_comm]
    _ = _ := by
      simp_rw [count_matching_multipliers,Finset.sum_add_distrib]
      simp only [← Finset.mul_sum, ← Finset.sum_mul]

end Contribution.Erdos1192.Dilation

/- A uniform finite-space estimate for rare large representation counts.
Split a count into an early part bounded in supremum, a middle part controlled
in square mean and a late part controlled in absolute mean. The same pointwise
inequality bounds the weak square tail and the second moment in a finite band. -/

namespace Contribution.Erdos1192.WeakTail

open scoped BigOperators

variable {Ω : Type*} [Fintype Ω]

/-- Expectation with respect to the uniform distribution on the finite sample space. -/
noncomputable def mean (f : Ω → ℝ) : ℝ := (∑ w, f w) / Fintype.card Ω

/-- Proportion of the samples on which the count reaches a given threshold. -/
noncomputable def tailProbability (R : Ω → ℝ) (t : ℝ) : ℝ := by
  classical
  exact ((Finset.univ.filter (fun w => t ≤ R w)).card : ℝ) / Fintype.card Ω

private theorem mean_mono {f g : Ω → ℝ} (h : ∀ w, f w ≤ g w) : mean f ≤ mean g :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum fun w _ => h w) (Nat.cast_nonneg _)

private theorem mean_mul (c : ℝ) (f : Ω → ℝ) :
    mean (fun w => c*f w) = c*mean f := by
  simp only [mean,← Finset.mul_sum,mul_div_assoc]

private theorem mean_sum {I : Type*} (S : Finset I) (f : I → Ω → ℝ) :
    mean (fun w => ∑ i ∈ S, f i w) = ∑ i ∈ S, mean (f i) := by
  unfold mean
  rw [Finset.sum_comm,Finset.sum_div]

/-- A pointwise bound on a clipped high count. The early part only needs an upper bound. -/
theorem clipped_pointwise (t U R E M L : ℝ) (ht : 0 ≤ t) (hU : t ≤ U)
    (hR : R ≤ E+M+L) (hE : E ≤ t/3) :
    (if t ≤ R then (min R U)^2 else 0) ≤ 9*M^2+3*U*|L| := by
  have hU₀ := ht.trans hU
  split_ifs with h
  · have hz : 0 ≤ min R U := le_min (ht.trans h) hU₀
    by_cases hm : R ≤ 3*|M|
    · have hsq := mul_self_le_mul_self hz ((min_le_left R U).trans hm)
      nlinarith [sq_abs M, mul_nonneg hU₀ (abs_nonneg L)]
    · have hl : R ≤ 3*|L| := by linarith [le_abs_self M,le_abs_self L]
      have hp := mul_le_mul ((min_le_left R U).trans hl) (min_le_right R U) hz
        (mul_nonneg (by norm_num : (0:ℝ)≤3) (abs_nonneg L))
      nlinarith [sq_nonneg M]
  · positivity

/-- On [t,U] this bounds the actual truncated second moment and also charges
each sample above U the fixed amount U squared. -/
theorem clipped_band (R E M L : Ω → ℝ) (t U : ℝ) (ht : 0 ≤ t) (hU : t ≤ U)
    (hR : ∀ w, R w ≤ E w+M w+L w) (hE : ∀ w, E w ≤ t/3) :
    mean (fun w => if t ≤ R w then (min (R w) U)^2 else 0) ≤
      9 * mean (fun w => (M w)^2) + 3*U*mean (fun w => |L w|) := by
  refine (mean_mono (fun w => clipped_pointwise t U _ _ _ _ ht hU (hR w) (hE w))).trans_eq ?_
  unfold mean
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum]
  ring

/-- The nonasymptotic weak-L² tail estimate for an arbitrary threshold. -/
theorem weak_tail (R E M L : Ω → ℝ) (t : ℝ) (ht : 0 ≤ t)
    (hR : ∀ w, R w ≤ E w+M w+L w) (hE : ∀ w, E w ≤ t/3) :
    t^2 * tailProbability R t ≤
      9 * mean (fun w => (M w)^2) + 3*t*mean (fun w => |L w|) := by
  classical
  apply le_trans _ (clipped_band R E M L t t ht le_rfl hR hE)
  apply le_of_eq
  have hp (w : Ω) : (if t ≤ R w then (min (R w) t)^2 else 0) =
      (if t ≤ R w then t^2 else 0) := by
    by_cases h : t ≤ R w <;> simp [h]
  simp_rw [hp]
  simp [tailProbability,mean,← Finset.sum_filter,mul_div_assoc,mul_comm]

/-- The square mean of a whole middle band follows from the individual
increment bounds even without invoking orthogonality. -/
theorem middle_mean {I : Type*} (S : Finset I) (D : I → Ω → ℝ) :
    mean (fun w => (∑ i ∈ S, D i w)^2) ≤
      (S.card:ℝ) * ∑ i ∈ S, mean (fun w => (D i w)^2) := by
  refine (mean_mono (fun w => sq_sum_le_card_mul_sum_sq (s:=S) (f:=fun i => D i w))).trans_eq ?_
  rw [mean_mul,mean_sum]

/-- The final band's absolute mean is bounded by the sum of the individual absolute means. -/
theorem late_mean {I : Type*} (S : Finset I) (D : I → Ω → ℝ) :
    mean (fun w => |∑ i ∈ S, D i w|) ≤ ∑ i ∈ S, mean (fun w => |D i w|) := by
  exact (mean_mono (fun w => Finset.abs_sum_le_sum_abs (fun i => D i w) S)).trans_eq (mean_sum _ _)


/-- Successive signed differences of the nonnegative integral representation counts. -/
def countStep (R : ℕ → Ω → ℕ) (i : ℕ) (w : Ω) : ℝ := (R (i+1) w : ℝ) - R i w

omit [Fintype Ω] in
private theorem telescopes (R : ℕ → Ω → ℕ) (a b : ℕ) (w : Ω) :
    (∑ i ∈ Finset.range b, countStep R (a+i) w) = (R (a+b) w:ℝ)-R a w := by
  simpa only [countStep,Nat.add_assoc,Nat.add_zero] using
    Finset.sum_range_sub (fun i => (R (a+i) w:ℝ)) b

/-- A direct use for natural-valued finite martingale counts on a common sample
space. Cut after a early steps and b middle steps, then take c late steps.
The middle mean-square bound is per increment. The late hypothesis is the sum
of the individual first moments times the upper endpoint U. -/
theorem count_tower_clipped (R : ℕ → Ω → ℕ) (a b c : ℕ) (t U V W : ℝ)
    (ht : 0 ≤ t) (hU : t ≤ U) (early : ∀ w, (R a w : ℝ) ≤ t/3)
    (middle : ∀ i < b, mean (fun w => (countStep R (a+i) w)^2) ≤ V)
    (late : U * (∑ i ∈ Finset.range c,
      mean (fun w => |countStep R (a+b+i) w|)) ≤ W) :
    mean (fun w => if t ≤ (R (a+b+c) w:ℝ) then (min (R (a+b+c) w:ℝ) U)^2 else 0)
      ≤ 9 * (b:ℝ)^2 * V + 3*W := by
  let M (w : Ω) := ∑ i ∈ Finset.range b, countStep R (a+i) w
  let L (w : Ω) := ∑ i ∈ Finset.range c, countStep R (a+b+i) w
  have split (w : Ω) : (R (a+b+c) w:ℝ) ≤ R a w + M w + L w := by
    dsimp [M,L]
    rw [telescopes,telescopes]
    linarith
  have hmid : mean (fun w => (M w)^2) ≤ (b:ℝ)^2*V := by
    calc
      _ ≤ (b:ℝ)* ∑ i ∈ Finset.range b, mean (fun w => (countStep R (a+i) w)^2) := by
        simpa only [Finset.card_range] using
          middle_mean (Finset.range b) (fun i => countStep R (a+i))
      _ ≤ (b:ℝ) * ∑ _i ∈ Finset.range b, V :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i hi => middle i (Finset.mem_range.mp hi))
          (Nat.cast_nonneg _)
      _ = _ := by simp [sq,mul_assoc]
  have hlate : U*mean (fun w => |L w|) ≤ W := by
    exact (mul_le_mul_of_nonneg_left (late_mean (Finset.range c) (fun i => countStep R (a+b+i)))
      (ht.trans hU)).trans late
  have h := clipped_band (fun w => (R (a+b+c) w:ℝ)) (fun w => (R a w:ℝ)) M L t U ht hU split early
  linarith

/-- With U=t the same three increment hypotheses give the literal weak-L²
inequality for the final natural-valued representation count. -/
theorem count_tower_weak_tail (R : ℕ → Ω → ℕ) (a b c : ℕ) (t V W : ℝ)
    (ht : 0 ≤ t) (early : ∀ w, (R a w : ℝ) ≤ t/3)
    (middle : ∀ i < b, mean (fun w => (countStep R (a+i) w)^2) ≤ V)
    (late : t * (∑ i ∈ Finset.range c,
      mean (fun w => |countStep R (a+b+i) w|)) ≤ W) :
    t^2 * tailProbability (fun w => (R (a+b+c) w:ℝ)) t ≤ 9*(b:ℝ)^2*V + 3*W := by
  classical
  apply le_trans _ (count_tower_clipped R a b c t t V W ht le_rfl early middle late)
  apply le_of_eq
  have hp (w : Ω) : (if t ≤ (R (a+b+c) w:ℝ) then (min (R (a+b+c) w:ℝ) t)^2 else 0) =
      (if t ≤ (R (a+b+c) w:ℝ) then t^2 else 0) := by
    by_cases h : t ≤ (R (a+b+c) w:ℝ) <;> simp [h]
  simp_rw [hp]
  simp [tailProbability,mean,← Finset.sum_filter,mul_div_assoc,mul_comm]


/-- For counts with a zero-mean difference on each old-count fiber, the
mean square of the difference equals the increase in the mean square count. -/
theorem count_variance_step (X Y : Ω → ℕ)
    (centered : ∀ v : ℕ, ∑ w ∈ Finset.univ.filter (fun w => X w=v),
      ((Y w:ℝ)-X w) = 0) :
    mean (fun w => ((Y w:ℝ)-X w)^2) =
      mean (fun w => (Y w:ℝ)^2) - mean (fun w => (X w:ℝ)^2) := by
  classical
  have hoff : (∑ w, (X w:ℝ)*((Y w:ℝ)-X w)) = 0 := by
    rw [← Finset.sum_fiberwise_of_maps_to (fun w => Finset.mem_image_of_mem X (a:=w))]
    apply Finset.sum_eq_zero
    intro v _
    calc
      _ = ∑ w ∈ Finset.univ.filter (fun w => X w=v), (v:ℝ)*((Y w:ℝ)-X w) := by
        apply Finset.sum_congr rfl
        intro w hw
        rw [(Finset.mem_filter.mp hw).2]
      _ = 0 := by rw [← Finset.mul_sum,centered,mul_zero]
  have h (w : Ω) : ((Y w:ℝ)-X w)^2 = (Y w:ℝ)^2-(X w:ℝ)^2-2*((X w:ℝ)*((Y w:ℝ)-X w)) := by ring
  unfold mean
  simp_rw [h]
  rw [Finset.sum_sub_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,hoff]
  ring

/-- For a positive count martingale the middle hypothesis can be read directly
from the increases in normalized additive energy. The centering premise
states the finite conditional-mean identity on every old-count fiber. -/
theorem martingale_count_tail (R : ℕ → Ω → ℕ) (a b c : ℕ) (t V W : ℝ)
    (ht : 0 ≤ t) (early : ∀ w, (R a w:ℝ) ≤ t/3)
    (centered : ∀ i < b, ∀ v : ℕ, ∑ w ∈ Finset.univ.filter (fun w => R (a+i) w=v),
      countStep R (a+i) w = 0)
    (energy : ∀ i < b, mean (fun w => (R (a+i+1) w:ℝ)^2) -
      mean (fun w => (R (a+i) w:ℝ)^2) ≤ V)
    (late : t * (∑ i ∈ Finset.range c, mean (fun w => |countStep R (a+b+i) w|)) ≤ W) :
    t^2 * tailProbability (fun w => (R (a+b+c) w:ℝ)) t ≤ 9*(b:ℝ)^2*V + 3*W := by
  apply count_tower_weak_tail _ _ _ _ _ _ _ ht early _ late
  intro i hi
  exact (count_variance_step (R (a+i)) (R (a+i+1)) (centered i hi)).le.trans (energy i hi)

end Contribution.Erdos1192.WeakTail

namespace Contribution.Erdos1192.Gluing

open Filter
open scoped Asymptotics BigOperators

/-- Sufficient dyadic hypotheses for the exact fixed-order conclusion of 1192.
The finite moment bound must include tuples using more than one stage. -/
theorem linear_basis_of_dyadic (B : ℕ → Finset ℕ) (r c j₀ : ℕ) (C : ℝ)
    (hC : 0 ≤ C) (hs : ∀ j, ∀ m ∈ B j, 2^j ≤ 2^c*m)
    (hc : ∀ j ≥ j₀, ∀ n : ℕ, 2^j ≤ n → n < 2^(j+1) → 0 < Erdos1192.f_r (↑(B j)) r n)
    (hm : ∀ k ≥ j₀, moment (↑(through B (k+c))) r (2^k) ≤ C*(2:ℝ)^k) :
    ∃ A : Set ℕ, (∀ᶠ n in atTop, Erdos1192.f_r A r n > 0) ∧
        (fun x : ℕ => ∑ n ∈ Finset.range (x+1), (Erdos1192.f_r A r n : ℝ)^2) =O[atTop]
          (fun x : ℕ => (x:ℝ)) := by
  obtain ⟨cover,bound⟩ := weighted_gluing B r c j₀ C (fun _ => 1) hC
    monotone_const (fun _ => zero_le_one) hs hc (by simpa using hm)
  refine ⟨assembled B,cover,Asymptotics.IsBigO.of_bound (2*C) ?_⟩
  filter_upwards [eventually_ge_atTop (2^j₀)] with x hx
  have hn : 0 ≤ moment (assembled B) r x := Finset.sum_nonneg fun _ _ => sq_nonneg _
  change ‖moment (assembled B) r x‖ ≤ 2*C*‖(x:ℝ)‖
  simpa [Real.norm_eq_abs,abs_of_nonneg hn] using bound x hx

end Contribution.Erdos1192.Gluing
