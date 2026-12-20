import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Ring
import Mathlib.Data.Real.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! A way to extend an Erdős 287 exclusion interval beyond a pair of missing
denominators. Charge the whole tail for denominators that cannot occur. -/

namespace Contribution.Erdos287Tail

open Finset

/-- Same formula as `Erdos287.max_gap` in the pinned problem. -/
def maxGap (k : ℕ) (s : Fin k → ℕ) : ℕ :=
  univ.sup (fun i : Fin (k-1) =>
    s ⟨i.val+1, by omega⟩ - s ⟨i.val, by omega⟩)

/-- With jumps at most two, the first entry above q has no predecessor
if q and q-1 are forbidden. Thus every term lies above q. -/
theorem above_pair {k q : ℕ} {s : Fin k → ℕ} (hs : StrictMono s)
    (holes : ∀ i, s i ≠ q - 1 ∧ s i ≠ q)
    (reaches : ∃ i, q < s i) (hgap : maxGap k s < 3) :
    ∀ i, q < s i := by
  let B := univ.filter (fun i => q < s i)
  obtain ⟨i, hi⟩ := reaches
  have hn : B.Nonempty := ⟨i, mem_filter.mpr ⟨mem_univ _, hi⟩⟩
  let j := B.min' hn
  have hj : q < s j := (mem_filter.mp (B.min'_mem hn)).2
  have first : j.val = 0 := by
    by_contra h
    let u : Fin k := ⟨j.val - 1, by omega⟩
    have hu : u < j := Fin.lt_def.mpr (by dsimp [u]; omega)
    have low : s u ≤ q := by
      by_contra! hh
      exact hu.not_ge (B.min'_le u (mem_filter.mpr ⟨mem_univ _, hh⟩))
    let v : Fin (k-1) := ⟨j.val - 1, by omega⟩
    have step : s j - s u ≤ maxGap k s := by
      have eq : (⟨v.val+1, by omega⟩ : Fin k) = j :=
        Fin.ext (by dsimp [v]; omega)
      unfold maxGap
      have bound := Finset.le_sup (f := fun t : Fin (k-1) =>
        s ⟨t.val+1, by omega⟩ - s ⟨t.val, by omega⟩) (mem_univ v)
      rw [eq] at bound
      exact bound
    obtain ⟨h₁, h₂⟩ := holes u
    omega
  intro t
  exact hj.trans_le (hs.monotone (Fin.le_def.mpr (by omega)))

/-- If a set E of forbidden values is in the tail, the tail needs at least
one unit of reciprocal mass in addition to the mass of E. -/
theorem tail_budget {k q U : ℕ} {s : Fin k → ℕ} (hs : StrictMono s)
    (hone : ∑ i, 1 / (s i : ℝ) = 1)
    (lo : ∀ i, q < s i) (hi : ∀ i, s i ≤ U)
    (E : Finset ℕ) (he : E ⊆ Ioc q U) (miss : ∀ i, s i ∉ E) :
    1 + (∑ n ∈ E, 1 / (n : ℝ)) ≤ ∑ n ∈ Ioc q U, 1 / (n : ℝ) := by
  let A := univ.image s
  have sub : A ⊆ Ioc q U := by
    intro n hn
    obtain ⟨i, _, rfl⟩ := mem_image.mp hn
    exact mem_Ioc.mpr ⟨lo i, hi i⟩
  have hd : Disjoint A E := by
    apply disjoint_left.mpr
    intro n hn
    obtain ⟨i, _, rfl⟩ := mem_image.mp hn
    exact miss i
  have mass : (∑ n ∈ A, 1 / (n : ℝ)) = 1 := by
    unfold A
    rw [sum_image hs.injective.injOn, hone]
  conv_lhs =>
    lhs
    rw [← mass]
  rw [← sum_union hd]
  exact sum_le_sum_of_subset_of_nonneg (union_subset sub he) (fun _ _ _ => by positivity)

/-- A solver can pass just a count of the forbidden tail denominators.
The proof supplies the order argument and all reciprocal-sum bookkeeping. -/
theorem gap_of_removed_count {k q U : ℕ} {s : Fin k → ℕ} (hs : StrictMono s)
    (hone : ∑ i, 1 / (s i : ℝ) = 1) (hi : ∀ i, s i ≤ U)
    (holes : ∀ i, s i ≠ q - 1 ∧ s i ≠ q) (reaches : ∃ i, q < s i)
    (E : Finset ℕ) (he : E ⊆ Ioc q U) (miss : ∀ i, s i ∉ E)
    (short : (∑ n ∈ Ioc q U, 1 / (n : ℝ)) < 1 + E.card * (1 / (U : ℝ))) :
    3 ≤ maxGap k s := by
  by_contra! hgap
  have hb := tail_budget hs hone (above_pair hs holes reaches hgap) hi E he miss
  have cost : (E.card : ℝ) * (1 / (U : ℝ)) ≤ ∑ n ∈ E, 1 / (n : ℝ) := by
    calc
      _ = ∑ _n ∈ E, 1 / (U : ℝ) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ _ := by
        apply sum_le_sum
        intro n hn
        have h := mem_Ioc.mp (he hn)
        have hp : 0 < n := by omega
        exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by exact_mod_cast h.2)
  exact (not_lt_of_ge ((add_le_add_right cost 1).trans hb)) short

/-- A prime with a small enough cofactor range cannot divide a denominator.
L can be any positive common multiple of the possible cofactors. -/
def Excluded (U d : ℕ) : Prop :=
  ∃ p L : ℕ, Nat.Prime p ∧ p ∣ d ∧ 0 < L ∧
    (∀ j ∈ Icc 1 (U / p), j ∣ L) ∧ (∑ j ∈ Icc 1 (U / p), L / j) < p

/-- Clear the denominators not divisible by p separately. The chosen
cofactors must then contribute a positive multiple of p. -/
theorem avoids {k U : ℕ} {s : Fin k → ℕ} (hs : StrictMono s)
    (pos : ∀ i, 0 < s i) (hi : ∀ i, s i ≤ U)
    (hone : ∑ i, 1 / (s i : ℝ) = 1) (m : Fin k) : ¬ Excluded U (s m) := by
  rintro ⟨p, L, hp, hm, hL, hd, ht⟩
  let A := univ.filter (fun i => p ∣ s i)
  let B := univ.filter (fun i => ¬ p ∣ s i)
  let D := ∏ i ∈ B, s i
  let t (i : Fin k) := s i / p
  have key (i : Fin k) (hi' : i ∈ A) : p * t i = s i :=
    Nat.mul_div_cancel' (mem_filter.mp hi').2
  have mem (i : Fin k) (hi' : i ∈ A) : t i ∈ Icc 1 (U / p) := by
    apply mem_Icc.mpr
    constructor
    · have hpos := pos i
      have h := key i hi'
      by_contra! hz
      rw [show t i = 0 by omega, Nat.mul_zero] at h
      omega
    · exact Nat.div_le_div_right (hi i)
  have hinj : Set.InjOn t A := by
    intro i hi' j hj heq
    apply hs.injective
    rw [← key i hi', ← key j hj, heq]
  let C := ∑ i ∈ A, L / t i
  have upper : C < p := by
    have sub : A.image t ⊆ Icc 1 (U / p) := by
      intro j hj
      obtain ⟨i, hi', rfl⟩ := mem_image.mp hj
      exact mem i hi'
    have h := sum_le_sum_of_subset_of_nonneg sub (f := fun j => L / j)
      (fun _ _ _ => Nat.zero_le _)
    rw [sum_image hinj] at h
    exact h.trans_lt ht
  have lower : 0 < C := by
    have hma : m ∈ A := mem_filter.mpr ⟨mem_univ _, hm⟩
    have hpos : 0 < L / t m :=
      Nat.div_pos (Nat.le_of_dvd hL (hd _ (mem m hma))) (mem_Icc.mp (mem m hma)).1
    exact hpos.trans_le (single_le_sum (f := fun i => L / t i)
      (fun _ _ => Nat.zero_le _) hma)
  have aux (i : Fin k) (b : ℕ) (hb : b * s i = p*D*L) :
      ((p*D*L : ℕ) : ℝ) * (1 / (s i : ℝ)) = (b : ℝ) := by
    have hp' : (0 : ℝ) < (s i : ℝ) := by exact_mod_cast pos i
    rw [← mul_div_assoc, mul_one, div_eq_iff hp'.ne']
    exact_mod_cast hb.symm
  have cleared :
      p*D*L = D*C + p * (∑ i ∈ B, L * (D / s i)) := by
    apply Nat.cast_injective (R := ℝ)
    unfold C
    rw [Finset.mul_sum, Finset.mul_sum, Nat.cast_add, Nat.cast_sum, Nat.cast_sum]
    calc
      _ = ((p*D*L : ℕ) : ℝ) * (∑ i, 1 / (s i : ℝ)) := by rw [hone, mul_one]
      _ = _ := by
        rw [← sum_filter_add_sum_filter_not univ (fun i => p ∣ s i),
          mul_add, Finset.mul_sum, Finset.mul_sum]
        congr 1
        · apply sum_congr rfl
          intro i hi'
          apply aux
          calc
            _ = p*D*(t i * (L / t i)) := by rw [← key i hi']; ring
            _ = _ := by rw [Nat.mul_div_cancel' (hd _ (mem i hi'))]
        · apply sum_congr rfl
          intro i hi'
          apply aux
          have hdiv : s i ∣ D := Finset.dvd_prod_of_mem s hi'
          calc
            _ = p*(s i * (D / s i))*L := by ring
            _ = _ := by rw [Nat.mul_div_cancel' hdiv]
  have notD : ¬ p ∣ D := hp.prime.not_dvd_finsetProd
    (fun _ hi' => (mem_filter.mp hi').2)
  have div : p ∣ D*C := by
    have h : p ∣ p * D * L := dvd_mul_of_dvd_left (dvd_mul_right _ _) _
    rw [cleared] at h
    exact (Nat.dvd_add_left (dvd_mul_right p _)).mp h
  exact (Nat.not_le_of_lt upper) (Nat.le_of_dvd lower ((hp.dvd_mul.mp div).resolve_left notD))

/-- A directly applicable version. The only inputs about missing denominators
are now arithmetic certificates independent of the candidate list. -/
theorem gap_of_prime_certificates {k q U : ℕ} {s : Fin k → ℕ}
    (hs : StrictMono s) (pos : ∀ i, 0 < s i)
    (hone : ∑ i, 1 / (s i : ℝ) = 1) (hi : ∀ i, s i ≤ U)
    (pair : Excluded U (q-1) ∧ Excluded U q) (reaches : ∃ i, q < s i)
    (E : Finset ℕ) (he : E ⊆ Ioc q U) (cert : ∀ d ∈ E, Excluded U d)
    (short : (∑ n ∈ Ioc q U, 1 / (n : ℝ)) < 1 + E.card * (1 / (U : ℝ))) :
    3 ≤ maxGap k s := by
  have miss := avoids hs pos hi hone
  exact gap_of_removed_count hs hone hi
    (fun i => ⟨fun eq => miss i (eq.symm ▸ pair.1), fun eq => miss i (eq.symm ▸ pair.2)⟩)
    reaches E he (fun i h => miss i (cert _ h)) short

end Contribution.Erdos287Tail
