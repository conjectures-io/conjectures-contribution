/-
Copyright 2026 Vasily Psykovsky
SPDX-License-Identifier: Apache-2.0

The definition of f below is from Copyright 2026 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0. See apache-2.0.txt.
The declaration is reproduced under a new namespace. The rest of the development
is independent of the upstream proof placeholder.

An inverse theorem for the power-sum bound in Erdős 323(ii).
`Contribution.Erdos323ii.f` repeats verbatim the definition `Erdos323.f` of Formal Conjectures
(FormalConjectures/ErdosProblems/323.lean, Apache-2.0), so the two agree by `rfl`.
Prepared with substantial AI assistance. See sources.md for sources and intended use.
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Data.Set.Card
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Int.Interval
import Mathlib.Data.Nat.Sqrt
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Order.Filter.FilterProduct
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.RingTheory.Localization.FractionRing

/-!
# An inverse theorem for Erdős 323(ii)

* `inverse_323`: failure forces a single family of superlinear signed slices.
* `Uniform.obstruction_iff`: a criterion valid for any finite polynomial map, domains
  depending on scale and arbitrary integer budgets.
* `Uniform.uniform_sections`: on that family, *every* proper section from a fixed
  polynomial span has only budget-order size, uniformly over varying coefficients.

The only count used from the target is its definition. The proof first reduces bounding all
collisions to slice bounds by maximal blocks, including exceptional collisions.
It then extracts witnesses preserving the growth rate, marks their defining equations
and descends polynomial obstructions on all marked powers. No geometric conjecture
or unproved counting estimate enters the inverse theorem.
-/

open Filter Finset
open scoped Asymptotics

namespace Contribution.Erdos323ii

noncomputable def f (k m x : ℕ) : ℕ :=
  { n : ℕ | n ≤ x ∧ ∃ (v : Fin m → ℕ), n = ∑ i, v i ^ k }.ncard

section Counting

variable {ι : Type} [Fintype ι] [DecidableEq ι] {P m C D : ℕ}

def proj (I : Finset ι) (x : ι → Fin P) : I → Fin P := fun i => x i.val

def Live (G : (ι → ℕ) → Prop) (I : Finset ι) (x : ι → Fin P) :=
  ∃ z, G z ∧ ∀ i ∈ I, z i = (x i).val

def Lines (G : (ι → ℕ) → Prop) (D : ℕ) :=
  ∀ z, G z → ∀ i : ι, ∀ P : ℕ, ∃ B : Finset (Fin P), B.card ≤ D ∧
    ∀ t : Fin P, t ∉ B → G (Function.update z i t.val)

open scoped Classical in
def Slices (X : Finset (ι → Fin P)) (m C : ℕ) (G : (ι → ℕ) → Prop) :=
  ∀ I : Finset ι, I.card = m+1 → ∀ a : ↥(Iᶜ) → Fin P,
    (X.filter fun x => Live G I x ∧ proj Iᶜ x = a).card ≤ C * P

omit [Fintype ι] in
lemma by_projection (Y : Finset (ι → Fin P)) (I : Finset ι) (M : ℕ)
    (h : ∀ a : I → Fin P, (Y.filter fun x => proj I x = a).card ≤ M) :
    Y.card ≤ M * P ^ I.card := by
  have t := card_le_mul_card_image_of_maps_to (s := Y) (t := univ)
    (f := proj I) (fun _ _ => mem_univ _) M (fun a _ => h a)
  simpa [Fintype.card_fun] using t

open scoped Classical in
def MaxBlock (G : (ι → ℕ) → Prop) (m : ℕ) (I : Finset ι) (x : ι → Fin P) :=
  I.card ≤ m+1 ∧ Live G I x ∧
    (I.card ≤ m → ∀ i ∉ I, ¬ Live G (insert i I) x)

open scoped Classical in
theorem small_block (X : Finset (ι → Fin P)) (I : Finset ι)
    (G : (ι → ℕ) → Prop) (line : Lines G D) (hm : I.card ≤ m) :
    (X.filter (MaxBlock G m I)).card ≤ (D+1) ^ Fintype.card ι * P ^ I.card := by
  classical
  apply by_projection
  intro a
  let Y := (X.filter (MaxBlock G m I)).filter (fun x => proj I x = a)
  change Y.card ≤ _
  rcases Y.eq_empty_or_nonempty with he|⟨u,hu⟩
  · simp [he]
  obtain ⟨hu',hua⟩ := mem_filter.mp hu
  obtain ⟨z,hz,hzu⟩ := (mem_filter.mp hu').2.2.1
  choose B hB ho using fun i => line z hz i P
  let T := fun i => insert (u i) (B i)
  have rangeT : ∀ x ∈ Y, ∀ i, x i ∈ T i := by
    intro x hx i
    obtain ⟨hx',hxa⟩ := mem_filter.mp hx
    have eq : ∀ j ∈ I, x j = u j := fun j hj =>
      congrFun (hxa.trans hua.symm) ⟨j,hj⟩
    by_cases hi : i ∈ I
    · exact mem_insert.mpr (.inl (eq i hi))
    apply mem_insert.mpr
    right
    by_contra h
    apply (mem_filter.mp hx').2.2.2 hm i hi
    refine ⟨_,ho i (x i) h, ?_⟩
    intro j hj
    rcases mem_insert.mp hj with rfl | hj
    · simp
    · rw [Function.update_of_ne (show j ≠ i from fun e => hi (e ▸ hj)), hzu j hj,eq j hj]
  let enc : Y → ∀ i, ↥(T i) := fun x i => ⟨x.val i, rangeT x x.property i⟩
  have inj : Function.Injective enc := by
    intro x y h
    exact Subtype.ext (funext fun i => congrArg Subtype.val (congrFun h i))
  have b := Fintype.card_le_of_injective enc inj
  rw [Fintype.card_coe, Fintype.card_pi] at b
  apply b.trans
  calc
    _ ≤ ∏ _i : ι, (D+1) := by
      apply Finset.prod_le_prod (fun _ _ => Nat.zero_le _) 
      intro i _
      rw [Fintype.card_coe]
      exact (card_insert_le _ _).trans (Nat.add_le_add_right (hB i) _)
    _ = _ := by simp

theorem block_count (X : Finset (ι → Fin P)) (G : (ι → ℕ) → Prop)
    (hi : Fintype.card ι = m+m) (hp : 1 ≤ P)
    (live : ∃ z, G z) (line : Lines G D) (slices : Slices X m C G) :
    X.card ≤ (2^(m+m) * ((D+1)^(m+m) + C)) * P^m := by
  classical
  let Y := fun I : Finset ι => X.filter (MaxBlock G m I)
  have cover : X ⊆ (univ : Finset ι).powerset.biUnion Y := by
    intro x hx
    let A := (univ : Finset ι).powerset.filter (fun I => I.card ≤ m+1 ∧ Live G I x)
    have e : ∅ ∈ A := by
      obtain ⟨z,hz⟩ := live
      exact mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _),by simp,
        z,hz,fun _ h => False.elim (notMem_empty _ h)⟩
    obtain ⟨I,hI,hmax⟩ := exists_max_image A card ⟨∅,e⟩
    obtain ⟨hu,hle,hl⟩ := mem_filter.mp hI
    refine mem_biUnion.mpr ⟨I,hu,mem_filter.mpr ⟨hx,hle,hl,?_⟩⟩
    intro h i hn hv
    have hs := card_insert_of_notMem hn
    have h' := hmax (insert i I) (mem_filter.mpr
      ⟨mem_powerset.mpr (subset_univ _), by omega,hv⟩)
    omega
  have bound (I : Finset ι) : (Y I).card ≤ ((D+1)^(m+m) + C) * P^m := by
    by_cases h : I.card ≤ m
    · apply (small_block X I G line h).trans
      rw [hi]
      exact Nat.mul_le_mul (Nat.le_add_right _ _) (Nat.pow_le_pow_right hp h)
    by_cases he : I.card = m+1
    · have q : (Y I).card ≤ C*P*P^(Iᶜ).card := by
        apply by_projection
        intro a
        apply le_trans _ (slices I he a)
        apply card_le_card
        intro x hx
        obtain ⟨hu,ha⟩ := mem_filter.mp hx
        exact mem_filter.mpr ⟨(mem_filter.mp hu).1,(mem_filter.mp hu).2.2.1,ha⟩
      have hm := card_le_univ I
      rw [card_compl, hi, mul_assoc, ← pow_succ', show m+m-I.card + 1 = m by omega] at q
      exact q.trans (Nat.mul_le_mul_right _ (Nat.le_add_left _ _))
    have hy : Y I = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro x hx
      have ht := (mem_filter.mp hx).2.1
      omega
    simp [hy]
  apply (card_le_card cover).trans
  apply card_biUnion_le.trans
  apply (sum_le_sum (fun I _ => bound I)).trans
  simp [hi,mul_assoc]

end Counting

abbrev Side (m P : ℕ) := Fin m → Fin P
abbrev Idx (m : ℕ) := Fin m ⊕ Fin m
def wt (k : ℕ) {m P : ℕ} (x : Side m P) := ∑ i, (x i).val ^ k

def col (k m P : ℕ) : Finset (Idx m → Fin P) :=
  univ.filter fun v =>
    wt k (m := m) (P := P) (fun i => v (Sum.inl i)) =
    wt k (m := m) (P := P) (fun i => v (Sum.inr i))

def images (k m P : ℕ) := (univ : Finset (Side m P)).image (wt k)

theorem second_moment (k m P : ℕ) :
    (P^m)^2 ≤ (images k m P).card * (col k m P).card := by
  classical
  let T := images k m P
  let A := fun n => (univ : Finset (Side m P)).filter (fun x => wt k x = n)
  have eq : ∑ n ∈ T, (A n).card = P^m := by
    have h : (↑(univ : Finset (Side m P)) : Set (Side m P)).MapsTo
        (wt k) (T : Set ℕ) := fun _ hx => mem_image_of_mem _ hx
    exact (card_eq_sum_card_fiberwise h).symm.trans (by simp [Side])
  let f := fun v : Idx m → Fin P => wt k (m := m) (P := P) (fun i => v (Sum.inl i))
  have hmap : (col k m P : Set (Idx m → Fin P)).MapsTo f (T : Set ℕ) :=
    fun v _ => mem_image_of_mem (wt k) (mem_univ (fun i : Fin m => v (Sum.inl i)))
  have hs : ∑ n ∈ T, (A n).card^2 ≤ (col k m P).card := by
    rw [card_eq_sum_card_fiberwise hmap]
    apply sum_le_sum
    intro n _
    rw [sq, ← card_product]
    apply card_le_card_of_injOn (fun u => Sum.elim u.1 u.2)
    · intro u hu
      obtain ⟨hx,hy⟩ := mem_product.mp hu
      have a := (mem_filter.mp hx).2
      have b := (mem_filter.mp hy).2
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,a.trans b.symm⟩,a⟩
    · intro u _ v _ h
      apply Prod.ext
      · exact funext (fun i => congrFun h (Sum.inl i))
      · exact funext (fun i => congrFun h (Sum.inr i))
  have hcs := sum_mul_sq_le_sq_mul_sq T (fun _ => (1 : ℕ)) (fun n => (A n).card)
  simp only [one_mul, one_pow, sum_const, smul_eq_mul, mul_one, eq] at hcs
  exact hcs.trans (Nat.mul_le_mul_left _ hs)

theorem compare_images {k m P x : ℕ} (hk : 0 < k) (hx : (2*m*P)^k ≤ x) :
    (images k m P).card ≤ f k m x := by
  let T := { n : ℕ | n ≤ x ∧ ∃ (v : Fin m → ℕ), n = ∑ i, v i ^ k }
  have ht : T.Finite := (Set.finite_Iic x).subset fun _ h => h.1
  rw [← Set.ncard_coe_finset]
  apply Set.ncard_le_ncard _ ht
  intro n hn
  obtain ⟨v,_,rfl⟩ := mem_image.mp hn
  refine ⟨?_,fun i => (v i).val,rfl⟩
  unfold wt
  calc
    _ ≤ ∑ _i : Fin m, P^k := sum_le_sum fun i _ => Nat.pow_le_pow_left (v i).isLt.le _
    _ = m * P^k := by simp
    _ ≤ m^k * P^k := Nat.mul_le_mul_right _ (Nat.le_self_pow hk.ne' m)
    _ = (m*P)^k := by rw [mul_pow]
    _ ≤ (2*m*P)^k := Nat.pow_le_pow_left (Nat.mul_le_mul_right _ (by omega)) _
    _ ≤ x := hx

def Energy (k m : ℕ) : Prop :=
  ∃ A b : ℕ, ∀ P ≥ b, (col k m P).card ≤ A * P^m

def BlockInput (k m : ℕ) : Prop :=
  ∃ (G : (Idx m → ℕ) → Prop) (D C b : ℕ), (∃ z, G z) ∧ Lines G D ∧
    ∀ P ≥ b, Slices (col k m P) m C G

theorem block_energy {k m : ℕ} (input : BlockInput k m) : Energy k m := by
  obtain ⟨G,D,C,b,live,line,sl⟩ := input
  exact ⟨2^(m+m) * ((D+1)^(m+m) + C), b+1, fun P h =>
    block_count _ G (by simp [Idx]) (by omega) live line (sl P (by omega))⟩

theorem single_energy (k : ℕ) (hk : 0 < k) : Energy k 1 := by
  refine ⟨1,0,fun P _ => ?_⟩
  simp only [pow_one,one_mul]
  refine le_trans (b := (univ : Finset (Fin P)).card) ?_ (by simp)
  apply card_le_card_of_injOn (fun x : Idx 1 → Fin P => x (Sum.inl 0)) (fun _ _ => mem_univ _)
  have eq (z) (hz : z ∈ col k 1 P) : z (Sum.inl 0) = z (Sum.inr 0) := by
    have h := (mem_filter.mp hz).2
    simp only [wt,Fin.sum_univ_one] at h
    exact Fin.ext (Nat.pow_left_injective hk.ne' h)
  intro x hx y hy h
  funext i
  rcases i with i | i
  · rw [show i = (0 : Fin 1) from Subsingleton.elim _ _]
    exact h
  · have h0 : i = (0 : Fin 1) := Subsingleton.elim _ _
    rw [h0, ← eq x hx, ← eq y hy]
    exact h

theorem from_energy_count {k m P x A : ℕ} (hk : 0 < k)
    (hx : (2*m*P)^k ≤ x) (hp : 1 ≤ P)
    (he : (col k m P).card ≤ A * P^m) : P^m ≤ A * f k m x := by
  apply Nat.le_of_mul_le_mul_right _ (pow_pos hp m)
  calc
    _ = (P^m)^2 := (sq _).symm
    _ ≤ _ := second_moment k m P
    _ ≤ f k m x * (A * P^m) := Nat.mul_le_mul (compare_images hk hx) he
    _ = _ := by ring

lemma integer_scale {m k x b : ℕ} (hm : 1 ≤ m) (hk : 0 < k)
    (hx : (2*m*(b+1))^k ≤ x) :
    ∃ H : ℕ, b ≤ H ∧ (2*m*H)^k ≤ x ∧ x ≤ (4*m*H)^k := by
  let P := fun j : ℕ => x < (2*m*j)^k
  have gap : ∃ j, P j := by
    refine ⟨x+1, ?_⟩
    exact lt_of_lt_of_le (by nlinarith : x < 2*m*(x+1)) (Nat.le_self_pow hk.ne' _)
  let j := Nat.find gap
  have hj : x < (2*m*j)^k := Nat.find_spec gap
  have hj' : b+1 < j := by
    by_contra! h
    exact (not_lt.mpr ((Nat.pow_le_pow_left (Nat.mul_le_mul_left (2*m) h) k).trans hx)) hj
  refine ⟨j-1, by omega, ?_, ?_⟩
  · exact Nat.le_of_not_gt (Nat.find_min gap (show j-1 < j by omega))
  · apply hj.le.trans
    apply Nat.pow_le_pow_left
    have : j ≤ 2*(j-1) := by omega
    calc
      _ ≤ 2*m*(2*(j-1)) := Nat.mul_le_mul_left _ this
      _ = _ := by ring

theorem from_energy (k m : ℕ) (hm : 1 ≤ m) (hkm : m < k)
    (input : Energy k m) :
    (fun x : ℕ => (x : ℝ) ^ ((m : ℝ) / (k : ℝ))) =O[atTop]
      (fun x : ℕ => (f k m x : ℝ)) := by
  obtain ⟨C,b,h⟩ := input
  have hk : 0 < k := by omega
  refine Asymptotics.isBigO_iff.mpr ⟨((4*m : ℕ) : ℝ)^m * (C : ℕ), ?_⟩
  filter_upwards [eventually_ge_atTop ((2*m*(b+1+1))^k)] with x hx
  obtain ⟨H,hH,hlo,hhi⟩ := integer_scale (b := b+1) hm hk hx
  have hcard := from_energy_count hk hlo (by omega) (h H (by omega))
  have hc : (H : ℝ)^m ≤ ((C : ℕ) : ℝ) * (f k m x : ℝ) := by exact_mod_cast hcard
  have hp : (x : ℝ) ≤ ((4*m*H : ℕ) : ℝ)^k := by exact_mod_cast hhi
  have hn : (k : ℝ) ≠ 0 := by positivity
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  calc
    _ ≤ (((4*m*H : ℕ) : ℝ)^k) ^ ((m : ℝ)/k) :=
      Real.rpow_le_rpow (by positivity) hp (by positivity)
    _ = ((4*m*H : ℕ) : ℝ)^m := by
      have hh : (k : ℝ) * ((m : ℝ)/k) = m := by rw [mul_comm, div_mul_cancel₀ _ hn]
      rw [← Real.rpow_natCast_mul (by positivity), hh, Real.rpow_natCast]
    _ = ((4*m : ℕ) : ℝ)^m * (H : ℝ)^m := by rw [Nat.cast_mul, mul_pow]
    _ ≤ ((4*m : ℕ) : ℝ)^m * (((C : ℕ) : ℝ) * (f k m x : ℝ)) :=
      mul_le_mul_of_nonneg_left hc (by positivity)
    _ = _ := by ring

section Polynomials
open MvPolynomial
variable {ι : Type} [DecidableEq ι]

def good (h : MvPolynomial ι ℚ) (z : ι → ℕ) :=
  MvPolynomial.eval (fun i => (z i : ℚ)) h ≠ 0

omit [DecidableEq ι] in
theorem some_good (h : MvPolynomial ι ℚ) (hne : h ≠ 0) : ∃ z, good h z := by
  by_contra he
  apply hne
  apply MvPolynomial.funext_set (fun _ => Set.range (fun n : ℕ => (n : ℚ)))
    (fun _ => Set.infinite_range_of_injective Nat.cast_injective)
  intro x hx
  have hy (i : ι) : ∃ n : ℕ, (n : ℚ) = x i := hx i (Set.mem_univ _)
  choose z hz using hy
  rw [map_zero, ← show (fun i => (z i : ℚ)) = x from funext hz]
  exact not_ne_iff.mp (fun h' => he ⟨z,h'⟩)

theorem line_degree (h : MvPolynomial ι ℚ) :
    ∃ D : ℕ, ∀ (z : ι → ℕ) (i : ι), ∃ q : Polynomial ℚ, q.natDegree ≤ D ∧
      ∀ t : ℕ, q.eval (t : ℚ) =
        MvPolynomial.eval (fun j => ((Function.update z i t j : ℕ) : ℚ)) h := by
  induction h using MvPolynomial.induction_on with
  | C a => exact ⟨0,fun _ _ => ⟨Polynomial.C a,by simp,fun _ => by simp⟩⟩
  | add p q hp hq =>
    obtain ⟨a,ha⟩ := hp
    obtain ⟨b,hb⟩ := hq
    refine ⟨max a b,fun z i => ?_⟩
    obtain ⟨u,hu,eu⟩ := ha z i
    obtain ⟨v,hv,ev⟩ := hb z i
    exact ⟨u+v, (Polynomial.natDegree_add_le _ _).trans (max_le_max hu hv),
      fun t => by rw [Polynomial.eval_add, eu t, ev t, map_add]⟩
  | mul_X p n hp =>
    obtain ⟨a,ha⟩ := hp
    refine ⟨a+1,fun z i => ?_⟩
    obtain ⟨u,hu,eu⟩ := ha z i
    by_cases hi : n = i
    · subst n
      exact ⟨u*Polynomial.X,Polynomial.natDegree_mul_le.trans
        (Nat.add_le_add hu (by simp)),fun t => by simp [eu t]⟩
    · exact ⟨u*Polynomial.C (z n : ℚ),Polynomial.natDegree_mul_le.trans
        (Nat.add_le_add hu (by simp)),fun t => by simp [eu t, hi]⟩

theorem poly_lines (h : MvPolynomial ι ℚ) : ∃ D, Lines (good h) D := by
  obtain ⟨D,hd⟩ := line_degree h
  refine ⟨D,?_⟩
  intro z hz i P
  obtain ⟨q,hq,eq⟩ := hd z i
  have qnz : q ≠ 0 := by
    intro H
    have t := eq (z i)
    rw [Function.update_eq_self, H, Polynomial.eval_zero] at t
    exact hz t.symm
  let B := univ.filter (fun t : Fin P => q.eval (t.val : ℚ) = 0)
  refine ⟨B,?_,?_⟩
  · apply le_trans _ ((Multiset.toFinset_card_le q.roots).trans
      ((Polynomial.card_roots' q).trans hq))
    apply card_le_card_of_injOn (fun t : Fin P => (t.val : ℚ))
    · intro t ht
      exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots qnz).mpr (mem_filter.mp ht).2)
    · exact fun _ _ _ _ e => Fin.ext (Nat.cast_injective e)
  · intro t ht ht'
    exact ht (mem_filter.mpr ⟨mem_univ _, (eq t.val).trans ht'⟩)

end Polynomials

def level {ι : Type} [Fintype ι] (k : ℕ) (a : ι → ℤ) (x : ι → ℕ) :=
  ∑ i, a i * (x i : ℤ)^k

def sign (m : ℕ) : Idx m → ℤ := Sum.elim (fun _ => 1) (fun _ => -1)

lemma balance {k m P : ℕ} (x : Idx m → Fin P) (hx : x ∈ col k m P) :
    level k (sign m) (fun i => (x i).val) = 0 := by
  have h := congrArg (fun t : ℕ => (t : ℤ)) (mem_filter.mp hx).2
  simp only [wt,Nat.cast_sum,Nat.cast_pow] at h
  unfold level
  rw [Fintype.sum_sum_type]
  simp [sign, sum_neg_distrib, h]

lemma balance_slice {k m P : ℕ} (I : Finset (Idx m)) (a : ↥(Iᶜ) → Fin P)
    (x : Idx m → Fin P) (hx : x ∈ col k m P) (ha : proj Iᶜ x = a) :
    level k (fun i : I => sign m i) (fun i => (x i).val) =
    - level k (fun i : ↥(Iᶜ) => sign m i) (fun i => (a i).val) := by
  subst a
  let w := fun i => sign m i * ((x i).val : ℤ)^k
  have h : ∑ i ∈ I, w i + ∑ i ∈ Iᶜ, w i = 0 :=
    (sum_add_sum_compl I w).trans (balance x hx)
  rw [sum_subtype I (fun _ => Iff.rfl) w, sum_subtype Iᶜ (fun _ => Iff.rfl) w] at h
  exact eq_neg_of_add_eq_zero_left h

open MvPolynomial

open scoped Classical in
/-- Exceptional-set level bound for the signed diagonal forms in `m + 1` variables: off one
nonzero polynomial, every level set on `[0, P) ^ (m + 1)` has `O(P)` points. -/
def SliceLevels (k m : ℕ) : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι], Fintype.card ι = m+1 →
    ∀ a : ι → ℤ, (∀ i, a i = 1 ∨ a i = -1) →
    ∃ (g : MvPolynomial ι ℚ) (C b : ℕ), g ≠ 0 ∧ ∀ (P : ℕ), b ≤ P → ∀ n : ℤ,
      (univ.filter fun x : ι → Fin P =>
        good g (fun i => (x i).val) ∧ level k a (fun i => (x i).val) = n).card ≤ C * P

open scoped Classical in
/-- Maximal-block decomposition of the collision set from slice bounds. -/
theorem blocks_of_slices {k m : ℕ} (hs : SliceLevels k m) : BlockInput k m := by
  classical
  let L := {I : Finset (Idx m) // I.card = m+1}
  let A := fun I : L => fun i : ↥I.val => sign m i
  have hA (I : L) (i : ↥I.val) : A I i = 1 ∨ A I i = -1 := by
    rcases i with ⟨i,hi⟩
    cases i
    · exact Or.inl rfl
    · exact Or.inr rfl
  have hs' (I : L) := hs ↥I.val (by rw [Fintype.card_coe, I.property]) (A I) (hA I)
  choose g C b H using hs'
  let ext := fun I : L => MvPolynomial.eval₂ MvPolynomial.C
    (fun i : ↥I.val => MvPolynomial.X (i.val : Idx m)) (g I)
  have eg (I : L) (z : Idx m → ℕ) : good (ext I) z ↔ good (g I) (fun i => z i) := by
    unfold good ext
    rw [MvPolynomial.eval_eval₂]
    have e : (MvPolynomial.eval (fun i => (z i : ℚ))).comp MvPolynomial.C = RingHom.id ℚ := by
      ext
      simp
    rw [e]
    simp only [MvPolynomial.eval_X]
    rfl
  have nz (I : L) : ext I ≠ 0 := by
    obtain ⟨z,hz⟩ := some_good (g I) (H I).1
    let v := fun i => if h : i ∈ I.val then z ⟨i,h⟩ else 0
    have hv : good (ext I) v := (eg I v).mpr (by simpa [v] using hz)
    intro e
    exact hv (by rw [e,map_zero])
  let R := ∏ I : L, ext I
  obtain ⟨D,line⟩ := poly_lines R
  have hr : R ≠ 0 := prod_ne_zero_iff.mpr (fun I _ => nz I)
  refine ⟨good R,D,univ.sup C,univ.sup b,some_good R hr,line,?_⟩
  intro P hp I hI a
  let J : L := ⟨I,hI⟩
  let n := - level k (fun i : ↥(Iᶜ) => sign m i) (fun i => (a i).val)
  have hc := (H J).2 P ((le_sup (mem_univ J)).trans hp) n
  apply le_trans _ (hc.trans (Nat.mul_le_mul_right _ (le_sup (mem_univ J))))
  apply card_le_card_of_injOn (proj I)
  · intro x hx
    obtain ⟨hc',⟨z,hz,eq⟩,ha⟩ := mem_filter.mp hx
    have ht : good (ext J) z := by
      unfold good R at hz
      rw [MvPolynomial.eval_prod] at hz
      exact prod_ne_zero_iff.mp hz J (mem_univ _)
    have h := (eg J z).mp ht
    have e : (fun i : I => z i) = (fun i : I => (proj I x i).val) :=
      funext fun i => eq i i.property
    change good (g J) (fun i : I => z i) at h
    rw [e] at h
    exact mem_filter.mpr ⟨mem_univ _,h,balance_slice I a x hc' ha⟩
  · intro x hx y hy h
    have e := (mem_filter.mp hx).2.2.trans (mem_filter.mp hy).2.2.symm
    funext i
    by_cases hi : i ∈ I
    · exact congrFun h ⟨i,hi⟩
    · exact congrFun e ⟨i,mem_compl.mpr hi⟩

/-- **Collision counting.** For fixed `1 ≤ m < k`, an exceptional-set slice bound gives the
Erdős 323(ii) lower bound `f k m x ≫ x ^ (m / k)`. -/
theorem lower_bound_of_slices {k m : ℕ} (hm : 1 ≤ m) (hkm : m < k) (hs : SliceLevels k m) :
    (fun x : ℕ => (x : ℝ) ^ ((m : ℝ) / (k : ℝ))) =O[atTop] (fun x : ℕ => (f k m x : ℝ)) :=
  from_energy k m hm hkm (block_energy (blocks_of_slices hs))

/-- The unconditional case `m = 1` of Erdős 323(ii). -/
theorem part_ii_one {k : ℕ} (hk : 1 < k) :
    (fun x : ℕ => (x : ℝ) ^ ((1 : ℕ) / (k : ℝ))) =O[atTop] (fun x : ℕ => (f k 1 x : ℝ)) := by
  have h := from_energy k 1 le_rfl hk (single_energy k (by omega))
  simpa using h

end Contribution.Erdos323ii

open Filter MvPolynomial Finset
open scoped Classical

noncomputable section
namespace Contribution.Erdos323ii.Uniform

section Core

/- Uniform fibre bounds for finite families of rational polynomials. -/

variable {I : Type} {B : Type}

def Generic {K : Type} [Field K] [Algebra ℚ K] (x : I → K) : Prop :=
  ∀ p : MvPolynomial I ℚ, p ≠ 0 → aeval x p ≠ 0

def SameFibre {K : Type} [Field K] [Algebra ℚ K]
    (f : B → MvPolynomial I ℚ) (S : Set (I → K)) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, ∀ b, aeval x (f b) = aeval y (f b)

def marked {K : Type} {s : ℕ} (b : Fin s → K) (S : Set (I → K)) (r : ℕ) :
    Set ((Fin s ⊕ Fin r × I) → K) :=
  Set.range fun x : Fin r → S =>
    Sum.elim b (fun ij : Fin r × I => (x ij.1).val ij.2)

/-- A polynomial detects failure of rational density in the rational Zariski closure. -/
def SparseQ {K : Type} [Field K] [Algebra ℚ K] (Y : Set (I → K)) : Prop :=
  ∃ p : MvPolynomial I ℚ, p ∉ vanishingIdeal ℚ Y ∧
    ∀ v ∈ zeroLocus ℚ (vanishingIdeal ℚ Y), eval v p = 0

section Transfer

variable {A : Type} (U : Ultrafilter A)

abbrev KStar (u : Ultrafilter A) := Germ (u : Filter A) ℚ
def liftPt (v : A → I → ℚ) : I → KStar U := fun i => Germ.ofFun (fun a => v a i)

theorem lift_eval (v : A → I → ℚ) (p : MvPolynomial I ℚ) :
    aeval (liftPt U v) p = Germ.ofFun (l := (U : Filter A)) (fun a => eval (v a) p) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    rw [aeval_C]
    simp only [eval_C]
    change algebraMap ℚ (KStar U) a = ((Germ.coeRingHom (U : Filter A)).comp
        (algebraMap ℚ (A → ℚ))) a
    congr 1
    exact Subsingleton.elim _ _
  | add p q hp hq => rw [map_add,hp,hq]; simp only [map_add]; rfl
  | mul_X p i hp => rw [map_mul,hp,aeval_X]; simp only [map_mul,eval_X]; rfl

theorem lift_zero (v : A → I → ℚ) (p : MvPolynomial I ℚ) :
    aeval (liftPt U v) p = 0 ↔ ∀ᶠ a in (U : Filter A), eval (v a) p = 0 := by
  rw [lift_eval]
  exact Germ.coe_eq (g := fun _ => (0 : ℚ))

theorem rational_density [Finite I] (Y : Set (I → KStar U)) : ¬ SparseQ Y := by
  rintro ⟨p,hp,hq⟩
  apply hp
  refine mem_vanishingIdeal_iff.mpr ?_
  intro x hx
  have hrep (i : I) : ∃ v : A → ℚ, Germ.ofFun (l := (U : Filter A)) v = x i :=
    Germ.inductionOn (x i) fun f => ⟨f,rfl⟩
  choose v hv using hrep
  let y := fun a i => v i a
  have hy : liftPt U y = x := funext hv
  obtain ⟨T,hT⟩ := Ideal.fg_of_isNoetherianRing (vanishingIdeal ℚ Y)
  have ev : ∀ᶠ a in (U : Filter A), ∀ t ∈ T, eval (y a) t = 0 := by
    apply (eventually_all_finset T).mpr
    intro t ht
    rw [← lift_zero,hy]
    have hu : t ∈ vanishingIdeal ℚ Y := by
      rw [← hT]
      exact Ideal.subset_span ht
    exact mem_vanishingIdeal_iff.mp hu x hx
  rw [← hy, lift_zero]
  apply ev.mono
  intro a ha
  apply hq
  rw [mem_zeroLocus_iff]
  have he : vanishingIdeal ℚ Y ≤ RingHom.ker (eval (y a)) := by
    rw [← hT]
    exact Ideal.span_le.mpr fun t ht => RingHom.mem_ker.mpr (ha t ht)
  intro t ht
  rw [aeval_eq_eval]
  exact RingHom.mem_ker.mp (he ht)

end Transfer

end Core

variable {I K : Type} [Field K] [CharZero K] {s r : ℕ}
abbrev Grid (s r : ℕ) (I : Type) := Fin s ⊕ Fin r × I
def row (b : Fin s → K) {S : Set (I → K)} (x : Fin r → S) : Grid s r I → K :=
  Sum.elim b (fun ij => (x ij.1).val ij.2)

/-- Freezing all but one factor of the marked power gives a polynomial over K. -/
theorem apart (b : Fin s → K) {S : Set (I → K)} (x : Fin r → S) (i : Fin r)
    (p : MvPolynomial (Grid s r I) ℚ) :
    ∃ q : MvPolynomial I K, ∀ z : S, aeval (row b (Function.update x i z)) p =
        aeval z.val q := by
  have elem (a : Grid s r I) : ∃ g : MvPolynomial I K,
      ∀ z : S, row b (Function.update x i z) a = aeval z.val g := by
    rcases a with j|⟨j,t⟩
    · exact ⟨C (b j),fun z => by simp [row]⟩
    by_cases he : j = i
    · subst j
      exact ⟨X t,fun z => by simp [row]⟩
    exact ⟨C ((x j).val t),fun z => by simp [row,Function.update_of_ne he]⟩
  induction p using MvPolynomial.induction_on with
  | C a => exact ⟨C (algebraMap ℚ K a),fun z => by simp⟩
  | add p q hp hq =>
    obtain ⟨u,hu⟩ := hp
    obtain ⟨v,hv⟩ := hq
    exact ⟨u+v,fun z => by rw [map_add,hu,hv,map_add]⟩
  | mul_X p j hp =>
    obtain ⟨u,hu⟩ := hp
    obtain ⟨v,hv⟩ := elem j
    exact ⟨u*v,fun z => by rw [map_mul,aeval_X,hu,hv,map_mul]⟩

theorem marked_prime (b : Fin s → K) {S : Set (I → K)}
    (hs : S.Nonempty) (hp : (vanishingIdeal K S).IsPrime) (r : ℕ) :
    (vanishingIdeal ℚ (marked b S r)).IsPrime := by
  constructor
  · intro h
    obtain ⟨z,hz⟩ := hs
    let x : Fin r → S := fun _ => ⟨z,hz⟩
    have h1 : (1 : MvPolynomial (Grid s r I) ℚ) ∈ vanishingIdeal ℚ (marked b S r) :=
      h.symm ▸ Submodule.mem_top
    have := mem_vanishingIdeal_iff.mp h1 (row b x) ⟨x,rfl⟩
    exact one_ne_zero ((map_one _).symm.trans this)
  intro p q hpq
  have split (L : Finset (Fin r)) (x y : Fin r → S) (h : ∀ j ∉ L, x j = y j) :
      aeval (row b x) p = 0 ∨ aeval (row b y) q = 0 := by
    induction L using Finset.induction_on generalizing x y with
    | empty =>
      have he : x = y := funext fun j => h j (notMem_empty _)
      subst y
      have := mem_vanishingIdeal_iff.mp hpq (row b x) ⟨x,rfl⟩
      rw [map_mul] at this
      exact mul_eq_zero.mp this
    | @insert i L hi ih =>
      obtain ⟨u,hu⟩ := apart b x i p
      obtain ⟨v,hv⟩ := apart b y i q
      have hh : u * v ∈ vanishingIdeal K S := by
        refine mem_vanishingIdeal_iff.mpr ?_
        intro z hz
        let z' : S := ⟨z,hz⟩
        have ht := ih (Function.update x i z') (Function.update y i z') (by
          intro j hj
          by_cases e : j = i
          · simp [e]
          · simp [Function.update_of_ne e,h j (by simp [e,hj])])
        rw [map_mul]
        exact mul_eq_zero.mpr (by rw [hu,hv] at ht; exact ht)
      rcases hp.mem_or_mem hh with h' | h'
      · left
        have e := (hu (x i)).trans (mem_vanishingIdeal_iff.mp h' _ (x i).property)
        simpa only [Function.update_eq_self] using e
      · right
        have e := (hv (y i)).trans (mem_vanishingIdeal_iff.mp h' _ (y i).property)
        simpa only [Function.update_eq_self] using e
  by_cases ht : p ∈ vanishingIdeal ℚ (marked b S r)
  · exact Or.inl ht
  simp only [mem_vanishingIdeal_iff] at ht
  push Not at ht
  obtain ⟨_,⟨x,rfl⟩,hx⟩ := ht
  refine Or.inr (mem_vanishingIdeal_iff.mpr ?_)
  rintro _ ⟨y,rfl⟩
  exact (split univ x y (by simp)).resolve_left hx

section Descent

variable {F : Type} [Field F] [CharZero F]

theorem separate_coeff {J : Type} [Fintype J] (b : Module.Basis J ℚ F)
    (p : MvPolynomial I F) :
    ∃ q : J → MvPolynomial I ℚ,
      ∀ (L : Type) [Field L] [CharZero L] [Algebra F L] (x : I → L),
        aeval x p = ∑ j, aeval x (q j) * algebraMap F L (b j) := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    refine ⟨fun j => C (b.repr c j),?_⟩
    intro L _ _ _ x
    rw [aeval_C]
    have h := congrArg (algebraMap F L) (b.sum_repr c)
    simp only [map_sum,Algebra.smul_def,map_mul] at h
    simpa [aeval_C] using h.symm
  | add p p' hp hp' =>
    obtain ⟨q,hq⟩ := hp
    obtain ⟨v,hv⟩ := hp'
    refine ⟨fun j => q j + v j,?_⟩
    intro L _ _ _ x
    simp only [map_add,hq L x,hv L x,add_mul,sum_add_distrib]
  | mul_X p t hp =>
    obtain ⟨q,hq⟩ := hp
    refine ⟨fun j => q j * X t,?_⟩
    intro L _ _ _ x
    simp only [map_mul,aeval_X,hq L x,sum_mul]
    exact sum_congr rfl (fun _ _ => mul_right_comm _ _ _)

def SparseOver (Y : Set (I → K)) : Prop :=
  ∃ (N : Type) (_ : Field N) (_ : CharZero N) (_ : Module.Finite ℚ N)
    (p : MvPolynomial I N),
    (∀ v ∈ zeroLocus ℚ (vanishingIdeal ℚ Y),
      aeval (fun i => algebraMap ℚ N (v i)) p = 0) ∧
    ∃ (L : Type) (_ : Field L) (_ : CharZero L) (_ : Algebra N L)
      (φ : K →ₐ[ℚ] L) (x : I → K), x ∈ Y ∧ aeval (fun j => φ (x j)) p ≠ 0

theorem descend {Y : Set (I → K)} (h : SparseOver Y) : SparseQ Y := by
  obtain ⟨N,_,_,_,p,hp,L,_,_,_,φ,x,hx,he⟩ := h
  let b := Module.finBasis ℚ N
  obtain ⟨q,hq⟩ := separate_coeff b p
  have hzero (v : I → ℚ) (hv : v ∈ zeroLocus ℚ (vanishingIdeal ℚ Y)) :
      ∀ j, eval v (q j) = 0 := by
    apply (Fintype.linearIndependent_iff.mp b.linearIndependent) (fun j => eval v (q j))
    have hh := hp v hv
    rw [hq N] at hh
    have e (j) : aeval (fun i => algebraMap ℚ N (v i)) (q j) =
        algebraMap ℚ N (eval v (q j)) := by
      rw [← aeval_eq_eval]
      exact (comp_aeval_apply v (Algebra.ofId ℚ N) (q j)).symm
    have hid (u : N) : algebraMap N N u = u := rfl
    simpa only [e,hid,Algebra.smul_def] using hh
  by_contra hn
  apply he
  rw [hq L]
  apply sum_eq_zero
  intro j _
  have hi : q j ∈ vanishingIdeal ℚ Y := by
    by_contra hf
    exact hn ⟨q j,hf,fun v hv => hzero v hv j⟩
  rw [← comp_aeval_apply x φ,mem_vanishingIdeal_iff.mp hi x hx,map_zero,zero_mul]

end Descent

section Marking
variable {B : Type} [Fintype B] [Finite I]

/-- A finite list stores a field of definition of the fibre, generators for
the chosen subvariety, and every marked power has a prime rational ideal. -/
def Model (f : B → MvPolynomial I ℚ) (S : Set (I → K)) (b : Fin s → K) : Prop :=
  (∀ x ∈ S, ∀ j, aeval x (f j) ∈ Set.range b) ∧
  (∃ T : Finset (MvPolynomial I K), Ideal.span (↑T : Set _) = vanishingIdeal K S ∧
    ∀ p ∈ T, ∀ m ∈ p.support, p.coeff m ∈ Set.range b) ∧
  (∀ r, (vanishingIdeal ℚ (marked b S r)).IsPrime)

theorem mark_generators (f : B → MvPolynomial I ℚ) (S : Set (I → K))
    (hs : S.Infinite) (hp : (vanishingIdeal K S).IsPrime) (hf : SameFibre f S) :
    ∃ s, ∃ b : Fin s → K, Model f S b := by
  obtain ⟨x,hx⟩ := hs.nonempty
  obtain ⟨T,hT⟩ := Ideal.fg_of_isNoetherianRing (vanishingIdeal K S)
  let W := univ.image (fun j => aeval x (f j)) ∪ T.biUnion (fun p => p.support.image p.coeff)
  let b : Fin W.card → K := fun i => (W.equivFin.symm i).val
  have hw (y : K) (hy : y ∈ W) : y ∈ Set.range b :=
    ⟨W.equivFin ⟨y,hy⟩, by simp [b]⟩
  refine ⟨_,b,?_,⟨T,hT,?_⟩,marked_prime b hs.nonempty hp⟩
  · intro y hy j
    rw [hf y hy x hx j]
    exact hw _ (mem_union_left _ (mem_image_of_mem _ (mem_univ j)))
  · intro p hp' m hm
    exact hw _ (mem_union_right _ (mem_biUnion.mpr ⟨p,hp',mem_image_of_mem _ hm⟩))

end Marking

section Selection
variable {I A : Type} (u : Ultrafilter A) (b : A → ℕ)

/-- Internal points of a varying finite configuration. -/
def Cloud (T : A → Finset (I → ℚ)) : Set (I → KStar u) :=
  {x | ∃ v : A → I → ℚ, (∀ᶠ a in (u : Filter A), v a ∈ T a) ∧ liftPt u v = x}

/-- Cardinality exceeds every constant multiple of the budget (with a unit floor). -/
def Large (T : A → Finset (I → ℚ)) : Prop :=
  ∀ C : ℕ, ∀ᶠ a in (u : Filter A), C * (b a + 1) < (T a).card

/-- No subfamily still exceeding the budget can have a smaller algebraic closure. -/
def Robust (T : A → Finset (I → ℚ)) : Prop :=
  ∀ V : A → Finset (I → ℚ), (∀ a, V a ⊆ T a) → Large u b V →
    vanishingIdeal (KStar u) (Cloud u V) ≤ vanishingIdeal (KStar u) (Cloud u T)

theorem cloud_mono {T V : A → Finset (I → ℚ)} (h : ∀ a, V a ⊆ T a) :
    Cloud u V ⊆ Cloud u T := by
  rintro _ ⟨v,hv,rfl⟩
  exact ⟨v,hv.mono (fun a ha => h a ha),rfl⟩

theorem large_infinite [Finite I] {T : A → Finset (I → ℚ)} (h : Large u b T) :
    (Cloud u T).Infinite := by
  have size (j : ℕ) : ∀ᶠ a in (u : Filter A), j < (T a).card := by
    filter_upwards [h j] with a ha
    rw [Nat.mul_add, Nat.mul_one] at ha
    omega
  let seq := fun (j : ℕ) (a : A) =>
    if hh : j < (T a).card then ((T a).equivFin.symm ⟨j,hh⟩).val else (fun _ => (0 : ℚ))
  let w := fun j => liftPt u (seq j)
  have inj : Function.Injective w := by
    intro i j e
    have ee : ∀ᶠ a in (u : Filter A), ∀ k : I, seq i a k = seq j a k :=
      eventually_all.mpr fun k => Germ.coe_eq.mp (congrFun e k)
    obtain ⟨a,he,hi,hj⟩ := (ee.and ((size i).and (size j))).exists
    have he' := funext he
    simp only [seq,dif_pos hi,dif_pos hj] at he'
    exact congrArg Fin.val ((T a).equivFin.symm.injective (Subtype.ext he'))
  apply (Set.infinite_range_of_injective inj).mono
  rintro _ ⟨j,rfl⟩
  refine ⟨seq j,?_,rfl⟩
  filter_upwards [size j] with a ha
  simp only [seq,dif_pos ha]
  exact Subtype.property _

theorem concentrate [Finite I] {T : A → Finset (I → ℚ)} (h : Large u b T) :
    ∃ V, (∀ a, V a ⊆ T a) ∧ Large u b V ∧ Robust u b V := by
  let D : Set (Ideal (MvPolynomial I (KStar u))) :=
    {J | ∃ V, (∀ a, V a ⊆ T a) ∧ Large u b V ∧ J = vanishingIdeal (KStar u) (Cloud u V)}
  have hn : D.Nonempty := ⟨_,T,fun _ => Finset.Subset.refl _,h,rfl⟩
  obtain ⟨J,⟨V,hv,hi,hj⟩,hm⟩ := wellFounded_gt.has_min D hn
  subst J
  refine ⟨V,hv,hi,?_⟩
  intro W hw hw'
  by_contra hle
  exact hm _ ⟨W,fun a => (hw a).trans (hv a),hw',rfl⟩
    (lt_of_le_not_ge (vanishingIdeal_anti_mono (cloud_mono u hw)) hle)

/-- Evaluation with moving coefficients, including coefficients outside the diagonal copy of ℚ. -/
theorem represent (p : MvPolynomial I (KStar u)) :
    ∃ g : A → MvPolynomial I ℚ, ∀ v : A → I → ℚ,
      aeval (liftPt u v) p = Germ.ofFun (l := (u : Filter A)) (fun a => eval (v a) (g a)) := by
  induction p using MvPolynomial.induction_on with
  | C x =>
    have ex : ∃ y : A → ℚ, Germ.ofFun (l := (u : Filter A)) y = x := by
      induction x using Germ.inductionOn with
      | _ y => exact ⟨y,rfl⟩
    obtain ⟨y,rfl⟩ := ex
    refine ⟨fun a => C (y a),fun v => ?_⟩
    simp only [aeval_C,eval_C]
    rfl
  | add p q hp hq =>
    obtain ⟨g,hg⟩ := hp
    obtain ⟨h,hh⟩ := hq
    refine ⟨fun a => g a + h a,fun v => ?_⟩
    rw [map_add,hg,hh]
    simp only [map_add]
    rfl
  | mul_X p i hp =>
    obtain ⟨g,hg⟩ := hp
    refine ⟨fun a => g a * X i,fun v => ?_⟩
    rw [map_mul,hg,aeval_X]
    simp only [map_mul,eval_X]
    rfl

theorem not_large {T : A → Finset (I → ℚ)} (h : ¬Large u b T) :
    ∃ C : ℕ, ∀ᶠ a in (u : Filter A), (T a).card ≤ C * (b a + 1) := by
  obtain ⟨C,hC⟩ := not_forall.mp h
  have hc : {a | C * (b a + 1) < (T a).card}ᶜ ∈ u :=
    Ultrafilter.compl_mem_iff_notMem.mpr hC
  exact ⟨C,Filter.Eventually.mono (p := fun a => ¬ C * (b a + 1) < (T a).card)
    (f := (u : Filter A)) hc fun _ ha => le_of_not_gt ha⟩

theorem robust_prime [Finite I] {T : A → Finset (I → ℚ)}
    (ht : Large u b T) (hr : Robust u b T) :
    (vanishingIdeal (KStar u) (Cloud u T)).IsPrime := by
  constructor
  · intro e
    obtain ⟨x,hx⟩ := (large_infinite u b ht).nonempty
    have t : (1 : MvPolynomial I (KStar u)) ∈ vanishingIdeal (KStar u) (Cloud u T) :=
      e.symm ▸ Submodule.mem_top
    exact one_ne_zero ((map_one (aeval (R := KStar u) x)).symm.trans
      (mem_vanishingIdeal_iff.mp t x hx))
  · intro p q hpq
    obtain ⟨g,hg⟩ := represent u p
    let V := fun a => (T a).filter fun x => eval x (g a) = 0
    by_cases hv : Large u b V
    · left
      apply hr V (fun _ => filter_subset _ _) hv
      apply mem_vanishingIdeal_iff.mpr
      rintro _ ⟨v,he,rfl⟩
      rw [hg]
      exact (Germ.coe_eq (g := fun _ => (0 : ℚ))).mpr (he.mono fun _ h => (mem_filter.mp h).2)
    right
    let W := fun a => (T a).filter fun x => ¬eval x (g a) = 0
    have hw : Large u b W := by
      obtain ⟨C,hC⟩ := not_large u b hv
      intro D
      filter_upwards [hC,ht (C+D)] with a ha hd
      rw [add_mul] at hd
      have e : (V a).card + (W a).card = (T a).card :=
        card_filter_add_card_filter_not _
      omega
    have sub : ∀ a, W a ⊆ T a := fun _ => filter_subset _ _
    apply hr W sub hw
    apply mem_vanishingIdeal_iff.mpr
    rintro _ ⟨v,he,rfl⟩
    have hh := mem_vanishingIdeal_iff.mp hpq _ (cloud_mono u sub ⟨v,he,rfl⟩)
    rw [map_mul,hg] at hh
    apply (mul_eq_zero.mp hh).resolve_left
    intro hz
    obtain ⟨a,ha,hz'⟩ := (he.and ((Germ.coe_eq (g := fun _ => (0 : ℚ))).mp hz)).exists
    exact (mem_filter.mp ha).2 hz'

/-- Uniform anti-concentration inside the extracted sets. The coefficients are chosen
*after* the sample. Only the finite list of polynomials is fixed in advance. -/
def SectionBound (T : A → Finset (I → ℚ)) : Prop :=
  ∀ (J : Type) [Fintype J] (g : J → MvPolynomial I ℚ),
    ∃ M : ℕ, ∀ᶠ a in (u : Filter A), ∀ c : J → ℚ,
      (∃ x ∈ T a, ∑ j, c j * eval x (g j) ≠ 0) →
      ((T a).filter fun x => ∑ j, c j * eval x (g j) = 0).card ≤ M * (b a + 1)

theorem uniform_sections {T : A → Finset (I → ℚ)} (hr : Robust u b T) :
    SectionBound u b T := by
  intro J fj g
  let val := fun (c : J → ℚ) (x : I → ℚ) => ∑ j, c j * eval x (g j)
  let proper := fun (a : A) (c : J → ℚ) => ∃ x ∈ T a, val c x ≠ 0
  let cut := fun (a : A) (c : J → ℚ) =>
    if proper a c then (T a).filter fun x => val c x = 0 else ∅
  have sub (a : A) (c : J → ℚ) : cut a c ⊆ T a := by
    unfold cut
    split
    · exact filter_subset _ _
    · exact empty_subset _
  have pick (a : A) : ∃ c, ∀ d, (cut a d).card ≤ (cut a c).card := by
    let L := (T a).powerset.filter fun V => ∃ c, cut a c = V
    have hl (d) : cut a d ∈ L :=
      mem_filter.mpr ⟨mem_powerset.mpr (sub a d),d,rfl⟩
    obtain ⟨V,hV,hm⟩ := exists_max_image L card ⟨_,hl 0⟩
    obtain ⟨c,rfl⟩ := (mem_filter.mp hV).2
    exact ⟨c,fun d => hm _ (hl d)⟩
  choose c hc using pick
  let V := fun a => cut a (c a)
  have hn : ¬ Large u b V := by
    intro h
    have he : ∀ᶠ a in (u : Filter A), proper a (c a) := by
      filter_upwards [h 0] with a ha
      by_contra hp
      simp [V,cut,hp] at ha
    let p : MvPolynomial I (KStar u) :=
      ∑ j, C (Germ.ofFun (l := (u : Filter A)) fun a => c a j) *
        MvPolynomial.map (algebraMap ℚ (KStar u)) (g j)
    have bridge (v : A → I → ℚ) : aeval (liftPt u v) p =
        Germ.ofFun (l := (u : Filter A)) (fun a => val (c a) (v a)) := by
      have hm (j : J) : aeval (liftPt u v) (MvPolynomial.map (algebraMap ℚ (KStar u)) (g j)) =
          aeval (liftPt u v) (g j) := by
        rw [aeval_eq_eval, eval_map]
        rfl
      have hsum : (fun a => val (c a) (v a)) =
          ∑ j, (fun a => c a j * eval (v a) (g j)) := by
        funext a
        simp [val]
      rw [hsum]
      change _ = Germ.coeRingHom (u : Filter A) (∑ j, fun a => c a j * eval (v a) (g j))
      simp only [p, map_sum, map_mul, aeval_C, hm, lift_eval]
      rfl
    have hz : p ∈ vanishingIdeal (KStar u) (Cloud u T) := by
      apply hr V (fun a => sub a _) h
      apply mem_vanishingIdeal_iff.mpr
      rintro _ ⟨v,hv,rfl⟩
      rw [bridge]
      apply (Germ.coe_eq (g := fun _ => (0 : ℚ))).mpr
      filter_upwards [hv,he] with a ha hpr
      simp only [V,cut,if_pos hpr] at ha
      exact (mem_filter.mp ha).2
    let v (a : A) := if hp : proper a (c a) then hp.choose else 0
    have ev : ∀ᶠ a in (u : Filter A), v a ∈ T a ∧ val (c a) (v a) ≠ 0 := by
      filter_upwards [he] with a ha
      simp only [v,dif_pos ha]
      exact ha.choose_spec
    have hh := mem_vanishingIdeal_iff.mp hz _ ⟨v,ev.mono (fun _ hv => hv.1),rfl⟩
    rw [bridge] at hh
    obtain ⟨a,ha,hh'⟩ := (ev.and ((Germ.coe_eq (g := fun _ => (0 : ℚ))).mp hh)).exists
    exact ha.2 hh'
  obtain ⟨M,hM⟩ := not_large u b hn
  refine ⟨M,?_⟩
  filter_upwards [hM] with a ha
  intro d hd
  have hh := le_trans (hc a d) ha
  rw [show cut a d = (T a).filter fun x => val d x = 0 from if_pos hd] at hh
  exact hh

end Selection

section Inverse

variable {I B : Type} (f : B → MvPolynomial I ℚ)
    (D : ℕ → Set (I → ℚ)) (cost : ℕ → ℕ)

def OpenBound : Prop :=
  ∃ (g : MvPolynomial I ℚ) (C b : ℕ), g ≠ 0 ∧ ∀ P ≥ b, ∀ T : Finset (I → ℚ),
    (∀ x ∈ T, x ∈ D P) → (∀ x ∈ T, ∀ y ∈ T, ∀ j, eval x (f j) = eval y (f j)) →
    (∀ x ∈ T, eval x g ≠ 0) → T.card ≤ C * (cost P + 1)

/-- A family with an ultrafilter of scales. The same subfamilies
carry the growth, irreducibility and all marked-power conclusions. -/
def Obstruction : Prop :=
  ∃ (A : Type) (u : Ultrafilter A) (P : A → ℕ) (T : A → Finset (I → ℚ)),
    Tendsto P (u : Filter A) atTop ∧
    (∀ a, ∀ x ∈ T a, x ∈ D (P a)) ∧
    (∀ a, ∀ x ∈ T a, ∀ y ∈ T a, ∀ j, eval x (f j) = eval y (f j)) ∧
    Large u (fun a => cost (P a)) T ∧ Robust u (fun a => cost (P a)) T ∧
    SectionBound u (fun a => cost (P a)) T ∧
    (Cloud u T).Infinite ∧ (vanishingIdeal (KStar u) (Cloud u T)).IsPrime ∧
    (∀ x ∈ Cloud u T, Generic x) ∧ SameFibre f (Cloud u T) ∧
    ∃ s, ∃ b : Fin s → KStar u, Model f (Cloud u T) b ∧
      ∀ r, ¬SparseOver (marked b (Cloud u T) r)

abbrev Test (I : Type) := ℕ × Finset (MvPolynomial I ℚ)

/-- Failure of a uniform open-set estimate can be witnessed on one budget-robust family. -/
theorem extract [Finite I] [Fintype B] (hn : ¬ OpenBound f D cost) :
    Obstruction f D cost := by
  have fail (a : Test I) :
      ∃ (P : ℕ) (T : Finset (I → ℚ)), a.1 ≤ P ∧ a.1 * (cost P + 1) < T.card ∧
        (∀ x ∈ T, x ∈ D P) ∧
        (∀ x ∈ T, ∀ y ∈ T, ∀ j, eval x (f j) = eval y (f j)) ∧
        ∀ x ∈ T, ∀ p ∈ a.2, p ≠ 0 → eval x p ≠ 0 := by
    by_contra hh
    let A := a.2.erase 0
    refine hn ⟨∏ p ∈ A, p, a.1, a.1, prod_ne_zero_iff.mpr (fun _ hp => (mem_erase.mp hp).1), ?_⟩
    intro P hP T hD hf hg
    by_contra! h
    refine hh ⟨P,T,hP,h,hD,hf,?_⟩
    intro x hx p hp hpn
    have tx := hg x hx
    rw [eval_prod] at tx
    exact prod_ne_zero_iff.mp tx p (mem_erase.mpr ⟨hpn,hp⟩)
  choose P T H using fail
  let u := Ultrafilter.of (atTop : Filter (Test I))
  have tail (a : Test I) : ∀ᶠ b in (u : Filter (Test I)), a ≤ b :=
    (eventually_ge_atTop a).filter_mono (Ultrafilter.of_le _)
  have big : Large u (fun a => cost (P a)) T := by
    intro C
    filter_upwards [tail (C,∅)] with a ha
    exact lt_of_le_of_lt (Nat.mul_le_mul_right _ ha.1) (H a).2.1
  obtain ⟨V,hv,hl,hr⟩ := concentrate u _ big
  have hi := large_infinite u _ hl
  have hp := robust_prime u _ hl hr
  have hf (a : Test I) : ∀ x ∈ V a, ∀ y ∈ V a, ∀ j, eval x (f j) = eval y (f j) :=
    fun x hx y hy => (H a).2.2.2.1 x (hv a hx) y (hv a hy)
  have sf : SameFibre f (Cloud u V) := by
    rintro _ ⟨v,hv',rfl⟩ _ ⟨w,hw,rfl⟩ j
    rw [lift_eval,lift_eval]
    exact Germ.coe_eq.mpr ((hv'.and hw).mono fun a h => hf a _ h.1 _ h.2 j)
  obtain ⟨s,b,hb⟩ := mark_generators f _ hi hp sf
  refine ⟨_,u,P,V,tendsto_atTop.2 ?_,fun a x hx => (H a).2.2.1 x (hv a hx),
    hf,hl,hr,uniform_sections u _ hr,hi,hp,?_,sf,s,b,hb,?_⟩
  · intro n
    filter_upwards [tail (n,∅)] with a ha
    exact le_trans ha.1 (H a).1
  · rintro _ ⟨v,hv',rfl⟩ p hpn he
    obtain ⟨a,ha,ht,hv''⟩ := (((lift_zero u v p).mp he).and ((tail (0,{p})).and hv')).exists
    exact (H a).2.2.2.2 _ (hv a hv'') p (ht.2 (mem_singleton_self p)) hpn ha
  · exact fun r h => rational_density u (marked b (Cloud u V) r) (descend h)

theorem obstruction_fails (ho : Obstruction f D cost) : ¬ OpenBound f D cost := by
  obtain ⟨A,u,P,T,ht,hd,hf,hl,_,_,_,_,hg,_⟩ := ho
  rintro ⟨g,C,b,hg0,h⟩
  have bad : ∀ᶠ a in (u : Filter A), ∃ x, x ∈ T a ∧ eval x g = 0 := by
    filter_upwards [ht.eventually (eventually_ge_atTop b),hl C] with a ha hC
    by_contra he
    exact (not_le.mpr hC) (h _ ha _ (hd a) (hf a) fun x hx hxg => he ⟨x,hx,hxg⟩)
  let v (a : A) := if he : ∃ x, x ∈ T a ∧ eval x g = 0 then he.choose else 0
  have ev : ∀ᶠ a in (u : Filter A), v a ∈ T a ∧ eval (v a) g = 0 := by
    filter_upwards [bad] with a ha
    simp only [v,dif_pos ha]
    exact ha.choose_spec
  exact hg _ ⟨v,ev.mono (fun _ hv => hv.1),rfl⟩ g hg0
    ((lift_zero u v g).mpr (ev.mono fun _ hv => hv.2))

theorem obstruction_iff [Finite I] [Fintype B] :
    Obstruction f D cost ↔ ¬ OpenBound f D cost :=
  ⟨obstruction_fails f D cost,extract f D cost⟩

end Inverse

end Contribution.Erdos323ii.Uniform
end

open Filter MvPolynomial Finset
open scoped Classical Asymptotics
noncomputable section
namespace Contribution.Erdos323ii

open _root_.Contribution.Erdos323ii.Uniform

def box (I : Type) (P : ℕ) : Set (I → ℚ) :=
  Set.range (fun x : I → Fin P => fun i => ((x i).val : ℚ))

def diagonal {I : Type} [Fintype I] (k : ℕ) (a : I → ℤ) (_ : Unit) : MvPolynomial I ℚ :=
  ∑ i, C (a i : ℚ) * X i ^ k

theorem eval_diagonal {I : Type} [Fintype I] (k : ℕ) (a : I → ℤ) (x : I → ℕ) (j : Unit) :
    eval (fun i => (x i : ℚ)) (diagonal k a j) = (level k a x : ℚ) := by
  simp [diagonal,level]

theorem slices_from_open {k m : ℕ}
    (h : ∀ (I : Type) [Fintype I], Fintype.card I = m + 1 →
      ∀ a : I → ℤ, (∀ i, a i = 1 ∨ a i = -1) →
        OpenBound (diagonal k a) (box I) id) : SliceLevels k m := by
  intro I fi de hc a ha
  obtain ⟨g,C,b,hg,hb⟩ := h I hc a ha
  refine ⟨g,2*C,max b 1,hg,?_⟩
  intro P hP n
  let V := univ.filter fun x : I → Fin P =>
    good g (fun i => (x i).val) ∧ level k a (fun i => (x i).val) = n
  let z := fun x : I → Fin P => fun i => ((x i).val : ℚ)
  have inj : Function.Injective z := by
    intro x y he
    funext i
    apply Fin.ext
    exact_mod_cast (show ((x i).val : ℚ) = ((y i).val : ℚ) from congrFun he i)
  have hbound := hb P (le_trans (le_max_left _ _) hP) (V.image z)
  have hD : ∀ x ∈ V.image z, x ∈ box I P := by
    intro x hx
    obtain ⟨y,_,rfl⟩ := mem_image.mp hx
    exact ⟨y,rfl⟩
  have hl : ∀ x ∈ V.image z, ∀ j, eval x (diagonal k a j) = (n : ℚ) := by
    intro x hx j
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    exact (eval_diagonal k a (fun i => (y i).val) j).trans
      (congrArg (fun t : ℤ => (t : ℚ)) (mem_filter.mp hy).2.2)
  have hne : ∀ x ∈ V.image z, eval x g ≠ 0 := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    exact (mem_filter.mp hy).2.1
  have he := hbound hD (fun x hx y hy j => (hl x hx j).trans (hl y hy j).symm) hne
  rw [card_image_of_injective _ inj] at he
  apply le_trans he
  have h1 : 1 ≤ P := le_trans (le_max_right _ _) hP
  calc
    C * (id P + 1) ≤ C * (P + P) := Nat.mul_le_mul_left C (Nat.add_le_add_left h1 P)
    _ = 2 * C * P := by ring

/-- An inverse theorem for the precise lower bound in Erdős 323(ii).
No uniformity, non-density or arithmetic-geometric hypothesis is assumed. -/
theorem inverse_323 {k m : ℕ} (hm : 1 ≤ m) (hkm : m < k) :
    (fun x : ℕ => (x : ℝ) ^ ((m : ℝ) / (k : ℝ))) =O[atTop] (fun x : ℕ => (f k m x : ℝ)) ∨
    ∃ (I : Type) (_ : Fintype I) (a : I → ℤ), Fintype.card I = m + 1 ∧
      (∀ i, a i = 1 ∨ a i = -1) ∧ Obstruction (diagonal k a) (box I) id := by
  apply or_iff_not_imp_left.mpr
  intro hn
  by_contra no
  apply hn
  apply lower_bound_of_slices hm hkm
  apply slices_from_open
  intro I fi hc a ha
  by_contra h
  exact no ⟨I,fi,a,hc,ha,extract _ _ _ h⟩

end Contribution.Erdos323ii
end
