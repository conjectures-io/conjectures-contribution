import Mathlib.Tactic
import FormalConjectures.ErdosProblems.«885»

/-! For every positive number of rows, a doubling recurrence constructs three
strictly increasing positive common factor differences. -/

namespace Contribution.Erdos885ThreeDifferences

open Erdos885

private theorem mem_factor_iff {n d : ℕ} :
    d ∈ factorDifferenceSet n ↔ ∃ b : ℕ, n = b * (b + d) := by
  constructor
  · rintro ⟨a, b, rfl, hd⟩
    rcases le_total a b with hab | hba
    · rw [abs_of_nonpos (sub_nonpos.mpr (by exact_mod_cast hab))] at hd
      exact ⟨a, by rw [show a + d = b by omega]⟩
    · rw [abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast hba))] at hd
      exact ⟨b, by rw [show b + d = a by omega, Nat.mul_comm]⟩
  · rintro ⟨b, rfl⟩
    refine ⟨b, b + d, rfl, ?_⟩
    push_cast
    rw [show (b : ℤ) - (b + d) = -d by ring, abs_neg, abs_of_nonneg (by positivity)]

/-- The equation itself forces the parity needed to divide both factors by two. -/
private theorem parity_of_square {d n s : ℕ} (h : d^2 + 4*n = s^2) : s % 2 = d % 2 := by
  have hmod := congrArg (· % 4) h
  simp only [Nat.add_mod, Nat.mul_mod_right, Nat.add_zero, Nat.mod_mod] at hmod
  have residue (x : ℕ) : x^2 % 4 = x % 2 := by
    rw [pow_two, Nat.mul_mod]
    have hx : x % 4 < 4 := Nat.mod_lt _ (by decide)
    interval_cases h : x % 4 <;> omega
  simpa only [residue] using hmod.symm

private theorem mem_iff_square {n d : ℕ} :
    d ∈ factorDifferenceSet n ↔ ∃ s : ℕ, d^2 + 4*n = s^2 := by
  rw [mem_factor_iff]
  constructor
  · rintro ⟨b, rfl⟩
    exact ⟨2*b+d, by ring⟩
  · rintro ⟨s, hs⟩
    have hds : d ≤ s := by
      by_contra! h
      nlinarith [Nat.pow_lt_pow_left h (by decide : 2 ≠ 0)]
    have hpar := parity_of_square hs
    let b := (s-d)/2
    have hb : s = 2*b+d := by dsimp [b]; omega
    exact ⟨b, by rw [hb] at hs; nlinarith⟩

private theorem difference_finite {n : ℕ} (hn : 1 ≤ n) : (factorDifferenceSet n).Finite := by
  apply (Set.finite_Iic n).subset
  intro d hd
  obtain ⟨b, rfl⟩ := mem_factor_iff.mp hd
  have hb : b ≠ 0 := by rintro rfl; simp at hn
  exact le_trans (Nat.le_add_left d b) (Nat.le_mul_of_pos_left _ (by omega))

/-- A, B, C encode the roots with common denominator H. All three roots have odd
numerators; the odd part V of H tracks distinctness under doubling. -/
structure Row (i : ℕ) where
  A : ℤ
  B : ℤ
  C : ℤ
  V : ℤ
  oddA : Odd A
  oddB : Odd B
  oddC : Odd C
  oddV : Odd V
  gapB : B^2 = A^2 + 3*(2^(i+2)*V)^2
  gapC : C^2 = A^2 + 8*(2^(i+2)*V)^2

def Row.H {i : ℕ} (r : Row i) : ℤ := 2^(i+2)*r.V

def first : Row 0 where
  A := 23
  B := 31
  C := 41
  V := 3
  oddA := ⟨11, rfl⟩
  oddB := ⟨15, rfl⟩
  oddC := ⟨20, rfl⟩
  oddV := ⟨1, rfl⟩
  gapB := by decide
  gapC := by decide

def numerator (a b c : ℤ) := a^2*b^2 + a^2*c^2 - b^2*c^2

private theorem numerator_odd {a b c : ℤ} (ha : Odd a) (hb : Odd b) (hc : Odd c) :
    Odd (numerator a b c) := by
  exact ((ha.pow.mul hb.pow).add_odd (ha.pow.mul hc.pow)).sub_odd (hb.pow.mul hc.pow)

private theorem gap (a b c : ℤ) :
    (numerator b a c)^2 - (numerator a b c)^2 =
      (2*a*b*c)^2 * (b^2-a^2) := by unfold numerator; ring

def step {i : ℕ} (r : Row i) : Row (i+1) where
  A := numerator r.A r.B r.C
  B := numerator r.B r.A r.C
  C := numerator r.C r.A r.B
  V := r.V*r.A*r.B*r.C
  oddA := numerator_odd r.oddA r.oddB r.oddC
  oddB := numerator_odd r.oddB r.oddA r.oddC
  oddC := numerator_odd r.oddC r.oddA r.oddB
  oddV := ((r.oddV.mul r.oddA).mul r.oddB).mul r.oddC
  gapB := by
    have h := gap r.A r.B r.C
    rw [r.gapB] at h
    rw [show i+1+2 = (i+2)+1 by omega, pow_succ]
    linear_combination h
  gapC := by
    have h := gap r.A r.C r.B
    have hs : numerator r.A r.C r.B = numerator r.A r.B r.C := by unfold numerator; ring
    rw [hs, r.gapC] at h
    rw [show i+1+2 = (i+2)+1 by omega, pow_succ]
    linear_combination h

def rows : (i : ℕ) → Row i
  | 0 => first
  | i+1 => step (rows i)

private theorem odd_ne_zero {z : ℤ} (h : Odd z) : z ≠ 0 := by
  obtain ⟨t,ht⟩ := h
  omega

private theorem Row.nonzeroH {i : ℕ} (r : Row i) : r.H ≠ 0 := by
  exact mul_ne_zero (pow_ne_zero _ (by decide)) (odd_ne_zero r.oddV)

/-- Increasing the power of two in the denominator distinguishes rows, even
after squaring and taking absolute values. -/
private theorem distinct_ratios {i j : ℕ} (hij : i < j) (r : Row i) (s : Row j) :
    (r.A*s.H)^2 ≠ (s.A*r.H)^2 := by
  intro hs
  obtain ⟨m, hm⟩ : ∃ m, j = i + 1 + m := ⟨j-(i+1), by omega⟩
  have hp : (2:ℤ)^(j+2) = 2^(i+2)*(2*2^m) := by
    rw [show j+2 = (i+2)+(m+1) by omega, pow_add, pow_succ]; ring
  unfold Row.H at hs
  rw [hp] at hs
  have hf : ((2:ℤ)^(i+2))^2 ≠ 0 := by positivity
  have hcancel : ((r.A*s.V)*(2*2^m))^2 = (s.A*r.V)^2 := by
    apply mul_right_cancel₀ hf
    linear_combination hs
  have ho := (s.oddA.mul r.oddV).mul (s.oddA.mul r.oddV)
  obtain ⟨t, ht⟩ := ho
  have he : ((r.A*s.V)*(2*2^m))^2 = 2*(2*(r.A*s.V*2^m)^2) := by ring
  rw [he, show (s.A*r.V)^2 = (s.A*r.V)*(s.A*r.V) by ring, ht] at hcancel
  omega

/-- After clearing the finitely many denominators, select the least first-column
root as the anchor. Its three positive roots become the common differences. -/
theorem arbitrarily_many_rows_three_differences (k : ℕ) :
    ∃ Ns : Finset ℕ, (∀ n ∈ Ns, 0 < n) ∧ Ns.card = k ∧
      ∃ d e f : ℕ, 0 < d ∧ d < e ∧ e < f ∧ ∀ n ∈ Ns,
        d ∈ factorDifferenceSet n ∧ e ∈ factorDifferenceSet n ∧ f ∈ factorDifferenceSet n := by
  classical
  let R (i : Fin (k+1)) := rows i.val
  let L : ℤ := ∏ i, (R i).H
  let scale (i : Fin (k+1)) : ℤ := ∏ j ∈ (Finset.univ.erase i), (R j).H
  have hL : L ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i _ => (R i).nonzeroH)
  have hscale (i : Fin (k+1)) : scale i * (R i).H = L :=
    Finset.prod_erase_mul _ _ (Finset.mem_univ i)
  let X (i : Fin (k+1)) := (scale i * (R i).A).natAbs
  let Y (i : Fin (k+1)) := (scale i * (R i).B).natAbs
  let Z (i : Fin (k+1)) := (scale i * (R i).C).natAbs
  have gaps (i : Fin (k+1)) :
      (Y i)^2 = (X i)^2 + 3*L.natAbs^2 ∧ (Z i)^2 = (X i)^2 + 8*L.natAbs^2 := by
    have hb : (R i).B^2 = (R i).A^2 + 3*(R i).H^2 := (R i).gapB
    have hc : (R i).C^2 = (R i).A^2 + 8*(R i).H^2 := (R i).gapC
    have lifted (u : ℤ) (c : ℕ) (hu : u^2 = (R i).A^2 + c*(R i).H^2) :
        (scale i * u).natAbs^2 = (X i)^2 + c*L.natAbs^2 := by
      apply Int.ofNat_inj.mp
      push_cast
      dsimp only [X]
      simp only [Int.natAbs_pow_two, sq_abs]
      rw [← hscale i]
      linear_combination (scale i)^2 * hu
    exact ⟨lifted _ 3 hb, lifted _ 8 hc⟩
  have distinct (i j : Fin (k+1)) (hlt : i < j) : X i ≠ X j := by
    intro h
    have hs : (scale i * (R i).A)^2 = (scale j * (R j).A)^2 := by
      rcases Int.natAbs_eq_natAbs_iff.mp h with he | he
      · rw [he]
      · rw [he, neg_sq]
    apply distinct_ratios hlt (R i) (R j)
    apply mul_right_cancel₀ (pow_ne_zero 2 hL)
    calc
      ((R i).A*(R j).H)^2*L^2 = (scale i*(R i).A)^2*((R i).H*(R j).H)^2 := by
        rw [← hscale i]; ring
      _ = (scale j*(R j).A)^2*((R i).H*(R j).H)^2 := by rw [hs]
      _ = ((R j).A*(R i).H)^2*L^2 := by rw [← hscale j]; ring
  have hinj : Function.Injective X := by
    intro i j h
    rcases lt_trichotomy i j with hij | hij | hji
    · exact False.elim (distinct i j hij h)
    · exact hij
    · exact False.elim (distinct j i hji h.symm)
  let T := Finset.univ.image X
  have hT : T.Nonempty := ⟨X 0, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  let a := T.min' hT
  obtain ⟨p, _, hp⟩ := Finset.mem_image.mp (T.min'_mem hT)
  change X p = a at hp
  let U := T.erase a
  let n (x : ℕ) := x^2 - a^2
  have small {x : ℕ} (hx : x ∈ U) : a < x := T.min'_lt_of_mem_erase_min' hT hx
  have diff {x : ℕ} (hx : x ∈ U) : n x + a^2 = x^2 :=
    Nat.sub_add_cancel (Nat.pow_le_pow_left (small hx).le 2)
  have nonzeroX : X p ≠ 0 := by
    have hs : scale p ≠ 0 := by intro hz; have := hscale p; rw [hz, zero_mul] at this; exact hL this.symm
    exact Int.natAbs_ne_zero.mpr (mul_ne_zero hs (odd_ne_zero (R p).oddA))
  refine ⟨U.image n, ?_, ?_, 2*a, 2*Y p, 2*Z p, ?_, ?_, ?_, ?_⟩
  · intro m hm
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hm
    have := Nat.pow_lt_pow_left (small hx) (by decide : 2 ≠ 0)
    have := diff hx
    omega
  · rw [Finset.card_image_of_injOn]
    · have hc : T.card = k+1 := by simp [T, Finset.card_image_of_injective _ hinj]
      rw [Finset.card_erase_of_mem (T.min'_mem hT), hc]; omega
    · intro x hx y hy h
      have hxy : x^2 = y^2 := by have := diff hx; have := diff hy; omega
      exact Nat.pow_left_injective (by decide : 2 ≠ 0) hxy
  · omega
  · have hl : 0 < L.natAbs := Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hL)
    have hh := (gaps p).1
    rw [hp] at hh
    by_contra! h
    have := Nat.pow_le_pow_left (show Y p ≤ a by omega) 2
    nlinarith
  · have hl : 0 < L.natAbs := Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hL)
    obtain ⟨hb,hc⟩ := gaps p
    by_contra! h
    have := Nat.pow_le_pow_left (show Z p ≤ Y p by omega) 2
    nlinarith
  · intro m hm
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hm
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (Finset.mem_of_mem_erase hx)
    change X i = x at hi
    have hn := diff hx
    obtain ⟨hbi,hci⟩ := gaps i
    obtain ⟨hbp,hcp⟩ := gaps p
    rw [hi] at hbi hci
    rw [hp] at hbp hcp
    exact ⟨mem_iff_square.mpr ⟨2*x, by nlinarith⟩,
      mem_iff_square.mpr ⟨2*Y i, by nlinarith⟩, mem_iff_square.mpr ⟨2*Z i, by nlinarith⟩⟩

theorem three_intersection_ncard (k : ℕ) (hk : 1 ≤ k) :
    ∃ Ns : Finset ℕ, (∀ n ∈ Ns, 1 ≤ n) ∧ Ns.card = k ∧
      (⋂ n ∈ Ns, factorDifferenceSet n).ncard ≥ 3 := by
  obtain ⟨Ns,hp,hk',d,e,f,_,hde,hef,h⟩ := arbitrarily_many_rows_three_differences k
  obtain ⟨n,hn⟩ := Finset.card_pos.mp (show 0 < Ns.card by omega)
  have hfin : (⋂ m ∈ Ns, factorDifferenceSet m).Finite :=
    (difference_finite (hp n hn)).subset (Set.iInter₂_subset n hn)
  have hsub : ({d,e,f} : Set ℕ) ⊆ ⋂ m ∈ Ns, factorDifferenceSet m := by
    intro x hx
    apply Set.mem_iInter₂.mpr
    intro m hm
    obtain ⟨hd,he,hf⟩ := h m hm
    rcases hx with rfl | rfl | hx
    · exact hd
    · exact he
    · change x = f at hx
      exact hx ▸ hf
  have hcard : ({d,e,f} : Set ℕ).ncard = 3 :=
    Set.ncard_eq_three.mpr ⟨d,e,f,hde.ne,(lt_trans hde hef).ne,hef.ne,rfl⟩
  exact ⟨Ns, hp, hk', hcard ▸ Set.ncard_le_ncard hsub hfin⟩

end Contribution.Erdos885ThreeDifferences
