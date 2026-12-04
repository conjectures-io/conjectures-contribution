import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Universal Odd-`k` Structural, `5`-adic, and Diophantine Approximation Framework (Erdős #686, `N = 25`)

Formalizes the complete unconditional structural, polynomial-approximation, and `5`-adic
framework for **all odd block lengths** `k = 2 * r + 1 ≥ 3` (`r ≥ 1`) in Erdős Problem #686
(`N = 25`):
  `∏ i ∈ Finset.Icc 1 (2 * r + 1), (m + i) = 25 * ∏ i ∈ Finset.Icc 1 (2 * r + 1), (n + i)`
  (`n + (2 * r + 1) ≤ m`).

Complements `proofs/general_even_k.lean` for the odd-length frontier (`k = 3, 5, 7, 9, ...`).

## Main Results
1. **Symmetric Midpoint Polynomial Reduction (`P_odd`):**
   * `midpoint_prod_odd`: `((∏ i ∈ Icc 1 (2 * r + 1), (m + i) : ℕ) : ℤ) = P_odd r (m + r + 1)`.
   * `odd_k_iff_P_odd`: Exact equivalence with `P_odd r (m + r + 1) = 25 * P_odd r (n + r + 1)`.
   * `P_odd_pos`, `P_odd_strictMono`, `odd_k_x_gt_y`: Positivity, strict monotonicity, and gap bounds.
2. **Exact Sum-of-Squares & Two-Sided Leading-Term Sandwich (All `r ≥ 1`):**
   * `S1 r := ∑ j ∈ Icc 1 r, j ^ 2`, `six_mul_S1`: `6 * S1 r = r * (r + 1) * (2 * r + 1)`.
   * `P_odd_le_pow`, `P_odd_le_sub_pow`, `P_odd_ge_pow_sub_r_sq`, and the sharp Bernoulli/Weierstrass
     lower bound `P_odd_ge_sub_S1`:
     `x ^ (2 * r + 1) - (S1 r : ℤ) * x ^ (2 * r - 1) ≤ P_odd r x ≤ x ^ (2 * r + 1)`.
3. **Universal Odd-`k` Linear Ratio & Effective `O(1 / y^2)` Diophantine Bounds:**
   * `odd_k_x_lt_three_y` (`x < 3 * y` for all `r ≥ 1`), `odd_k_x_lt_five_y`, and
     `odd_k_x_lt_two_y` (`x < 2 * y` for all `r ≥ 2`, i.e., all odd `k ≥ 5`).
   * `odd_k_thue_bound`: `|x ^ (2 * r + 1) - 25 * y ^ (2 * r + 1)| ≤ 25 * (S1 r : ℤ) * x ^ (2 * r - 1)`.
   * `odd_k_diophantine_approx` & `odd_k_diophantine_approx_rat`:
     `|x ^ (2 * r + 1) - 25 * y ^ (2 * r + 1)| ≤ oddThueConst r * y ^ (2 * r - 1)` and
     `|((x : ℚ) / y) ^ (2 * r + 1) - 25| ≤ (oddThueConst r : ℚ) / (y : ℚ) ^ 2`.
4. **Exact `5`-adic Valuation & Modular Obstruction Laws:**
   * `odd_k_five_valuation`: `padicValNat 5 (∏ (m + i)) = padicValNat 5 (∏ (n + i)) + 2`.
   * `odd_k_exists_dvd_25`: For **every** odd `k = 2 * r + 1 ≥ 3`, at least one factor in
     `[m + 1, m + 2 * r + 1]` is divisible by `25`.
   * `k5_five_adic_structure`: For `k = 5`, there exist unique `i_m, i_n ∈ Icc 1 5` and `a, b ∈ ℕ`
     with `m + i_m = 5 * a`, `n + i_n = 5 * b`, `padicValNat 5 a = padicValNat 5 b + 2`,
     forcing **`125 ∣ (m + i_m)`**.
5. **Sharp `k = 5` Instantiation (`k5_sharp_diophantine_bound`):**
   * For every `k = 5` solution (`x = m + 3`, `y = n + 3 ≥ 3`):
     `y ≥ 23`, `19 * y < 10 * x`, `x < 2 * y`, `0 < 25 * y ^ 5 - x ^ 5`,
     `25 * y ^ 5 - x ^ 5 < 91 * y ^ 3`, and a unique element of `{m + 1, ..., m + 5}` is
     divisible by `125`.
-/

namespace Contribution.Erdos686GeneralOddKTwentyFive

open Finset

/-! ## 0. Version-Agnostic Product Monotonicity Helpers -/

private lemma int_prod_le_prod {ι : Type*} [DecidableEq ι] {s : Finset ι} {f g : ι → ℤ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hga : f a ≤ g a := hfg a (Finset.mem_insert_self a s)
    have hps_nn : 0 ≤ ∏ i ∈ s, f i :=
      Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hps_le : ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i :=
      ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
         (fun i hi => hfg i (Finset.mem_insert_of_mem hi))
    calc f a * ∏ i ∈ s, f i ≤ g a * ∏ i ∈ s, f i := mul_le_mul_of_nonneg_right hga hps_nn
      _ ≤ g a * ∏ i ∈ s, g i := mul_le_mul_of_nonneg_left hps_le (le_trans hfa hga)

private lemma int_prod_lt_prod {ι : Type*} [DecidableEq ι] {s : Finset ι}
    (hne : s.Nonempty) {f g : ι → ℤ}
    (hf : ∀ i ∈ s, 0 < f i) (hfg : ∀ i ∈ s, f i < g i) :
    ∏ i ∈ s, f i < ∏ i ∈ s, g i := by
  induction s using Finset.induction_on with
  | empty => simp at hne
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hfa : 0 < f a := hf a (Finset.mem_insert_self a s)
    have hga : f a < g a := hfg a (Finset.mem_insert_self a s)
    by_cases hs : s.Nonempty
    · have hfs : ∀ i ∈ s, 0 < f i := fun i hi => hf i (Finset.mem_insert_of_mem hi)
      have hgs : ∀ i ∈ s, f i < g i := fun i hi => hfg i (Finset.mem_insert_of_mem hi)
      have hps_pos : 0 < ∏ i ∈ s, f i := Finset.prod_pos hfs
      have hps_lt : ∏ i ∈ s, f i < ∏ i ∈ s, g i := ih hs hfs hgs
      calc f a * ∏ i ∈ s, f i < g a * ∏ i ∈ s, f i := mul_lt_mul_of_pos_right hga hps_pos
        _ < g a * ∏ i ∈ s, g i := mul_lt_mul_of_pos_left hps_lt (lt_trans hfa hga)
    · simp [Finset.not_nonempty_iff_eq_empty.mp hs, hga]

/-! ## 1. Symmetric Midpoint Polynomial Reduction (`P_odd`) -/

/-- Symmetric midpoint polynomial `P_{2r+1}(x) = x * ∏_{j=1}^r (x^2 - j^2)`. -/
def P_odd (r : ℕ) (x : ℤ) : ℤ :=
  x * ∏ j ∈ Finset.Icc 1 r, (x ^ 2 - (j : ℤ) ^ 2)

private lemma left_half_prod_odd (r m : ℕ) :
    ∏ i ∈ Finset.Icc 1 r, ((m : ℤ) + i) =
      ∏ j ∈ Finset.Icc 1 r, (((m : ℤ) + r + 1) - (j : ℤ)) := by
  refine Finset.prod_bij (fun i _ => r + 1 - i) ?hi ?hinj ?hsurj ?heq
  · intro i hi
    rw [Finset.mem_Icc] at hi ⊢; omega
  · intro i₁ hi₁ i₂ hi₂ h
    rw [Finset.mem_Icc] at hi₁ hi₂; omega
  · intro j hj
    rw [Finset.mem_Icc] at hj
    exact ⟨r + 1 - j, Finset.mem_Icc.mpr (by omega), by omega⟩
  · intro i hi
    rw [Finset.mem_Icc] at hi
    have hle : i ≤ r + 1 := by omega
    rw [Nat.cast_sub hle]
    push_cast
    ring

private lemma right_half_prod_odd (r m : ℕ) :
    ∏ i ∈ Finset.Icc (r + 2) (2 * r + 1), ((m : ℤ) + i) =
      ∏ j ∈ Finset.Icc 1 r, (((m : ℤ) + r + 1) + (j : ℤ)) := by
  refine Finset.prod_bij (fun i _ => i - (r + 1)) ?hi ?hinj ?hsurj ?heq
  · intro i hi
    rw [Finset.mem_Icc] at hi ⊢; omega
  · intro i₁ hi₁ i₂ hi₂ h
    rw [Finset.mem_Icc] at hi₁ hi₂; omega
  · intro j hj
    rw [Finset.mem_Icc] at hj
    exact ⟨j + (r + 1), Finset.mem_Icc.mpr (by omega), by omega⟩
  · intro i hi
    rw [Finset.mem_Icc] at hi
    have hle : r + 1 ≤ i := by omega
    rw [Nat.cast_sub hle]
    push_cast
    ring

/-- **Midpoint Product Identity for Odd Block Lengths**:
`∏_{i=1}^{2r+1} (m + i) = P_odd r (m + r + 1)`. -/
theorem midpoint_prod_odd (r m : ℕ) :
    ((∏ i ∈ Finset.Icc 1 (2 * r + 1), (m + i) : ℕ) : ℤ) =
      P_odd r ((m : ℤ) + r + 1) := by
  push_cast
  have hsplit1 : Finset.Icc 1 (2 * r + 1) =
      insert (r + 1) (Finset.Icc 1 r ∪ Finset.Icc (r + 2) (2 * r + 1)) := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_union]
    omega
  have hnot : r + 1 ∉ Finset.Icc 1 r ∪ Finset.Icc (r + 2) (2 * r + 1) := by
    simp only [Finset.mem_union, Finset.mem_Icc]
    omega
  have hdisj : Disjoint (Finset.Icc 1 r) (Finset.Icc (r + 2) (2 * r + 1)) := by
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    rw [Finset.mem_Icc] at hx₁ hx₂
    omega
  rw [hsplit1, Finset.prod_insert hnot, Finset.prod_union hdisj,
    left_half_prod_odd, right_half_prod_odd, ← Finset.prod_mul_distrib]
  unfold P_odd
  have hmid : (m : ℤ) + ((r + 1 : ℕ) : ℤ) = (m : ℤ) + r + 1 := by push_cast; ring
  rw [hmid]
  congr 1
  refine Finset.prod_congr rfl fun j _ => ?_
  ring

/-- **Exact Odd-`k` Polynomial Reduction**:
`∏_{i=1}^{2r+1} (m + i) = 25 * ∏_{i=1}^{2r+1} (n + i)` iff
`P_odd r (m + r + 1) = 25 * P_odd r (n + r + 1)`. -/
theorem odd_k_iff_P_odd (r m n : ℕ) :
    (∏ i ∈ Finset.Icc 1 (2 * r + 1), (m + i) =
        25 * ∏ i ∈ Finset.Icc 1 (2 * r + 1), (n + i)) ↔
      P_odd r ((m : ℤ) + r + 1) = 25 * P_odd r ((n : ℤ) + r + 1) := by
  rw [← midpoint_prod_odd r m, ← midpoint_prod_odd r n]
  constructor
  · intro h; exact_mod_cast h
  · intro h; exact_mod_cast h

/-- Positivity of `P_odd r x` for all `x > r`. -/
theorem P_odd_pos {r : ℕ} {x : ℤ} (hx : (r : ℤ) < x) : 0 < P_odd r x := by
  unfold P_odd
  have hx0 : 0 < x := by omega
  refine mul_pos hx0 (Finset.prod_pos fun j hj => ?_)
  rw [Finset.mem_Icc] at hj
  have hj_le : (j : ℤ) < x := lt_of_le_of_lt (Int.ofNat_le.mpr hj.2) hx
  have hj_pos : 0 ≤ (j : ℤ) := Int.natCast_nonneg j
  nlinarith

/-- Strict monotonicity of `P_odd r` on `{x : ℤ | r < x}`. -/
theorem P_odd_strictMono {r : ℕ} {x y : ℤ} (hx : (r : ℤ) < x) (hxy : x < y) :
    P_odd r x < P_odd r y := by
  unfold P_odd
  have hx0 : 0 < x := by omega
  have hpx_pos : 0 < ∏ j ∈ Finset.Icc 1 r, (x ^ 2 - (j : ℤ) ^ 2) := by
    refine Finset.prod_pos fun j hj => ?_
    rw [Finset.mem_Icc] at hj
    have hj_le : (j : ℤ) < x := lt_of_le_of_lt (Int.ofNat_le.mpr hj.2) hx
    have hj_pos : 0 ≤ (j : ℤ) := Int.natCast_nonneg j
    nlinarith
  have hprod_le :
      ∏ j ∈ Finset.Icc 1 r, (x ^ 2 - (j : ℤ) ^ 2) ≤
        ∏ j ∈ Finset.Icc 1 r, (y ^ 2 - (j : ℤ) ^ 2) := by
    refine int_prod_le_prod (fun j hj => ?_) (fun j _ => ?_)
    · rw [Finset.mem_Icc] at hj
      have hj_le : (j : ℤ) < x := lt_of_le_of_lt (Int.ofNat_le.mpr hj.2) hx
      have hj_pos : 0 ≤ (j : ℤ) := Int.natCast_nonneg j
      nlinarith
    · nlinarith
  calc x * ∏ j ∈ Finset.Icc 1 r, (x ^ 2 - (j : ℤ) ^ 2)
      < y * ∏ j ∈ Finset.Icc 1 r, (x ^ 2 - (j : ℤ) ^ 2) :=
        mul_lt_mul_of_pos_right hxy hpx_pos
    _ ≤ y * ∏ j ∈ Finset.Icc 1 r, (y ^ 2 - (j : ℤ) ^ 2) :=
        mul_le_mul_of_nonneg_left hprod_le (by omega)

/-- Midpoint gap bounds from `n + (2 * r + 1) ≤ m`. -/
theorem odd_k_x_gt_y {r m n : ℕ} (hmn : n + (2 * r + 1) ≤ m) :
    ((n : ℤ) + r + 1) + (2 * (r : ℤ) + 1) ≤ (m : ℤ) + r + 1 ∧
      (r : ℤ) + 1 ≤ (n : ℤ) + r + 1 := by
  omega

/-! ## 2. Exact Sum-of-Squares `S1 r` & Two-Sided Leading-Term Sandwich -/

/-- Sum of squares `S1 r = ∑_{j=1}^r j^2`. -/
def S1 (r : ℕ) : ℕ :=
  ∑ j ∈ Finset.Icc 1 r, j ^ 2

/-- Closed-form identity `6 * S1 r = r * (r + 1) * (2 * r + 1)`. -/
theorem six_mul_S1 (r : ℕ) : 6 * S1 r = r * (r + 1) * (2 * r + 1) := by
  induction r with
  | zero =>
    simp [S1]
  | succ r ih =>
    have hsplit : Finset.Icc 1 (r + 1) = insert (r + 1) (Finset.Icc 1 r) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : r + 1 ∉ Finset.Icc 1 r := by simp
    unfold S1 at ih ⊢
    rw [hsplit, Finset.sum_insert hnot]
    linarith

/-- Leading-term upper bound `P_odd r x ≤ x ^ (2 * r + 1)` for all `x > r`. -/
theorem P_odd_le_pow {r : ℕ} {x : ℤ} (hx : (r : ℤ) < x) :
    P_odd r x ≤ x ^ (2 * r + 1) := by
  unfold P_odd
  have hx0 : 0 < x := by omega
  have hprod : ∏ j ∈ Finset.Icc 1 r, (x ^ 2 - (j : ℤ) ^ 2) ≤ ∏ _j ∈ Finset.Icc 1 r, x ^ 2 := by
    refine int_prod_le_prod (fun j hj => ?_) (fun j _ => ?_)
    · rw [Finset.mem_Icc] at hj
      have hj_le : (j : ℤ) < x := lt_of_le_of_lt (Int.ofNat_le.mpr hj.2) hx
      have hj_pos : 0 ≤ (j : ℤ) := Int.natCast_nonneg j
      nlinarith
    · nlinarith
  rw [Finset.prod_const, Nat.card_Icc] at hprod
  have hcard : r + 1 - 1 = r := by omega
  rw [hcard, ← pow_mul] at hprod
  have hmul : x * ∏ j ∈ Finset.Icc 1 r, (x ^ 2 - (j : ℤ) ^ 2) ≤ x * x ^ (2 * r) :=
    mul_le_mul_of_nonneg_left hprod (le_of_lt hx0)
  have hpow : x * x ^ (2 * r) = x ^ (2 * r + 1) := by rw [pow_succ]; ring
  linarith

/-- Sharper leading-term upper bound `P_odd r x ≤ x ^ (2 * r + 1) - x ^ (2 * r - 1)` for `r ≥ 1, x > r`. -/
theorem P_odd_le_sub_pow {r : ℕ} (hr : 1 ≤ r) {x : ℤ} (hx : (r : ℤ) < x) :
    P_odd r x ≤ x ^ (2 * r + 1) - x ^ (2 * r - 1) := by
  unfold P_odd
  have hx0 : 0 < x := by omega
  have hsplit : Finset.Icc 1 r = insert 1 (Finset.Icc 2 r) := by
    ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hnot : (1 : ℕ) ∉ Finset.Icc 2 r := by simp
  rw [hsplit, Finset.prod_insert hnot]
  have hrest :
      ∏ j ∈ Finset.Icc 2 r, (x ^ 2 - (j : ℤ) ^ 2) ≤ ∏ _j ∈ Finset.Icc 2 r, x ^ 2 := by
    refine int_prod_le_prod (fun j hj => ?_) (fun j _ => ?_)
    · rw [Finset.mem_Icc] at hj
      have hj_le : (j : ℤ) < x := lt_of_le_of_lt (Int.ofNat_le.mpr hj.2) hx
      have hj_pos : 0 ≤ (j : ℤ) := Int.natCast_nonneg j
      nlinarith
    · nlinarith
  rw [Finset.prod_const, Nat.card_Icc] at hrest
  have hcard : r + 1 - 2 = r - 1 := by omega
  rw [hcard, ← pow_mul] at hrest
  have h1pos : 0 ≤ x ^ 2 - ((1 : ℕ) : ℤ) ^ 2 := by
    have hx1 : 1 ≤ x := by omega
    push_cast; nlinarith
  have hmul : x * ((x ^ 2 - ((1 : ℕ) : ℤ) ^ 2) * ∏ j ∈ Finset.Icc 2 r, (x ^ 2 - (j : ℤ) ^ 2)) ≤
      x * ((x ^ 2 - 1) * x ^ (2 * (r - 1))) := by
    refine mul_le_mul_of_nonneg_left ?_ (le_of_lt hx0)
    have hstep := mul_le_mul_of_nonneg_left hrest h1pos
    simpa using hstep
  have hpow1 : x * (x ^ 2 * x ^ (2 * (r - 1))) = x ^ (2 * r + 1) := by
    have he : 1 + 2 + 2 * (r - 1) = 2 * r + 1 := by omega
    calc x * (x ^ 2 * x ^ (2 * (r - 1)))
        = x ^ 1 * x ^ 2 * x ^ (2 * (r - 1)) := by ring
      _ = x ^ (1 + 2 + 2 * (r - 1)) := by rw [← pow_add, ← pow_add]
      _ = x ^ (2 * r + 1) := by rw [he]
  have hpow2 : x * x ^ (2 * (r - 1)) = x ^ (2 * r - 1) := by
    have he : 1 + 2 * (r - 1) = 2 * r - 1 := by omega
    calc x * x ^ (2 * (r - 1))
        = x ^ 1 * x ^ (2 * (r - 1)) := by ring
      _ = x ^ (1 + 2 * (r - 1)) := by rw [← pow_add]
      _ = x ^ (2 * r - 1) := by rw [he]
  have hexp : x * ((x ^ 2 - 1) * x ^ (2 * (r - 1))) =
      x * (x ^ 2 * x ^ (2 * (r - 1))) - x * x ^ (2 * (r - 1)) := by ring
  linarith

/-- Coarse polynomial lower bound `(x^2 - r^2)^r * x ≤ P_odd r x` for all `x > r`. -/
theorem P_odd_ge_pow_sub_r_sq {r : ℕ} {x : ℤ} (hx : (r : ℤ) < x) :
    (x ^ 2 - (r : ℤ) ^ 2) ^ r * x ≤ P_odd r x := by
  unfold P_odd
  have hx0 : 0 < x := by omega
  have hprod :
      ∏ _j ∈ Finset.Icc 1 r, (x ^ 2 - (r : ℤ) ^ 2) ≤
        ∏ j ∈ Finset.Icc 1 r, (x ^ 2 - (j : ℤ) ^ 2) := by
    refine int_prod_le_prod (fun _ _ => ?_) (fun j hj => ?_)
    · have hr0 : 0 ≤ (r : ℤ) := Int.natCast_nonneg r
      nlinarith
    · rw [Finset.mem_Icc] at hj
      have hj_le : (j : ℤ) ≤ r := Int.ofNat_le.mpr hj.2
      have hj0 : 0 ≤ (j : ℤ) := Int.natCast_nonneg j
      nlinarith
  rw [Finset.prod_const, Nat.card_Icc] at hprod
  have hcard : r + 1 - 1 = r := by omega
  rw [hcard] at hprod
  have hmul := mul_le_mul_of_nonneg_left hprod (le_of_lt hx0)
  linarith

/-- Pure-integer Bernoulli/Weierstrass product inequality:
if `0 ≤ a j ≤ X` for all `j ∈ Icc 1 r` (`r ≥ 1`), then
`X ^ r - (∑ j ∈ Icc 1 r, a j) * X ^ (r - 1) ≤ ∏ j ∈ Icc 1 r, (X - a j)`. -/
private lemma bernoulli_prod_sub_ge {r : ℕ} (hr : 1 ≤ r) {X : ℤ} (hX : 0 ≤ X)
    {a : ℕ → ℤ} (ha0 : ∀ j ∈ Finset.Icc 1 r, 0 ≤ a j) (haX : ∀ j ∈ Finset.Icc 1 r, a j ≤ X) :
    X ^ r - (∑ j ∈ Finset.Icc 1 r, a j) * X ^ (r - 1) ≤
      ∏ j ∈ Finset.Icc 1 r, (X - a j) := by
  induction r, hr using Nat.le_induction with
  | base =>
    simp
  | succ k hk ih =>
    have hsplit : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : k + 1 ∉ Finset.Icc 1 k := by simp
    have hmem_sub : ∀ j ∈ Finset.Icc 1 k, j ∈ Finset.Icc 1 (k + 1) := by
      intro j hj; rw [Finset.mem_Icc] at hj ⊢; omega
    have hih := ih (fun j hj => ha0 j (hmem_sub j hj)) (fun j hj => haX j (hmem_sub j hj))
    have hak_nn : 0 ≤ a (k + 1) := ha0 (k + 1) (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)
    have hXak_nn : 0 ≤ X - a (k + 1) := by
      have := haX (k + 1) (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)
      omega
    have hsum_nn : 0 ≤ ∑ j ∈ Finset.Icc 1 k, a j :=
      Finset.sum_nonneg fun j hj => ha0 j (hmem_sub j hj)
    have hpow_nn : 0 ≤ X ^ (k - 1) := pow_nonneg hX _
    have hmul : (X - a (k + 1)) * (X ^ k - (∑ j ∈ Finset.Icc 1 k, a j) * X ^ (k - 1)) ≤
        (X - a (k + 1)) * ∏ j ∈ Finset.Icc 1 k, (X - a j) :=
      mul_le_mul_of_nonneg_left hih hXak_nn
    have hXk : X * X ^ (k - 1) = X ^ k := by
      conv_rhs => rw [show k = (k - 1) + 1 by omega, pow_succ]
      ring
    have hXsucc : X * X ^ k = X ^ (k + 1) := by rw [pow_succ]; ring
    have hrem_nn : 0 ≤ a (k + 1) * (∑ j ∈ Finset.Icc 1 k, a j) * X ^ (k - 1) :=
      mul_nonneg (mul_nonneg hak_nn hsum_nn) hpow_nn
    have hexpand :
        (X - a (k + 1)) * (X ^ k - (∑ j ∈ Finset.Icc 1 k, a j) * X ^ (k - 1)) =
          X ^ (k + 1) - (a (k + 1) + ∑ j ∈ Finset.Icc 1 k, a j) * X ^ k +
            a (k + 1) * (∑ j ∈ Finset.Icc 1 k, a j) * X ^ (k - 1) := by
      calc (X - a (k + 1)) * (X ^ k - (∑ j ∈ Finset.Icc 1 k, a j) * X ^ (k - 1))
          = X * X ^ k - a (k + 1) * X ^ k -
              (∑ j ∈ Finset.Icc 1 k, a j) * (X * X ^ (k - 1)) +
              a (k + 1) * (∑ j ∈ Finset.Icc 1 k, a j) * X ^ (k - 1) := by ring
        _ = X ^ (k + 1) - (a (k + 1) + ∑ j ∈ Finset.Icc 1 k, a j) * X ^ k +
              a (k + 1) * (∑ j ∈ Finset.Icc 1 k, a j) * X ^ (k - 1) := by
            rw [hXsucc, hXk]; ring
    rw [hsplit, Finset.sum_insert hnot, Finset.prod_insert hnot, Nat.add_sub_cancel]
    linarith

/-- **Sharp Bernoulli / Weierstrass Leading-Term Lower Bound**:
For all `r ≥ 1` and all `x > r`,
`x ^ (2 * r + 1) - (S1 r : ℤ) * x ^ (2 * r - 1) ≤ P_odd r x`. -/
theorem P_odd_ge_sub_S1 {r : ℕ} (hr : 1 ≤ r) {x : ℤ} (hx : (r : ℤ) < x) :
    x ^ (2 * r + 1) - (S1 r : ℤ) * x ^ (2 * r - 1) ≤ P_odd r x := by
  unfold P_odd
  have hx0 : 0 < x := by omega
  have hB := bernoulli_prod_sub_ge hr (sq_nonneg x) (a := fun j => (j : ℤ) ^ 2)
    (fun j _ => sq_nonneg (j : ℤ))
    (fun j hj => by
      rw [Finset.mem_Icc] at hj
      have hj_le : (j : ℤ) < x := lt_of_le_of_lt (Int.ofNat_le.mpr hj.2) hx
      have hj0 : 0 ≤ (j : ℤ) := Int.natCast_nonneg j
      nlinarith)
  have hS1 : (∑ j ∈ Finset.Icc 1 r, (j : ℤ) ^ 2) = (S1 r : ℤ) := by
    unfold S1; push_cast; rfl
  rw [hS1, ← pow_mul, ← pow_mul] at hB
  have hmul := mul_le_mul_of_nonneg_left hB (le_of_lt hx0)
  have hpow1 : x * x ^ (2 * r) = x ^ (2 * r + 1) := by rw [pow_succ]; ring
  have hpow2 : x * x ^ (2 * (r - 1)) = x ^ (2 * r - 1) := by
    have he : 1 + 2 * (r - 1) = 2 * r - 1 := by omega
    calc x * x ^ (2 * (r - 1))
        = x ^ 1 * x ^ (2 * (r - 1)) := by ring
      _ = x ^ (1 + 2 * (r - 1)) := by rw [← pow_add]
      _ = x ^ (2 * r - 1) := by rw [he]
  have hexp : x * (x ^ (2 * r) - (S1 r : ℤ) * x ^ (2 * (r - 1))) =
      x * x ^ (2 * r) - (S1 r : ℤ) * (x * x ^ (2 * (r - 1))) := by ring
  rw [hpow1, hpow2] at hexp
  linarith

/-! ## 3. Universal Odd-`k` Linear Ratio Bounds & Effective `O(1 / y^2)` Thue Inequality -/

/-- General linear upper bound helper: if `25 ≤ c * (c^2)^r`, then `x < c * y`. -/
private lemma odd_k_x_lt_mul_y {r : ℕ} (hr : 1 ≤ r) {c : ℤ} (hc : 2 ≤ c)
    (hpow25 : 25 ≤ c * (c ^ 2) ^ r) {x y : ℤ}
    (hy : (r : ℤ) < y) (heq : P_odd r x = 25 * P_odd r y) : x < c * y := by
  by_contra hge
  have hcy : c * y ≤ x := by omega
  have hy0 : 0 < y := by omega
  have hcsq4 : 4 ≤ c ^ 2 := by nlinarith
  have hne : (Finset.Icc 1 r).Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hr⟩⟩
  have hprod_lt :
      ∏ j ∈ Finset.Icc 1 r, (c ^ 2 * (y ^ 2 - (j : ℤ) ^ 2)) <
        ∏ j ∈ Finset.Icc 1 r, (x ^ 2 - (j : ℤ) ^ 2) := by
    refine int_prod_lt_prod hne ?_ ?_
    · intro j hj
      rw [Finset.mem_Icc] at hj
      have hj_lt : (j : ℤ) < y := lt_of_le_of_lt (Int.ofNat_le.mpr hj.2) hy
      have hj0 : 0 ≤ (j : ℤ) := Int.natCast_nonneg j
      have hfac : 0 < y ^ 2 - (j : ℤ) ^ 2 := by nlinarith
      nlinarith
    · intro j hj
      rw [Finset.mem_Icc] at hj
      have hj1 : (1 : ℤ) ≤ (j : ℤ) := Int.ofNat_le.mpr hj.1
      have hjsq : (1 : ℤ) ≤ (j : ℤ) ^ 2 := by nlinarith
      have hcy0 : 0 ≤ c * y := by nlinarith
      have hxy : c ^ 2 * y ^ 2 ≤ x ^ 2 := by
        have : (c * y) ^ 2 ≤ x ^ 2 := by nlinarith
        linarith
      nlinarith
  rw [Finset.prod_mul_distrib, Finset.prod_const, Nat.card_Icc] at hprod_lt
  have hcard : r + 1 - 1 = r := by omega
  rw [hcard] at hprod_lt
  have hcy_pos : 0 < c * y := by nlinarith
  have hpx_pos : 0 < ∏ j ∈ Finset.Icc 1 r, (x ^ 2 - (j : ℤ) ^ 2) := by
    have hpy_pos : 0 < ∏ j ∈ Finset.Icc 1 r, (y ^ 2 - (j : ℤ) ^ 2) := by
      refine Finset.prod_pos fun j hj => ?_
      rw [Finset.mem_Icc] at hj
      have hj_lt : (j : ℤ) < y := lt_of_le_of_lt (Int.ofNat_le.mpr hj.2) hy
      have hj0 : 0 ≤ (j : ℤ) := Int.natCast_nonneg j
      nlinarith
    have hc2r_pos : 0 < (c ^ 2) ^ r := pow_pos (by linarith) r
    linarith [mul_pos hc2r_pos hpy_pos]
  have hfull : c * y * ((c ^ 2) ^ r * ∏ j ∈ Finset.Icc 1 r, (y ^ 2 - (j : ℤ) ^ 2)) <
      x * ∏ j ∈ Finset.Icc 1 r, (x ^ 2 - (j : ℤ) ^ 2) := by
    calc c * y * ((c ^ 2) ^ r * ∏ j ∈ Finset.Icc 1 r, (y ^ 2 - (j : ℤ) ^ 2))
        < c * y * ∏ j ∈ Finset.Icc 1 r, (x ^ 2 - (j : ℤ) ^ 2) :=
          mul_lt_mul_of_pos_left hprod_lt hcy_pos
      _ ≤ x * ∏ j ∈ Finset.Icc 1 r, (x ^ 2 - (j : ℤ) ^ 2) :=
          mul_le_mul_of_nonneg_right hcy (le_of_lt hpx_pos)
  have hPy_pos : 0 < P_odd r y := P_odd_pos hy
  have hmul_le : 25 * P_odd r y ≤ (c * (c ^ 2) ^ r) * P_odd r y :=
    mul_le_mul_of_nonneg_right hpow25 (le_of_lt hPy_pos)
  have hrew : c * y * ((c ^ 2) ^ r * ∏ j ∈ Finset.Icc 1 r, (y ^ 2 - (j : ℤ) ^ 2)) =
      (c * (c ^ 2) ^ r) * P_odd r y := by
    unfold P_odd; ring
  rw [hrew] at hfull
  change (c * (c ^ 2) ^ r) * P_odd r y < P_odd r x at hfull
  linarith

/-- **Universal Odd-`k` Linear Bound (`x < 3 * y`)**:
Holds for **every** odd `k = 2 * r + 1 ≥ 3` (`r ≥ 1`) and every `y > r`. -/
theorem odd_k_x_lt_three_y {r : ℕ} (hr : 1 ≤ r) {x y : ℤ}
    (hy : (r : ℤ) < y) (heq : P_odd r x = 25 * P_odd r y) : x < 3 * y := by
  refine odd_k_x_lt_mul_y hr (by norm_num : (2 : ℤ) ≤ 3) ?_ hy heq
  have h9 : (9 : ℤ) ≤ (3 ^ 2) ^ r := by
    calc (9 : ℤ) = (3 ^ 2) ^ 1 := by norm_num
      _ ≤ (3 ^ 2) ^ r := pow_le_pow_right₀ (by norm_num) hr
  linarith

/-- Corollary: `x < 5 * y` for all odd `k = 2 * r + 1 ≥ 3` (`r ≥ 1`). -/
theorem odd_k_x_lt_five_y {r : ℕ} (hr : 1 ≤ r) {x y : ℤ}
    (hy : (r : ℤ) < y) (heq : P_odd r x = 25 * P_odd r y) : x < 5 * y := by
  have h := odd_k_x_lt_three_y hr hy heq
  omega

/-- **Sharper Odd-`k` Linear Bound (`x < 2 * y`)**:
Holds for **every** odd `k = 2 * r + 1 ≥ 5` (`r ≥ 2`) and every `y > r`. -/
theorem odd_k_x_lt_two_y {r : ℕ} (hr : 2 ≤ r) {x y : ℤ}
    (hy : (r : ℤ) < y) (heq : P_odd r x = 25 * P_odd r y) : x < 2 * y := by
  refine odd_k_x_lt_mul_y (by omega) le_rfl ?_ hy heq
  have h16 : (16 : ℤ) ≤ (2 ^ 2) ^ r := by
    calc (16 : ℤ) = (2 ^ 2) ^ 2 := by norm_num
      _ ≤ (2 ^ 2) ^ r := pow_le_pow_right₀ (by norm_num) hr
  linarith

/-- **Universal Odd-`k` Thue Approximation Bound**:
For every `r ≥ 1` and every solution `P_odd r x = 25 * P_odd r y` with `r < y < x`:
`|x ^ (2 * r + 1) - 25 * y ^ (2 * r + 1)| ≤ 25 * (S1 r : ℤ) * x ^ (2 * r - 1)`. -/
theorem odd_k_thue_bound {r : ℕ} (hr : 1 ≤ r) {x y : ℤ}
    (hy : (r : ℤ) < y) (hyx : y < x) (heq : P_odd r x = 25 * P_odd r y) :
    |x ^ (2 * r + 1) - 25 * y ^ (2 * r + 1)| ≤ 25 * (S1 r : ℤ) * x ^ (2 * r - 1) := by
  have hx : (r : ℤ) < x := lt_trans hy hyx
  have hPx_le : P_odd r x ≤ x ^ (2 * r + 1) := P_odd_le_pow hx
  have hPx_ge : x ^ (2 * r + 1) - (S1 r : ℤ) * x ^ (2 * r - 1) ≤ P_odd r x := P_odd_ge_sub_S1 hr hx
  have hPy_le : P_odd r y ≤ y ^ (2 * r + 1) := P_odd_le_pow hy
  have hPy_ge : y ^ (2 * r + 1) - (S1 r : ℤ) * y ^ (2 * r - 1) ≤ P_odd r y := P_odd_ge_sub_S1 hr hy
  have hy0 : 0 ≤ y := by omega
  have hpow_le : y ^ (2 * r - 1) ≤ x ^ (2 * r - 1) :=
    pow_le_pow_left₀ hy0 (le_of_lt hyx) (2 * r - 1)
  have hS1_nn : 0 ≤ (S1 r : ℤ) := Int.natCast_nonneg (S1 r)
  have hxpow_nn : 0 ≤ x ^ (2 * r - 1) := pow_nonneg (by omega) _
  have hS1x_nn : 0 ≤ (S1 r : ℤ) * x ^ (2 * r - 1) := mul_nonneg hS1_nn hxpow_nn
  have h25y_le : 25 * (S1 r : ℤ) * y ^ (2 * r - 1) ≤ 25 * (S1 r : ℤ) * x ^ (2 * r - 1) := by
    have hmul := mul_le_mul_of_nonneg_left hpow_le (by linarith : 0 ≤ 25 * (S1 r : ℤ))
    linarith
  rw [abs_le]
  constructor <;> linarith

/-- Explicit computable Diophantine approximation constant `C(r)` in
`|x^(2r+1) - 25*y^(2r+1)| ≤ C(r) * y^(2r-1)`. -/
def oddThueConst (r : ℕ) : ℤ :=
  25 * (S1 r : ℤ) * 3 ^ (2 * r - 1)

/-- **Universal Odd-`k` Effective Diophantine Inequality (Integer Form)**:
For every `r ≥ 1` and every solution `P_odd r x = 25 * P_odd r y` (`r < y < x`):
`|x ^ (2 * r + 1) - 25 * y ^ (2 * r + 1)| ≤ oddThueConst r * y ^ (2 * r - 1)`. -/
theorem odd_k_diophantine_approx {r : ℕ} (hr : 1 ≤ r) {x y : ℤ}
    (hy : (r : ℤ) < y) (hyx : y < x) (heq : P_odd r x = 25 * P_odd r y) :
    |x ^ (2 * r + 1) - 25 * y ^ (2 * r + 1)| ≤ oddThueConst r * y ^ (2 * r - 1) := by
  have hthue := odd_k_thue_bound hr hy hyx heq
  have hx3y : x < 3 * y := odd_k_x_lt_three_y hr hy heq
  have hx0 : 0 ≤ x := by omega
  have hpow : x ^ (2 * r - 1) ≤ 3 ^ (2 * r - 1) * y ^ (2 * r - 1) := by
    calc x ^ (2 * r - 1) ≤ (3 * y) ^ (2 * r - 1) := pow_le_pow_left₀ hx0 (le_of_lt hx3y) _
      _ = 3 ^ (2 * r - 1) * y ^ (2 * r - 1) := mul_pow 3 y _
  have h25S1_nn : 0 ≤ 25 * (S1 r : ℤ) := by
    have : 0 ≤ (S1 r : ℤ) := Int.natCast_nonneg (S1 r)
    linarith
  have hmul := mul_le_mul_of_nonneg_left hpow h25S1_nn
  unfold oddThueConst
  linarith

/-- **Universal Odd-`k` `O(1 / y^2)` Rational Approximation Corollary**:
For every `r ≥ 1` and every solution `P_odd r x = 25 * P_odd r y` (`r < y < x`):
`|((x : ℚ) / y) ^ (2 * r + 1) - 25| ≤ (oddThueConst r : ℚ) / (y : ℚ) ^ 2`. -/
theorem odd_k_diophantine_approx_rat {r : ℕ} (hr : 1 ≤ r) {x y : ℤ}
    (hy : (r : ℤ) < y) (hyx : y < x) (heq : P_odd r x = 25 * P_odd r y) :
    |((x : ℚ) / (y : ℚ)) ^ (2 * r + 1) - 25| ≤ (oddThueConst r : ℚ) / (y : ℚ) ^ 2 := by
  have hint := odd_k_diophantine_approx hr hy hyx heq
  have hy_pos : (0 : ℚ) < (y : ℚ) := by
    have : (0 : ℤ) < y := by omega
    exact_mod_cast this
  have hy_ne : (y : ℚ) ≠ 0 := hy_pos.ne'
  have hpow_pos : (0 : ℚ) < (y : ℚ) ^ (2 * r + 1) := pow_pos hy_pos _
  have hpow_ne : (y : ℚ) ^ (2 * r + 1) ≠ 0 := hpow_pos.ne'
  have hrat_int : |((x : ℚ) ^ (2 * r + 1) - 25 * (y : ℚ) ^ (2 * r + 1))| ≤
      (oddThueConst r : ℚ) * (y : ℚ) ^ (2 * r - 1) := by
    exact_mod_cast hint
  have hrew : ((x : ℚ) / (y : ℚ)) ^ (2 * r + 1) - 25 =
      ((x : ℚ) ^ (2 * r + 1) - 25 * (y : ℚ) ^ (2 * r + 1)) / (y : ℚ) ^ (2 * r + 1) := by
    rw [div_pow, sub_div, mul_div_cancel_right₀ _ hpow_ne]
  rw [hrew, abs_div, abs_of_pos hpow_pos]
  have hdiv : |((x : ℚ) ^ (2 * r + 1) - 25 * (y : ℚ) ^ (2 * r + 1))| / (y : ℚ) ^ (2 * r + 1) ≤
      ((oddThueConst r : ℚ) * (y : ℚ) ^ (2 * r - 1)) / (y : ℚ) ^ (2 * r + 1) :=
    div_le_div_of_nonneg_right hrat_int (le_of_lt hpow_pos)
  have hsimp : ((oddThueConst r : ℚ) * (y : ℚ) ^ (2 * r - 1)) / (y : ℚ) ^ (2 * r + 1) =
      (oddThueConst r : ℚ) / (y : ℚ) ^ 2 := by
    have hysplit : (y : ℚ) ^ (2 * r + 1) = (y : ℚ) ^ 2 * (y : ℚ) ^ (2 * r - 1) := by
      rw [← pow_add, show 2 + (2 * r - 1) = 2 * r + 1 by omega]
    have hne1 : (y : ℚ) ^ (2 * r - 1) ≠ 0 := pow_ne_zero _ hy_ne
    rw [hysplit, mul_div_mul_right _ _ hne1]
  linarith

/-! ## 4. Exact `5`-adic Valuation & Modular Obstruction Laws -/

private lemma prime_five : Nat.Prime 5 := by decide

private lemma v5_eq_factorization (n : ℕ) : padicValNat 5 n = n.factorization 5 :=
  (Nat.factorization_def n prime_five).symm

private lemma block_prod_ne_zero (k m : ℕ) : (∏ i ∈ Finset.Icc 1 k, (m + i)) ≠ 0 := by
  have hpos : 0 < ∏ i ∈ Finset.Icc 1 k, (m + i) :=
    Finset.prod_pos fun i hi => by rw [Finset.mem_Icc] at hi; omega
  exact hpos.ne'

/-- **Exact `5`-adic Valuation Shift for All Odd `k = 2 * r + 1`**:
`padicValNat 5 (∏ (m + i)) = padicValNat 5 (∏ (n + i)) + 2`. -/
theorem odd_k_five_valuation {r m n : ℕ}
    (heq : (∏ i ∈ Finset.Icc 1 (2 * r + 1), (m + i)) =
      25 * (∏ i ∈ Finset.Icc 1 (2 * r + 1), (n + i))) :
    padicValNat 5 (∏ i ∈ Finset.Icc 1 (2 * r + 1), (m + i)) =
      padicValNat 5 (∏ i ∈ Finset.Icc 1 (2 * r + 1), (n + i)) + 2 := by
  rw [v5_eq_factorization, v5_eq_factorization]
  have hPn_ne : (∏ i ∈ Finset.Icc 1 (2 * r + 1), (n + i)) ≠ 0 := block_prod_ne_zero (2 * r + 1) n
  rw [heq, Nat.factorization_mul (by norm_num) hPn_ne, Finsupp.add_apply]
  have h25 : (25 : ℕ).factorization 5 = 2 := by
    rw [show (25 : ℕ) = 5 ^ 2 by norm_num, prime_five.factorization_pow]
    simp
  rw [h25, add_comm]

private lemma factorization_five_prod {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → ℕ)
    (hf : ∀ i ∈ s, f i ≠ 0) :
    (∏ i ∈ s, f i).factorization 5 = ∑ i ∈ s, (f i).factorization 5 := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    have hfa : f a ≠ 0 := hf a (Finset.mem_insert_self a s)
    have hps : ∏ i ∈ s, f i ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i hi => hf i (Finset.mem_insert_of_mem hi)
    rw [Nat.factorization_mul hfa hps, Finsupp.add_apply,
      ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))]

/-- Count of multiples of `5` in `[t + 1, t + k]` equals `(t + k) / 5 - t / 5`. -/
private lemma card_mult5_Icc (t k : ℕ) :
    ((Finset.Icc 1 k).filter (fun i => 5 ∣ t + i)).card = (t + k) / 5 - t / 5 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hsplit : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : k + 1 ∉ Finset.Icc 1 k := by simp
    rw [hsplit, Finset.filter_insert]
    by_cases hdvd : 5 ∣ t + (k + 1)
    · simp only [hdvd, ite_true]
      rw [Finset.card_insert_of_notMem (by simp [hnot]), ih]
      obtain ⟨q, hq⟩ := hdvd
      have h1 : (t + (k + 1)) / 5 = q := by omega
      have h2 : (t + k) / 5 = q - 1 := by omega
      have h3 : t / 5 ≤ q - 1 := by omega
      omega
    · simp only [hdvd, ite_false, ih]
      have h1 : (t + (k + 1)) / 5 = (t + k) / 5 := by omega
      rw [h1]

/-- **Universal `5`-adic Jump Obstruction for ALL Odd `k = 2 * r + 1 ≥ 3`**:
In every odd-`k` solution, at least one factor in `[m + 1, m + 2 * r + 1]` is divisible by `25`. -/
theorem odd_k_exists_dvd_25 {r m n : ℕ}
    (heq : (∏ i ∈ Finset.Icc 1 (2 * r + 1), (m + i)) =
      25 * (∏ i ∈ Finset.Icc 1 (2 * r + 1), (n + i))) :
    ∃ i ∈ Finset.Icc 1 (2 * r + 1), 25 ∣ m + i := by
  set k := 2 * r + 1
  have hval := odd_k_five_valuation heq
  rw [v5_eq_factorization, v5_eq_factorization] at hval
  rw [factorization_five_prod (Finset.Icc 1 k) (fun i => m + i)
      (fun i hi => by rw [Finset.mem_Icc] at hi; omega),
    factorization_five_prod (Finset.Icc 1 k) (fun i => n + i)
      (fun i hi => by rw [Finset.mem_Icc] at hi; omega)] at hval
  set Sn := (Finset.Icc 1 k).filter (fun i => 5 ∣ n + i)
  set Sm := (Finset.Icc 1 k).filter (fun i => 5 ∣ m + i)
  have hSn_le : Sn.card ≤ ∑ i ∈ Finset.Icc 1 k, (n + i).factorization 5 := by
    have h1 : Sn.card = ∑ _i ∈ Sn, 1 := by simp
    have h2 : ∑ _i ∈ Sn, 1 ≤ ∑ i ∈ Sn, (n + i).factorization 5 := by
      refine Finset.sum_le_sum fun i hi => ?_
      rw [Finset.mem_filter, Finset.mem_Icc] at hi
      have hne : n + i ≠ 0 := by omega
      have hpow : 5 ^ 1 ∣ n + i := by simpa using hi.2
      exact (prime_five.pow_dvd_iff_le_factorization hne).mp hpow
    have h3 : ∑ i ∈ Sn, (n + i).factorization 5 ≤ ∑ i ∈ Finset.Icc 1 k, (n + i).factorization 5 :=
      Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
    omega
  have hcard_diff : Sm.card ≤ Sn.card + 1 := by
    rw [card_mult5_Icc m k, card_mult5_Icc n k]
    omega
  by_contra hno
  push Not at hno
  have hSm_ge : ∑ i ∈ Finset.Icc 1 k, (m + i).factorization 5 ≤ Sm.card := by
    have hsum_filt :
        ∑ i ∈ Finset.Icc 1 k, (m + i).factorization 5 = ∑ i ∈ Sm, (m + i).factorization 5 := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun i hi hnot => ?_
      rw [Finset.mem_filter] at hnot
      have hndvd : ¬ 5 ∣ m + i := fun hd => hnot ⟨hi, hd⟩
      exact Nat.factorization_eq_zero_of_not_dvd hndvd
    rw [hsum_filt]
    have h1 : ∑ i ∈ Sm, (m + i).factorization 5 ≤ ∑ _i ∈ Sm, 1 := by
      refine Finset.sum_le_sum fun i hi => ?_
      rw [Finset.mem_filter, Finset.mem_Icc] at hi
      have hnot25 : ¬ 25 ∣ m + i := hno i (Finset.mem_Icc.mpr hi.1)
      have hne : m + i ≠ 0 := by omega
      by_contra hgt
      have hge2 : 2 ≤ (m + i).factorization 5 := by omega
      have hdvd25 : 5 ^ 2 ∣ m + i := (prime_five.pow_dvd_iff_le_factorization hne).mpr hge2
      exact hnot25 (by simpa using hdvd25)
    simpa using h1
  omega

/-- Every block of `5` consecutive positive integers `{t + 1, ..., t + 5}` contains a
**unique** multiple of `5`, whose `5`-adic valuation equals that of the entire product. -/
private lemma unique_mult5_block5 (t : ℕ) :
    ∃ i ∈ Finset.Icc 1 5, ∃ a : ℕ, 1 ≤ a ∧ t + i = 5 * a ∧
      (∀ j ∈ Finset.Icc 1 5, 5 ∣ t + j → j = i) ∧
      padicValNat 5 (∏ j ∈ Finset.Icc 1 5, (t + j)) = padicValNat 5 a + 1 := by
  set i := 5 - t % 5
  have hi_mem : i ∈ Finset.Icc 1 5 := by rw [Finset.mem_Icc]; omega
  set a := t / 5 + 1
  have ha1 : 1 ≤ a := by omega
  have hti : t + i = 5 * a := by omega
  have huniq : ∀ j ∈ Finset.Icc 1 5, 5 ∣ t + j → j = i := by
    intro j hj hdvd
    rw [Finset.mem_Icc] at hj
    omega
  refine ⟨i, hi_mem, a, ha1, hti, huniq, ?_⟩
  rw [v5_eq_factorization, v5_eq_factorization]
  rw [factorization_five_prod (Finset.Icc 1 5) (fun j => t + j)
      (fun j hj => by rw [Finset.mem_Icc] at hj; omega)]
  rw [Finset.sum_eq_single i]
  · rw [hti, Nat.factorization_mul (by norm_num) (by omega), Finsupp.add_apply]
    have h5 : (5 : ℕ).factorization 5 = 1 := by
      rw [show (5 : ℕ) = 5 ^ 1 by norm_num, prime_five.factorization_pow]
      simp
    rw [h5, add_comm]
  · intro j hj hji
    have hndvd : ¬ 5 ∣ t + j := fun hd => hji (huniq j hj hd)
    exact Nat.factorization_eq_zero_of_not_dvd hndvd
  · intro hnot; exact absurd hi_mem hnot

/-- **Exact `k = 5` Modular & `5`-adic Structure Theorem**:
For any `k = 5` solution, there exist unique multiples of `5` in `[m + 1, m + 5]` (`m + i_m = 5 * a`)
and `[n + 1, n + 5]` (`n + i_n = 5 * b`) such that `padicValNat 5 a = padicValNat 5 b + 2`,
forcing **`125 ∣ (m + i_m)`**. -/
theorem k5_five_adic_structure {m n : ℕ}
    (heq : (∏ i ∈ Finset.Icc 1 5, (m + i)) = 25 * (∏ i ∈ Finset.Icc 1 5, (n + i))) :
    ∃ i_m ∈ Finset.Icc 1 5, ∃ i_n ∈ Finset.Icc 1 5, ∃ a b : ℕ,
      1 ≤ a ∧ 1 ≤ b ∧ m + i_m = 5 * a ∧ n + i_n = 5 * b ∧
      (∀ j ∈ Finset.Icc 1 5, 5 ∣ m + j → j = i_m) ∧
      (∀ j ∈ Finset.Icc 1 5, 5 ∣ n + j → j = i_n) ∧
      padicValNat 5 a = padicValNat 5 b + 2 ∧
      125 ∣ m + i_m := by
  obtain ⟨im, him, a, ha1, hma, huniqm, hvalm⟩ := unique_mult5_block5 m
  obtain ⟨in_, hin, b, hb1, hnb, huniqn, hvaln⟩ := unique_mult5_block5 n
  have hshift : padicValNat 5 (∏ i ∈ Finset.Icc 1 5, (m + i)) =
      padicValNat 5 (∏ i ∈ Finset.Icc 1 5, (n + i)) + 2 :=
    odd_k_five_valuation (r := 2) heq
  have hvab : padicValNat 5 a = padicValNat 5 b + 2 := by omega
  have h25a : 25 ∣ a := by
    have h2le : 2 ≤ a.factorization 5 := by
      rw [← v5_eq_factorization]; omega
    have h : 5 ^ 2 ∣ a := (prime_five.pow_dvd_iff_le_factorization (by omega)).mpr h2le
    simpa using h
  have h125 : 125 ∣ m + im := by
    obtain ⟨c, hc⟩ := h25a
    exact ⟨c, by omega⟩
  exact ⟨im, him, in_, hin, a, b, ha1, hb1, hma, hnb, huniqm, huniqn, hvab, h125⟩

/-! ## 5. Concrete Sharp `k = 5` Reduction Corollary -/

/-- Explicit quintic expansion `P_odd 2 x = x^5 - 5 * x^3 + 4 * x`. -/
theorem P_odd_two_eq (x : ℤ) : P_odd 2 x = x ^ 5 - 5 * x ^ 3 + 4 * x := by
  unfold P_odd
  have h : Finset.Icc 1 2 = ({1, 2} : Finset ℕ) := by decide
  rw [h]
  simp only [Finset.prod_pair (by decide : (1 : ℕ) ≠ 2)]
  push_cast
  ring

private lemma k5_no_sol_small_y {x y : ℤ} (hy3 : 3 ≤ y) (hy22 : y ≤ 22)
    (heq : P_odd 2 x = 25 * P_odd 2 y) : False := by
  have hx_lt : x < 2 * y := odd_k_x_lt_two_y (r := 2) le_rfl (by omega) heq
  have hy_lt_x : y < x := by
    by_contra hle
    have hxy : x ≤ y := by omega
    by_cases hx2 : 2 < x
    · have hmono : P_odd 2 x ≤ P_odd 2 y := by
        rcases eq_or_lt_of_le hxy with rfl | hlt
        · exact le_rfl
        · exact le_of_lt (P_odd_strictMono (r := 2) hx2 hlt)
      have hpos : 0 < P_odd 2 y := P_odd_pos (r := 2) (by omega)
      linarith
    · have hPx_le : P_odd 2 x ≤ 0 := by
        rw [P_odd_two_eq]
        have hx_neg : x ≤ 2 := by omega
        by_cases hx0 : x ≤ -2
        · have : (x ^ 2 - 1) * (x ^ 2 - 4) ≥ 0 := mul_nonneg (by nlinarith) (by nlinarith)
          nlinarith
        · have hx_cases : x = -1 ∨ x = 0 ∨ x = 1 ∨ x = 2 := by omega
          rcases hx_cases with rfl | rfl | rfl | rfl <;> norm_num
      have hpos : 0 < P_odd 2 y := P_odd_pos (r := 2) (by omega)
      linarith
  -- Direct kernel check over the tiny finite box `3 ≤ y ≤ 22`, `y < x < 2 * y`
  have hdec : ∀ y0 ∈ Finset.Icc (3 : ℕ) 22, ∀ x0 ∈ Finset.Icc (y0 + 1) (2 * y0 - 1),
      (x0 : ℤ) ^ 5 - 5 * (x0 : ℤ) ^ 3 + 4 * (x0 : ℤ) ≠
        25 * ((y0 : ℤ) ^ 5 - 5 * (y0 : ℤ) ^ 3 + 4 * (y0 : ℤ)) := by
    decide +kernel
  have hmem_y : y.toNat ∈ Finset.Icc (3 : ℕ) 22 := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hmem_x : x.toNat ∈ Finset.Icc (y.toNat + 1) (2 * y.toNat - 1) :=
    Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hy_eq : ((y.toNat : ℕ) : ℤ) = y := by omega
  have hx_eq : ((x.toNat : ℕ) : ℤ) = x := by omega
  rw [P_odd_two_eq, P_odd_two_eq] at heq
  have hcontra := hdec y.toNat hmem_y x.toNat hmem_x
  rw [hx_eq, hy_eq] at hcontra
  exact hcontra heq

/-- **Sharp Concrete `k = 5` Diophantine & `5`-adic Reduction Theorem**:
For every `k = 5` solution `(m, n)` (`n + 5 ≤ m`), letting `x = m + 3` and `y = n + 3`:
1. `23 ≤ y`, `19 * y < 10 * x`, and `x < 2 * y`;
2. `0 < 25 * y ^ 5 - x ^ 5` (i.e., `x ^ 5 < 25 * y ^ 5`) and `25 * y ^ 5 - x ^ 5 < 91 * y ^ 3`;
3. There is a unique `i ∈ Finset.Icc 1 5` with `5 ∣ (m + i)`, and it satisfies `125 ∣ (m + i)`. -/
theorem k5_sharp_diophantine_bound {m n : ℕ} (hmn : n + 5 ≤ m)
    (heq : (∏ i ∈ Finset.Icc 1 5, (m + i)) = 25 * (∏ i ∈ Finset.Icc 1 5, (n + i))) :
    let x : ℤ := (m : ℤ) + 3
    let y : ℤ := (n : ℤ) + 3
    23 ≤ y ∧ 19 * y < 10 * x ∧ x < 2 * y ∧
      0 < 25 * y ^ 5 - x ^ 5 ∧ 25 * y ^ 5 - x ^ 5 < 91 * y ^ 3 ∧
      (∃ i ∈ Finset.Icc 1 5, 125 ∣ m + i ∧ ∀ j ∈ Finset.Icc 1 5, 5 ∣ m + j → j = i) := by
  have hP : P_odd 2 ((m : ℤ) + 3) = 25 * P_odd 2 ((n : ℤ) + 3) := by
    have h := (odd_k_iff_P_odd 2 m n).mp heq
    have hm3 : (m : ℤ) + (2 : ℕ) + 1 = (m : ℤ) + 3 := by push_cast; ring
    have hn3 : (n : ℤ) + (2 : ℕ) + 1 = (n : ℤ) + 3 := by push_cast; ring
    rwa [hm3, hn3] at h
  set x : ℤ := (m : ℤ) + 3
  set y : ℤ := (n : ℤ) + 3
  have hy3 : 3 ≤ y := by omega
  have hyx : y < x := by omega
  have hy23 : 23 ≤ y := by
    by_contra hlt
    exact k5_no_sol_small_y hy3 (by omega) hP
  have hx2y : x < 2 * y := odd_k_x_lt_two_y (r := 2) le_rfl (by omega) hP
  have hpoly : x ^ 5 - 5 * x ^ 3 + 4 * x = 25 * (y ^ 5 - 5 * y ^ 3 + 4 * y) := by
    rwa [P_odd_two_eq, P_odd_two_eq] at hP
  -- Sharp lower ratio `19 * y < 10 * x` for `y ≥ 23`
  have h19y : 19 * y < 10 * x := by
    by_contra hge
    have h10x : 10 * x ≤ 19 * y := by omega
    have h10x5 : (10 * x) ^ 5 ≤ (19 * y) ^ 5 := pow_le_pow_left₀ (by omega) h10x 5
    have hPx_le : x ^ 5 - 5 * x ^ 3 + 4 * x ≤ x ^ 5 := by
      have hx2 : 2 ≤ x := by omega
      have h1 : 4 * x ≤ 5 * x ^ 3 := by nlinarith [sq_nonneg x]
      linarith
    have hscale : 100000 * (25 * (y ^ 5 - 5 * y ^ 3 + 4 * y)) ≤ 2476099 * y ^ 5 := by
      have h1 : 100000 * x ^ 5 ≤ 2476099 * y ^ 5 := by
        have h10 : (10 * x) ^ 5 = 100000 * x ^ 5 := by ring
        have h19 : (19 * y) ^ 5 = 2476099 * y ^ 5 := by ring
        linarith
      linarith
    have hy2 : 529 ≤ y ^ 2 := by nlinarith
    have hy3_pos : 0 < y ^ 3 := pow_pos (by omega) 3
    have hcontra : 2476099 * y ^ 5 < 100000 * (25 * (y ^ 5 - 5 * y ^ 3 + 4 * y)) := by
      have h1 : 23901 * y ^ 5 = (23901 * y ^ 2) * y ^ 3 := by ring
      have h2 : 12500000 * y ^ 3 < 23901 * y ^ 5 := by
        have hcoeff : 12500000 < 23901 * y ^ 2 := by nlinarith
        have hmul := mul_lt_mul_of_pos_right hcoeff hy3_pos
        linarith
      nlinarith
    linarith
  -- Positivity `0 < 25 * y^5 - x^5`
  have hpos_diff : 0 < 25 * y ^ 5 - x ^ 5 := by
    have hrel : 25 * y ^ 5 - x ^ 5 = 5 * (25 * y ^ 3 - x ^ 3) - 4 * (25 * y - x) := by linarith
    have hx3_lt : x ^ 3 < 8 * y ^ 3 := by
      have h1 : x ^ 3 < (2 * y) ^ 3 := pow_lt_pow_left₀ hx2y (by omega) (by norm_num)
      linarith
    have hy2_ge : 529 ≤ y ^ 2 := by nlinarith
    have h85y3 : 100 * y < 85 * y ^ 3 := by nlinarith
    linarith
  -- Sharp upper bound `25 * y^5 - x^5 < 91 * y^3`
  have hup_diff : 25 * y ^ 5 - x ^ 5 < 91 * y ^ 3 := by
    have hrel : 25 * y ^ 5 - x ^ 5 = 5 * (25 * y ^ 3 - x ^ 3) - 4 * (25 * y - x) := by linarith
    have h19_3 : (19 * y) ^ 3 < (10 * x) ^ 3 := pow_lt_pow_left₀ h19y (by omega) (by norm_num)
    have hx3_lo : 6859 * y ^ 3 < 1000 * x ^ 3 := by
      have h19 : (19 * y) ^ 3 = 6859 * y ^ 3 := by ring
      have h10 : (10 * x) ^ 3 = 1000 * x ^ 3 := by ring
      linarith
    have h25yx : 0 < 25 * y - x := by omega
    have hy3_pos : 0 < y ^ 3 := pow_pos (by omega) 3
    linarith
  -- Unique multiple of 5 in `[m + 1, m + 5]` is divisible by `125`
  obtain ⟨im, him, _, _, _, _, _, _, _, _, huniqm, _, _, h125⟩ := k5_five_adic_structure heq
  exact ⟨hy23, h19y, hx2y, hpos_diff, hup_diff, ⟨im, him, h125, huniqm⟩⟩

end Contribution.Erdos686GeneralOddKTwentyFive
