import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Degree.Defs
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Unconditional Finiteness for All Perfect Powers `N = c^d` (`c, d ≥ 2`) and `d ∣ k` (Erdős #686)

Proves unconditionally that for **every** `c ≥ 2`, **every** `d ≥ 2` (`N = c ^ d`), and **every**
`r ≥ 1` (`k = d * r`), the Diophantine equation
  `∏ i ∈ Finset.Icc 1 (d * r), (m + i) = c ^ d * ∏ i ∈ Finset.Icc 1 (d * r), (n + i)`
  (`n + d * r ≤ m`)
has only **finitely many** solutions `(m, n) ∈ ℕ × ℕ`, with an explicit computable upper bound
`N0 c d r : ℕ` (`n < N0 c d r` and `m < c * (N0 c d r + d * r)`).

This generalizes both `proofs/even_k_finiteness.lean` (`c = 5, d = 2`) and
`proofs/square_N_even_k_finiteness.lean` (`c ≥ 2, d = 2`) to **all** perfect-power ratios `N = c^d`
whenever `d ∣ k` (the complete Runge regime of Erdős #686).

## Proof Architecture
1. **Monic Consecutive-Product Polynomial (`P_pow_poly`, `P_pow_int_poly`):**
   `P_{d,r}(X) := ∏_{i=1}^{d*r} (X + i)` is monic of degree `d * r` with `d * r` distinct integer
   roots `-1, ..., -(d * r)`. In particular `-1` is a simple root, so `P_{d,r}` is never a `d`-th
   power in `ℚ[X]` for `d ≥ 2, r ≥ 1`.
2. **Iterative Rational `d`-th Root Decomposition (`Q_step`, `Q_pow_poly`):**
   Starting from `Q_0 = X^r`, sequential cancellation
     `Q_{k+1} = Q_k + ((P - Q_k^d).coeff (d * r - (k + 1)) / d) * X^(r - (k + 1))`
   matches the top `r + 1` coefficients of `P_{d,r}` via the binomial theorem (`add_pow`), yielding
   a monic polynomial `Q_{d,r} ∈ ℚ[X]` of degree `r` with `deg(P_{d,r} - Q_{d,r}^d) < (d - 1) * r`.
3. **Scaled Integer Decomposition (`S`, `Q_pow_int_poly`, `R_pow_int_poly`):**
   Clearing the denominators of `Q_{d,r}` by `S d r > 0` yields `Q, R ∈ ℤ[X]` with:
   * `(S d r) ^ d * P_{d,r}(x) = Q(x) ^ d + R(x)`,
   * `deg Q = r`, `lc Q = S d r > 0`, `R ≠ 0`, and `deg R < (d - 1) * r`.
4. **Adaptive `((4d - 1)/(4d), (4d + 1)/(4d))` Leading-Term Domination & Explicit `V0 c d r`:**
   For `x > y ≥ V0 c d r` satisfying `P_{d,r}(x) = c^d * P_{d,r}(y)`:
   * **Case 1 (`Q(x) = c * Q(y)`):** Then `R(x) = c^d * R(y)` with `t := deg R < (d - 1) * r`.
     Domination gives `(4d - 1) * x^r < (4d + 1) * c * y^r` and `(4d - 1) * c^d * y^t < (4d + 1) * x^t`,
     forcing `(4d - 1)^(t + r) * c^(d * r) < (4d + 1)^(t + r) * c^t`, which contradicts
     `(4d + 1)^d < 2 * (4d - 1)^d` (proved in pure integers via Bernoulli's inequality) since
     `t + r < d * r` and `r + t < d * r`.
   * **Case 2 (`Q(x) ≠ c * Q(y)`):** Then `|Q(x)^d - (c * Q(y))^d| ≥ (min (Q x) (c * Q y))^(d - 1)`
     grows as `Ω(y^((d - 1) * r))`, strictly dominating `|R(x) - c^d * R(y)| = O(y^((d - 1) * r - 1))`.
5. **Main Theorems (`power_N_div_k_explicit_upper_bound`, `power_N_div_k_solutions_finite`):**
   Deduces explicit computable bounds `n < N0 c d r`, `m < c * (N0 c d r + d * r)`, and
   `Set.Finite` of the solution set for all `c ≥ 2`, `d ≥ 2`, `r ≥ 1`.
-/

namespace Contribution.Erdos686PowerNDivKFiniteness

open Finset

/-! ## 0. Elementary Pure-Integer Inequalities -/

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

/-- Elementary gap lower bound: for `0 ≤ u < v` and `d ≥ 1`, `u ^ (d - 1) ≤ v ^ d - u ^ d`. -/
private lemma pow_sub_pow_ge {d : ℕ} (hd : 1 ≤ d) {u v : ℤ} (hu : 0 ≤ u) (huv : u < v) :
    u ^ (d - 1) ≤ v ^ d - u ^ d := by
  have h1 : u ^ d + u ^ (d - 1) ≤ (u + 1) ^ d := by
    induction d, hd using Nat.le_induction with
    | base => simp
    | succ k hk ih =>
      rw [Nat.add_sub_cancel, pow_succ, pow_succ]
      have hstep : (u ^ k + u ^ (k - 1)) * (u + 1) ≤ (u + 1) ^ k * (u + 1) :=
        mul_le_mul_of_nonneg_right ih (by omega)
      have hnn1 : 0 ≤ u ^ k := pow_nonneg hu k
      have hnn2 : 0 ≤ u ^ (k - 1) := pow_nonneg hu (k - 1)
      have hnn3 : 0 ≤ u * u ^ (k - 1) := mul_nonneg hu hnn2
      linarith
  have h2 : (u + 1) ^ d ≤ v ^ d := pow_le_pow_left₀ (by omega) (by omega) d
  linarith

/-- Symmetric absolute power-difference bound: for `A > 0, B > 0, A ≠ B, d ≥ 1`,
`(min A B) ^ (d - 1) ≤ |A ^ d - B ^ d|`. -/
private lemma min_pow_le_abs_pow_sub {d : ℕ} (hd : 1 ≤ d) {A B : ℤ}
    (hA : 0 < A) (hB : 0 < B) (hne : A ≠ B) :
    (min A B) ^ (d - 1) ≤ |A ^ d - B ^ d| := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · rw [min_eq_left (le_of_lt hlt)]
    have h := pow_sub_pow_ge hd (le_of_lt hA) hlt
    have hle : A ^ d ≤ B ^ d := pow_le_pow_left₀ (le_of_lt hA) (le_of_lt hlt) d
    rw [abs_of_nonpos (by linarith)]
    linarith
  · rw [min_eq_right (le_of_lt hgt)]
    have h := pow_sub_pow_ge hd (le_of_lt hB) hgt
    have hle : B ^ d ≤ A ^ d := pow_le_pow_left₀ (le_of_lt hB) (le_of_lt hgt) d
    rw [abs_of_nonneg (by linarith)]
    linarith

/-- Bernoulli-type pure-integer lower bound `(X - 2) ^ d ≥ X ^ d - 2 * d * X ^ (d - 1)` for `X ≥ 2, d ≥ 1`. -/
private lemma pow_sub_two_ge {d : ℕ} (hd : 1 ≤ d) {X : ℤ} (hX : 2 ≤ X) :
    X ^ d - 2 * (d : ℤ) * X ^ (d - 1) ≤ (X - 2) ^ d := by
  induction d, hd using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    have hX2 : 0 ≤ X - 2 := by omega
    have hmul : (X ^ k - 2 * (k : ℤ) * X ^ (k - 1)) * (X - 2) ≤ (X - 2) ^ k * (X - 2) :=
      mul_le_mul_of_nonneg_right ih hX2
    have hXk : X ^ (k - 1) * X = X ^ k := by
      conv_rhs => rw [show k = (k - 1) + 1 by omega, pow_succ]
    have hXsucc : X ^ k * X = X ^ (k + 1) := by rw [pow_succ]
    have hnn : 0 ≤ 4 * (k : ℤ) * X ^ (k - 1) :=
      mul_nonneg (by positivity) (pow_nonneg (by omega) _)
    have hexp : (X ^ k - 2 * (k : ℤ) * X ^ (k - 1)) * (X - 2) =
        X ^ (k + 1) - 2 * ((k + 1 : ℕ) : ℤ) * X ^ k + 4 * (k : ℤ) * X ^ (k - 1) := by
      push_cast
      calc (X ^ k - 2 * (k : ℤ) * X ^ (k - 1)) * (X - 2)
          = X ^ k * X - 2 * X ^ k - 2 * (k : ℤ) * (X ^ (k - 1) * X) +
              4 * (k : ℤ) * X ^ (k - 1) := by ring
        _ = X ^ (k + 1) - 2 * ((k : ℤ) + 1) * X ^ k + 4 * (k : ℤ) * X ^ (k - 1) := by
            rw [hXsucc, hXk]; ring
    rw [Nat.add_sub_cancel, pow_succ (X - 2) k]
    linarith

/-- Key adaptive-domination inequality: `(4 * d + 1) ^ d < 2 * (4 * d - 1) ^ d` for all `d ≥ 1`. -/
private lemma four_d_plus_one_pow_lt {d : ℕ} (hd : 1 ≤ d) :
    (4 * (d : ℤ) + 1) ^ d < 2 * (4 * (d : ℤ) - 1) ^ d := by
  set X : ℤ := 4 * (d : ℤ) + 1
  have hX2 : 2 ≤ X := by dsimp [X]; omega
  have hB := pow_sub_two_ge hd hX2
  have hXsub : X - 2 = 4 * (d : ℤ) - 1 := by dsimp [X]; ring
  rw [hXsub] at hB
  have hXpow : X ^ d = X * X ^ (d - 1) := by
    conv_lhs => rw [show d = (d - 1) + 1 by omega, pow_succ]
    ring
  have hXpos : 0 < X ^ (d - 1) := pow_pos (by omega) _
  have hcoef : X < 2 * (X - 2 * (d : ℤ)) := by dsimp [X]; omega
  have hmul : X * X ^ (d - 1) < (2 * (X - 2 * (d : ℤ))) * X ^ (d - 1) :=
    mul_lt_mul_of_pos_right hcoef hXpos
  have hrew : (2 * (X - 2 * (d : ℤ))) * X ^ (d - 1) =
      2 * (X ^ d - 2 * (d : ℤ) * X ^ (d - 1)) := by
    rw [hXpow]; ring
  linarith

/-! ## 1. Consecutive-Product Polynomials & Linear Ratio Upper Bound -/

/-- Consecutive-product polynomial evaluated on `ℤ`: `P_{d,r}(x) = ∏_{i=1}^{d*r} (x + i)`. -/
def P_pow (d r : ℕ) (x : ℤ) : ℤ :=
  ∏ i ∈ Finset.Icc 1 (d * r), (x + (i : ℤ))

/-- Monic rational consecutive-product polynomial `P_{d,r}(X) ∈ ℚ[X]`. -/
noncomputable def P_pow_poly (d r : ℕ) : Polynomial ℚ :=
  ∏ i ∈ Finset.Icc 1 (d * r), (Polynomial.X + Polynomial.C (i : ℚ))

/-- Monic integer consecutive-product polynomial `P_{d,r}(X) ∈ ℤ[X]`. -/
noncomputable def P_pow_int_poly (d r : ℕ) : Polynomial ℤ :=
  ∏ i ∈ Finset.Icc 1 (d * r), (Polynomial.X + Polynomial.C (i : ℤ))

private lemma P_pow_eq_nat_prod (d r m : ℕ) :
    P_pow d r (m : ℤ) = ((∏ i ∈ Finset.Icc 1 (d * r), (m + i) : ℕ) : ℤ) := by
  unfold P_pow
  push_cast
  rfl

private lemma P_pow_pos {d r : ℕ} {x : ℤ} (hx : 0 ≤ x) : 0 < P_pow d r x := by
  unfold P_pow
  refine Finset.prod_pos fun i hi => ?_
  rw [Finset.mem_Icc] at hi
  omega

/-- **Generalized Linear Upper Bound**:
For all `c ≥ 2`, `d ≥ 2`, `r ≥ 1`, and `0 ≤ y`, if `P_pow d r x = c^d * P_pow d r y`,
then `x < c * (y + d * r)`. -/
theorem power_N_div_k_x_lt_c_mul {c d r : ℕ} (hc : 2 ≤ c) (hd : 2 ≤ d) (hr : 1 ≤ r)
    {x y : ℤ} (hy : 0 ≤ y) (heq : P_pow d r x = (c : ℤ) ^ d * P_pow d r y) :
    x < (c : ℤ) * (y + ((d * r : ℕ) : ℤ)) := by
  by_contra hge
  have hxm : (c : ℤ) * (y + ((d * r : ℕ) : ℤ)) ≤ x := by omega
  have hc2 : (2 : ℤ) ≤ (c : ℤ) := by exact_mod_cast hc
  have hdr1 : 1 ≤ d * r := Nat.mul_pos (by omega) hr
  have hne : (Finset.Icc 1 (d * r)).Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hdr1⟩⟩
  have hprod_lt :
      ∏ i ∈ Finset.Icc 1 (d * r), ((c : ℤ) * (y + (i : ℤ))) <
        ∏ i ∈ Finset.Icc 1 (d * r), (x + (i : ℤ)) := by
    refine int_prod_lt_prod hne ?_ ?_
    · intro i hi
      rw [Finset.mem_Icc] at hi
      have hi1 : (1 : ℤ) ≤ (i : ℤ) := Int.ofNat_le.mpr hi.1
      nlinarith
    · intro i hi
      rw [Finset.mem_Icc] at hi
      have hi1 : (1 : ℤ) ≤ (i : ℤ) := Int.ofNat_le.mpr hi.1
      have hidr : (i : ℤ) ≤ ((d * r : ℕ) : ℤ) := Int.ofNat_le.mpr hi.2
      nlinarith
  rw [Finset.prod_mul_distrib, Finset.prod_const, Nat.card_Icc] at hprod_lt
  have hcard : d * r + 1 - 1 = d * r := by omega
  rw [hcard] at hprod_lt
  have hcd_le : (c : ℤ) ^ d ≤ (c : ℤ) ^ (d * r) :=
    pow_le_pow_right₀ (by linarith) (Nat.le_mul_of_pos_right d hr)
  have hPy_pos : 0 < P_pow d r y := P_pow_pos hy
  have hmul_le : (c : ℤ) ^ d * P_pow d r y ≤ (c : ℤ) ^ (d * r) * P_pow d r y :=
    mul_le_mul_of_nonneg_right hcd_le (le_of_lt hPy_pos)
  change (c : ℤ) ^ (d * r) * P_pow d r y < P_pow d r x at hprod_lt
  linarith

/-! ## 2. Iterative Rational `d`-th Root Polynomial Decomposition -/

private lemma x_add_c_monic (a : ℚ) : (Polynomial.X + Polynomial.C a : Polynomial ℚ).Monic := by
  refine Polynomial.monic_X.add_of_left ?_
  by_cases ha : a = 0
  · simp [ha]
  · simp [Polynomial.degree_C ha]

private lemma x_add_c_natDegree (a : ℚ) :
    (Polynomial.X + Polynomial.C a : Polynomial ℚ).natDegree = 1 := by
  have hd : (Polynomial.C a : Polynomial ℚ).natDegree < (Polynomial.X : Polynomial ℚ).natDegree := by
    simp
  rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt hd, Polynomial.natDegree_X]

private lemma P_pow_poly_monic (d r : ℕ) : (P_pow_poly d r).Monic := by
  dsimp [P_pow_poly]
  exact Polynomial.monic_prod_of_monic _ _ fun _ _ => x_add_c_monic _

private lemma P_pow_poly_natDegree (d r : ℕ) : (P_pow_poly d r).natDegree = d * r := by
  have hgen (k : ℕ) :
      (∏ i ∈ Finset.Icc 1 k, (Polynomial.X + Polynomial.C (i : ℚ))).natDegree = k := by
    induction k with
    | zero => simp
    | succ k ih =>
      have hsplit : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot : k + 1 ∉ Finset.Icc 1 k := by simp
      rw [hsplit, Finset.prod_insert hnot]
      have hmon1 : (Polynomial.X + Polynomial.C ((k + 1 : ℕ) : ℚ)).Monic := x_add_c_monic _
      have hmon2 : (∏ i ∈ Finset.Icc 1 k, (Polynomial.X + Polynomial.C (i : ℚ))).Monic :=
        Polynomial.monic_prod_of_monic _ _ fun _ _ => x_add_c_monic _
      rw [Polynomial.natDegree_mul hmon1.ne_zero hmon2.ne_zero, x_add_c_natDegree, ih]
      ring
  exact hgen (d * r)

/-- Sequential rational `d`-th root approximant `Q_step d r k ∈ ℚ[X]` matching the top `k + 1`
coefficients of `P_pow_poly d r`. -/
noncomputable def Q_step (d r : ℕ) : ℕ → Polynomial ℚ
  | 0 => Polynomial.X ^ r
  | k + 1 =>
      let Qk := Q_step d r k
      let a := ((P_pow_poly d r - Qk ^ d).coeff (d * r - (k + 1))) / (d : ℚ)
      Qk + Polynomial.C a * Polynomial.X ^ (r - (k + 1))

/-- Full rational `d`-th root truncation `Q_{d,r} ∈ ℚ[X]` of degree `r`. -/
noncomputable def Q_pow_poly (d r : ℕ) : Polynomial ℚ :=
  Q_step d r r

private lemma natDegree_C_mul_X_pow_le (a : ℚ) (e : ℕ) :
    (Polynomial.C a * Polynomial.X ^ e : Polynomial ℚ).natDegree ≤ e := by
  by_cases ha : a = 0
  · simp [ha]
  · rw [Polynomial.natDegree_C_mul_X_pow e a ha]

private lemma Q_step_monic_and_deg {d r k : ℕ} (hk : k ≤ r) :
    (Q_step d r k).Monic ∧ (Q_step d r k).natDegree = r := by
  induction k with
  | zero =>
    exact ⟨Polynomial.monic_X_pow r, Polynomial.natDegree_X_pow r⟩
  | succ k ih =>
    obtain ⟨hmon, hdeg⟩ := ih (by omega)
    dsimp only [Q_step]
    set a : ℚ := ((P_pow_poly d r - (Q_step d r k) ^ d).coeff (d * r - (k + 1))) / (d : ℚ)
    set T : Polynomial ℚ := Polynomial.C a * Polynomial.X ^ (r - (k + 1))
    have hT_deg : T.natDegree < (Q_step d r k).natDegree := by
      have h1 : T.natDegree ≤ r - (k + 1) := natDegree_C_mul_X_pow_le a (r - (k + 1))
      omega
    have hdeg_lt : T.degree < (Q_step d r k).degree := by
      by_cases hT0 : T = 0
      · rw [hT0, Polynomial.degree_zero, Polynomial.degree_eq_natDegree hmon.ne_zero]
        exact WithBot.bot_lt_coe _
      · exact Polynomial.degree_lt_degree hT_deg
    refine ⟨hmon.add_of_left hdeg_lt, ?_⟩
    rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt hT_deg, hdeg]

private lemma Q_pow_poly_monic (d r : ℕ) : (Q_pow_poly d r).Monic :=
  (Q_step_monic_and_deg le_rfl).1

private lemma Q_pow_poly_natDegree (d r : ℕ) : (Q_pow_poly d r).natDegree = r :=
  (Q_step_monic_and_deg le_rfl).2

/-- Core binomial-cancellation invariant: for every `k ≤ r`, `P_pow_poly d r - (Q_step d r k)^d`
vanishes at all degrees `j ≥ d * r - k`. -/
private lemma Q_step_coeff_zero {d r : ℕ} (hd : 2 ≤ d) :
    ∀ k : ℕ, k ≤ r → ∀ j : ℕ, d * r - k ≤ j →
      (P_pow_poly d r - (Q_step d r k) ^ d).coeff j = 0 := by
  intro k
  induction k with
  | zero =>
    intro _ j hj
    rw [Nat.sub_zero] at hj
    dsimp only [Q_step]
    rw [Polynomial.coeff_sub, sub_eq_zero]
    rcases eq_or_lt_of_le hj with rfl | hgt
    · have hP : (P_pow_poly d r).coeff (d * r) = 1 := by
        rw [← P_pow_poly_natDegree d r]; exact (P_pow_poly_monic d r).leadingCoeff
      have hQ : ((Polynomial.X ^ r : Polynomial ℚ) ^ d).coeff (d * r) = 1 := by
        rw [← pow_mul, mul_comm r d, Polynomial.coeff_X_pow]
        simp
      rw [hP, hQ]
    · have hP0 : (P_pow_poly d r).coeff j = 0 :=
        Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [P_pow_poly_natDegree]; exact hgt)
      have hQ0 : ((Polynomial.X ^ r : Polynomial ℚ) ^ d).coeff j = 0 := by
        rw [← pow_mul, mul_comm r d, Polynomial.coeff_X_pow]
        have hne : j ≠ d * r := by omega
        simp [hne]
      rw [hP0, hQ0]
  | succ k ih =>
    intro hkr j hj
    have ihk := ih (by omega)
    obtain ⟨hmon, hdeg⟩ := Q_step_monic_and_deg (d := d) (r := r) (k := k) (by omega)
    set Qk : Polynomial ℚ := Q_step d r k
    set a : ℚ := ((P_pow_poly d r - Qk ^ d).coeff (d * r - (k + 1))) / (d : ℚ)
    set e : ℕ := r - (k + 1)
    set T : Polynomial ℚ := Polynomial.C a * Polynomial.X ^ e
    have hstep_eq : Q_step d r (k + 1) = T + Qk := by
      dsimp only [Q_step]; ring
    rw [hstep_eq]
    -- Expand `(T + Qk)^d` via `add_pow` with `d = d' + 2`
    obtain ⟨d', hd'⟩ : ∃ d', d = d' + 2 := ⟨d - 2, by omega⟩
    have hbinom :
        (T + Qk) ^ d =
          Qk ^ d + Polynomial.C ((d : ℚ) * a) * Qk ^ (d - 1) * Polynomial.X ^ e +
            ∑ m ∈ Finset.range (d' + 1),
              T ^ (m + 2) * Qk ^ (d' - m) * ((d.choose (m + 2) : ℕ) : Polynomial ℚ) := by
      rw [add_pow, hd']
      rw [Finset.sum_range_succ', Finset.sum_range_succ']
      simp only [Nat.zero_add, pow_zero, one_mul, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one,
        mul_one, pow_one, Nat.choose_one_right]
      have hsub1 : d' + 2 - 1 = d' + 1 := by omega
      rw [hsub1]
      have hlin : T * Qk ^ (d' + 1) * ((d' + 2 : ℕ) : Polynomial ℚ) =
          Polynomial.C (((d' + 2 : ℕ) : ℚ) * a) * Qk ^ (d' + 1) * Polynomial.X ^ e := by
        dsimp only [T]
        rw [Polynomial.C_mul, Polynomial.C_eq_natCast]
        ring
      have hrest :
          ∑ m ∈ Finset.range (d' + 1),
            T ^ (m + 1 + 1) * Qk ^ (d' + 2 - (m + 1 + 1)) * (((d' + 2).choose (m + 1 + 1) : ℕ) : Polynomial ℚ) =
          ∑ m ∈ Finset.range (d' + 1),
            T ^ (m + 2) * Qk ^ (d' - m) * (((d' + 2).choose (m + 2) : ℕ) : Polynomial ℚ) := by
        refine Finset.sum_congr rfl fun m _ => ?_
        have hs : d' + 2 - (m + 1 + 1) = d' - m := by omega
        rw [hs]
      rw [hlin, hrest]
      ring
    -- Every `m + 2` term in the binomial tail has degree `< d * r - (k + 1) ≤ j`
    have htail_zero :
        (∑ m ∈ Finset.range (d' + 1),
          T ^ (m + 2) * Qk ^ (d' - m) * ((d.choose (m + 2) : ℕ) : Polynomial ℚ)).coeff j = 0 := by
      rw [Polynomial.finsetSum_coeff]
      refine Finset.sum_eq_zero fun m hm => ?_
      rw [Finset.mem_range] at hm
      refine Polynomial.coeff_eq_zero_of_natDegree_lt ?_
      have hT_deg : T.natDegree ≤ e := natDegree_C_mul_X_pow_le a e
      have hTm : (T ^ (m + 2)).natDegree ≤ (m + 2) * e :=
        le_trans Polynomial.natDegree_pow_le (Nat.mul_le_mul_left (m + 2) hT_deg)
      have hQm : (Qk ^ (d' - m)).natDegree ≤ (d' - m) * r :=
        le_trans Polynomial.natDegree_pow_le (by rw [hdeg])
      have hC_deg : (((d.choose (m + 2) : ℕ) : Polynomial ℚ)).natDegree = 0 := by
        rw [← Polynomial.C_eq_natCast]; exact Polynomial.natDegree_C _
      have hmul_deg :
          (T ^ (m + 2) * Qk ^ (d' - m) * ((d.choose (m + 2) : ℕ) : Polynomial ℚ)).natDegree ≤
            (m + 2) * e + (d' - m) * r := by
        calc (T ^ (m + 2) * Qk ^ (d' - m) * ((d.choose (m + 2) : ℕ) : Polynomial ℚ)).natDegree
            ≤ (T ^ (m + 2) * Qk ^ (d' - m)).natDegree +
                (((d.choose (m + 2) : ℕ) : Polynomial ℚ)).natDegree := Polynomial.natDegree_mul_le
          _ = (T ^ (m + 2) * Qk ^ (d' - m)).natDegree := by rw [hC_deg, add_zero]
          _ ≤ (T ^ (m + 2)).natDegree + (Qk ^ (d' - m)).natDegree := Polynomial.natDegree_mul_le
          _ ≤ (m + 2) * e + (d' - m) * r := Nat.add_le_add hTm hQm
      have hstrict : (m + 2) * e + (d' - m) * r < d * r - (k + 1) := by
        have he_add : e + (k + 1) = r := by dsimp [e]; omega
        have h1 : (m + 2) * e + (m + 2) * (k + 1) = (m + 2) * r := by
          rw [← mul_add, he_add]
        have h2 : (m + 2) * r + (d' - m) * r = d * r := by
          rw [← add_mul, show (m + 2) + (d' - m) = d by omega]
        have h3 : 2 * (k + 1) ≤ (m + 2) * (k + 1) := Nat.mul_le_mul_right (k + 1) (by omega)
        omega
      omega
    -- Rewrite `P - (T + Qk)^d` using `hbinom` and `htail_zero`
    have hcoeff_split :
        (P_pow_poly d r - (T + Qk) ^ d).coeff j =
          (P_pow_poly d r - Qk ^ d).coeff j -
            (Polynomial.C ((d : ℚ) * a) * Qk ^ (d - 1) * Polynomial.X ^ e).coeff j := by
      rw [hbinom, Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_add,
        htail_zero, add_zero, Polynomial.coeff_sub]
      ring
    rw [hcoeff_split]
    have hQd1_mon : (Qk ^ (d - 1)).Monic := hmon.pow (d - 1)
    have hQd1_deg : (Qk ^ (d - 1)).natDegree = (d - 1) * r := by
      rw [hmon.natDegree_pow, hdeg]
    have htop_eq : (d - 1) * r + e = d * r - (k + 1) := by
      dsimp [e]
      have : (d - 1) * r + r = d * r := by
        calc (d - 1) * r + r = (d - 1 + 1) * r := by ring
          _ = d * r := by rw [Nat.sub_add_cancel (by omega)]
      omega
    rcases eq_or_lt_of_le hj with rfl | hgt
    · -- Top cancelled degree `j = d * r - (k + 1)`
      have hQd1_lc : (Qk ^ (d - 1)).coeff ((d - 1) * r) = 1 := by
        rw [← hQd1_deg]
        exact hQd1_mon.leadingCoeff
      rw [← htop_eq, Polynomial.coeff_mul_X_pow, Polynomial.coeff_C_mul,
        hQd1_lc, mul_one, htop_eq]
      have hd_ne : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hda : (d : ℚ) * a = (P_pow_poly d r - Qk ^ d).coeff (d * r - (k + 1)) := by
        dsimp only [a]; exact mul_div_cancel₀ _ hd_ne
      rw [hda, sub_self]
    · -- Higher degree `j > d * r - (k + 1) ≥ d * r - k`
      have h1 : (P_pow_poly d r - Qk ^ d).coeff j = 0 := ihk j (by omega)
      have h2 : (Polynomial.C ((d : ℚ) * a) * Qk ^ (d - 1) * Polynomial.X ^ e).coeff j = 0 := by
        refine Polynomial.coeff_eq_zero_of_natDegree_lt ?_
        calc (Polynomial.C ((d : ℚ) * a) * Qk ^ (d - 1) * Polynomial.X ^ e).natDegree
            ≤ (Polynomial.C ((d : ℚ) * a) * Qk ^ (d - 1)).natDegree +
                (Polynomial.X ^ e : Polynomial ℚ).natDegree := Polynomial.natDegree_mul_le
          _ ≤ (Polynomial.C ((d : ℚ) * a)).natDegree + (Qk ^ (d - 1)).natDegree + e := by
              rw [Polynomial.natDegree_X_pow]
              exact Nat.add_le_add_right Polynomial.natDegree_mul_le e
          _ = (d - 1) * r + e := by rw [Polynomial.natDegree_C, zero_add, hQd1_deg]
          _ = d * r - (k + 1) := htop_eq
          _ < j := hgt
      rw [h1, h2, sub_zero]

/-- For every `d ≥ 2` and `r ≥ 1`, `P_pow_poly d r` has `-1` as a simple root, so it is never a
`d`-th power in `ℚ[X]`; hence `P_pow_poly d r - (Q_pow_poly d r) ^ d ≠ 0`. -/
private lemma P_sub_Q_pow_ne_zero {d r : ℕ} (hd : 2 ≤ d) (hr : 1 ≤ r) :
    P_pow_poly d r - (Q_pow_poly d r) ^ d ≠ 0 := by
  intro hzero
  have hpow : P_pow_poly d r = (Q_pow_poly d r) ^ d := sub_eq_zero.mp hzero
  have hdr1 : 1 ≤ d * r := Nat.mul_pos (by omega) hr
  set G : Polynomial ℚ := ∏ i ∈ Finset.Icc 2 (d * r), (Polynomial.X + Polynomial.C (i : ℚ))
  have hP_fac : P_pow_poly d r = (Polynomial.X + Polynomial.C 1) * G := by
    dsimp only [P_pow_poly, G]
    have hsplit : Finset.Icc 1 (d * r) = insert 1 (Finset.Icc 2 (d * r)) := by
      ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : (1 : ℕ) ∉ Finset.Icc 2 (d * r) := by simp
    rw [hsplit, Finset.prod_insert hnot]
    simp
  have hQ_root : (Q_pow_poly d r).eval (-1) = 0 := by
    have h1 : ((Q_pow_poly d r).eval (-1)) ^ d = 0 := by
      calc ((Q_pow_poly d r).eval (-1)) ^ d
          = ((Q_pow_poly d r) ^ d).eval (-1) := by rw [Polynomial.eval_pow]
        _ = (P_pow_poly d r).eval (-1) := by rw [← hpow]
        _ = ((Polynomial.X + Polynomial.C 1) * G).eval (-1) := by rw [hP_fac]
        _ = 0 := by simp [Polynomial.eval_mul, Polynomial.eval_add]
    by_contra hne
    exact pow_ne_zero d hne h1
  have hdvdQ : Polynomial.X - Polynomial.C (-1) ∣ Q_pow_poly d r :=
    Polynomial.dvd_iff_isRoot.mpr hQ_root
  have hlin_eq : (Polynomial.X - Polynomial.C (-1) : Polynomial ℚ) = Polynomial.X + Polynomial.C 1 := by
    rw [map_neg, sub_neg_eq_add]
  rw [hlin_eq] at hdvdQ
  obtain ⟨H, hH⟩ := hdvdQ
  have hcancel : (Polynomial.X + Polynomial.C 1) * G =
      (Polynomial.X + Polynomial.C 1) *
        ((Polynomial.X + Polynomial.C 1) * ((Polynomial.X + Polynomial.C 1) ^ (d - 2) * H ^ d)) := by
    have hd_split : (Polynomial.X + Polynomial.C 1 : Polynomial ℚ) ^ d =
        (Polynomial.X + Polynomial.C 1) *
          ((Polynomial.X + Polynomial.C 1) * (Polynomial.X + Polynomial.C 1) ^ (d - 2)) := by
      have he : d = (d - 2) + 1 + 1 := by omega
      conv_lhs => rw [he, pow_succ, pow_succ]
      ring
    calc (Polynomial.X + Polynomial.C 1) * G
        = P_pow_poly d r := hP_fac.symm
      _ = (Q_pow_poly d r) ^ d := hpow
      _ = ((Polynomial.X + Polynomial.C 1) * H) ^ d := by rw [hH]
      _ = (Polynomial.X + Polynomial.C 1) ^ d * H ^ d := mul_pow _ _ d
      _ = (Polynomial.X + Polynomial.C 1) *
            ((Polynomial.X + Polynomial.C 1) * ((Polynomial.X + Polynomial.C 1) ^ (d - 2) * H ^ d)) := by
          rw [hd_split]; ring
  have hX1_ne : (Polynomial.X + Polynomial.C 1 : Polynomial ℚ) ≠ 0 := by
    intro h0
    have := congrArg (fun p : Polynomial ℚ => p.eval 0) h0
    simp at this
  have hG_eq : G = (Polynomial.X + Polynomial.C 1) * ((Polynomial.X + Polynomial.C 1) ^ (d - 2) * H ^ d) :=
    mul_left_cancel₀ hX1_ne hcancel
  have hG_zero : G.eval (-1) = 0 := by
    rw [hG_eq, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
    ring
  have hG_ne : G.eval (-1) ≠ 0 := by
    dsimp only [G]
    rw [Polynomial.eval_prod]
    refine Finset.prod_ne_zero_iff.mpr fun i hi => ?_
    rw [Finset.mem_Icc] at hi
    rw [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
    have hi2 : (2 : ℚ) ≤ (i : ℚ) := by exact_mod_cast hi.1
    linarith
  exact hG_ne hG_zero

/-! ## 3. Scaled Integer Polynomial Square-Free `d`-th Root Decomposition -/

/-- Explicit positive natural scaling factor clearing all denominators of `Q_pow_poly d r`. -/
noncomputable def S_nat (d r : ℕ) : ℕ :=
  ∏ k ∈ Finset.range (r + 1), ((Q_pow_poly d r).coeff k).den

/-- Positive integer scaling factor `S d r > 0`. -/
noncomputable def S (d r : ℕ) : ℤ := (S_nat d r : ℤ)

theorem S_pos (d r : ℕ) : 0 < S d r := by
  dsimp only [S, S_nat]
  exact_mod_cast Finset.prod_pos fun k _ => ((Q_pow_poly d r).coeff k).den_pos

private noncomputable def qIntCoeff (d r k : ℕ) : ℤ :=
  ((Q_pow_poly d r).coeff k).num * ((S_nat d r / ((Q_pow_poly d r).coeff k).den : ℕ) : ℤ)

private lemma qIntCoeff_cast {d r k : ℕ} (hk : k ≤ r) :
    (qIntCoeff d r k : ℚ) = (S d r : ℚ) * (Q_pow_poly d r).coeff k := by
  set q : ℚ := (Q_pow_poly d r).coeff k
  have hmem : k ∈ Finset.range (r + 1) := Finset.mem_range.mpr (by omega)
  have hdvd : q.den ∣ S_nat d r :=
    Finset.dvd_prod_of_mem (fun i => ((Q_pow_poly d r).coeff i).den) hmem
  have hdiv_mul : (S_nat d r / q.den) * q.den = S_nat d r := Nat.div_mul_cancel hdvd
  have hdiv_q : ((S_nat d r / q.den : ℕ) : ℚ) * (q.den : ℚ) = (S d r : ℚ) := by
    dsimp only [S]
    rw [Int.cast_natCast, ← Nat.cast_mul, hdiv_mul]
  have hden_ne : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_pos.ne'
  have hnum_div : (q.num : ℚ) / (q.den : ℚ) = q := Rat.num_div_den q
  dsimp only [qIntCoeff]
  push_cast
  calc (q.num : ℚ) * ((S_nat d r / q.den : ℕ) : ℚ)
      = ((q.num : ℚ) / (q.den : ℚ)) * (q.den : ℚ) * ((S_nat d r / q.den : ℕ) : ℚ) := by
          rw [div_mul_cancel₀ _ hden_ne]
    _ = ((q.num : ℚ) / (q.den : ℚ)) * (((S_nat d r / q.den : ℕ) : ℚ) * (q.den : ℚ)) := by ring
    _ = q * (S d r : ℚ) := by rw [hnum_div, hdiv_q]
    _ = (S d r : ℚ) * q := mul_comm _ _

/-- Scaled integer `d`-th root polynomial `Q_pow_int_poly d r ∈ ℤ[X]` with leading term `(S d r) * X^r`. -/
noncomputable def Q_pow_int_poly (d r : ℕ) : Polynomial ℤ :=
  ∑ k ∈ Finset.range (r + 1), Polynomial.C (qIntCoeff d r k) * Polynomial.X ^ k

/-- Scaled integer remainder polynomial `R_pow_int_poly d r ∈ ℤ[X]` of degree `< (d - 1) * r`. -/
noncomputable def R_pow_int_poly (d r : ℕ) : Polynomial ℤ :=
  Polynomial.C ((S d r) ^ d) * P_pow_int_poly d r - (Q_pow_int_poly d r) ^ d

private lemma P_pow_int_poly_eval (d r : ℕ) (x : ℤ) :
    (P_pow_int_poly d r).eval x = P_pow d r x := by
  dsimp only [P_pow_int_poly, P_pow]
  rw [Polynomial.eval_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]

private lemma P_pow_int_poly_map_rat (d r : ℕ) :
    (P_pow_int_poly d r).map (Int.castRingHom ℚ) = P_pow_poly d r := by
  dsimp only [P_pow_int_poly, P_pow_poly]
  rw [Polynomial.map_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Polynomial.map_add, Polynomial.map_X, Polynomial.map_C]
  simp

private lemma Q_pow_int_poly_coeff (d r k : ℕ) :
    (Q_pow_int_poly d r).coeff k = if k ≤ r then qIntCoeff d r k else 0 := by
  dsimp only [Q_pow_int_poly]
  rw [Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow]
  by_cases hkr : k ≤ r
  · simp only [hkr, ite_true]
    rw [Finset.sum_eq_single k]
    · simp
    · intro b _ hne; simp [Ne.symm hne]
    · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
  · simp only [hkr, ite_false]
    refine Finset.sum_eq_zero fun b hb => ?_
    rw [Finset.mem_range] at hb
    have hne : k ≠ b := by omega
    simp [hne]

private lemma Q_pow_int_poly_map_rat (d r : ℕ) :
    (Q_pow_int_poly d r).map (Int.castRingHom ℚ) = Polynomial.C (S d r : ℚ) * Q_pow_poly d r := by
  ext k
  rw [Polynomial.coeff_map, Polynomial.coeff_C_mul, Q_pow_int_poly_coeff]
  by_cases hkr : k ≤ r
  · simp only [hkr, ite_true]
    exact qIntCoeff_cast hkr
  · simp only [hkr, ite_false, map_zero]
    have hgt : (Q_pow_poly d r).natDegree < k := by rw [Q_pow_poly_natDegree]; omega
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt, mul_zero]

private lemma R_pow_int_poly_map_rat (d r : ℕ) :
    (R_pow_int_poly d r).map (Int.castRingHom ℚ) =
      Polynomial.C ((S d r : ℚ) ^ d) * (P_pow_poly d r - (Q_pow_poly d r) ^ d) := by
  dsimp only [R_pow_int_poly]
  rw [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow,
    P_pow_int_poly_map_rat, Q_pow_int_poly_map_rat]
  simp only [eq_intCast, Int.cast_pow]
  rw [mul_pow, ← Polynomial.C_pow]
  ring

/-- **Scaled Integer `d`-th Root Decomposition for ALL `d ≥ 2, r ≥ 1`**:
`(S d r)^d * P_pow d r x = (Q_pow_int_poly d r).eval x ^ d + (R_pow_int_poly d r).eval x`. -/
theorem scaled_pow_decomp (d r : ℕ) (x : ℤ) :
    (S d r) ^ d * P_pow d r x =
      (Q_pow_int_poly d r).eval x ^ d + (R_pow_int_poly d r).eval x := by
  dsimp only [R_pow_int_poly]
  rw [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
    P_pow_int_poly_eval]
  ring

theorem Q_pow_int_poly_natDegree (d r : ℕ) : (Q_pow_int_poly d r).natDegree = r := by
  have hQ_r : (Q_pow_poly d r).coeff r = 1 := by
    have h := (Q_pow_poly_monic d r).leadingCoeff
    rwa [Polynomial.leadingCoeff, Q_pow_poly_natDegree] at h
  have hcoeff_r : (Q_pow_int_poly d r).coeff r = S d r := by
    have hrat : ((Q_pow_int_poly d r).coeff r : ℚ) = (S d r : ℚ) := by
      have h := congrArg (fun p : Polynomial ℚ => p.coeff r) (Q_pow_int_poly_map_rat d r)
      rw [Polynomial.coeff_map, Polynomial.coeff_C_mul, hQ_r, mul_one] at h
      exact h
    exact_mod_cast hrat
  refine le_antisymm ?_ ?_
  · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro k hk
    rw [Q_pow_int_poly_coeff]
    have hnot : ¬ k ≤ r := by omega
    simp [hnot]
  · exact Polynomial.le_natDegree_of_ne_zero (by rw [hcoeff_r]; exact (S_pos d r).ne')

theorem Q_pow_int_poly_leadingCoeff (d r : ℕ) : (Q_pow_int_poly d r).leadingCoeff = S d r := by
  rw [Polynomial.leadingCoeff, Q_pow_int_poly_natDegree]
  have hQ_r : (Q_pow_poly d r).coeff r = 1 := by
    have h := (Q_pow_poly_monic d r).leadingCoeff
    rwa [Polynomial.leadingCoeff, Q_pow_poly_natDegree] at h
  have hrat : ((Q_pow_int_poly d r).coeff r : ℚ) = (S d r : ℚ) := by
    have h := congrArg (fun p : Polynomial ℚ => p.coeff r) (Q_pow_int_poly_map_rat d r)
    rw [Polynomial.coeff_map, Polynomial.coeff_C_mul, hQ_r, mul_one] at h
    exact h
  exact_mod_cast hrat

theorem R_pow_int_poly_natDegree_lt {d r : ℕ} (hd : 2 ≤ d) (hr : 1 ≤ r) :
    (R_pow_int_poly d r).natDegree < (d - 1) * r := by
  have hpos : 1 ≤ (d - 1) * r := Nat.mul_pos (by omega) hr
  have hle : (R_pow_int_poly d r).natDegree ≤ (d - 1) * r - 1 := by
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro k hk
    have hk_ge : d * r - r ≤ k := by
      have : (d - 1) * r = d * r - r := by
        rw [Nat.sub_mul, one_mul]
      omega
    have hrat : ((R_pow_int_poly d r).coeff k : ℚ) = 0 := by
      have h := congrArg (fun p : Polynomial ℚ => p.coeff k) (R_pow_int_poly_map_rat d r)
      rw [Polynomial.coeff_map, Polynomial.coeff_C_mul] at h
      dsimp only [Q_pow_poly] at h
      rw [Q_step_coeff_zero hd r le_rfl k hk_ge, mul_zero] at h
      exact h
    exact_mod_cast hrat
  omega

theorem R_pow_int_poly_ne_zero {d r : ℕ} (hd : 2 ≤ d) (hr : 1 ≤ r) :
    R_pow_int_poly d r ≠ 0 := by
  intro h0
  have hmap := R_pow_int_poly_map_rat d r
  rw [h0, Polynomial.map_zero] at hmap
  have hSd_ne : (Polynomial.C ((S d r : ℚ) ^ d) : Polynomial ℚ) ≠ 0 := by
    rw [ne_eq, Polynomial.C_eq_zero]
    exact pow_ne_zero d (by exact_mod_cast (S_pos d r).ne')
  rcases mul_eq_zero.mp hmap.symm with hc0 | hdiff0
  · exact hSd_ne hc0
  · exact P_sub_Q_pow_ne_zero hd hr hdiff0

/-! ## 4. Parameterized `((M - 1)/M, (M + 1)/M)` Polynomial Leading-Term Domination -/

/-- Sum of absolute values of all non-leading coefficients of `f ∈ ℤ[X]`. -/
noncomputable def polyLowerSum (f : Polynomial ℤ) : ℤ :=
  ∑ i ∈ Finset.range f.natDegree, |f.coeff i|

private lemma abs_eval_sub_leading_le (f : Polynomial ℤ) {x : ℤ} (hx : 1 ≤ x) :
    |f.eval x - f.leadingCoeff * x ^ f.natDegree| ≤
      polyLowerSum f * x ^ (f.natDegree - 1) := by
  rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ, Polynomial.leadingCoeff, add_sub_cancel_right]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  dsimp only [polyLowerSum]
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi => ?_
  rw [Finset.mem_range] at hi
  rw [abs_mul, abs_pow, abs_of_nonneg (by omega : 0 ≤ x)]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  exact pow_le_pow_right₀ hx (by omega)

/-- Parameterized absolute leading-term domination for any `M ≥ 2`:
if `f ≠ 0`, `1 ≤ x`, and `M * polyLowerSum f + 1 ≤ x`, then
`(M - 1) * |lc(f)| * x^deg < M * |f(x)| < (M + 1) * |lc(f)| * x^deg`. -/
private lemma poly_domination_abs {f : Polynomial ℤ} (hf : f ≠ 0) {M x : ℤ}
    (hM : 2 ≤ M) (hx1 : 1 ≤ x) (hxM : M * polyLowerSum f + 1 ≤ x) :
    (M - 1) * |f.leadingCoeff| * x ^ f.natDegree < M * |f.eval x| ∧
    M * |f.eval x| < (M + 1) * |f.leadingCoeff| * x ^ f.natDegree := by
  have hlc_ne : f.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hf
  have hlc_ge1 : 1 ≤ |f.leadingCoeff| := by
    have : 0 < |f.leadingCoeff| := abs_pos.mpr hlc_ne
    omega
  have hsub := abs_eval_sub_leading_le f hx1
  by_cases hd0 : f.natDegree = 0
  · have hM0 : polyLowerSum f = 0 := by simp [polyLowerSum, hd0]
    rw [hd0, hM0, pow_zero, zero_mul, mul_one] at hsub
    have heq : f.eval x = f.leadingCoeff :=
      sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm hsub (abs_nonneg _)))
    rw [hd0, pow_zero, mul_one, heq]
    constructor <;> nlinarith
  · have hpow_eq : x ^ f.natDegree = x * x ^ (f.natDegree - 1) := by
      conv_lhs => rw [show f.natDegree = (f.natDegree - 1) + 1 by omega, pow_succ]
      ring
    have hpow_pos : 0 < x ^ (f.natDegree - 1) := pow_pos (by omega) _
    have hMM_lt : M * polyLowerSum f < |f.leadingCoeff| * x := by
      have h1 : x ≤ |f.leadingCoeff| * x := le_mul_of_one_le_left (by omega) hlc_ge1
      omega
    have herr_lt : M * |f.eval x - f.leadingCoeff * x ^ f.natDegree| <
        |f.leadingCoeff| * x ^ f.natDegree := by
      have h1 : M * |f.eval x - f.leadingCoeff * x ^ f.natDegree| ≤
          (M * polyLowerSum f) * x ^ (f.natDegree - 1) := by
        have h := mul_le_mul_of_nonneg_left hsub (by omega : 0 ≤ M)
        linarith
      have h2 : (M * polyLowerSum f) * x ^ (f.natDegree - 1) <
          (|f.leadingCoeff| * x) * x ^ (f.natDegree - 1) :=
        mul_lt_mul_of_pos_right hMM_lt hpow_pos
      calc M * |f.eval x - f.leadingCoeff * x ^ f.natDegree|
          ≤ (M * polyLowerSum f) * x ^ (f.natDegree - 1) := h1
        _ < (|f.leadingCoeff| * x) * x ^ (f.natDegree - 1) := h2
        _ = |f.leadingCoeff| * x ^ f.natDegree := by rw [hpow_eq]; ring
    have htri1 : |f.leadingCoeff * x ^ f.natDegree| - |f.eval x| ≤
        |f.eval x - f.leadingCoeff * x ^ f.natDegree| := by
      have h := abs_sub_abs_le_abs_sub (f.leadingCoeff * x ^ f.natDegree) (f.eval x)
      rwa [abs_sub_comm] at h
    have htri2 : |f.eval x| - |f.leadingCoeff * x ^ f.natDegree| ≤
        |f.eval x - f.leadingCoeff * x ^ f.natDegree| :=
      abs_sub_abs_le_abs_sub (f.eval x) (f.leadingCoeff * x ^ f.natDegree)
    have habs_lead : |f.leadingCoeff * x ^ f.natDegree| = |f.leadingCoeff| * x ^ f.natDegree := by
      rw [abs_mul, abs_pow, abs_of_nonneg (by omega : 0 ≤ x)]
    rw [habs_lead] at htri1 htri2
    have hm1 := mul_le_mul_of_nonneg_left htri1 (by omega : 0 ≤ M)
    have hm2 := mul_le_mul_of_nonneg_left htri2 (by omega : 0 ≤ M)
    constructor <;> nlinarith

/-- Positive-leading-coefficient specialization:
`(M - 1) * lc(f) * x^deg < M * f(x) < (M + 1) * lc(f) * x^deg`. -/
private lemma poly_domination_pos {f : Polynomial ℤ} (hlc : 0 < f.leadingCoeff) {M x : ℤ}
    (hM : 2 ≤ M) (hx1 : 1 ≤ x) (hxM : M * polyLowerSum f + 1 ≤ x) :
    (M - 1) * f.leadingCoeff * x ^ f.natDegree < M * f.eval x ∧
    M * f.eval x < (M + 1) * f.leadingCoeff * x ^ f.natDegree := by
  have hsub := abs_eval_sub_leading_le f hx1
  by_cases hd0 : f.natDegree = 0
  · have hM0 : polyLowerSum f = 0 := by simp [polyLowerSum, hd0]
    rw [hd0, hM0, pow_zero, zero_mul, mul_one] at hsub
    have heq : f.eval x = f.leadingCoeff :=
      sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm hsub (abs_nonneg _)))
    rw [hd0, pow_zero, mul_one, heq]
    constructor <;> nlinarith
  · have hpow_eq : x ^ f.natDegree = x * x ^ (f.natDegree - 1) := by
      conv_lhs => rw [show f.natDegree = (f.natDegree - 1) + 1 by omega, pow_succ]
      ring
    have hpow_pos : 0 < x ^ (f.natDegree - 1) := pow_pos (by omega) _
    have hMM_lt : M * polyLowerSum f < f.leadingCoeff * x := by
      have h1 : x ≤ f.leadingCoeff * x := le_mul_of_one_le_left (by omega) (by omega)
      omega
    have herr_lt : M * |f.eval x - f.leadingCoeff * x ^ f.natDegree| <
        f.leadingCoeff * x ^ f.natDegree := by
      have h1 : M * |f.eval x - f.leadingCoeff * x ^ f.natDegree| ≤
          (M * polyLowerSum f) * x ^ (f.natDegree - 1) := by
        have h := mul_le_mul_of_nonneg_left hsub (by omega : 0 ≤ M)
        linarith
      have h2 : (M * polyLowerSum f) * x ^ (f.natDegree - 1) <
          (f.leadingCoeff * x) * x ^ (f.natDegree - 1) :=
        mul_lt_mul_of_pos_right hMM_lt hpow_pos
      calc M * |f.eval x - f.leadingCoeff * x ^ f.natDegree|
          ≤ (M * polyLowerSum f) * x ^ (f.natDegree - 1) := h1
        _ < (f.leadingCoeff * x) * x ^ (f.natDegree - 1) := h2
        _ = f.leadingCoeff * x ^ f.natDegree := by rw [hpow_eq]; ring
    have habs_lo := neg_le_of_abs_le (le_refl |f.eval x - f.leadingCoeff * x ^ f.natDegree|)
    have habs_hi := le_of_abs_le (le_refl |f.eval x - f.leadingCoeff * x ^ f.natDegree|)
    have hm1 := mul_le_mul_of_nonneg_left habs_lo (by omega : 0 ≤ M)
    have hm2 := mul_le_mul_of_nonneg_left habs_hi (by omega : 0 ≤ M)
    constructor <;> nlinarith

/-! ## 5. Explicit Asymptotic Threshold `V0 c d r` & Main Universal Finiteness Theorems -/

/-- Explicit remainder bound constant `B_R(c, d, r)` for `|R(x) - c^d * R(y)| ≤ B_R * y^((d-1)*r - 1)`
when `0 ≤ x ≤ 2 * c * y`. -/
noncomputable def remBoundConst (c d r : ℕ) : ℤ :=
  ∑ i ∈ Finset.range ((d - 1) * r),
    |(R_pow_int_poly d r).coeff i| * ((2 * (c : ℤ)) ^ i + (c : ℤ) ^ d)

private lemma remBoundConst_nonneg (c d r : ℕ) : 0 ≤ remBoundConst c d r :=
  Finset.sum_nonneg fun i _ => mul_nonneg (abs_nonneg _) (by positivity)

private lemma abs_R_diff_le {c d r : ℕ} (hd : 2 ≤ d) (hr : 1 ≤ r) {x y : ℤ}
    (hy1 : 1 ≤ y) (hx0 : 0 ≤ x) (hx2cy : x ≤ 2 * (c : ℤ) * y) :
    |(R_pow_int_poly d r).eval x - (c : ℤ) ^ d * (R_pow_int_poly d r).eval y| ≤
      remBoundConst c d r * y ^ ((d - 1) * r - 1) := by
  have hdeg : (R_pow_int_poly d r).natDegree < (d - 1) * r := R_pow_int_poly_natDegree_lt hd hr
  have heval_sum (z : ℤ) :
      (R_pow_int_poly d r).eval z =
        ∑ i ∈ Finset.range ((d - 1) * r), (R_pow_int_poly d r).coeff i * z ^ i :=
    Polynomial.eval_eq_sum_range' hdeg z
  rw [heval_sum x, heval_sum y, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  dsimp only [remBoundConst]
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi => ?_
  rw [Finset.mem_range] at hi
  have h1 : |(R_pow_int_poly d r).coeff i * x ^ i - (c : ℤ) ^ d * ((R_pow_int_poly d r).coeff i * y ^ i)| ≤
      |(R_pow_int_poly d r).coeff i * x ^ i| + |(c : ℤ) ^ d * ((R_pow_int_poly d r).coeff i * y ^ i)| :=
    abs_sub _ _
  have hx_pow : x ^ i ≤ (2 * (c : ℤ)) ^ i * y ^ i := by
    calc x ^ i ≤ (2 * (c : ℤ) * y) ^ i := pow_le_pow_left₀ hx0 hx2cy i
      _ = (2 * (c : ℤ)) ^ i * y ^ i := mul_pow (2 * (c : ℤ)) y i
  have hy_pow : y ^ i ≤ y ^ ((d - 1) * r - 1) := pow_le_pow_right₀ hy1 (by omega)
  have h1' : |(R_pow_int_poly d r).coeff i * x ^ i| ≤
      |(R_pow_int_poly d r).coeff i| * ((2 * (c : ℤ)) ^ i * y ^ ((d - 1) * r - 1)) := by
    rw [abs_mul, abs_pow, abs_of_nonneg hx0]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    calc x ^ i ≤ (2 * (c : ℤ)) ^ i * y ^ i := hx_pow
      _ ≤ (2 * (c : ℤ)) ^ i * y ^ ((d - 1) * r - 1) := mul_le_mul_of_nonneg_left hy_pow (by positivity)
  have h2' : |(c : ℤ) ^ d * ((R_pow_int_poly d r).coeff i * y ^ i)| ≤
      |(R_pow_int_poly d r).coeff i| * ((c : ℤ) ^ d * y ^ ((d - 1) * r - 1)) := by
    rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ (c : ℤ) ^ d),
      abs_pow, abs_of_nonneg (by omega : 0 ≤ y)]
    have hmul := mul_le_mul_of_nonneg_left hy_pow
      (by positivity : 0 ≤ (c : ℤ) ^ d * |(R_pow_int_poly d r).coeff i|)
    linarith
  have hcomb : |(R_pow_int_poly d r).coeff i| * ((2 * (c : ℤ)) ^ i * y ^ ((d - 1) * r - 1)) +
      |(R_pow_int_poly d r).coeff i| * ((c : ℤ) ^ d * y ^ ((d - 1) * r - 1)) =
      |(R_pow_int_poly d r).coeff i| * ((2 * (c : ℤ)) ^ i + (c : ℤ) ^ d) * y ^ ((d - 1) * r - 1) := by
    ring
  linarith

/-- Explicit computable asymptotic threshold `V0 c d r : ℤ` above which no solution
`P_pow d r x = c^d * P_pow d r y` (`y < x`) exists. -/
noncomputable def V0 (c d r : ℕ) : ℤ :=
  max ((d * r : ℕ) : ℤ)
    (max (4 * (d : ℤ) * polyLowerSum (Q_pow_int_poly d r) + 1)
      (max (4 * (d : ℤ) * polyLowerSum (R_pow_int_poly d r) + 1)
        ((4 * (d : ℤ)) ^ (d - 1) * remBoundConst c d r + 1)))

/-- Explicit computable natural-number upper bound `N0 c d r` on `n`. -/
noncomputable def N0 (c d r : ℕ) : ℕ := (V0 c d r).toNat

/-- Pure-arithmetic contradiction for Case 1 (`Q(x) = c * Q(y)` and `R(x) = c^d * R(y)`). -/
private lemma case_eq_contra {c d r t : ℕ} (hc : 2 ≤ c) (hd : 2 ≤ d) (hr : 1 ≤ r)
    (ht_lt : t < (d - 1) * r) {x y : ℤ} (hx1 : 1 ≤ x) (hy1 : 1 ≤ y)
    (hxr_lt : (4 * (d : ℤ) - 1) * x ^ r < (4 * (d : ℤ) + 1) * (c : ℤ) * y ^ r)
    (hyt_lt : (4 * (d : ℤ) - 1) * (c : ℤ) ^ d * y ^ t < (4 * (d : ℤ) + 1) * x ^ t) : False := by
  have hc2 : (2 : ℤ) ≤ (c : ℤ) := by exact_mod_cast hc
  set M : ℤ := 4 * (d : ℤ)
  have hM1_pos : 0 < M - 1 := by dsimp [M]; omega
  rcases Nat.eq_zero_or_pos t with ht0 | ht_pos
  · rw [ht0, pow_zero, pow_zero] at hyt_lt
    have hcd4 : (4 : ℤ) ≤ (c : ℤ) ^ d := by
      calc (4 : ℤ) = 2 ^ 2 := by norm_num
        _ ≤ (c : ℤ) ^ 2 := pow_le_pow_left₀ (by norm_num) hc2 2
        _ ≤ (c : ℤ) ^ d := pow_le_pow_right₀ (by linarith) hd
    nlinarith only [hyt_lt, hcd4, hM1_pos]
  · have hpow_lo : ((M - 1) * (c : ℤ) ^ d) ^ r * y ^ (t * r) < (M + 1) ^ r * x ^ (t * r) := by
      have h1 : ((M - 1) * (c : ℤ) ^ d * y ^ t) ^ r < ((M + 1) * x ^ t) ^ r :=
        pow_lt_pow_left₀ hyt_lt (by positivity) (by omega)
      rw [mul_pow ((M - 1) * (c : ℤ) ^ d) (y ^ t) r, mul_pow (M + 1) (x ^ t) r,
        ← pow_mul, ← pow_mul] at h1
      exact h1
    have hpow_hi : (M - 1) ^ t * x ^ (t * r) < ((M + 1) * (c : ℤ)) ^ t * y ^ (t * r) := by
      have h1 : ((M - 1) * x ^ r) ^ t < ((M + 1) * (c : ℤ) * y ^ r) ^ t :=
        pow_lt_pow_left₀ hxr_lt (by positivity) (by omega)
      rw [mul_pow (M - 1) (x ^ r) t, mul_pow ((M + 1) * (c : ℤ)) (y ^ r) t,
        ← pow_mul, ← pow_mul, mul_comm r t] at h1
      exact h1
    have hcmp1 : (M - 1) ^ t * (((M - 1) * (c : ℤ) ^ d) ^ r * y ^ (t * r)) <
        (M - 1) ^ t * ((M + 1) ^ r * x ^ (t * r)) :=
      mul_lt_mul_of_pos_left hpow_lo (pow_pos hM1_pos t)
    have hcmp2 : (M + 1) ^ r * ((M - 1) ^ t * x ^ (t * r)) <
        (M + 1) ^ r * (((M + 1) * (c : ℤ)) ^ t * y ^ (t * r)) :=
      mul_lt_mul_of_pos_left hpow_hi (by positivity)
    have hcmp : ((M - 1) ^ t * ((M - 1) * (c : ℤ) ^ d) ^ r) * y ^ (t * r) <
        ((M + 1) ^ r * ((M + 1) * (c : ℤ)) ^ t) * y ^ (t * r) := by
      linarith only [hcmp1, hcmp2]
    have hytr_pos : 0 < y ^ (t * r) := pow_pos (by omega) _
    have hcoeff_lt : (M - 1) ^ t * ((M - 1) * (c : ℤ) ^ d) ^ r <
        (M + 1) ^ r * ((M + 1) * (c : ℤ)) ^ t :=
      lt_of_mul_lt_mul_right hcmp (le_of_lt hytr_pos)
    have htr_lt : t + r < d * r := by
      have : (d - 1) * r + r = d * r := by
        rw [Nat.sub_mul, one_mul, Nat.sub_add_cancel (Nat.le_mul_of_pos_left r (by omega))]
      omega
    have hMd_lt : (M + 1) ^ d < (c : ℤ) * (M - 1) ^ d := by
      have h1 : (M + 1) ^ d < 2 * (M - 1) ^ d := four_d_plus_one_pow_lt (by omega)
      have h2 : 2 * (M - 1) ^ d ≤ (c : ℤ) * (M - 1) ^ d :=
        mul_le_mul_of_nonneg_right hc2 (pow_nonneg (le_of_lt hM1_pos) d)
      linarith only [h1, h2]
    have hMdr_lt : (M + 1) ^ (d * r) < (c : ℤ) ^ r * (M - 1) ^ (d * r) := by
      have h1 : ((M + 1) ^ d) ^ r < ((c : ℤ) * (M - 1) ^ d) ^ r :=
        pow_lt_pow_left₀ hMd_lt (by positivity) (by omega)
      rwa [mul_pow, ← pow_mul, ← pow_mul] at h1
    set gap := d * r - (t + r)
    have hsum_exp : (t + r) + gap = d * r := by omega
    have hMtr_lt : (M + 1) ^ (t + r) < (c : ℤ) ^ r * (M - 1) ^ (t + r) := by
      have hstep1 : (M + 1) ^ (t + r) * (M - 1) ^ gap ≤ (M + 1) ^ (t + r) * (M + 1) ^ gap :=
        mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (le_of_lt hM1_pos) (by omega) gap) (by positivity)
      have hstep2 : (M + 1) ^ (t + r) * (M + 1) ^ gap = (M + 1) ^ (d * r) := by
        rw [← pow_add, hsum_exp]
      have hstep3 : (c : ℤ) ^ r * (M - 1) ^ (d * r) =
          ((c : ℤ) ^ r * (M - 1) ^ (t + r)) * (M - 1) ^ gap := by
        rw [← hsum_exp, pow_add]; ring
      have hmul_lt : (M + 1) ^ (t + r) * (M - 1) ^ gap <
          ((c : ℤ) ^ r * (M - 1) ^ (t + r)) * (M - 1) ^ gap := by
        linarith only [hstep1, hstep2, hstep3, hMdr_lt]
      exact lt_of_mul_lt_mul_right hmul_lt (pow_nonneg (le_of_lt hM1_pos) gap)
    have hct_pos : (0 : ℤ) < (c : ℤ) ^ t := pow_pos (by linarith) t
    have hmul_ct : (M + 1) ^ (t + r) * (c : ℤ) ^ t <
        ((c : ℤ) ^ r * (M - 1) ^ (t + r)) * (c : ℤ) ^ t :=
      mul_lt_mul_of_pos_right hMtr_lt hct_pos
    have hc_pow_le : (c : ℤ) ^ (r + t) ≤ (c : ℤ) ^ (d * r) :=
      pow_le_pow_right₀ (by linarith) (by omega)
    have hrhs_eq : (M + 1) ^ r * ((M + 1) * (c : ℤ)) ^ t = (M + 1) ^ (t + r) * (c : ℤ) ^ t := by
      rw [mul_pow, ← mul_assoc, ← pow_add, add_comm r t]
    have hlhs_eq : (M - 1) ^ t * ((M - 1) * (c : ℤ) ^ d) ^ r =
        (M - 1) ^ (t + r) * (c : ℤ) ^ (d * r) := by
      rw [mul_pow, ← pow_mul, ← mul_assoc, ← pow_add]
    have hmid_eq : ((c : ℤ) ^ r * (M - 1) ^ (t + r)) * (c : ℤ) ^ t =
        (M - 1) ^ (t + r) * (c : ℤ) ^ (r + t) := by
      calc ((c : ℤ) ^ r * (M - 1) ^ (t + r)) * (c : ℤ) ^ t
          = (M - 1) ^ (t + r) * ((c : ℤ) ^ r * (c : ℤ) ^ t) := by ring
        _ = (M - 1) ^ (t + r) * (c : ℤ) ^ (r + t) := by rw [← pow_add]
    have hmid_le : (M - 1) ^ (t + r) * (c : ℤ) ^ (r + t) ≤
        (M - 1) ^ (t + r) * (c : ℤ) ^ (d * r) :=
      mul_le_mul_of_nonneg_left hc_pow_le (pow_nonneg (le_of_lt hM1_pos) _)
    linarith only [hcoeff_lt, hmul_ct, hrhs_eq, hlhs_eq, hmid_eq, hmid_le]

/-- Pure-arithmetic contradiction for Case 2 (`Q(x) ≠ c * Q(y)`). -/
private lemma case_ne_contra {d r : ℕ} (hd : 2 ≤ d) (hr : 1 ≤ r) {A B D BR y : ℤ}
    (hy1 : 1 ≤ y) (hA : 0 < A) (hB : 0 < B) (hne : A ≠ B)
    (habs_eq : |A ^ d - B ^ d| = D)
    (hA_lo : (4 * (d : ℤ) - 1) * y ^ r < 4 * (d : ℤ) * A)
    (hB_lo : (4 * (d : ℤ) - 1) * y ^ r < 4 * (d : ℤ) * B)
    (hD_le : D ≤ BR * y ^ ((d - 1) * r - 1))
    (hBR_y : (4 * (d : ℤ)) ^ (d - 1) * BR + 1 ≤ y) : False := by
  set M : ℤ := 4 * (d : ℤ)
  have hM1 : 1 ≤ M - 1 := by dsimp [M]; omega
  have hM0 : 0 ≤ M := by dsimp [M]; omega
  have hmin_le : (min A B) ^ (d - 1) ≤ D := by
    rw [← habs_eq]
    exact min_pow_le_abs_pow_sub (by omega) hA hB hne
  have hmin_lo : (M - 1) * y ^ r < M * min A B := by
    rcases le_total A B with hAB | hBA
    · rwa [min_eq_left hAB]
    · rwa [min_eq_right hBA]
  have hpow_lo : (M - 1) ^ (d - 1) * y ^ ((d - 1) * r) < M ^ (d - 1) * (min A B) ^ (d - 1) := by
    have h1 : ((M - 1) * y ^ r) ^ (d - 1) < (M * min A B) ^ (d - 1) :=
      pow_lt_pow_left₀ hmin_lo (by positivity) (by omega)
    rw [mul_pow, mul_pow, ← pow_mul, mul_comm r (d - 1)] at h1
    exact h1
  have h1 : M ^ (d - 1) * (min A B) ^ (d - 1) ≤ M ^ (d - 1) * D :=
    mul_le_mul_of_nonneg_left hmin_le (pow_nonneg hM0 _)
  have h2 : M ^ (d - 1) * D ≤ M ^ (d - 1) * (BR * y ^ ((d - 1) * r - 1)) :=
    mul_le_mul_of_nonneg_left hD_le (pow_nonneg hM0 _)
  have hdr_pos : 1 ≤ (d - 1) * r := Nat.mul_pos (by omega) hr
  have hpow_split : y ^ ((d - 1) * r) = y * y ^ ((d - 1) * r - 1) := by
    conv_lhs => rw [show (d - 1) * r = ((d - 1) * r - 1) + 1 by omega, pow_succ]
    ring
  have hpow_pos : 0 < y ^ ((d - 1) * r - 1) := pow_pos (by omega) _
  have hM1_ge1 : 1 ≤ (M - 1) ^ (d - 1) := one_le_pow₀ hM1
  have hBR_lt : M ^ (d - 1) * BR < (M - 1) ^ (d - 1) * y := by
    have hy_le : y ≤ (M - 1) ^ (d - 1) * y := le_mul_of_one_le_left (by omega) hM1_ge1
    linarith only [hBR_y, hy_le]
  have hcontra : M ^ (d - 1) * (BR * y ^ ((d - 1) * r - 1)) <
      (M - 1) ^ (d - 1) * y ^ ((d - 1) * r) := by
    rw [hpow_split]
    have h := mul_lt_mul_of_pos_right hBR_lt hpow_pos
    linarith only [h]
  linarith only [hpow_lo, h1, h2, hcontra]

/-- **Core Generalized Asymptotic Exclusion Theorem**:
For every `c ≥ 2`, `d ≥ 2`, and `r ≥ 1`, there are no integers `x > y ≥ V0 c d r` satisfying
`P_pow d r x = c^d * P_pow d r y`. -/
theorem power_N_div_k_no_sol_ge_V0 {c d r : ℕ} (hc : 2 ≤ c) (hd : 2 ≤ d) (hr : 1 ≤ r)
    {x y : ℤ} (hy : V0 c d r ≤ y) (hyx : y < x)
    (heq : P_pow d r x = (c : ℤ) ^ d * P_pow d r y) : False := by
  have hc2 : (2 : ℤ) ≤ (c : ℤ) := by exact_mod_cast hc
  have hdr1 : 1 ≤ d * r := Nat.mul_pos (by omega) hr
  have hy_dr : ((d * r : ℕ) : ℤ) ≤ y := le_trans (le_max_left _ _) hy
  have hy_Q : 4 * (d : ℤ) * polyLowerSum (Q_pow_int_poly d r) + 1 ≤ y :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hy)
  have hy_R : 4 * (d : ℤ) * polyLowerSum (R_pow_int_poly d r) + 1 ≤ y :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hy))
  have hy_BR : (4 * (d : ℤ)) ^ (d - 1) * remBoundConst c d r + 1 ≤ y :=
    le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hy))
  have hy1 : 1 ≤ y := by
    have : (1 : ℤ) ≤ ((d * r : ℕ) : ℤ) := by exact_mod_cast hdr1
    linarith
  have hx1 : 1 ≤ x := by omega
  have hx_lt_cy : x < (c : ℤ) * (y + ((d * r : ℕ) : ℤ)) :=
    power_N_div_k_x_lt_c_mul hc hd hr (by omega) heq
  have hx_le_2cy : x ≤ 2 * (c : ℤ) * y := by nlinarith
  have hM2 : (2 : ℤ) ≤ 4 * (d : ℤ) := by omega
  have hQ_lc : 0 < (Q_pow_int_poly d r).leadingCoeff := by
    rw [Q_pow_int_poly_leadingCoeff]; exact S_pos d r
  have hQy_dom := poly_domination_pos hQ_lc hM2 hy1 hy_Q
  have hQx_dom := poly_domination_pos hQ_lc hM2 hx1 (le_trans hy_Q (le_of_lt hyx))
  rw [Q_pow_int_poly_natDegree, Q_pow_int_poly_leadingCoeff] at hQy_dom hQx_dom
  have hS_ge1 : 1 ≤ S d r := S_pos d r
  have hQy_pos : 0 < (Q_pow_int_poly d r).eval y := by
    have hpow : 0 < y ^ r := pow_pos (by omega) r
    have h1 : 0 < (4 * (d : ℤ) - 1) * S d r * y ^ r := by nlinarith
    nlinarith only [hQy_dom.1, h1, hM2]
  have hQx_pos : 0 < (Q_pow_int_poly d r).eval x := by
    have hpow : 0 < x ^ r := pow_pos (by omega) r
    have h1 : 0 < (4 * (d : ℤ) - 1) * S d r * x ^ r := by nlinarith
    nlinarith only [hQx_dom.1, h1, hM2]
  have h_id : (Q_pow_int_poly d r).eval x ^ d - ((c : ℤ) * (Q_pow_int_poly d r).eval y) ^ d =
      (c : ℤ) ^ d * (R_pow_int_poly d r).eval y - (R_pow_int_poly d r).eval x := by
    have hx_dec := scaled_pow_decomp d r x
    have hy_dec := scaled_pow_decomp d r y
    rw [heq] at hx_dec
    have hmul : (S d r) ^ d * ((c : ℤ) ^ d * P_pow d r y) =
        (c : ℤ) ^ d * ((Q_pow_int_poly d r).eval y ^ d + (R_pow_int_poly d r).eval y) := by
      rw [← hy_dec]; ring
    rw [mul_pow]
    linarith only [hx_dec, hmul]
  by_cases hQeq : (Q_pow_int_poly d r).eval x = (c : ℤ) * (Q_pow_int_poly d r).eval y
  · have hReq : (R_pow_int_poly d r).eval x = (c : ℤ) ^ d * (R_pow_int_poly d r).eval y := by
      rw [hQeq, sub_self] at h_id; omega
    have hxr_lt : (4 * (d : ℤ) - 1) * x ^ r < (4 * (d : ℤ) + 1) * (c : ℤ) * y ^ r := by
      have hQy_mul : 4 * (d : ℤ) * ((c : ℤ) * (Q_pow_int_poly d r).eval y) <
          (c : ℤ) * ((4 * (d : ℤ) + 1) * S d r * y ^ r) := by
        have h := mul_lt_mul_of_pos_left hQy_dom.2 (by linarith : (0 : ℤ) < c)
        linarith only [h]
      have h1 : (4 * (d : ℤ) - 1) * S d r * x ^ r < (c : ℤ) * ((4 * (d : ℤ) + 1) * S d r * y ^ r) := by
        rw [hQeq] at hQx_dom
        linarith only [hQx_dom.1, hQy_mul]
      have h2 : S d r * ((4 * (d : ℤ) - 1) * x ^ r) <
          S d r * ((4 * (d : ℤ) + 1) * (c : ℤ) * y ^ r) := by linarith only [h1]
      exact lt_of_mul_lt_mul_left h2 (le_of_lt (S_pos d r))
    have hR_ne : R_pow_int_poly d r ≠ 0 := R_pow_int_poly_ne_zero hd hr
    have ht_lt : (R_pow_int_poly d r).natDegree < (d - 1) * r := R_pow_int_poly_natDegree_lt hd hr
    have ha_pos : 0 < |(R_pow_int_poly d r).leadingCoeff| :=
      abs_pos.mpr (Polynomial.leadingCoeff_ne_zero.mpr hR_ne)
    have hRy_dom := poly_domination_abs hR_ne hM2 hy1 hy_R
    have hRx_dom := poly_domination_abs hR_ne hM2 hx1 (le_trans hy_R (le_of_lt hyx))
    have habs_Rx : |(R_pow_int_poly d r).eval x| = (c : ℤ) ^ d * |(R_pow_int_poly d r).eval y| := by
      rw [hReq, abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ (c : ℤ) ^ d)]
    have hyt_lt : (4 * (d : ℤ) - 1) * (c : ℤ) ^ d * y ^ (R_pow_int_poly d r).natDegree <
        (4 * (d : ℤ) + 1) * x ^ (R_pow_int_poly d r).natDegree := by
      have hRy_mul : (c : ℤ) ^ d * ((4 * (d : ℤ) - 1) * |(R_pow_int_poly d r).leadingCoeff| *
          y ^ (R_pow_int_poly d r).natDegree) <
          (c : ℤ) ^ d * (4 * (d : ℤ) * |(R_pow_int_poly d r).eval y|) :=
        mul_lt_mul_of_pos_left hRy_dom.1 (by positivity)
      have h1 : (c : ℤ) ^ d * ((4 * (d : ℤ) - 1) * |(R_pow_int_poly d r).leadingCoeff| *
          y ^ (R_pow_int_poly d r).natDegree) <
          (4 * (d : ℤ) + 1) * |(R_pow_int_poly d r).leadingCoeff| *
          x ^ (R_pow_int_poly d r).natDegree := by
        rw [habs_Rx] at hRx_dom
        linarith only [hRx_dom.2, hRy_mul]
      have h2 : |(R_pow_int_poly d r).leadingCoeff| *
          ((4 * (d : ℤ) - 1) * (c : ℤ) ^ d * y ^ (R_pow_int_poly d r).natDegree) <
          |(R_pow_int_poly d r).leadingCoeff| *
          ((4 * (d : ℤ) + 1) * x ^ (R_pow_int_poly d r).natDegree) := by linarith only [h1]
      exact lt_of_mul_lt_mul_left h2 (le_of_lt ha_pos)
    exact case_eq_contra hc hd hr ht_lt hx1 hy1 hxr_lt hyt_lt
  · have hA_lo : (4 * (d : ℤ) - 1) * y ^ r < 4 * (d : ℤ) * (Q_pow_int_poly d r).eval x := by
      have hyr_le : y ^ r ≤ x ^ r := pow_le_pow_left₀ (by omega) (le_of_lt hyx) r
      have hS1 : (4 * (d : ℤ) - 1) ≤ (4 * (d : ℤ) - 1) * S d r :=
        le_mul_of_one_le_right (by omega) hS_ge1
      have h1 : (4 * (d : ℤ) - 1) * y ^ r ≤ (4 * (d : ℤ) - 1) * S d r * x ^ r :=
        calc (4 * (d : ℤ) - 1) * y ^ r
            ≤ (4 * (d : ℤ) - 1) * x ^ r := mul_le_mul_of_nonneg_left hyr_le (by omega)
          _ ≤ ((4 * (d : ℤ) - 1) * S d r) * x ^ r :=
              mul_le_mul_of_nonneg_right hS1 (pow_nonneg (by omega) r)
      linarith only [h1, hQx_dom.1]
    have hB_lo : (4 * (d : ℤ) - 1) * y ^ r <
        4 * (d : ℤ) * ((c : ℤ) * (Q_pow_int_poly d r).eval y) := by
      have hyr_pos : 0 < y ^ r := pow_pos (by omega) r
      have hS1 : 4 * (d : ℤ) - 1 ≤ (4 * (d : ℤ) - 1) * S d r :=
        le_mul_of_one_le_right (by omega) hS_ge1
      have hcoeff : 4 * (d : ℤ) - 1 ≤ (c : ℤ) * ((4 * (d : ℤ) - 1) * S d r) :=
        le_trans hS1 (le_mul_of_one_le_left (by linarith only [hS1, hM2]) (by linarith only [hc2]))
      have h1 : (4 * (d : ℤ) - 1) * y ^ r ≤
          (c : ℤ) * ((4 * (d : ℤ) - 1) * S d r * y ^ r) := by
        have h := mul_le_mul_of_nonneg_right hcoeff (le_of_lt hyr_pos)
        linarith only [h]
      have h2 : (c : ℤ) * ((4 * (d : ℤ) - 1) * S d r * y ^ r) <
          (c : ℤ) * (4 * (d : ℤ) * (Q_pow_int_poly d r).eval y) :=
        mul_lt_mul_of_pos_left hQy_dom.1 (by linarith)
      linarith only [h1, h2]
    exact case_ne_contra hd hr hy1 hQx_pos (mul_pos (by linarith) hQy_pos) hQeq
      (by rw [h_id, abs_sub_comm]) hA_lo hB_lo
      (abs_R_diff_le hd hr hy1 (by omega) hx_le_2cy) hy_BR

/-- **Explicit Computable Upper Bound for All Perfect Powers `N = c^d` (`c, d ≥ 2`) and `d ∣ k`**:
Every solution `(m, n)` with `n + d * r ≤ m` satisfies
`n < N0 c d r` and `m < c * (N0 c d r + d * r)`. -/
theorem power_N_div_k_explicit_upper_bound {c d r : ℕ} (hc : 2 ≤ c) (hd : 2 ≤ d) (hr : 1 ≤ r) :
    ∀ m n : ℕ, n + d * r ≤ m →
      (∏ i ∈ Finset.Icc 1 (d * r), (m + i)) = c ^ d * (∏ i ∈ Finset.Icc 1 (d * r), (n + i)) →
      n < N0 c d r ∧ m < c * (N0 c d r + d * r) := by
  intro m n hmn heq
  have hP : P_pow d r (m : ℤ) = (c : ℤ) ^ d * P_pow d r (n : ℤ) := by
    rw [P_pow_eq_nat_prod, P_pow_eq_nat_prod]
    exact_mod_cast heq
  have hV0_nn : 0 ≤ V0 c d r := by
    have : (0 : ℤ) ≤ ((d * r : ℕ) : ℤ) := Int.natCast_nonneg _
    exact le_trans this (le_max_left _ _)
  have hV0_eq : ((N0 c d r : ℕ) : ℤ) = V0 c d r := by
    dsimp only [N0]; omega
  have hn_lt : n < N0 c d r := by
    by_contra hge
    have hnge : N0 c d r ≤ n := by omega
    have hy_ge : V0 c d r ≤ (n : ℤ) := by
      have : (N0 c d r : ℤ) ≤ (n : ℤ) := by exact_mod_cast hnge
      linarith
    have hyx : (n : ℤ) < (m : ℤ) := by
      have hdr1 : 1 ≤ d * r := Nat.mul_pos (by omega) hr
      omega
    exact power_N_div_k_no_sol_ge_V0 hc hd hr hy_ge hyx hP
  have hx_lt : (m : ℤ) < (c : ℤ) * ((n : ℤ) + ((d * r : ℕ) : ℤ)) :=
    power_N_div_k_x_lt_c_mul hc hd hr (Int.natCast_nonneg n) hP
  have hm_lt : m < c * (N0 c d r + d * r) := by
    have hm_nat : m < c * (n + d * r) := by exact_mod_cast hx_lt
    have hmul : c * (n + d * r) ≤ c * (N0 c d r + d * r) :=
      Nat.mul_le_mul_left c (by omega)
    omega
  exact ⟨hn_lt, hm_lt⟩

/-- **Unconditional Finiteness Theorem for All Perfect Powers `N = c^d` (`c, d ≥ 2`) and `d ∣ k`**:
For every `c ≥ 2`, `d ≥ 2`, and `r ≥ 1`, the set of pairs `(m, n) ∈ ℕ × ℕ` with `n + d * r ≤ m` and
`∏_{i=1}^{d*r} (m + i) = c^d * ∏_{i=1}^{d*r} (n + i)` is finite. -/
theorem power_N_div_k_solutions_finite {c d r : ℕ} (hc : 2 ≤ c) (hd : 2 ≤ d) (hr : 1 ≤ r) :
    Set.Finite {p : ℕ × ℕ | p.2 + d * r ≤ p.1 ∧
      (∏ i ∈ Finset.Icc 1 (d * r), (p.1 + i)) =
        c ^ d * (∏ i ∈ Finset.Icc 1 (d * r), (p.2 + i))} := by
  refine ((Finset.range (c * (N0 c d r + d * r)) ×ˢ Finset.range (N0 c d r)).finite_toSet).subset ?_
  rintro ⟨m, n⟩ ⟨hmn, heq⟩
  obtain ⟨hn, hm⟩ := power_N_div_k_explicit_upper_bound hc hd hr m n hmn heq
  simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_range]
  exact ⟨hm, hn⟩

end Contribution.Erdos686PowerNDivKFiniteness
