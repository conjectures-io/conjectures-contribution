import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Degree.Defs
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Unconditional Finiteness for All Square `N = c^2` (`c ≥ 2`) and All Even `k = 2 * r ≥ 2` (Erdős #686)

Proves unconditionally that for **every** integer `c ≥ 2` (`N = c^2`) and **every** integer `r ≥ 1`
(`k = 2 * r ≥ 2`), the Diophantine equation
  `∏ i ∈ Finset.Icc 1 (2 * r), (m + i) = c ^ 2 * ∏ i ∈ Finset.Icc 1 (2 * r), (n + i)`
  (`n + 2 * r ≤ m`)
has only **finitely many** solutions `(m, n) ∈ ℕ × ℕ`, with an explicit computable upper bound
`N0 c r : ℕ` (`n < N0 c r` and `m < (c + 1) * N0 c r + 2 * r`).

Also includes the universal `n = 0` exclusion corollary `erdos686_n0_excluded_all_k` for `N = 25`
covering **all** block lengths `k ≥ 2` (both even and odd).

## Proof Architecture
1. **Midpoint reduction (`P_even`, `even_k_iff_P_even`):**
   `2^(2r) * ∏_{i=1}^{2r} (m + i) = P_even r (2*m + 2*r + 1)` where
   `P_even r x = ∏_{j=1}^r (x^2 - (2*j - 1)^2)`.
2. **Rational & scaled integer polynomial square-root decomposition (`S`, `Q_even_int_poly`,
   `R_even_int_poly`):**
   For every `r ≥ 1`, constructs an explicit positive integer `S r > 0` and integer polynomials
   `Q_even_int_poly r`, `R_even_int_poly r ∈ ℤ[X]` satisfying:
   * `(S r) ^ 2 * P_even r x = (Q_even_int_poly r).eval x ^ 2 + (R_even_int_poly r).eval x`,
   * `(Q_even_int_poly r).natDegree = r` and `(Q_even_int_poly r).leadingCoeff = S r > 0`,
   * `R_even_int_poly r ≠ 0` (since `X = 1` is a simple root of `P_even_poly r`, so `P_even_poly r`
     cannot be a square in `ℚ[X]`) and `(R_even_int_poly r).natDegree < r`.
3. **Generalized linear upper bound (`even_k_u_lt_c_v`):**
   For all `c ≥ 2`, `r ≥ 1`, `v ≥ 2 * r`, and `P_even r u = c^2 * P_even r v`, we have `u < c * v`.
4. **Sharp `7/8`–`9/8` polynomial domination & explicit threshold `V0 c r` (`square_N_even_k_no_sol_ge_V0`):**
   Above `V0 c r`, polynomial leading-term domination gives `7/8 * |lc| * x^d < |f.eval x| < 9/8 * |lc| * x^d`
   for both `Q_even_int_poly r` and `R_even_int_poly r`, simultaneously excluding:
   * `c * Q v ≠ Q u` (since `|c * Q v - Q u| * (c * Q v + Q u) = |R u - c^2 * R v|`, where the LHS
     grows as `Ω(c * v^r)` while the RHS is `O(B_R(c, r) * v^{r-1})`), and
   * `c * Q v = Q u` (which forces `R u = c^2 * R v`, yielding `7 * u^r < 9 * c * v^r` alongside
     `7 * c^2 * v^t < 9 * u^t` for `t = deg(R) < r`, contradicting `9^(t + r) * c^t < 7^(t + r) * c^(2*r)`
     which holds for all `c ≥ 2` since `81 = 9^2 < 98 = 7^2 * 2`).
5. **Main Theorems (`square_N_even_k_explicit_upper_bound`, `square_N_even_k_solutions_finite`) &
   Universal `n = 0` Corollary (`erdos686_n0_excluded_all_k`):**
   Deduces explicit bounds, `Set.Finite` for all `c ≥ 2, r ≥ 1`, and excludes `n = 0` for `N = 25`
   and all `k ≥ 2` via `Nat.choose (m + k) k ≥ Nat.choose (2 * k) k ≥ Nat.choose 8 4 = 70 > 25`.
-/

namespace Contribution.Erdos686SquareNEvenKFiniteness

open Finset

/-! ## 1. Symmetric Midpoint Polynomial & Generalized Reduction -/

/-- Symmetric midpoint polynomial `P_{2r}(x) = ∏_{j=1}^r (x^2 - (2j - 1)^2)`. -/
def P_even (r : ℕ) (x : ℤ) : ℤ :=
  ∏ j ∈ Finset.Icc 1 r, (x ^ 2 - (2 * (j : ℤ) - 1) ^ 2)

private lemma left_half_prod (r m : ℕ) :
    (2 : ℤ) ^ r * ∏ i ∈ Finset.Icc 1 r, ((m : ℤ) + i) =
      ∏ j ∈ Finset.Icc 1 r, ((2 * (m : ℤ) + 2 * (r : ℤ) + 1) - (2 * (j : ℤ) - 1)) := by
  have hpow : (2 : ℤ) ^ r = ∏ _i ∈ Finset.Icc 1 r, (2 : ℤ) := by
    simp [Finset.prod_const, Nat.card_Icc]
  rw [hpow, ← Finset.prod_mul_distrib]
  refine Finset.prod_bij (fun i _ => r + 1 - i) ?hi ?hinj ?hsurj ?heq
  · intro i hi
    rw [Finset.mem_Icc] at hi ⊢
    omega
  · intro i₁ hi₁ i₂ hi₂ h
    rw [Finset.mem_Icc] at hi₁ hi₂
    omega
  · intro j hj
    rw [Finset.mem_Icc] at hj
    refine ⟨r + 1 - j, ?_, ?_⟩
    · rw [Finset.mem_Icc]; omega
    · omega
  · intro i hi
    rw [Finset.mem_Icc] at hi
    have hle : i ≤ r + 1 := by omega
    rw [Nat.cast_sub hle]
    push_cast
    ring

private lemma right_half_prod (r m : ℕ) :
    (2 : ℤ) ^ r * ∏ i ∈ Finset.Icc (r + 1) (2 * r), ((m : ℤ) + i) =
      ∏ j ∈ Finset.Icc 1 r, ((2 * (m : ℤ) + 2 * (r : ℤ) + 1) + (2 * (j : ℤ) - 1)) := by
  have hcard : (Finset.Icc (r + 1) (2 * r)).card = r := by
    simp only [Nat.card_Icc]
    omega
  have hpow : (2 : ℤ) ^ r = ∏ _i ∈ Finset.Icc (r + 1) (2 * r), (2 : ℤ) := by
    rw [Finset.prod_const, hcard]
  rw [hpow, ← Finset.prod_mul_distrib]
  refine Finset.prod_bij (fun i _ => i - r) ?hi ?hinj ?hsurj ?heq
  · intro i hi
    rw [Finset.mem_Icc] at hi ⊢
    omega
  · intro i₁ hi₁ i₂ hi₂ h
    rw [Finset.mem_Icc] at hi₁ hi₂
    omega
  · intro j hj
    rw [Finset.mem_Icc] at hj
    refine ⟨j + r, ?_, ?_⟩
    · rw [Finset.mem_Icc]; omega
    · omega
  · intro i hi
    rw [Finset.mem_Icc] at hi
    have hle : r ≤ i := by omega
    rw [Nat.cast_sub hle]
    ring

/-- General midpoint identity:
`2^(2r) * ∏_{i=1}^{2r} (m + i) = P_even r (2 * m + 2 * r + 1)`. -/
theorem midpoint_prod_general (r m : ℕ) :
    (2 : ℤ) ^ (2 * r) * ∏ i ∈ Finset.Icc 1 (2 * r), ((m : ℤ) + i) =
      P_even r (2 * (m : ℤ) + 2 * (r : ℤ) + 1) := by
  have hsplit : Finset.Icc 1 (2 * r) = Finset.Icc 1 r ∪ Finset.Icc (r + 1) (2 * r) := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_union]
    omega
  have hdisj : Disjoint (Finset.Icc 1 r) (Finset.Icc (r + 1) (2 * r)) := by
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    rw [Finset.mem_Icc] at hx₁ hx₂
    omega
  rw [hsplit, Finset.prod_union hdisj]
  have hpow : (2 : ℤ) ^ (2 * r) = (2 : ℤ) ^ r * (2 : ℤ) ^ r := by
    rw [← pow_add, two_mul]
  rw [hpow, mul_mul_mul_comm, left_half_prod, right_half_prod, ← Finset.prod_mul_distrib]
  unfold P_even
  refine Finset.prod_congr rfl ?_
  intro j _
  ring

/-- Equivalence between the consecutive product equation for `N = c^2` and
`P_even r u = c^2 * P_even r v`. -/
theorem even_k_iff_P_even (c r m n : ℕ) :
    (∏ i ∈ Finset.Icc 1 (2 * r), (m + i) =
        c ^ 2 * ∏ i ∈ Finset.Icc 1 (2 * r), (n + i)) ↔
      P_even r (2 * (m : ℤ) + 2 * (r : ℤ) + 1) =
        (c : ℤ) ^ 2 * P_even r (2 * (n : ℤ) + 2 * (r : ℤ) + 1) := by
  constructor
  · intro h
    have hz :
        (∏ i ∈ Finset.Icc 1 (2 * r), ((m : ℤ) + i)) =
          (c : ℤ) ^ 2 * ∏ i ∈ Finset.Icc 1 (2 * r), ((n : ℤ) + i) := by
      exact_mod_cast h
    have hm := midpoint_prod_general r m
    have hn := midpoint_prod_general r n
    calc
      P_even r (2 * (m : ℤ) + 2 * (r : ℤ) + 1)
          = (2 : ℤ) ^ (2 * r) * ∏ i ∈ Finset.Icc 1 (2 * r), ((m : ℤ) + i) := hm.symm
      _ = (c : ℤ) ^ 2 * ((2 : ℤ) ^ (2 * r) * ∏ i ∈ Finset.Icc 1 (2 * r), ((n : ℤ) + i)) := by
          rw [hz]; ring
      _ = (c : ℤ) ^ 2 * P_even r (2 * (n : ℤ) + 2 * (r : ℤ) + 1) := by rw [hn]
  · intro h
    have hm := midpoint_prod_general r m
    have hn := midpoint_prod_general r n
    have hmul :
        (2 : ℤ) ^ (2 * r) * ∏ i ∈ Finset.Icc 1 (2 * r), ((m : ℤ) + i) =
          (2 : ℤ) ^ (2 * r) * ((c : ℤ) ^ 2 * ∏ i ∈ Finset.Icc 1 (2 * r), ((n : ℤ) + i)) := by
      calc
        (2 : ℤ) ^ (2 * r) * ∏ i ∈ Finset.Icc 1 (2 * r), ((m : ℤ) + i)
            = P_even r (2 * (m : ℤ) + 2 * (r : ℤ) + 1) := hm
        _ = (c : ℤ) ^ 2 * P_even r (2 * (n : ℤ) + 2 * (r : ℤ) + 1) := h
        _ = (2 : ℤ) ^ (2 * r) * ((c : ℤ) ^ 2 * ∏ i ∈ Finset.Icc 1 (2 * r), ((n : ℤ) + i)) := by
            rw [← hn]; ring
    have hpow_ne : (2 : ℤ) ^ (2 * r) ≠ 0 := pow_ne_zero _ (by norm_num)
    have hz :
        (∏ i ∈ Finset.Icc 1 (2 * r), ((m : ℤ) + i)) =
          (c : ℤ) ^ 2 * ∏ i ∈ Finset.Icc 1 (2 * r), ((n : ℤ) + i) :=
      mul_left_cancel₀ hpow_ne hmul
    exact_mod_cast hz

private lemma P_even_pos {r : ℕ} {x : ℤ} (hx : 2 * (r : ℤ) ≤ x) : 0 < P_even r x := by
  unfold P_even
  refine Finset.prod_pos ?_
  intro j hj
  rw [Finset.mem_Icc] at hj
  have hj_le : 2 * (j : ℤ) - 1 < x := by
    have : (j : ℤ) ≤ r := Int.ofNat_le.mpr hj.2
    linarith
  have hj_pos : 0 ≤ 2 * (j : ℤ) - 1 := by
    have : (1 : ℤ) ≤ j := Int.ofNat_le.mpr hj.1
    linarith
  nlinarith

private lemma finset_prod_lt_prod_int {ι : Type*} [DecidableEq ι] {s : Finset ι}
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

/-- **Generalized Linear Upper Bound (`u < c * v`)**:
For all `c ≥ 2`, `r ≥ 1`, `v ≥ 2 * r`, and `P_even r u = c^2 * P_even r v`, we have `u < c * v`. -/
theorem even_k_u_lt_c_v {c r : ℕ} (hc : 2 ≤ c) (hr : 1 ≤ r) {u v : ℤ}
    (hv : 2 * (r : ℤ) ≤ v) (heq : P_even r u = (c : ℤ) ^ 2 * P_even r v) : u < (c : ℤ) * v := by
  by_contra hge
  have hcv : (c : ℤ) * v ≤ u := by omega
  have hc2 : (2 : ℤ) ≤ (c : ℤ) := by exact_mod_cast hc
  have hcsq4 : (4 : ℤ) ≤ (c : ℤ) ^ 2 := by nlinarith
  have hv_pos : 0 < v := by
    have hr1 : (1 : ℤ) ≤ (r : ℤ) := by exact_mod_cast hr
    linarith
  have hcv_pos : 0 < (c : ℤ) * v := by nlinarith
  have hne : (Finset.Icc 1 r).Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hr⟩⟩
  have hprod_lt :
      ∏ j ∈ Finset.Icc 1 r, ((c : ℤ) ^ 2 * (v ^ 2 - (2 * (j : ℤ) - 1) ^ 2)) <
        ∏ j ∈ Finset.Icc 1 r, (u ^ 2 - (2 * (j : ℤ) - 1) ^ 2) := by
    refine finset_prod_lt_prod_int hne ?_ ?_
    · intro j hj
      rw [Finset.mem_Icc] at hj
      have hj_le : 2 * (j : ℤ) - 1 < v := by
        have : (j : ℤ) ≤ r := Int.ofNat_le.mpr hj.2
        linarith
      have hj_pos : 0 ≤ 2 * (j : ℤ) - 1 := by
        have : (1 : ℤ) ≤ j := Int.ofNat_le.mpr hj.1
        linarith
      have hfac : 0 < v ^ 2 - (2 * (j : ℤ) - 1) ^ 2 := by nlinarith
      nlinarith
    · intro j hj
      rw [Finset.mem_Icc] at hj
      have hj1 : (1 : ℤ) ≤ 2 * (j : ℤ) - 1 := by
        have : (1 : ℤ) ≤ j := Int.ofNat_le.mpr hj.1
        linarith
      have hsq1 : (1 : ℤ) ≤ (2 * (j : ℤ) - 1) ^ 2 := by nlinarith
      have huv : (c : ℤ) ^ 2 * v ^ 2 ≤ u ^ 2 := by
        have : ((c : ℤ) * v) ^ 2 ≤ u ^ 2 := by nlinarith
        linarith
      nlinarith
  rw [Finset.prod_mul_distrib, Finset.prod_const, Nat.card_Icc] at hprod_lt
  have hcard : r + 1 - 1 = r := by omega
  rw [hcard] at hprod_lt
  have hcsq_le : (c : ℤ) ^ 2 ≤ ((c : ℤ) ^ 2) ^ r := by
    calc (c : ℤ) ^ 2 = ((c : ℤ) ^ 2) ^ 1 := (pow_one _).symm
      _ ≤ ((c : ℤ) ^ 2) ^ r := pow_le_pow_right₀ (by linarith) hr
  have hPv_pos : 0 < P_even r v := P_even_pos hv
  have hmul_le : (c : ℤ) ^ 2 * P_even r v ≤ ((c : ℤ) ^ 2) ^ r * P_even r v :=
    mul_le_mul_of_nonneg_right hcsq_le (le_of_lt hPv_pos)
  change ((c : ℤ) ^ 2) ^ r * P_even r v < P_even r u at hprod_lt
  linarith

/-! ## 2. Rational & Scaled Integer Polynomial Square-Root Decomposition -/

/-- Remainder degree upper bound `2 * ((r - 1) / 2) < r` for `r ≥ 1`. -/
def degR (r : ℕ) : ℕ := 2 * ((r - 1) / 2)

private lemma degR_lt {r : ℕ} (hr : 1 ≤ r) : degR r < r := by
  dsimp [degR]; omega

private lemma degR_add_eq {r : ℕ} (hr : 1 ≤ r) : degR r + 2 * (r / 2 + 1) = 2 * r := by
  dsimp [degR]; omega

/-- Symmetric even polynomial `P_{2r}(X) ∈ ℚ[X]`. -/
noncomputable def P_even_poly (r : ℕ) : Polynomial ℚ :=
  ∏ j ∈ Finset.Icc 1 r, (Polynomial.X ^ 2 - Polynomial.C (((2 * j - 1 : ℕ) : ℚ) ^ 2))

/-- Symmetric even polynomial `P_{2r}(X) ∈ ℤ[X]`. -/
noncomputable def P_even_int_poly (r : ℕ) : Polynomial ℤ :=
  ∏ j ∈ Finset.Icc 1 r, (Polynomial.X ^ 2 - Polynomial.C ((2 * (j : ℤ) - 1) ^ 2))

private lemma xsq_sub_c_monic (a : ℚ) :
    (Polynomial.X ^ 2 - Polynomial.C a : Polynomial ℚ).Monic := by
  refine (Polynomial.monic_X_pow 2).sub_of_left ?_
  by_cases ha : a = 0
  · simp [ha]; decide
  · simp [Polynomial.degree_C ha]

private lemma xsq_sub_c_natDegree (a : ℚ) :
    (Polynomial.X ^ 2 - Polynomial.C a : Polynomial ℚ).natDegree = 2 := by
  have hd : (Polynomial.C a : Polynomial ℚ).natDegree < (Polynomial.X ^ 2 : Polynomial ℚ).natDegree := by
    simp
  rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt hd, Polynomial.natDegree_X_pow]

private lemma xsq_sub_c_odd_coeff (a : ℚ) {k : ℕ} (hk : Odd k) :
    (Polynomial.X ^ 2 - Polynomial.C a : Polynomial ℚ).coeff k = 0 := by
  simp only [Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_C]
  have hk2 : k ≠ 2 := by rintro rfl; exact (by decide : ¬ Odd 2) hk
  have hk0 : k ≠ 0 := by rintro rfl; exact (by decide : ¬ Odd 0) hk
  simp [hk2, hk0]

private lemma P_even_poly_monic (r : ℕ) : (P_even_poly r).Monic := by
  dsimp [P_even_poly]
  exact Polynomial.monic_prod_of_monic _ _ fun _ _ => xsq_sub_c_monic _

private lemma P_even_poly_natDegree (r : ℕ) : (P_even_poly r).natDegree = 2 * r := by
  induction r with
  | zero => simp [P_even_poly]
  | succ r ih =>
    have hsplit : Finset.Icc 1 (r + 1) = insert (r + 1) (Finset.Icc 1 r) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : r + 1 ∉ Finset.Icc 1 r := by simp
    have hstep : P_even_poly (r + 1) =
        (Polynomial.X ^ 2 - Polynomial.C (((2 * (r + 1) - 1 : ℕ) : ℚ) ^ 2)) * P_even_poly r := by
      dsimp [P_even_poly]
      rw [hsplit, Finset.prod_insert hnot]
    rw [hstep, Polynomial.natDegree_mul (xsq_sub_c_monic _).ne_zero (P_even_poly_monic r).ne_zero,
      xsq_sub_c_natDegree, ih]
    ring

private lemma P_even_poly_odd_coeff (r : ℕ) : ∀ {k : ℕ}, Odd k → (P_even_poly r).coeff k = 0 := by
  induction r with
  | zero =>
    intro k hk
    simp only [P_even_poly, Finset.Icc_eq_empty_of_lt (by decide : 0 < 1), Finset.prod_empty,
      Polynomial.coeff_one]
    have hk0 : k ≠ 0 := by rintro rfl; exact (by decide : ¬ Odd 0) hk
    simp [hk0]
  | succ r ih =>
    have hsplit : Finset.Icc 1 (r + 1) = insert (r + 1) (Finset.Icc 1 r) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : r + 1 ∉ Finset.Icc 1 r := by simp
    have hstep : P_even_poly (r + 1) =
        (Polynomial.X ^ 2 - Polynomial.C (((2 * (r + 1) - 1 : ℕ) : ℚ) ^ 2)) * P_even_poly r := by
      dsimp [P_even_poly]
      rw [hsplit, Finset.prod_insert hnot]
    intro k hk
    rw [hstep, Polynomial.coeff_mul]
    refine Finset.sum_eq_zero fun ab hab => ?_
    rw [Finset.mem_antidiagonal] at hab
    have hpar : Odd ab.1 ∨ Odd ab.2 := by
      rcases Nat.even_or_odd ab.1 with hev1 | h1
      · rcases Nat.even_or_odd ab.2 with hev2 | h2
        · exact absurd hk (Nat.not_odd_iff_even.mpr (hab ▸ hev1.add hev2))
        · exact Or.inr h2
      · exact Or.inl h1
    rcases hpar with h1 | h2
    · rw [xsq_sub_c_odd_coeff _ h1, zero_mul]
    · rw [ih h2, mul_zero]

/-- Inductive coefficients `qCoeff r t` of the rational square-root truncation polynomial `Q_r`. -/
noncomputable def qCoeff (r : ℕ) : ℕ → ℚ
  | 0 => 1
  | t + 1 => ((P_even_poly r).coeff (2 * r - 2 * (t + 1)) -
      ∑ j : Finset.Icc 1 t, qCoeff r j.1 * qCoeff r (t + 1 - j.1)) / 2
termination_by t => t
decreasing_by
  all_goals
    have hj := j.2
    rw [Finset.mem_Icc] at hj
    omega

private lemma qCoeff_zero (r : ℕ) : qCoeff r 0 = 1 := by simp [qCoeff]

private lemma qCoeff_succ (r t : ℕ) :
    qCoeff r (t + 1) = ((P_even_poly r).coeff (2 * r - 2 * (t + 1)) -
      ∑ j ∈ Finset.Icc 1 t, qCoeff r j * qCoeff r (t + 1 - j)) / 2 := by
  rw [qCoeff]
  congr 2
  exact (Finset.sum_coe_sort (Finset.Icc 1 t) (fun j => qCoeff r j * qCoeff r (t + 1 - j)))

/-- Explicit monic rational square-root truncation polynomial `Q_r ∈ ℚ[X]` of degree `r`. -/
noncomputable def Q_even_poly (r : ℕ) : Polynomial ℚ :=
  ∑ t ∈ Finset.range (r / 2 + 1), Polynomial.C (qCoeff r t) * Polynomial.X ^ (r - 2 * t)

private lemma Q_even_poly_coeff_of_ge {r k : ℕ} (hk : r ≤ k) :
    (Q_even_poly r).coeff k = if k = r then 1 else 0 := by
  dsimp [Q_even_poly]
  rw [Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow]
  rcases eq_or_lt_of_le hk with rfl | hgt
  · have hmem : 0 ∈ Finset.range (r / 2 + 1) := Finset.mem_range.mpr (by omega)
    rw [Finset.sum_eq_single 0]
    · simp [qCoeff_zero]
    · intro b hb hb0
      rw [Finset.mem_range] at hb
      have hne : r ≠ r - 2 * b := by omega
      simp [hne]
    · intro hnot; exact absurd hmem hnot
  · simp only [hgt.ne', ite_false]
    refine Finset.sum_eq_zero fun b _ => ?_
    have hne : k ≠ r - 2 * b := by omega
    simp [hne]

private lemma Q_even_poly_natDegree (r : ℕ) : (Q_even_poly r).natDegree = r := by
  refine le_antisymm ?_ ?_
  · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro k hk
    rw [Q_even_poly_coeff_of_ge hk.le]
    simp [hk.ne']
  · exact Polynomial.le_natDegree_of_ne_zero
      (by rw [Q_even_poly_coeff_of_ge le_rfl]; simp)

private lemma Q_even_poly_sq_coeff (r : ℕ) {t : ℕ} (ht : t ≤ r / 2) :
    ((Q_even_poly r) ^ 2).coeff (2 * r - 2 * t) =
      ∑ j ∈ Finset.range (t + 1), qCoeff r j * qCoeff r (t - j) := by
  rw [sq, Polynomial.coeff_mul]
  have hQ_coeff (k : ℕ) :
      (Q_even_poly r).coeff k =
        ∑ s ∈ Finset.range (r / 2 + 1), if k = r - 2 * s then qCoeff r s else 0 := by
    dsimp [Q_even_poly]
    rw [Polynomial.finsetSum_coeff]
    simp only [Polynomial.coeff_C_mul_X_pow]
  have hsum_anti :
      ∑ ab ∈ Finset.antidiagonal (2 * r - 2 * t),
        (Q_even_poly r).coeff ab.1 * (Q_even_poly r).coeff ab.2 =
      ∑ j ∈ Finset.range (t + 1),
        (Q_even_poly r).coeff (r - 2 * j) * (Q_even_poly r).coeff (r - 2 * (t - j)) := by
    refine Finset.sum_bij_ne_zero (fun ab _ _ => (r - ab.1) / 2) ?hi ?hinj ?hsurj ?heq
    · intro ab hab hne
      rw [Finset.mem_antidiagonal] at hab
      have hle1 : ab.1 ≤ r := by
        by_contra hgt
        have hzero : (Q_even_poly r).coeff ab.1 = 0 := by
          rw [Q_even_poly_coeff_of_ge (by omega)]
          have hne' : ab.1 ≠ r := by omega
          simp [hne']
        exact hne (by simp [hzero])
      have hle2 : ab.2 ≤ r := by
        by_contra hgt
        have hzero : (Q_even_poly r).coeff ab.2 = 0 := by
          rw [Q_even_poly_coeff_of_ge (by omega)]
          have hne' : ab.2 ≠ r := by omega
          simp [hne']
        exact hne (by simp [hzero])
      rw [Finset.mem_range]; omega
    · intro ab₁ hab₁ hne₁ ab₂ hab₂ hne₂ heq
      rw [Finset.mem_antidiagonal] at hab₁ hab₂
      have hpar1 : 2 ∣ r - ab₁.1 := by
        by_contra hodd
        rw [hQ_coeff ab₁.1] at hne₁
        have hz : ∑ s ∈ Finset.range (r / 2 + 1), (if ab₁.1 = r - 2 * s then qCoeff r s else 0) = 0 := by
          refine Finset.sum_eq_zero fun s hs => ?_
          have hne' : ab₁.1 ≠ r - 2 * s := by
            intro he; apply hodd
            have hs_le : 2 * s ≤ r := by rw [Finset.mem_range] at hs; omega
            omega
          simp [hne']
        exact hne₁ (by simp [hz])
      have hpar2 : 2 ∣ r - ab₂.1 := by
        by_contra hodd
        rw [hQ_coeff ab₂.1] at hne₂
        have hz : ∑ s ∈ Finset.range (r / 2 + 1), (if ab₂.1 = r - 2 * s then qCoeff r s else 0) = 0 := by
          refine Finset.sum_eq_zero fun s hs => ?_
          have hne' : ab₂.1 ≠ r - 2 * s := by
            intro he; apply hodd
            have hs_le : 2 * s ≤ r := by rw [Finset.mem_range] at hs; omega
            omega
          simp [hne']
        exact hne₂ (by simp [hz])
      have hle1 : ab₁.1 ≤ r := by
        by_contra hgt
        have hzero : (Q_even_poly r).coeff ab₁.1 = 0 := by
          rw [Q_even_poly_coeff_of_ge (by omega)]
          have hne' : ab₁.1 ≠ r := by omega
          simp [hne']
        exact hne₁ (by simp [hzero])
      have hle2 : ab₂.1 ≤ r := by
        by_contra hgt
        have hzero : (Q_even_poly r).coeff ab₂.1 = 0 := by
          rw [Q_even_poly_coeff_of_ge (by omega)]
          have hne' : ab₂.1 ≠ r := by omega
          simp [hne']
        exact hne₂ (by simp [hzero])
      ext <;> omega
    · intro j hj hne
      rw [Finset.mem_range] at hj
      refine ⟨(r - 2 * j, r - 2 * (t - j)), Finset.mem_antidiagonal.mpr (by omega), hne, ?_⟩
      omega
    · intro ab hab hne
      rw [Finset.mem_antidiagonal] at hab
      have hpar1 : 2 ∣ r - ab.1 := by
        by_contra hodd
        rw [hQ_coeff ab.1] at hne
        have hz : ∑ s ∈ Finset.range (r / 2 + 1), (if ab.1 = r - 2 * s then qCoeff r s else 0) = 0 := by
          refine Finset.sum_eq_zero fun s hs => ?_
          have hne' : ab.1 ≠ r - 2 * s := by
            intro he; apply hodd
            have hs_le : 2 * s ≤ r := by rw [Finset.mem_range] at hs; omega
            omega
          simp [hne']
        exact hne (by simp [hz])
      have hle1 : ab.1 ≤ r := by
        by_contra hgt
        have hzero : (Q_even_poly r).coeff ab.1 = 0 := by
          rw [Q_even_poly_coeff_of_ge (by omega)]
          have hne' : ab.1 ≠ r := by omega
          simp [hne']
        exact hne (by simp [hzero])
      have hle2 : ab.2 ≤ r := by
        by_contra hgt
        have hzero : (Q_even_poly r).coeff ab.2 = 0 := by
          rw [Q_even_poly_coeff_of_ge (by omega)]
          have hne' : ab.2 ≠ r := by omega
          simp [hne']
        exact hne (by simp [hzero])
      congr 1 <;> congr 1 <;> omega
  rw [hsum_anti]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Finset.mem_range] at hj
  have hc (s : ℕ) (hs : s ≤ r / 2) : (Q_even_poly r).coeff (r - 2 * s) = qCoeff r s := by
    rw [hQ_coeff, Finset.sum_eq_single s]
    · simp
    · intro b hb hne
      rw [Finset.mem_range] at hb
      have hne' : r - 2 * s ≠ r - 2 * b := by omega
      simp [hne']
    · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
  rw [hc j (by omega), hc (t - j) (by omega)]

private lemma Q_even_poly_coeff_odd_par {r k : ℕ} (hk : Odd (2 * r - k)) (_hkle : k ≤ 2 * r) :
    ((Q_even_poly r) ^ 2).coeff k = 0 := by
  rw [sq, Polynomial.coeff_mul]
  refine Finset.sum_eq_zero fun ab hab => ?_
  rw [Finset.mem_antidiagonal] at hab
  have hQ_odd_diff (x : ℕ) (hx : ¬ 2 ∣ r - x ∨ r < x) : (Q_even_poly r).coeff x = 0 := by
    rcases hx with hnd | hgt
    · dsimp [Q_even_poly]
      rw [Polynomial.finsetSum_coeff]
      refine Finset.sum_eq_zero fun s hs => ?_
      rw [Polynomial.coeff_C_mul_X_pow]
      rw [Finset.mem_range] at hs
      have hne' : x ≠ r - 2 * s := by intro he; apply hnd; omega
      simp [hne']
    · rw [Q_even_poly_coeff_of_ge hgt.le]
      simp [hgt.ne']
  have hdisj : (¬ 2 ∣ r - ab.1 ∨ r < ab.1) ∨ (¬ 2 ∣ r - ab.2 ∨ r < ab.2) := by
    by_contra hnone
    push Not at hnone
    rcases hnone with ⟨⟨h1, hl1⟩, ⟨h2, hl2⟩⟩
    obtain ⟨a1, ha1⟩ := h1
    obtain ⟨a2, ha2⟩ := h2
    have hk_even : Even k := ⟨r - a1 - a2, by omega⟩
    have h2rk_even : Even (2 * r - k) := by
      obtain ⟨m, hm⟩ := hk_even
      exact ⟨r - m, by omega⟩
    exact (Nat.not_odd_iff_even.mpr h2rk_even) hk
  rcases hdisj with h1 | h2
  · rw [hQ_odd_diff ab.1 h1, zero_mul]
  · rw [hQ_odd_diff ab.2 h2, mul_zero]

private lemma P_sub_Q_sq_coeff_zero_of_gt {r : ℕ} (hr : 1 ≤ r) :
    ∀ k : ℕ, degR r < k → (P_even_poly r - (Q_even_poly r) ^ 2).coeff k = 0 := by
  intro k hk
  rw [Polynomial.coeff_sub, sub_eq_zero]
  by_cases hgt : 2 * r < k
  · have hP0 : (P_even_poly r).coeff k = 0 :=
      Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [P_even_poly_natDegree]; exact hgt)
    have hQ0 : ((Q_even_poly r) ^ 2).coeff k = 0 := by
      refine Polynomial.coeff_eq_zero_of_natDegree_lt ?_
      calc ((Q_even_poly r) ^ 2).natDegree ≤ (Q_even_poly r).natDegree + (Q_even_poly r).natDegree := by
            rw [sq]; exact Polynomial.natDegree_mul_le
        _ = 2 * r := by rw [Q_even_poly_natDegree]; ring
        _ < k := hgt
    rw [hP0, hQ0]
  · have hkle : k ≤ 2 * r := by omega
    by_cases hodd : Odd k
    · have h2rk_odd : Odd (2 * r - k) := by
        obtain ⟨m, hm⟩ := hodd
        exact ⟨r - 1 - m, by omega⟩
      rw [P_even_poly_odd_coeff r hodd, Q_even_poly_coeff_odd_par h2rk_odd hkle]
    · have hev : Even k := Nat.not_odd_iff_even.mp hodd
      obtain ⟨u, hu⟩ := hev
      set t := r - u
      have ht_le : t ≤ r / 2 := by
        have hdeg := degR_add_eq hr
        omega
      have hk_eq : k = 2 * r - 2 * t := by omega
      rw [hk_eq, Q_even_poly_sq_coeff r ht_le]
      rcases t with _ | s
      · simp only [Nat.mul_zero, Nat.sub_zero, Nat.zero_add, Finset.sum_range_one]
        rw [qCoeff_zero, mul_one, ← P_even_poly_natDegree r]
        exact (P_even_poly_monic r).leadingCoeff
      · have hsum_split :
            ∑ j ∈ Finset.range (s + 2), qCoeff r j * qCoeff r (s + 1 - j) =
              qCoeff r 0 * qCoeff r (s + 1) +
              (∑ j ∈ Finset.Icc 1 s, qCoeff r j * qCoeff r (s + 1 - j)) +
              qCoeff r (s + 1) * qCoeff r 0 := by
          rw [Finset.sum_range_succ, Finset.sum_range_succ']
          simp only [Nat.sub_self, Nat.sub_zero]
          have hIcc : ∑ j ∈ Finset.range s, qCoeff r (j + 1) * qCoeff r (s + 1 - (j + 1)) =
              ∑ j ∈ Finset.Icc 1 s, qCoeff r j * qCoeff r (s + 1 - j) := by
            refine Finset.sum_nbij (· + 1)
              (fun j hj => by rw [Finset.mem_range] at hj; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
              (fun a _ b _ h => by dsimp only at h; omega)
              (fun y hy => by
                rw [Finset.mem_coe, Finset.mem_Icc] at hy
                exact ⟨y - 1, Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)), by dsimp only; omega⟩)
              (fun _ _ => rfl)
          rw [hIcc]
          ring
        rw [hsum_split, qCoeff_succ, qCoeff_zero]
        ring

/-- For every `r ≥ 1`, `P_even_poly r` is NOT a perfect square in `ℚ[X]` (since `X = 1` is a
simple root), hence the remainder `P_even_poly r - (Q_even_poly r) ^ 2` is nonzero. -/
private lemma P_sub_Q_sq_ne_zero {r : ℕ} (hr : 1 ≤ r) :
    P_even_poly r - (Q_even_poly r) ^ 2 ≠ 0 := by
  intro hzero
  have hsq : P_even_poly r = (Q_even_poly r) ^ 2 := sub_eq_zero.mp hzero
  set G : Polynomial ℚ :=
    (Polynomial.X + Polynomial.C 1) *
      ∏ j ∈ Finset.Icc 2 r, (Polynomial.X ^ 2 - Polynomial.C (((2 * j - 1 : ℕ) : ℚ) ^ 2))
  have hP_fac : P_even_poly r = (Polynomial.X - Polynomial.C 1) * G := by
    dsimp only [P_even_poly, G]
    have hsplit : Finset.Icc 1 r = insert 1 (Finset.Icc 2 r) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : (1 : ℕ) ∉ Finset.Icc 2 r := by simp
    rw [hsplit, Finset.prod_insert hnot]
    have h1 : (Polynomial.X ^ 2 - Polynomial.C (((2 * 1 - 1 : ℕ) : ℚ) ^ 2)) =
        (Polynomial.X - Polynomial.C 1) * (Polynomial.X + Polynomial.C 1) := by
      norm_num; ring
    rw [h1, mul_assoc]
  have hQ1 : (Q_even_poly r).eval 1 = 0 := by
    have h1 : ((Q_even_poly r).eval 1) ^ 2 = 0 := by
      calc ((Q_even_poly r).eval 1) ^ 2 = ((Q_even_poly r) ^ 2).eval 1 := by rw [Polynomial.eval_pow]
        _ = (P_even_poly r).eval 1 := by rw [← hsq]
        _ = ((Polynomial.X - Polynomial.C 1) * G).eval 1 := by rw [hP_fac]
        _ = 0 := by simp [Polynomial.eval_mul, Polynomial.eval_sub]
    nlinarith
  have hdvdQ : Polynomial.X - Polynomial.C 1 ∣ Q_even_poly r :=
    Polynomial.dvd_iff_isRoot.mpr hQ1
  obtain ⟨H, hH⟩ := hdvdQ
  have hcancel : (Polynomial.X - Polynomial.C 1) * G =
      (Polynomial.X - Polynomial.C 1) * ((Polynomial.X - Polynomial.C 1) * H ^ 2) := by
    calc (Polynomial.X - Polynomial.C 1) * G = P_even_poly r := hP_fac.symm
      _ = (Q_even_poly r) ^ 2 := hsq
      _ = ((Polynomial.X - Polynomial.C 1) * H) ^ 2 := by rw [hH]
      _ = (Polynomial.X - Polynomial.C 1) * ((Polynomial.X - Polynomial.C 1) * H ^ 2) := by ring
  have hX1_ne : (Polynomial.X - Polynomial.C 1 : Polynomial ℚ) ≠ 0 := by
    intro h0
    have := congrArg (fun p : Polynomial ℚ => p.eval 0) h0
    simp at this
  have hG_eq : G = (Polynomial.X - Polynomial.C 1) * H ^ 2 := mul_left_cancel₀ hX1_ne hcancel
  have hG1_zero : G.eval 1 = 0 := by
    rw [hG_eq, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
      sub_self, zero_mul]
  have hG1_ne : G.eval 1 ≠ 0 := by
    dsimp only [G]
    rw [Polynomial.eval_mul, Polynomial.eval_prod]
    refine mul_ne_zero (by rw [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]; norm_num) ?_
    refine Finset.prod_ne_zero_iff.mpr fun j hj => ?_
    rw [Finset.mem_Icc] at hj
    simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C, one_pow]
    have hge3 : (3 : ℚ) ≤ ((2 * j - 1 : ℕ) : ℚ) := by
      have : 3 ≤ 2 * j - 1 := by omega
      exact_mod_cast this
    nlinarith
  exact hG1_ne hG1_zero

/-- Explicit positive integer scaling factor clearing all denominators of `Q_even_poly r`. -/
noncomputable def S_nat (r : ℕ) : ℕ :=
  ∏ k ∈ Finset.range (r + 1), ((Q_even_poly r).coeff k).den

noncomputable def S (r : ℕ) : ℤ := (S_nat r : ℤ)

theorem S_pos (r : ℕ) : 0 < S r := by
  dsimp only [S, S_nat]
  exact_mod_cast Finset.prod_pos fun k _ => ((Q_even_poly r).coeff k).den_pos

private noncomputable def qIntCoeff (r k : ℕ) : ℤ :=
  ((Q_even_poly r).coeff k).num * ((S_nat r / ((Q_even_poly r).coeff k).den : ℕ) : ℤ)

private lemma qIntCoeff_cast {r k : ℕ} (hk : k ≤ r) :
    (qIntCoeff r k : ℚ) = (S r : ℚ) * (Q_even_poly r).coeff k := by
  set q : ℚ := (Q_even_poly r).coeff k
  have hmem : k ∈ Finset.range (r + 1) := Finset.mem_range.mpr (by omega)
  have hdvd : q.den ∣ S_nat r := Finset.dvd_prod_of_mem (fun i => ((Q_even_poly r).coeff i).den) hmem
  have hdiv_mul : (S_nat r / q.den) * q.den = S_nat r := Nat.div_mul_cancel hdvd
  have hdiv_q : ((S_nat r / q.den : ℕ) : ℚ) * (q.den : ℚ) = (S r : ℚ) := by
    dsimp only [S]
    rw [Int.cast_natCast, ← Nat.cast_mul, hdiv_mul]
  have hden_ne : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_pos.ne'
  have hnum_div : (q.num : ℚ) / (q.den : ℚ) = q := Rat.num_div_den q
  dsimp only [qIntCoeff]
  push_cast
  calc (q.num : ℚ) * ((S_nat r / q.den : ℕ) : ℚ)
      = ((q.num : ℚ) / (q.den : ℚ)) * (q.den : ℚ) * ((S_nat r / q.den : ℕ) : ℚ) := by
          rw [div_mul_cancel₀ _ hden_ne]
    _ = ((q.num : ℚ) / (q.den : ℚ)) * (((S_nat r / q.den : ℕ) : ℚ) * (q.den : ℚ)) := by ring
    _ = q * (S r : ℚ) := by rw [hnum_div, hdiv_q]
    _ = (S r : ℚ) * q := mul_comm _ _

/-- Scaled integer square-root polynomial `Q_even_int_poly r ∈ ℤ[X]` with leading term `(S r) * X^r`. -/
noncomputable def Q_even_int_poly (r : ℕ) : Polynomial ℤ :=
  ∑ k ∈ Finset.range (r + 1), Polynomial.C (qIntCoeff r k) * Polynomial.X ^ k

/-- Scaled integer remainder polynomial `R_even_int_poly r ∈ ℤ[X]` of degree `< r`. -/
noncomputable def R_even_int_poly (r : ℕ) : Polynomial ℤ :=
  Polynomial.C ((S r) ^ 2) * P_even_int_poly r - (Q_even_int_poly r) ^ 2

private lemma P_even_int_poly_eval (r : ℕ) (x : ℤ) :
    (P_even_int_poly r).eval x = P_even r x := by
  dsimp only [P_even_int_poly, P_even]
  rw [Polynomial.eval_prod]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C]

private lemma P_even_int_poly_map_rat (r : ℕ) :
    (P_even_int_poly r).map (Int.castRingHom ℚ) = P_even_poly r := by
  dsimp only [P_even_int_poly, P_even_poly]
  rw [Polynomial.map_prod]
  refine Finset.prod_congr rfl fun j hj => ?_
  rw [Finset.mem_Icc] at hj
  simp only [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C]
  congr 2
  have h1 : 1 ≤ 2 * j := by omega
  have hcast : (Int.castRingHom ℚ) ((2 * (j : ℤ) - 1) ^ 2) = (((2 * j - 1 : ℕ) : ℚ) ^ 2) := by
    simp only [eq_intCast, Int.cast_pow, Int.cast_sub, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast,
      Int.cast_one]
    rw [Nat.cast_sub h1]
    push_cast
    ring
  exact hcast

private lemma Q_even_int_poly_coeff (r k : ℕ) :
    (Q_even_int_poly r).coeff k = if k ≤ r then qIntCoeff r k else 0 := by
  dsimp only [Q_even_int_poly]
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

private lemma Q_even_int_poly_map_rat (r : ℕ) :
    (Q_even_int_poly r).map (Int.castRingHom ℚ) = Polynomial.C (S r : ℚ) * Q_even_poly r := by
  ext k
  rw [Polynomial.coeff_map, Polynomial.coeff_C_mul, Q_even_int_poly_coeff]
  by_cases hkr : k ≤ r
  · simp only [hkr, ite_true]
    exact qIntCoeff_cast hkr
  · simp only [hkr, ite_false, map_zero]
    have hgt : r < k := by omega
    rw [Q_even_poly_coeff_of_ge hgt.le]
    simp [hgt.ne']

private lemma R_even_int_poly_map_rat (r : ℕ) :
    (R_even_int_poly r).map (Int.castRingHom ℚ) =
      Polynomial.C ((S r : ℚ) ^ 2) * (P_even_poly r - (Q_even_poly r) ^ 2) := by
  dsimp only [R_even_int_poly]
  rw [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow,
    P_even_int_poly_map_rat, Q_even_int_poly_map_rat]
  simp only [eq_intCast, Int.cast_pow]
  rw [mul_pow, ← Polynomial.C_pow]
  ring

/-- **Scaled Integer Square-Root Decomposition for ALL `r ≥ 1`**:
`(S r)^2 * P_even r x = (Q_even_int_poly r).eval x ^ 2 + (R_even_int_poly r).eval x`. -/
theorem scaled_square_decomp (r : ℕ) (x : ℤ) :
    (S r) ^ 2 * P_even r x =
      (Q_even_int_poly r).eval x ^ 2 + (R_even_int_poly r).eval x := by
  dsimp only [R_even_int_poly]
  rw [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
    P_even_int_poly_eval]
  ring

theorem Q_even_int_poly_natDegree (r : ℕ) : (Q_even_int_poly r).natDegree = r := by
  have hcoeff_r : (Q_even_int_poly r).coeff r = S r := by
    have hrat : ((Q_even_int_poly r).coeff r : ℚ) = (S r : ℚ) := by
      have h := congrArg (fun p : Polynomial ℚ => p.coeff r) (Q_even_int_poly_map_rat r)
      rw [Polynomial.coeff_map, Polynomial.coeff_C_mul, Q_even_poly_coeff_of_ge le_rfl] at h
      simpa using h
    exact_mod_cast hrat
  refine le_antisymm ?_ ?_
  · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro k hk
    rw [Q_even_int_poly_coeff]
    have hnot : ¬ k ≤ r := by omega
    simp [hnot]
  · exact Polynomial.le_natDegree_of_ne_zero (by rw [hcoeff_r]; exact (S_pos r).ne')

theorem Q_even_int_poly_leadingCoeff (r : ℕ) : (Q_even_int_poly r).leadingCoeff = S r := by
  rw [Polynomial.leadingCoeff, Q_even_int_poly_natDegree]
  have hrat : ((Q_even_int_poly r).coeff r : ℚ) = (S r : ℚ) := by
    have h := congrArg (fun p : Polynomial ℚ => p.coeff r) (Q_even_int_poly_map_rat r)
    rw [Polynomial.coeff_map, Polynomial.coeff_C_mul, Q_even_poly_coeff_of_ge le_rfl] at h
    simpa using h
  exact_mod_cast hrat

theorem R_even_int_poly_natDegree_lt {r : ℕ} (hr : 1 ≤ r) : (R_even_int_poly r).natDegree < r := by
  have hle : (R_even_int_poly r).natDegree ≤ degR r := by
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro k hk
    have hrat : ((R_even_int_poly r).coeff k : ℚ) = 0 := by
      have h := congrArg (fun p : Polynomial ℚ => p.coeff k) (R_even_int_poly_map_rat r)
      rw [Polynomial.coeff_map, Polynomial.coeff_C_mul, P_sub_Q_sq_coeff_zero_of_gt hr k hk,
        mul_zero] at h
      exact h
    exact_mod_cast hrat
  exact lt_of_le_of_lt hle (degR_lt hr)

theorem R_even_int_poly_ne_zero {r : ℕ} (hr : 1 ≤ r) : R_even_int_poly r ≠ 0 := by
  intro h0
  have hmap := R_even_int_poly_map_rat r
  rw [h0, Polynomial.map_zero] at hmap
  have hS2_ne : (Polynomial.C ((S r : ℚ) ^ 2) : Polynomial ℚ) ≠ 0 := by
    rw [ne_eq, Polynomial.C_eq_zero]
    exact pow_ne_zero 2 (by exact_mod_cast (S_pos r).ne')
  rcases mul_eq_zero.mp hmap.symm with hc0 | hdiff0
  · exact hS2_ne hc0
  · exact P_sub_Q_sq_ne_zero hr hdiff0

/-! ## 3. Universal Sharp (`7/8`–`9/8`) Integer Polynomial Leading-Term Domination -/

/-- Sum of absolute values of all non-leading coefficients of `f ∈ ℤ[X]`. -/
noncomputable def polyLowerSum (f : Polynomial ℤ) : ℤ :=
  ∑ i ∈ Finset.range f.natDegree, |f.coeff i|

private lemma polyLowerSum_nonneg (f : Polynomial ℤ) : 0 ≤ polyLowerSum f :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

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

/-- For any nonzero `f ∈ ℤ[X]` and `x ≥ max 1 (8 * polyLowerSum f + 1)`:
`7 * |lc(f)| * x^d < 8 * |f(x)| < 9 * |lc(f)| * x^d`. -/
private lemma poly_domination_abs {f : Polynomial ℤ} (hf : f ≠ 0) {x : ℤ}
    (hx1 : 1 ≤ x) (hxM : 8 * polyLowerSum f + 1 ≤ x) :
    7 * |f.leadingCoeff| * x ^ f.natDegree < 8 * |f.eval x| ∧
    8 * |f.eval x| < 9 * |f.leadingCoeff| * x ^ f.natDegree := by
  have hlc_ne : f.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hf
  have hlc_ge1 : 1 ≤ |f.leadingCoeff| := by
    have : 0 < |f.leadingCoeff| := abs_pos.mpr hlc_ne
    omega
  have hsub := abs_eval_sub_leading_le f hx1
  by_cases hd0 : f.natDegree = 0
  · have hM0 : polyLowerSum f = 0 := by simp [polyLowerSum, hd0]
    rw [hd0, hM0, pow_zero, zero_mul, mul_one] at hsub
    have heq : f.eval x = f.leadingCoeff := sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm hsub (abs_nonneg _)))
    rw [hd0, pow_zero, mul_one, heq]
    constructor <;> omega
  · have hpow_eq : x ^ f.natDegree = x * x ^ (f.natDegree - 1) := by
      conv_lhs => rw [show f.natDegree = (f.natDegree - 1) + 1 by omega, pow_succ]
      ring
    have hpow_pos : 0 < x ^ (f.natDegree - 1) := pow_pos (by omega) _
    have h8M_lt : 8 * polyLowerSum f < |f.leadingCoeff| * x := by
      have h1 : x ≤ |f.leadingCoeff| * x := le_mul_of_one_le_left (by omega) hlc_ge1
      omega
    have herr_lt : 8 * |f.eval x - f.leadingCoeff * x ^ f.natDegree| <
        |f.leadingCoeff| * x ^ f.natDegree := by
      rw [hpow_eq]
      have h1 : 8 * |f.eval x - f.leadingCoeff * (x * x ^ (f.natDegree - 1))| ≤
          (8 * polyLowerSum f) * x ^ (f.natDegree - 1) := by
        rw [← hpow_eq]; linarith
      have h2 : (8 * polyLowerSum f) * x ^ (f.natDegree - 1) <
          (|f.leadingCoeff| * x) * x ^ (f.natDegree - 1) :=
        mul_lt_mul_of_pos_right h8M_lt hpow_pos
      linarith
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
    constructor <;> linarith

/-- Positive-leading-coefficient specialization:
`7 * lc(f) * x^d < 8 * f(x) < 9 * lc(f) * x^d` (and `0 < f(x)`). -/
private lemma poly_domination_pos {f : Polynomial ℤ} (hlc : 0 < f.leadingCoeff) {x : ℤ}
    (hx1 : 1 ≤ x) (hxM : 8 * polyLowerSum f + 1 ≤ x) :
    7 * f.leadingCoeff * x ^ f.natDegree < 8 * f.eval x ∧
    8 * f.eval x < 9 * f.leadingCoeff * x ^ f.natDegree := by
  have hsub := abs_eval_sub_leading_le f hx1
  by_cases hd0 : f.natDegree = 0
  · have hM0 : polyLowerSum f = 0 := by simp [polyLowerSum, hd0]
    rw [hd0, hM0, pow_zero, zero_mul, mul_one] at hsub
    have heq : f.eval x = f.leadingCoeff := sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm hsub (abs_nonneg _)))
    rw [hd0, pow_zero, mul_one, heq]
    constructor <;> omega
  · have hpow_eq : x ^ f.natDegree = x * x ^ (f.natDegree - 1) := by
      conv_lhs => rw [show f.natDegree = (f.natDegree - 1) + 1 by omega, pow_succ]
      ring
    have hpow_pos : 0 < x ^ (f.natDegree - 1) := pow_pos (by omega) _
    have h8M_lt : 8 * polyLowerSum f < f.leadingCoeff * x := by
      have h1 : x ≤ f.leadingCoeff * x := le_mul_of_one_le_left (by omega) (by omega)
      omega
    have herr_lt : 8 * |f.eval x - f.leadingCoeff * x ^ f.natDegree| <
        f.leadingCoeff * x ^ f.natDegree := by
      rw [hpow_eq]
      have h1 : 8 * |f.eval x - f.leadingCoeff * (x * x ^ (f.natDegree - 1))| ≤
          (8 * polyLowerSum f) * x ^ (f.natDegree - 1) := by
        rw [← hpow_eq]; linarith
      have h2 : (8 * polyLowerSum f) * x ^ (f.natDegree - 1) <
          (f.leadingCoeff * x) * x ^ (f.natDegree - 1) :=
        mul_lt_mul_of_pos_right h8M_lt hpow_pos
      linarith
    have habs_lo := neg_le_of_abs_le (le_refl |f.eval x - f.leadingCoeff * x ^ f.natDegree|)
    have habs_hi := le_of_abs_le (le_refl |f.eval x - f.leadingCoeff * x ^ f.natDegree|)
    constructor <;> linarith

/-! ## 4. Explicit Asymptotic Threshold `V0 c r` & Universal Finiteness Theorems -/

/-- Explicit bound constant `B_R(c, r)` for `|R(u) - c^2 * R(v)| ≤ B_R(c, r) * v^(r - 1)`
when `0 ≤ u ≤ c * v`. -/
noncomputable def remBoundConst (c r : ℕ) : ℤ :=
  ∑ i ∈ Finset.range r, |(R_even_int_poly r).coeff i| * ((c : ℤ) ^ i + (c : ℤ) ^ 2)

private lemma remBoundConst_nonneg (c r : ℕ) : 0 ≤ remBoundConst c r :=
  Finset.sum_nonneg fun i _ => mul_nonneg (abs_nonneg _) (by positivity)

private lemma abs_R_diff_le {c r : ℕ} (hr : 1 ≤ r) {u v : ℤ}
    (hv1 : 1 ≤ v) (hu0 : 0 ≤ u) (hucv : u ≤ (c : ℤ) * v) :
    |(R_even_int_poly r).eval u - (c : ℤ) ^ 2 * (R_even_int_poly r).eval v| ≤
      remBoundConst c r * v ^ (r - 1) := by
  have hdeg : (R_even_int_poly r).natDegree < r := R_even_int_poly_natDegree_lt hr
  have heval_sum (x : ℤ) :
      (R_even_int_poly r).eval x = ∑ i ∈ Finset.range r, (R_even_int_poly r).coeff i * x ^ i :=
    Polynomial.eval_eq_sum_range' hdeg x
  rw [heval_sum u, heval_sum v, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  dsimp only [remBoundConst]
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi => ?_
  rw [Finset.mem_range] at hi
  have h1 : |(R_even_int_poly r).coeff i * u ^ i - (c : ℤ) ^ 2 * ((R_even_int_poly r).coeff i * v ^ i)| ≤
      |(R_even_int_poly r).coeff i * u ^ i| + |(c : ℤ) ^ 2 * ((R_even_int_poly r).coeff i * v ^ i)| :=
    abs_sub _ _
  have hu_pow : u ^ i ≤ (c : ℤ) ^ i * v ^ i := by
    calc u ^ i ≤ ((c : ℤ) * v) ^ i := pow_le_pow_left₀ hu0 hucv i
      _ = (c : ℤ) ^ i * v ^ i := mul_pow (c : ℤ) v i
  have hv_pow : v ^ i ≤ v ^ (r - 1) := pow_le_pow_right₀ hv1 (by omega)
  have h1' : |(R_even_int_poly r).coeff i * u ^ i| ≤
      |(R_even_int_poly r).coeff i| * ((c : ℤ) ^ i * v ^ (r - 1)) := by
    rw [abs_mul, abs_pow, abs_of_nonneg hu0]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    calc u ^ i ≤ (c : ℤ) ^ i * v ^ i := hu_pow
      _ ≤ (c : ℤ) ^ i * v ^ (r - 1) := mul_le_mul_of_nonneg_left hv_pow (by positivity)
  have h2' : |(c : ℤ) ^ 2 * ((R_even_int_poly r).coeff i * v ^ i)| ≤
      |(R_even_int_poly r).coeff i| * ((c : ℤ) ^ 2 * v ^ (r - 1)) := by
    rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ (c : ℤ) ^ 2),
      abs_pow, abs_of_nonneg (by omega : 0 ≤ v)]
    have hmul := mul_le_mul_of_nonneg_left hv_pow
      (by positivity : 0 ≤ (c : ℤ) ^ 2 * |(R_even_int_poly r).coeff i|)
    linarith
  have hcomb : |(R_even_int_poly r).coeff i| * ((c : ℤ) ^ i * v ^ (r - 1)) +
      |(R_even_int_poly r).coeff i| * ((c : ℤ) ^ 2 * v ^ (r - 1)) =
      |(R_even_int_poly r).coeff i| * ((c : ℤ) ^ i + (c : ℤ) ^ 2) * v ^ (r - 1) := by ring
  linarith

/-- Explicit computable asymptotic threshold `V0 c r : ℤ` above which no solution
`P_even r u = c^2 * P_even r v` (`v < u`) exists. -/
noncomputable def V0 (c r : ℕ) : ℤ :=
  max ((c : ℤ) * (2 * (r : ℤ) + 1))
    (max (8 * polyLowerSum (Q_even_int_poly r) + 1)
      (max (8 * polyLowerSum (R_even_int_poly r) + 1) (remBoundConst c r + 1)))

/-- Explicit computable natural-number upper bound `N0 c r` on `n` for all `c ≥ 2` and `k = 2 * r`. -/
noncomputable def N0 (c r : ℕ) : ℕ := (V0 c r).toNat

/-- **Core Generalized Asymptotic Exclusion Theorem**:
For every `c ≥ 2` and `r ≥ 1`, there are no integers `u > v ≥ V0 c r` satisfying
`P_even r u = c^2 * P_even r v`. -/
theorem square_N_even_k_no_sol_ge_V0 {c r : ℕ} (hc : 2 ≤ c) (hr : 1 ≤ r) {u v : ℤ}
    (hv : V0 c r ≤ v) (hvu : v < u) (heq : P_even r u = (c : ℤ) ^ 2 * P_even r v) : False := by
  have hc2 : (2 : ℤ) ≤ (c : ℤ) := by exact_mod_cast hc
  have hr1 : (1 : ℤ) ≤ (r : ℤ) := by exact_mod_cast hr
  have hv_c2r : (c : ℤ) * (2 * (r : ℤ) + 1) ≤ v := le_trans (le_max_left _ _) hv
  have hv_2r : 2 * (r : ℤ) ≤ v := by nlinarith
  have hv_Q : 8 * polyLowerSum (Q_even_int_poly r) + 1 ≤ v :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hv)
  have hv_R : 8 * polyLowerSum (R_even_int_poly r) + 1 ≤ v :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hv))
  have hv_BR : remBoundConst c r + 1 ≤ v :=
    le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hv))
  have hv1 : 1 ≤ v := by linarith
  have hu1 : 1 ≤ u := by linarith
  have hu_lt_cv : u < (c : ℤ) * v := even_k_u_lt_c_v hc hr hv_2r heq
  -- Domination bounds for `Q_even_int_poly r` at `v` and `u`
  have hQ_lc : 0 < (Q_even_int_poly r).leadingCoeff := by
    rw [Q_even_int_poly_leadingCoeff]; exact S_pos r
  have hQv_dom := poly_domination_pos hQ_lc hv1 hv_Q
  have hQu_dom := poly_domination_pos hQ_lc hu1 (le_trans hv_Q (le_of_lt hvu))
  rw [Q_even_int_poly_natDegree, Q_even_int_poly_leadingCoeff] at hQv_dom hQu_dom
  have hS_ge1 : 1 ≤ S r := S_pos r
  have hQv_pos : 0 < (Q_even_int_poly r).eval v := by
    have hpow : 0 < v ^ r := pow_pos (by omega) r
    nlinarith [hQv_dom.1, hS_ge1]
  have hQu_pos : 0 < (Q_even_int_poly r).eval u := by
    have hpow : 0 < u ^ r := pow_pos (by omega) r
    nlinarith [hQu_dom.1, hS_ge1]
  -- Core algebraic identity from scaled square-completion
  have h_id : ((c : ℤ) * (Q_even_int_poly r).eval v - (Q_even_int_poly r).eval u) *
      ((c : ℤ) * (Q_even_int_poly r).eval v + (Q_even_int_poly r).eval u) =
      (R_even_int_poly r).eval u - (c : ℤ) ^ 2 * (R_even_int_poly r).eval v := by
    have hu_dec := scaled_square_decomp r u
    have hv_dec := scaled_square_decomp r v
    rw [heq] at hu_dec
    have hmul : (S r) ^ 2 * ((c : ℤ) ^ 2 * P_even r v) =
        (c : ℤ) ^ 2 * ((Q_even_int_poly r).eval v ^ 2 + (R_even_int_poly r).eval v) := by
      rw [← hv_dec]; ring
    linarith
  by_cases hd0 : (c : ℤ) * (Q_even_int_poly r).eval v - (Q_even_int_poly r).eval u = 0
  · -- Case 1: `Q u = c * Q v` and `R u = c^2 * R v`
    have hQu_eq : (Q_even_int_poly r).eval u = (c : ℤ) * (Q_even_int_poly r).eval v := by omega
    have hRu_eq : (R_even_int_poly r).eval u = (c : ℤ) ^ 2 * (R_even_int_poly r).eval v := by
      rw [hd0, zero_mul] at h_id; omega
    -- Upper bound `7 * u ^ r < 9 * c * v ^ r` from `Q u = c * Q v`
    have hur_lt : 7 * u ^ r < 9 * (c : ℤ) * v ^ r := by
      have hQv_mul : 8 * ((c : ℤ) * (Q_even_int_poly r).eval v) <
          (c : ℤ) * (9 * S r * v ^ r) := by
        have h1 := mul_lt_mul_of_pos_left hQv_dom.2 (by linarith : (0 : ℤ) < c)
        linarith
      have h1 : 7 * S r * u ^ r < (c : ℤ) * (9 * S r * v ^ r) := by
        rw [hQu_eq] at hQu_dom
        linarith [hQu_dom.1, hQv_mul]
      have h2 : S r * (7 * u ^ r) < S r * (9 * (c : ℤ) * v ^ r) := by linarith
      exact lt_of_mul_lt_mul_left h2 (le_of_lt (S_pos r))
    -- Lower bound `7 * c^2 * v ^ t < 9 * u ^ t` from `|R u| = c^2 * |R v|`
    have hR_ne : R_even_int_poly r ≠ 0 := R_even_int_poly_ne_zero hr
    set t := (R_even_int_poly r).natDegree
    set a := (R_even_int_poly r).leadingCoeff
    have ht_lt : t < r := R_even_int_poly_natDegree_lt hr
    have ha_pos : 0 < |a| := abs_pos.mpr (Polynomial.leadingCoeff_ne_zero.mpr hR_ne)
    have hRv_dom := poly_domination_abs hR_ne hv1 hv_R
    have hRu_dom := poly_domination_abs hR_ne hu1 (le_trans hv_R (le_of_lt hvu))
    have habs_Ru : |(R_even_int_poly r).eval u| = (c : ℤ) ^ 2 * |(R_even_int_poly r).eval v| := by
      rw [hRu_eq, abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ (c : ℤ) ^ 2)]
    have hvt_lt : 7 * (c : ℤ) ^ 2 * v ^ t < 9 * u ^ t := by
      have hRv_mul : (c : ℤ) ^ 2 * (7 * |a| * v ^ t) <
          (c : ℤ) ^ 2 * (8 * |(R_even_int_poly r).eval v|) :=
        mul_lt_mul_of_pos_left hRv_dom.1 (by positivity)
      have h1 : (c : ℤ) ^ 2 * (7 * |a| * v ^ t) < 9 * |a| * u ^ t := by
        rw [habs_Ru] at hRu_dom
        linarith [hRu_dom.2, hRv_mul]
      have h2 : |a| * (7 * (c : ℤ) ^ 2 * v ^ t) < |a| * (9 * u ^ t) := by linarith
      exact lt_of_mul_lt_mul_left h2 (le_of_lt ha_pos)
    -- Contradict `7 * c^2 * v ^ t < 9 * u ^ t` against `7 * u ^ r < 9 * c * v ^ r` using `t < r`
    rcases Nat.eq_zero_or_pos t with ht0 | ht_pos
    · rw [ht0, pow_zero, pow_zero] at hvt_lt
      nlinarith
    · have hpow_lo : (7 * (c : ℤ) ^ 2) ^ r * v ^ (t * r) < 9 ^ r * u ^ (t * r) := by
        have h1 : (7 * (c : ℤ) ^ 2 * v ^ t) ^ r < (9 * u ^ t) ^ r :=
          pow_lt_pow_left₀ hvt_lt (by positivity) (by omega)
        rw [mul_pow (7 * (c : ℤ) ^ 2) (v ^ t) r, mul_pow (9 : ℤ) (u ^ t) r,
          ← pow_mul, ← pow_mul] at h1
        exact h1
      have hpow_hi : 7 ^ t * u ^ (t * r) < (9 * (c : ℤ)) ^ t * v ^ (t * r) := by
        have h1 : (7 * u ^ r) ^ t < (9 * (c : ℤ) * v ^ r) ^ t :=
          pow_lt_pow_left₀ hur_lt (by positivity) (by omega)
        rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, mul_comm r t] at h1
        exact h1
      have hcmp1 : 7 ^ t * ((7 * (c : ℤ) ^ 2) ^ r * v ^ (t * r)) <
          7 ^ t * (9 ^ r * u ^ (t * r)) :=
        mul_lt_mul_of_pos_left hpow_lo (by positivity)
      have hcmp2 : 9 ^ r * (7 ^ t * u ^ (t * r)) <
          9 ^ r * ((9 * (c : ℤ)) ^ t * v ^ (t * r)) :=
        mul_lt_mul_of_pos_left hpow_hi (by positivity)
      have hcmp : (7 ^ t * (7 * (c : ℤ) ^ 2) ^ r) * v ^ (t * r) <
          (9 ^ r * (9 * (c : ℤ)) ^ t) * v ^ (t * r) := by linarith
      have hvtr_pos : 0 < v ^ (t * r) := pow_pos (by omega) _
      have hcoeff_lt : 7 ^ t * (7 * (c : ℤ) ^ 2) ^ r < 9 ^ r * (9 * (c : ℤ)) ^ t :=
        lt_of_mul_lt_mul_right hcmp (le_of_lt hvtr_pos)
      -- Show the reverse inequality `9^r * (9 * c)^t < 7^t * (7 * c^2)^r` for all `c ≥ 2, 1 ≤ t < r`
      have h9_lt : (9 : ℤ) ^ (t + r) < 7 ^ (t + r) * (c : ℤ) ^ r := by
        have hstep1 : (9 : ℤ) ^ (t + r) * 7 ^ (r - t) ≤ 9 ^ (t + r) * 9 ^ (r - t) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) (by norm_num) _) (by positivity)
        have hsum_exp : (t + r) + (r - t) = 2 * r := by omega
        have h9_2r : (9 : ℤ) ^ (t + r) * 9 ^ (r - t) = 81 ^ r := by
          rw [← pow_add, hsum_exp, pow_mul]; norm_num
        have h81_lt_98 : (81 : ℤ) ^ r < 98 ^ r :=
          pow_lt_pow_left₀ (by norm_num) (by norm_num) (by omega)
        have h98_le : (98 : ℤ) ^ r ≤ 7 ^ (2 * r) * (c : ℤ) ^ r := by
          have h98_eq : (98 : ℤ) ^ r = 7 ^ (2 * r) * 2 ^ r := by
            rw [pow_mul]; norm_num; rw [← mul_pow]; norm_num
          rw [h98_eq]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) hc2 r) (by positivity)
        have h7_split : (7 : ℤ) ^ (2 * r) * (c : ℤ) ^ r =
            (7 ^ (t + r) * (c : ℤ) ^ r) * 7 ^ (r - t) := by
          rw [← hsum_exp, pow_add]; ring
        have hmul_lt : (9 : ℤ) ^ (t + r) * 7 ^ (r - t) <
            (7 ^ (t + r) * (c : ℤ) ^ r) * 7 ^ (r - t) := by
          linarith [hstep1, h9_2r, h81_lt_98, h98_le, h7_split]
        exact lt_of_mul_lt_mul_right hmul_lt (by positivity)
      have hct_pos : (0 : ℤ) < (c : ℤ) ^ t := pow_pos (by linarith) t
      have hmul_ct : (9 : ℤ) ^ (t + r) * (c : ℤ) ^ t <
          (7 ^ (t + r) * (c : ℤ) ^ r) * (c : ℤ) ^ t :=
        mul_lt_mul_of_pos_right h9_lt hct_pos
      have hc_pow_le : (c : ℤ) ^ (r + t) ≤ (c : ℤ) ^ (2 * r) :=
        pow_le_pow_right₀ (by linarith) (by omega)
      have hrhs_eq : (9 : ℤ) ^ r * (9 * (c : ℤ)) ^ t = 9 ^ (t + r) * (c : ℤ) ^ t := by
        rw [mul_pow, ← mul_assoc, ← pow_add, add_comm r t]
      have hlhs_eq : (7 : ℤ) ^ t * (7 * (c : ℤ) ^ 2) ^ r = 7 ^ (t + r) * (c : ℤ) ^ (2 * r) := by
        rw [mul_pow, ← pow_mul, ← mul_assoc, ← pow_add]
      have hmid_eq : (7 : ℤ) ^ (t + r) * (c : ℤ) ^ r * (c : ℤ) ^ t =
          7 ^ (t + r) * (c : ℤ) ^ (r + t) := by
        rw [mul_assoc, ← pow_add]
      have hmid_le : (7 : ℤ) ^ (t + r) * (c : ℤ) ^ (r + t) ≤ 7 ^ (t + r) * (c : ℤ) ^ (2 * r) :=
        mul_le_mul_of_nonneg_left hc_pow_le (by positivity)
      linarith
  · -- Case 2: `|c * Q v - Q u| ≥ 1`, contradicted by `|R u - c^2 * R v| ≤ B_R(c, r) * v^(r - 1)`
    have hd_ge1 : 1 ≤ |(c : ℤ) * (Q_even_int_poly r).eval v - (Q_even_int_poly r).eval u| := by
      have : 0 < |(c : ℤ) * (Q_even_int_poly r).eval v - (Q_even_int_poly r).eval u| := abs_pos.mpr hd0
      omega
    have hsum_pos : 0 < (c : ℤ) * (Q_even_int_poly r).eval v + (Q_even_int_poly r).eval u := by
      nlinarith
    have habs_id : |(c : ℤ) * (Q_even_int_poly r).eval v - (Q_even_int_poly r).eval u| *
        ((c : ℤ) * (Q_even_int_poly r).eval v + (Q_even_int_poly r).eval u) =
        |(R_even_int_poly r).eval u - (c : ℤ) ^ 2 * (R_even_int_poly r).eval v| := by
      rw [← h_id, abs_mul, abs_of_pos hsum_pos]
    have hlhs_ge : 14 * v ^ r <
        8 * |(R_even_int_poly r).eval u - (c : ℤ) ^ 2 * (R_even_int_poly r).eval v| := by
      have h1 : (c : ℤ) * (Q_even_int_poly r).eval v ≤
          |(c : ℤ) * (Q_even_int_poly r).eval v - (Q_even_int_poly r).eval u| *
            ((c : ℤ) * (Q_even_int_poly r).eval v + (Q_even_int_poly r).eval u) := by
        calc (c : ℤ) * (Q_even_int_poly r).eval v
            ≤ (c : ℤ) * (Q_even_int_poly r).eval v + (Q_even_int_poly r).eval u := by linarith
          _ = 1 * ((c : ℤ) * (Q_even_int_poly r).eval v + (Q_even_int_poly r).eval u) := (one_mul _).symm
          _ ≤ |(c : ℤ) * (Q_even_int_poly r).eval v - (Q_even_int_poly r).eval u| *
                ((c : ℤ) * (Q_even_int_poly r).eval v + (Q_even_int_poly r).eval u) :=
              mul_le_mul_of_nonneg_right hd_ge1 (le_of_lt hsum_pos)
      have hvr_pos : 0 < v ^ r := pow_pos (by omega) r
      have h7c : 14 * v ^ r ≤ 7 * (c : ℤ) * S r * v ^ r := by
        have h1' : 14 ≤ 7 * (c : ℤ) * S r := by nlinarith [hc2, hS_ge1]
        exact mul_le_mul_of_nonneg_right h1' (le_of_lt hvr_pos)
      have hcQv : 7 * (c : ℤ) * S r * v ^ r < 8 * ((c : ℤ) * (Q_even_int_poly r).eval v) := by
        have h := mul_lt_mul_of_pos_left hQv_dom.1 (by linarith : (0 : ℤ) < c)
        linarith
      linarith [h1, habs_id, h7c, hcQv]
    have hrhs_le := abs_R_diff_le hr hv1 (by omega) (le_of_lt hu_lt_cv)
    have hpow_eq : v ^ r = v * v ^ (r - 1) := by
      conv_lhs => rw [show r = (r - 1) + 1 by omega, pow_succ]
      ring
    have hpow_pos : 0 < v ^ (r - 1) := pow_pos (by omega) _
    have hBR_lt : 8 * remBoundConst c r < 14 * v := by
      have hnn := remBoundConst_nonneg c r
      linarith
    have hmul_lt : 8 * (remBoundConst c r * v ^ (r - 1)) < 14 * v ^ r := by
      rw [hpow_eq]
      have h1 := mul_lt_mul_of_pos_right hBR_lt hpow_pos
      linarith
    linarith

/-- **Explicit Computable Upper Bound for All Square `N = c^2` (`c ≥ 2`) and All Even `k = 2 * r ≥ 2`**:
Every solution `(m, n)` with `n + 2 * r ≤ m` satisfies `n < N0 c r` and `m < (c + 1) * N0 c r + 2 * r`. -/
theorem square_N_even_k_explicit_upper_bound {c r : ℕ} (hc : 2 ≤ c) (hr : 1 ≤ r) :
    ∀ m n : ℕ, n + 2 * r ≤ m →
      (∏ i ∈ Finset.Icc 1 (2 * r), (m + i)) = c ^ 2 * (∏ i ∈ Finset.Icc 1 (2 * r), (n + i)) →
      n < N0 c r ∧ m < (c + 1) * N0 c r + 2 * r := by
  intro m n hmn heq
  have hP := (even_k_iff_P_even c r m n).mp heq
  set u : ℤ := 2 * (m : ℤ) + 2 * (r : ℤ) + 1
  set v : ℤ := 2 * (n : ℤ) + 2 * (r : ℤ) + 1
  have hc2 : (2 : ℤ) ≤ (c : ℤ) := by exact_mod_cast hc
  have hV0_ge : (c : ℤ) * (2 * (r : ℤ) + 1) ≤ V0 c r := le_max_left _ _
  have hV0_nonneg : 0 ≤ V0 c r := by nlinarith
  have hV0_eq : ((N0 c r : ℕ) : ℤ) = V0 c r := by
    dsimp only [N0]; omega
  have hn_lt : n < N0 c r := by
    by_contra hge
    have hnge : N0 c r ≤ n := by omega
    have hv_ge : V0 c r ≤ v := by
      dsimp only [v]
      have : (N0 c r : ℤ) ≤ n := by exact_mod_cast hnge
      linarith
    have hvu : v < u := by
      dsimp only [u, v]
      have : (n : ℤ) + 2 * (r : ℤ) ≤ m := by exact_mod_cast hmn
      have hr1 : (1 : ℤ) ≤ r := by exact_mod_cast hr
      linarith
    exact square_N_even_k_no_sol_ge_V0 hc hr hv_ge hvu hP
  have hu_lt_cv : u < (c : ℤ) * v := even_k_u_lt_c_v hc hr (by dsimp only [v]; omega) hP
  have hm_lt : m < (c + 1) * N0 c r + 2 * r := by
    have hn_le : (n : ℤ) + 1 ≤ (N0 c r : ℤ) := by exact_mod_cast hn_lt
    have hu_in : 2 * (m : ℤ) + 2 * (r : ℤ) + 1 <
        2 * (c : ℤ) * (n : ℤ) + (c : ℤ) * (2 * (r : ℤ) + 1) := by
      dsimp only [u, v] at hu_lt_cv
      linarith
    have hcn_le : 2 * (c : ℤ) * (n : ℤ) ≤ 2 * (c : ℤ) * ((N0 c r : ℤ) - 1) := by
      nlinarith
    have hm_int : (m : ℤ) < ((c : ℤ) + 1) * (N0 c r : ℤ) + 2 * (r : ℤ) := by
      linarith [hu_in, hcn_le, hV0_ge, hV0_eq]
    exact_mod_cast hm_int
  exact ⟨hn_lt, hm_lt⟩

/-- **Unconditional Finiteness Theorem for All Square `N = c^2` (`c ≥ 2`) and All Even `k = 2 * r ≥ 2`**:
For every `c ≥ 2` and `r ≥ 1`, the set of pairs `(m, n) ∈ ℕ × ℕ` with `n + 2 * r ≤ m` and
`∏_{i=1}^{2r} (m + i) = c^2 * ∏_{i=1}^{2r} (n + i)` is finite. -/
theorem square_N_even_k_solutions_finite {c r : ℕ} (hc : 2 ≤ c) (hr : 1 ≤ r) :
    Set.Finite {p : ℕ × ℕ | p.2 + 2 * r ≤ p.1 ∧
      (∏ i ∈ Finset.Icc 1 (2 * r), (p.1 + i)) = c ^ 2 * (∏ i ∈ Finset.Icc 1 (2 * r), (p.2 + i))} := by
  refine ((Finset.range ((c + 1) * N0 c r + 2 * r) ×ˢ Finset.range (N0 c r)).finite_toSet).subset ?_
  rintro ⟨m, n⟩ ⟨hmn, heq⟩
  obtain ⟨hn, hm⟩ := square_N_even_k_explicit_upper_bound hc hr m n hmn heq
  simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_range]
  exact ⟨hm, hn⟩

/-! ## 5. Universal `n = 0` Exclusion for `N = 25` Across All `k ≥ 2` (Even and Odd) -/

private lemma prod_Icc_mul_factorial (m k : ℕ) :
    (∏ i ∈ Finset.Icc 1 k, (m + i)) * Nat.factorial m = Nat.factorial (m + k) := by
  induction k with
  | zero =>
    simp
  | succ k ih =>
    have hsplit : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : k + 1 ∉ Finset.Icc 1 k := by simp
    rw [hsplit, Finset.prod_insert hnot, mul_assoc, ih]
    have hfac : Nat.factorial (m + (k + 1)) = (m + (k + 1)) * Nat.factorial (m + k) := by
      rw [← add_assoc]; exact Nat.factorial_succ (m + k)
    exact hfac.symm

private lemma prod_Icc_eq_choose_mul_factorial (m k : ℕ) :
    ∏ i ∈ Finset.Icc 1 k, (m + i) = Nat.choose (m + k) k * Nat.factorial k := by
  refine Nat.eq_of_mul_eq_mul_right (Nat.factorial_pos m) ?_
  rw [prod_Icc_mul_factorial]
  have h := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_left k m)
  rw [Nat.add_sub_cancel] at h
  exact h.symm

private lemma prod_Icc_id_eq_factorial (k : ℕ) :
    ∏ i ∈ Finset.Icc 1 k, i = Nat.factorial k := by
  simpa using prod_Icc_eq_choose_mul_factorial 0 k

private lemma central_binom_mono {k : ℕ} :
    Nat.choose (2 * k) k ≤ Nat.choose (2 * (k + 1)) (k + 1) := by
  have h1 : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
  rw [h1, Nat.choose_succ_succ]
  have h2 : Nat.choose (2 * k) k ≤ Nat.choose (2 * k + 1) k :=
    Nat.choose_le_choose k (by omega)
  omega

private lemma central_binom_ge_70 {k : ℕ} (hk : 4 ≤ k) : 70 ≤ Nat.choose (2 * k) k := by
  induction k, hk using Nat.le_induction with
  | base =>
    decide
  | succ k _ ih =>
    exact le_trans ih central_binom_mono

/-- **Universal `n = 0` Exclusion for `N = 25` Across All `k ≥ 2` (Both Even and Odd)**:
There are no `k ≥ 2` and `m ≥ k` such that `∏_{i=1}^k (m + i) = 25 * k!`. -/
theorem erdos686_n0_excluded_all_k {k m : ℕ} (hk : 2 ≤ k) (hmk : k ≤ m) :
    (∏ i ∈ Finset.Icc 1 k, (m + i)) ≠ 25 * (∏ i ∈ Finset.Icc 1 k, i) := by
  intro heq
  rw [prod_Icc_eq_choose_mul_factorial, prod_Icc_id_eq_factorial] at heq
  have hch : Nat.choose (m + k) k = 25 :=
    Nat.eq_of_mul_eq_mul_right (Nat.factorial_pos k) heq
  by_cases hk4 : 4 ≤ k
  · have hge1 : 70 ≤ Nat.choose (2 * k) k := central_binom_ge_70 hk4
    have hge2 : Nat.choose (2 * k) k ≤ Nat.choose (m + k) k :=
      Nat.choose_le_choose k (by omega)
    omega
  · have hk23 : k = 2 ∨ k = 3 := by omega
    rcases hk23 with rfl | rfl
    · have hprod : (m + 1) * (m + 2) = 50 := by
        have h2 : ∏ i ∈ Finset.Icc 1 2, (m + i) = (m + 1) * (m + 2) := by
          simp [Finset.prod_Icc_succ_top]
        have hf2 : Nat.factorial 2 = 2 := by decide
        have hEq2 : ∏ i ∈ Finset.Icc 1 2, (m + i) = 25 * Nat.factorial 2 := by
          rw [prod_Icc_eq_choose_mul_factorial, hch]
        linarith
      by_cases hm5 : m ≤ 5
      · nlinarith
      · nlinarith
    · have hprod : (m + 1) * (m + 2) * (m + 3) = 150 := by
        have h3 : ∏ i ∈ Finset.Icc 1 3, (m + i) = (m + 1) * (m + 2) * (m + 3) := by
          simp [Finset.prod_Icc_succ_top]
        have hf3 : Nat.factorial 3 = 6 := by decide
        have hEq3 : ∏ i ∈ Finset.Icc 1 3, (m + i) = 25 * Nat.factorial 3 := by
          rw [prod_Icc_eq_choose_mul_factorial, hch]
        linarith
      by_cases hm3 : m ≤ 3
      · have hle : (m + 1) * (m + 2) ≤ 20 := by nlinarith
        nlinarith
      · have hge : 30 ≤ (m + 1) * (m + 2) := by nlinarith
        nlinarith

end Contribution.Erdos686SquareNEvenKFiniteness
