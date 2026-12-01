/-
Portions Copyright (c) 2026 Brandon Yates. All rights reserved.
Released under the Apache License, Version 2.0. See license.txt.
This standalone adaptation proves exact reduced denominators for an explicit
little q-Legendre coefficient. See sources.md for the division of authorship.
-/
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace Contribution.Erdos1049Pade
open Finset

def qbin (P Q : ℤ) : ℕ → ℕ → ℤ
  | _, 0 => 1
  | 0, (_ + 1) => 0
  | (n + 1), (k + 1) => Q ^ (k + 1) * qbin P Q n (k + 1) + P ^ (n - k) * qbin P Q n k

@[simp] theorem qbin_zero_right (P Q : ℤ) (n : ℕ) : qbin P Q n 0 = 1 := by
  cases n <;> rfl

@[simp] theorem qbin_zero_succ (P Q : ℤ) (k : ℕ) : qbin P Q 0 (k + 1) = 0 := rfl

theorem qbin_succ_succ (P Q : ℤ) (n k : ℕ) :
    qbin P Q (n + 1) (k + 1) = Q ^ (k + 1) * qbin P Q n (k + 1) + P ^ (n - k) * qbin P Q n k :=
  rfl

private theorem qbin_eq_zero_aux (P Q : ℤ) : ∀ n k : ℕ, n < k → qbin P Q n k = 0 := by
  intro n
  induction n with
  | zero =>
      intro k hk
      obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      exact qbin_zero_succ P Q k'
  | succ n ih =>
      intro k hk
      obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      rw [qbin_succ_succ, ih (k' + 1) (by omega), ih k' (by omega)]
      ring

theorem qbin_eq_zero_of_lt (P Q : ℤ) {n k : ℕ} (h : n < k) : qbin P Q n k = 0 :=
  qbin_eq_zero_aux P Q n k h

@[simp] theorem qbin_self (P Q : ℤ) (n : ℕ) : qbin P Q n n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [qbin_succ_succ, qbin_eq_zero_of_lt P Q (Nat.lt_succ_self n), ih, Nat.sub_self]
      ring

theorem qbin_mul_prod_aux (P Q : ℤ) (m k : ℕ) :
    qbin P Q (m + k) k * ∏ j ∈ Finset.range k, (P ^ (j + 1) - Q ^ (j + 1))
      = ∏ j ∈ Finset.range k, (P ^ (m + j + 1) - Q ^ (m + j + 1)) := by
  induction m generalizing k with
  | zero => simp
  | succ m ihm =>
      induction k with
      | zero => simp
      | succ k ihk =>
          -- unfold the two products at their top factor
          rw [Finset.prod_range_succ (fun j => P ^ (j + 1) - Q ^ (j + 1)) k,
              Finset.prod_range_succ (fun j => P ^ (m + 1 + j + 1) - Q ^ (m + 1 + j + 1)) k]
          -- Apply the homogeneous q-Pascal recurrence
          rw [show m + 1 + (k + 1) = (m + k + 1) + 1 from by omega, qbin_succ_succ,
              show m + k + 1 - k = m + 1 from by omega,
              show qbin P Q (m + k + 1) (k + 1) = qbin P Q (m + (k + 1)) (k + 1) from by
                rw [show m + k + 1 = m + (k + 1) from by omega],
              show qbin P Q (m + k + 1) k = qbin P Q (m + 1 + k) k from by
                rw [show m + k + 1 = m + 1 + k from by omega]]
          -- the two induction hypotheses
          have hU := ihm (k + 1)
          rw [Finset.prod_range_succ (fun j => P ^ (j + 1) - Q ^ (j + 1)) k] at hU
          -- index shift:  ∏_{j<k+1} f(m+j) = f(m) * ∏_{j<k} f(m+1+j)
          have hshift :
              ∏ j ∈ Finset.range (k + 1), (P ^ (m + j + 1) - Q ^ (m + j + 1))
                = (P ^ (m + 1) - Q ^ (m + 1)) *
                    ∏ j ∈ Finset.range k, (P ^ (m + 1 + j + 1) - Q ^ (m + 1 + j + 1)) := by
            rw [Finset.prod_range_succ' (fun j => P ^ (m + j + 1) - Q ^ (m + j + 1)) k]
            simp only [show ∀ j : ℕ, m + (j + 1) + 1 = m + 1 + j + 1 from fun j => by omega,
              Nat.add_zero]
            ring
          rw [hshift] at hU
          linear_combination
            Q ^ (k + 1) * hU + P ^ (m + 1) * (P ^ (k + 1) - Q ^ (k + 1)) * ihk

theorem qbin_mul_prod (P Q : ℤ) {n k : ℕ} (h : k ≤ n) :
    qbin P Q n k * ∏ j ∈ Finset.range k, (P ^ (j + 1) - Q ^ (j + 1))
      = ∏ j ∈ Finset.range k, (P ^ (n - k + j + 1) - Q ^ (n - k + j + 1)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.add_sub_cancel_left, Nat.add_comm k m]
  exact qbin_mul_prod_aux P Q m k

noncomputable def gauss (t : ℝ) (n k : ℕ) : ℝ :=
  ∏ j ∈ Finset.range k, (t ^ (n - k + j + 1) - 1) / (t ^ (j + 1) - 1)

noncomputable def legCoef (t : ℝ) (n j : ℕ) : ℝ :=
  (-1) ^ j * t ^ (j.choose 2) * gauss t n j * gauss t (n + j) n

noncomputable def legG (t : ℝ) (n : ℕ) (w : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (n + 1), legCoef t n j * w ^ j

noncomputable def legVal (t : ℝ) (n : ℕ) : ℝ := legG t n 1

theorem legVal_eq (t : ℝ) (n : ℕ) :
    legVal t n = ∑ j ∈ Finset.range (n + 1), legCoef t n j := by
  simp [legVal, legG]

theorem two_mul_choose_two (j : ℕ) : 2 * j.choose 2 = j * (j - 1) := by
  rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self j).two_dvd]

theorem two_mul_choose_two_add (j : ℕ) : 2 * j.choose 2 + j = j * j := by
  have h := two_mul_choose_two j
  rcases j with _ | a
  · simp
  · have hred : (a + 1) * (a + 1 - 1) = (a + 1) * a := by rw [Nat.add_sub_cancel]
    have hsq : (a + 1) * (a + 1) = (a + 1) * a + (a + 1) := by ring
    omega

def degTerm (n j : ℕ) : ℕ := j.choose 2 + j * (n - j) + n * j

theorem degTerm_diag (n : ℕ) : degTerm n n = n.choose 2 + n * n := by
  simp [degTerm]

private theorem choose_two_add (j m : ℕ) :
    (j + m).choose 2 = j.choose 2 + j * m + m.choose 2 := by
  have hA := two_mul_choose_two_add j
  have hB := two_mul_choose_two_add m
  have hC := two_mul_choose_two_add (j + m)
  have hexp : (j + m) * (j + m) = j * j + 2 * (j * m) + m * m := by ring
  omega

theorem degTerm_add_gap {n j : ℕ} (h : j ≤ n) :
    degTerm n j + ((n - j) * n + (n - j).choose 2) = degTerm n n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h
  have hsub : j + m - j = m := by omega
  have hself : j + m - (j + m) = 0 := by omega
  simp only [degTerm, hsub, hself]
  rw [choose_two_add]
  ring

theorem one_lt_ratBase {P Q : ℤ} (hQ : 0 < Q) (hPQ : Q < P) : (1 : ℝ) < (P : ℝ) / (Q : ℝ) := by
  have hQ0 : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQ
  rw [lt_div_iff₀ hQ0, one_mul]
  exact_mod_cast hPQ

private theorem Qpow_lt_Ppow {P Q : ℤ} (hQ : 0 < Q) (hPQ : Q < P) {s : ℕ} (hs : 1 ≤ s) :
    ((Q : ℝ)) ^ s < ((P : ℝ)) ^ s := by
  have hQ0 : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQ
  have hQs : (0 : ℝ) < (Q : ℝ) ^ s := pow_pos hQ0 s
  have h := one_lt_pow₀ (one_lt_ratBase hQ hPQ) (by omega : s ≠ 0)
  rw [div_pow, lt_div_iff₀ hQs, one_mul] at h
  exact h

private theorem sub_pow_pos {P Q : ℤ} (hQ : 0 < Q) (hPQ : Q < P) {s : ℕ} (hs : 1 ≤ s) :
    (0 : ℝ) < (P : ℝ) ^ s - (Q : ℝ) ^ s :=
  sub_pos.mpr (Qpow_lt_Ppow hQ hPQ hs)

def Cexp (n : ℕ) : ℕ := degTerm n n

private theorem factor_rat {P Q : ℤ} (hQ : 0 < Q) (hPQ : Q < P) (m j : ℕ) :
    (Q : ℝ) ^ m * ((((P : ℝ) / (Q : ℝ)) ^ (m + j + 1) - 1) /
        ((((P : ℝ) / (Q : ℝ)) ^ (j + 1)) - 1))
      = ((P : ℝ) ^ (m + j + 1) - (Q : ℝ) ^ (m + j + 1)) /
          ((P : ℝ) ^ (j + 1) - (Q : ℝ) ^ (j + 1)) := by
  have hQ0 : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQ
  have hQne : ((Q : ℝ)) ≠ 0 := ne_of_gt hQ0
  have hdne : ((P : ℝ) ^ (j + 1) - (Q : ℝ) ^ (j + 1)) ≠ 0 :=
    ne_of_gt (sub_pow_pos hQ hPQ (by omega))
  have hQA : ((Q : ℝ)) ^ (m + j + 1) ≠ 0 := pow_ne_zero _ hQne
  have hQB : ((Q : ℝ)) ^ (j + 1) ≠ 0 := pow_ne_zero _ hQne
  have e1 : (((P : ℝ) / (Q : ℝ)) ^ (m + j + 1) - 1)
      = ((P : ℝ) ^ (m + j + 1) - (Q : ℝ) ^ (m + j + 1)) / ((Q : ℝ) ^ (m + j + 1)) := by
    rw [div_pow]
    field_simp
  have e2 : (((P : ℝ) / (Q : ℝ)) ^ (j + 1) - 1)
      = ((P : ℝ) ^ (j + 1) - (Q : ℝ) ^ (j + 1)) / ((Q : ℝ) ^ (j + 1)) := by
    rw [div_pow]
    field_simp
  have hsplit : ((Q : ℝ)) ^ (m + j + 1) = (Q : ℝ) ^ m * (Q : ℝ) ^ (j + 1) := by
    rw [← pow_add]
    ring_nf
  have hq : ((Q : ℝ)) ^ (m + j + 1) / (Q : ℝ) ^ (j + 1) = (Q : ℝ) ^ m := by
    rw [hsplit, mul_div_assoc, div_self hQB, mul_one]
  rw [e1, e2, div_div_div_comm, hq]
  field_simp

theorem gauss_rat {P Q : ℤ} (hQ : 0 < Q) (hPQ : Q < P) {n k : ℕ} (h : k ≤ n) :
    (Q : ℝ) ^ (k * (n - k)) * gauss ((P : ℝ) / (Q : ℝ)) n k = (qbin P Q n k : ℝ) := by
  have hdne : (∏ j ∈ Finset.range k, ((P : ℝ) ^ (j + 1) - (Q : ℝ) ^ (j + 1))) ≠ 0 :=
    ne_of_gt (Finset.prod_pos (fun j _ => sub_pow_pos hQ hPQ (by omega)))
  calc (Q : ℝ) ^ (k * (n - k)) * gauss ((P : ℝ) / (Q : ℝ)) n k
      = ∏ j ∈ Finset.range k, ((Q : ℝ) ^ (n - k) *
          ((((P : ℝ) / (Q : ℝ)) ^ (n - k + j + 1) - 1) /
            ((((P : ℝ) / (Q : ℝ)) ^ (j + 1)) - 1))) := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range, ← pow_mul,
          Nat.mul_comm (n - k) k]
        rfl
    _ = ∏ j ∈ Finset.range k, (((P : ℝ) ^ (n - k + j + 1) - (Q : ℝ) ^ (n - k + j + 1)) /
          ((P : ℝ) ^ (j + 1) - (Q : ℝ) ^ (j + 1))) :=
        Finset.prod_congr rfl (fun j _ => factor_rat hQ hPQ (n - k) j)
    _ = (∏ j ∈ Finset.range k, ((P : ℝ) ^ (n - k + j + 1) - (Q : ℝ) ^ (n - k + j + 1))) /
          (∏ j ∈ Finset.range k, ((P : ℝ) ^ (j + 1) - (Q : ℝ) ^ (j + 1))) := by
        rw [Finset.prod_div_distrib]
    _ = (qbin P Q n k : ℝ) := by
        rw [div_eq_iff hdne]
        have h2 := qbin_mul_prod P Q h
        have h3 : ((qbin P Q n k : ℝ)) *
            ∏ j ∈ Finset.range k, ((P : ℝ) ^ (j + 1) - (Q : ℝ) ^ (j + 1))
              = ∏ j ∈ Finset.range k,
                  ((P : ℝ) ^ (n - k + j + 1) - (Q : ℝ) ^ (n - k + j + 1)) := by
          exact_mod_cast congrArg (fun z : ℤ => (z : ℝ)) h2
        exact h3.symm

def legCoefZ (P Q : ℤ) (n j : ℕ) : ℤ :=
  (-1) ^ j * P ^ (j.choose 2) * qbin P Q n j * qbin P Q (n + j) n * Q ^ (Cexp n - degTerm n j)

theorem legCoef_rat {P Q : ℤ} (hQ : 0 < Q) (hPQ : Q < P) {n j : ℕ} (h : j ≤ n) :
    (Q : ℝ) ^ Cexp n * legCoef ((P : ℝ) / (Q : ℝ)) n j = (legCoefZ P Q n j : ℝ) := by
  have hQ0 : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQ
  have hQne : ((Q : ℝ)) ≠ 0 := ne_of_gt hQ0
  obtain ⟨e, hgap⟩ : ∃ e, degTerm n j + e = Cexp n := by
    refine ⟨(n - j) * n + (n - j).choose 2, ?_⟩
    unfold Cexp
    exact degTerm_add_gap h
  have hsub : Cexp n - degTerm n j = e := by omega
  have h1 : (Q : ℝ) ^ (j * (n - j)) * gauss ((P : ℝ) / (Q : ℝ)) n j = (qbin P Q n j : ℝ) :=
    gauss_rat hQ hPQ h
  have h2 : (Q : ℝ) ^ (n * j) * gauss ((P : ℝ) / (Q : ℝ)) (n + j) n
      = (qbin P Q (n + j) n : ℝ) := by
    have := gauss_rat hQ hPQ (Nat.le_add_right n j)
    rwa [show n + j - n = j from by omega] at this
  have hP : ((P : ℝ)) ^ (j.choose 2)
      = (Q : ℝ) ^ (j.choose 2) * (((P : ℝ) / (Q : ℝ)) ^ (j.choose 2)) := by
    rw [div_pow]
    field_simp
  unfold legCoef legCoefZ
  push_cast
  rw [hsub, hP, ← h1, ← h2, ← hgap]
  simp only [degTerm]
  ring

private theorem gaussian_mod_base_den (P Q : ℤ) (n j : ℕ) (hj : j ≤ n) :
    qbin P Q n j ≡ P^(j*(n-j)) [ZMOD Q] := by
  induction n generalizing j with
  | zero =>
    have : j = 0 := by omega
    subst j
    simp
  | succ n ih =>
    cases j with
    | zero => simp
    | succ j =>
      have h := ih j (by omega)
      rw [qbin_succ_succ]
      have hz : Q^(j+1) * qbin P Q n (j+1) ≡ 0 [ZMOD Q] :=
        ((dvd_pow_self Q (by omega : j+1 ≠ 0)).mul_right _).modEq_zero_int
      have hh := hz.add (h.mul_left (P^(n-j)))
      rw [zero_add, ← pow_add] at hh
      have he : n-j+j*(n-j) = (j+1)*(n+1-(j+1)) := by
        rw [Nat.add_sub_add_right, Nat.add_mul, Nat.one_mul, Nat.add_comm]
      simpa [he] using hh

theorem pade_leading_coefficient_unit (P Q : ℤ) (hPQ : IsCoprime P Q) (n : ℕ) :
    IsCoprime (∑ j ∈ Finset.range (n+1), legCoefZ P Q n j) Q := by
  have htail : Q ∣ ∑ j ∈ Finset.range n, legCoefZ P Q n j := by
    apply Finset.dvd_sum
    intro j hj
    have hjn := Finset.mem_range.mp hj
    have hgap := degTerm_add_gap hjn.le
    have hpos : 0 < (n-j)*n := Nat.mul_pos (by omega) (by omega)
    have hn : Cexp n-degTerm n j ≠ 0 := by
      unfold Cexp
      omega
    exact (dvd_pow_self Q hn).mul_left _
  have hlast : legCoefZ P Q n n ≡ (-1)^n * P^(Cexp n) [ZMOD Q] := by
    have h := (gaussian_mod_base_den P Q (n+n) n (by omega)).mul_left
      ((-1:ℤ)^n * P^(n.choose 2))
    simpa [legCoefZ, Cexp, degTerm, pow_add, mul_assoc] using h
  have hsum := htail.modEq_zero_int.add hlast
  rw [zero_add, ← Finset.sum_range_succ] at hsum
  have hc : IsCoprime ((-1:ℤ)^n * P^(Cexp n)) Q :=
    (show IsCoprime ((-1:ℤ)^n) Q from isCoprime_one_left.neg_left.pow_left).mul_left hPQ.pow_left
  obtain ⟨k,hk⟩ := hsum.dvd
  obtain ⟨i,j,hij⟩ := hc
  refine ⟨i,j+i*k,?_⟩
  linear_combination hij - i*hk

/-- For coprime P > Q > 0, the coefficient of the Lambert value in the unscaled
Van Assche Padé form has reduced denominator exactly Q^(n.choose 2 + n*n). -/
theorem pade_denominator_exact (P Q : ℤ) (hQ : 0 < Q) (hPQ : Q < P)
    (hc : IsCoprime P Q) (n : ℕ) :
    ∃ c : ℚ, (c:ℝ) = legVal ((P:ℝ)/Q) n ∧ (c.den:ℤ) = Q^(Cexp n) := by
  let z : ℤ := ∑ j ∈ Finset.range (n+1), legCoefZ P Q n j
  let D : ℤ := Q^(Cexp n)
  have hd : 0 < D := pow_pos hQ _
  have hz : IsCoprime z D := (pade_leading_coefficient_unit P Q hc n).pow_right
  let c : ℚ := (z:ℚ)/D
  have hden : (c.den:ℤ) = D := Rat.den_div_eq_of_coprime hd (Int.isCoprime_iff_gcd_eq_one.mp hz)
  refine ⟨c,?_,hden⟩
  have hclear : (D:ℝ)*legVal ((P:ℝ)/Q) n = (z:ℝ) := by
    dsimp [D,z]
    push_cast
    rw [legVal_eq, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j hj => legCoef_rat hQ hPQ (by simpa using Finset.mem_range.mp hj)
  change (((z:ℚ)/D : ℚ):ℝ) = _
  push_cast
  exact (div_eq_iff (show (D:ℝ) ≠ 0 by exact_mod_cast hd.ne')).mpr (by rw [mul_comm]; exact hclear.symm)

/-- The base 3/2 has no cancellation of a single factor of 2 in this coefficient. -/
theorem three_halves_pade_denominator (n : ℕ) :
    ∃ c : ℚ, (c : ℝ) = legVal (3/2) n ∧ (c.den : ℤ) = 2^(n.choose 2 + n*n) := by
  simpa [Cexp, degTerm_diag] using
    pade_denominator_exact 3 2 (by decide) (by decide) (show IsCoprime (3:ℤ) 2 from ⟨1, -1, by norm_num⟩) n

end Contribution.Erdos1049Pade
