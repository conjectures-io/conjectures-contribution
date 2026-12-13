import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Order.Lattice.Nat
import Mathlib.Tactic.NormNum
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Tactic.Ring

/-!
Upper bounds for the sum of factorial excesses for every k in Erdős #400.
The statement applies to arbitrary k at least two, with no computation.
-/

namespace Contribution.Erdos400Window

open Nat

/-- The prime part of `(a+b+1) * choose (a+b) b` is at most `a+b+1`.
Use whichever of `a+b+1`, `a+1`, and `b+1` is a unit at the prime. -/
theorem row_factorization_bound (a b p : ℕ) (hp : p.Prime) :
    ((a+b+1) * (a+b).choose b).factorization p ≤ log p (a+b+1) := by
  have hk : b ≤ a+b := by omega
  have shifted (k : ℕ) (hkm : k ≤ a+b) (hunit : ¬ p ∣ k+1) :
      ((a+b+1) * (a+b).choose k).factorization p ≤ log p (a+b+1) := by
    rw [Nat.add_one_mul_choose_eq, Nat.factorization_mul (Nat.choose_ne_zero (by omega))
      (by omega), Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd hunit, add_zero]
    exact Nat.factorization_choose_le_log
  by_cases hm : p ∣ a+b+1
  · by_cases hb : p ∣ b+1
    · have ha : ¬ p ∣ a+1 := by
        intro h
        have both : p ∣ (a+b+1)+1 := by
          rw [show (a+b+1)+1 = (a+1)+(b+1) by omega]
          exact Nat.dvd_add h hb
        exact hp.not_dvd_one ((Nat.dvd_add_right hm).mp both)
      rw [← Nat.choose_symm_add]
      exact shifted a (by omega) ha
    · exact shifted b hk hb
  · rw [Nat.factorization_mul (by omega) (Nat.choose_ne_zero hk), Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hm, zero_add]
    exact Nat.factorization_choose_le_log.trans (Nat.log_mono_right (by omega))

private theorem val_mono {s t : ℕ} (h : s ≤ t) (p : ℕ) :
    s.factorial.factorization p ≤ t.factorial.factorization p :=
  Nat.factorization_le_factorization_of_dvd_right (Nat.factorial_dvd_factorial h)
    (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _)

private theorem merge (a b p : ℕ) (hp : p.Prime) :
    (a+b+1).factorial.factorization p ≤
    a.factorial.factorization p + b.factorial.factorization p + log p (a+b+1) := by
  have eq : (a+b+1).factorial =
      ((a+b+1) * (a+b).choose b) * (a.factorial * b.factorial) := by
    rw [Nat.factorial_succ, ← Nat.add_choose_mul_factorial_mul_factorial a b]
    ring
  rw [eq, Nat.factorization_mul
    (Nat.mul_ne_zero (by omega) (Nat.choose_ne_zero (by omega)))
    (Nat.mul_ne_zero (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _)),
    Finsupp.add_apply, Nat.factorization_mul (Nat.factorial_ne_zero _)
    (Nat.factorial_ne_zero _), Finsupp.add_apply]
  have h := row_factorization_bound a b p hp
  omega

private theorem tower {k : ℕ} (a : Fin (k+1) → ℕ) (p : ℕ) (hp : p.Prime)
    (z : ℕ) (hz : z ≤ (∑ i, a i)+1) (base : k = 0 → z ≤ ∑ i, a i) :
    z.factorial.factorization p ≤ (∏ i, (a i)!).factorization p +
      k * log p ((∑ i, a i)+1) := by
  induction k generalizing z with
  | zero =>
    have h := val_mono (base rfl) p
    simpa using h
  | succ k ih =>
    let t : Fin (k+1) → ℕ := fun i => a i.succ
    let b := ∑ i, t i
    have hs : ∑ i, a i = a 0 + b := Fin.sum_univ_succ a
    have ht : (∏ i, (a i)!) = (a 0)! * (∏ i, (t i)!) :=
      Fin.prod_univ_succ (fun i => (a i)!)
    rw [hs] at hz
    rw [hs, ht, Nat.factorization_mul (Nat.factorial_ne_zero _)
      (Finset.prod_ne_zero_iff.mpr (fun _ _ => Nat.factorial_ne_zero _)),
      Finsupp.add_apply, Nat.succ_mul]
    have hi : b.factorial.factorization p ≤ (∏ i, (t i)!).factorization p +
        k * log p (b+1) :=
      ih t b (Nat.le_succ _) (fun _ => le_rfl)
    have hl : k * log p (b+1) ≤ k * log p (a 0+b+1) :=
      Nat.mul_le_mul_left _ (Nat.log_mono_right (by omega))
    have hm := (val_mono hz p).trans (merge (a 0) b p hp)
    omega

/-- If a factorial product has excess r then the exponent of every prime
in the product from n+1 through n+r+1 lies between the indicated limits.
The extra endpoint is free because the top binomial row is shifted. -/
theorem window {k : ℕ} (hk : 2 ≤ k) (a : Fin k → ℕ) (n r p : ℕ) (hp : p.Prime)
    (hs : (∑ i, a i) = n+r) (hd : (∏ i, (a i)!) ∣ n.factorial) :
    (r+1).factorial.factorization p ≤
        (n+r+1).factorial.factorization p - n.factorial.factorization p ∧
    (n+r+1).factorial.factorization p - n.factorial.factorization p ≤
        (k-1) * log p (n+r+1) := by
  cases k with
  | zero => omega
  | succ j =>
    have h := tower a p hp (n+r+1) (by rw [hs]) (by omega)
    rw [hs] at h
    have ha := Nat.factorization_le_factorization_of_dvd_right (a := p) hd
      (Finset.prod_ne_zero_iff.mpr (fun _ _ => Nat.factorial_ne_zero _))
      (Nat.factorial_ne_zero _)
    have hm : n.factorial * (r+1).factorial ∣ (n+r+1).factorial := by
      rw [Nat.add_assoc, ← Nat.add_choose_mul_factorial_mul_factorial n (r+1), mul_assoc]
      exact dvd_mul_left _ _
    have hl := Nat.factorization_le_factorization_of_dvd_right (a := p) hm
      (Nat.mul_ne_zero (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _))
      (Nat.factorial_ne_zero _)
    rw [Nat.factorization_mul (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _),
      Finsupp.add_apply] at hl
    rw [Nat.succ_sub_one]
    omega

private theorem sum_bits_le (xs : List ℕ) (h : ∀ d ∈ xs, d < 2) : xs.sum ≤ xs.length := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    have ha := h a (by simp)
    have hb := ih (fun d hd => h d (List.mem_cons_of_mem a hd))
    rw [List.sum_cons, List.length_cons]
    omega

/-- Successive bounds substitute the previous bound on r into both logs. -/
def coarse (k x : ℕ) : ℕ :=
  (k-1) * log 2 (k*x+1) + log 2 (k * log 2 (k*x+1) + 1)

def cap (k x : ℕ) : ℕ :=
  (k-1) * log 2 (x + coarse k x + 1) + log 2 (coarse k x + 1)

private theorem binary_step {k : ℕ} (hk : 2 ≤ k) (a : Fin k → ℕ) (n r : ℕ)
    (hs : (∑ i, a i) = n+r) (hd : (∏ i, (a i)!) ∣ n.factorial) :
    r ≤ (k-1) * log 2 (n+r+1) + log 2 (r+1) := by
  obtain ⟨hl, hu⟩ := window hk a n r 2 Nat.prime_two hs hd
  have digits : (Nat.digits 2 (r+1)).sum ≤ log 2 (r+1)+1 := by
    rw [← Nat.length_digits 2 (r+1) (by decide) (by omega)]
    exact sum_bits_le _ (fun _ hd' => Nat.digits_lt_base (by decide) hd')
  have leg := Nat.sub_one_mul_factorization_factorial (n := r+1) Nat.prime_two
  rw [show (2 : ℕ) - 1 = 1 by rfl, one_mul] at leg
  omega

theorem excess_le {k : ℕ} (hk : 2 ≤ k) (a : Fin k → ℕ) (n x : ℕ)
    (hn : 1 ≤ n) (hx : n ≤ x) (hd : (∏ i, (a i)!) ∣ n.factorial) :
    (∑ i, a i) - n ≤ cap k x := by
  by_cases he : (∑ i, a i) ≤ n
  · exact le_trans (Nat.sub_eq_zero_of_le he).le (Nat.zero_le _)
  have bound : (∑ i, a i) ≤ k*x := by
    have hi (i : Fin k) : a i ≤ x := by
      have hd' : (a i)! ∣ n.factorial :=
        (Finset.dvd_prod_of_mem (fun j => (a j)!) (Finset.mem_univ i)).trans hd
      by_contra! hh
      exact (Nat.not_lt_of_ge (Nat.le_of_dvd n.factorial_pos hd'))
        (Nat.factorial_lt_of_lt hn (by omega))
    simpa using (Finset.sum_le_sum (s := Finset.univ) (fun i _ => hi i))
  let r := (∑ i, a i) - n
  have hs : (∑ i, a i) = n+r := by dsimp [r]; omega
  have step := binary_step hk a n r hs hd
  have first : (k-1) * log 2 (n+r+1) ≤ (k-1) * log 2 (k*x+1) :=
    Nat.mul_le_mul_left _ (Nat.log_mono_right (by omega))
  have small : r ≤ k * log 2 (k*x+1) := by
    have h : log 2 (r+1) ≤ log 2 (k*x+1) := Nat.log_mono_right (by omega)
    exact (step.trans (Nat.add_le_add first h)).trans_eq (by
      rw [← Nat.succ_mul, show (k-1).succ = k by omega])
  have mid : r ≤ coarse k x :=
    step.trans (Nat.add_le_add first (Nat.log_mono_right (by omega)))
  exact step.trans (Nat.add_le_add
    (Nat.mul_le_mul_left _ (Nat.log_mono_right (Nat.succ_le_succ (Nat.add_le_add hx mid))))
    (Nat.log_mono_right (Nat.succ_le_succ mid)))

/-- Same definition as the pinned g. -/
noncomputable def g (k n : ℕ) : ℕ :=
  sSup { ((∑ i, a i) - n) | (a : Fin k → ℕ) (_ : (∏ i, (a i) !) ∣ n !) }

theorem g_le {k : ℕ} (hk : 2 ≤ k) (n x : ℕ) (hn : 1 ≤ n) (hx : n ≤ x) :
    g k n ≤ cap k x := by
  apply csSup_le
  · refine ⟨0, (fun _ => 0), ?_, ?_⟩ <;> simp
  · rintro _ ⟨a, hd, rfl⟩
    exact excess_le hk a n x hn hx hd

/-- All k and exactly the interval in part (i). -/
theorem sum_le {k : ℕ} (hk : 2 ≤ k) (x : ℕ) :
    (∑ n ∈ Finset.Icc 1 x, g k n) ≤ x * cap k x := by
  have h := Finset.sum_le_sum (s := Finset.Icc 1 x)
    (fun n hn => g_le hk n x (Finset.mem_Icc.mp hn).1 (Finset.mem_Icc.mp hn).2)
  simpa [Finset.sum_const, Nat.card_Icc] using h

end Contribution.Erdos400Window
