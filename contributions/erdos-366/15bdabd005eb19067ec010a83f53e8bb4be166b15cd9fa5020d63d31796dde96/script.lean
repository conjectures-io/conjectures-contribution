import Mathlib
import FormalConjectures.ErdosProblems.«366»

/-!
# Partial results for Erdős problem 366

The two `candidate_iff` results for `Pell79` and `Index128` reduce the question
for two explicit positive integers to squarefullness of their respective
cofactors. `witness_of_any_cofactor` derives the full existential statement
if either cofactor is squarefull. This premise remains open.

For a third candidate, `Index431.exact_obstruction` proves that a specific
prime divides the successor exactly twice. `Index431.not_cubefull` rules it out.
All candidate integers are defined by finite recurrences below.

In the project's pinned Formal Conjectures checkout, this file can be checked
with `lake env lean -DwarningAsError=true /path/to/script.lean`.
-/

namespace Contribution.Erdos366.QuadraticDescent

/-- Squarefullness on the left can be tested using only the squarefree part
and its square root cofactor. -/
theorem full_two_iff_core_dvd {a s : ℕ} (ha : Squarefree a) :
    Nat.Full 2 (a * s^2) ↔ a ∣ s := by
  by_cases hs : s = 0
  · subst s
    simp [Nat.Full.zero_right]
  constructor
  · intro hf
    rw [← Nat.prod_primeFactors_of_squarefree ha, Nat.prod_primeFactors_dvd_iff hs]
    intro p hpa
    obtain ⟨hp, hda, _⟩ := Nat.mem_primeFactors.mp hpa
    have hmem : p ∈ (a * s^2).primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hp, dvd_mul_of_dvd_left hda _, mul_ne_zero ha.ne_zero (pow_ne_zero _ hs)⟩
    have hpp : p * p ∣ a * s^2 := by simpa only [← sq p] using hf p hmem
    exact Nat.mem_primeFactors.mpr
      ⟨hp, hp.dvd_of_dvd_pow (ha.dvd_of_squarefree_of_mul_dvd_mul_right hpp), hs⟩
  · intro hcore p hmem
    obtain ⟨hp, hdiv, _⟩ := Nat.mem_primeFactors.mp hmem
    have hps : p ∣ s := (hp.dvd_mul.mp hdiv).elim (fun h => h.trans hcore) hp.dvd_of_dvd_pow
    exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hps 2) _

/-- A remaining cofactor in an adjacent Pell pair enters the right endpoint
as a square. If it is coprime to the cubefull part already known, deciding
squarefullness of that cofactor decides cubefullness of the entire endpoint. -/
theorem full_three_mul_square_iff {a c : ℕ} (ha : a ≠ 0) (hfull : Nat.Full 3 a)
    (hcop : a.Coprime c) : Nat.Full 3 (a * c^2) ↔ Nat.Full 2 c := by
  by_cases hc : c = 0
  · subst c
    simp [Nat.Full.zero_right]
  have hprod := mul_ne_zero ha (pow_ne_zero 2 hc)
  constructor
  · intro hf p hmem
    obtain ⟨hp, hpc, _⟩ := Nat.mem_primeFactors.mp hmem
    have hpa : ¬ p ∣ a := fun h => (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p, hp, h, hpc⟩) hcop
    have hdiv : p ∣ a * c^2 := dvd_mul_of_dvd_right (dvd_pow hpc (by decide : 2 ≠ 0)) _
    have hv := (hp.pow_dvd_iff_le_factorization hprod).mp
      (hf p (Nat.mem_primeFactors.mpr ⟨hp, hdiv, hprod⟩))
    simp [Nat.factorization_mul ha (pow_ne_zero 2 hc), Nat.factorization_pow,
      Nat.factorization_eq_zero_of_not_dvd hpa] at hv
    apply (hp.pow_dvd_iff_le_factorization hc).mpr
    omega
  · intro hf p hmem
    obtain ⟨hp, hdiv, _⟩ := Nat.mem_primeFactors.mp hmem
    rcases hp.dvd_mul.mp hdiv with hpa | hpc
    · exact dvd_mul_of_dvd_left (hfull p (Nat.mem_primeFactors.mpr ⟨hp, hpa, ha⟩)) _
    · have h2 := hf p (Nat.mem_primeFactors.mpr ⟨hp, hp.dvd_of_dvd_pow hpc, hc⟩)
      have h4 : p^4 ∣ c^2 := by simpa only [← pow_mul] using pow_dvd_pow_of_dvd h2 2
      exact dvd_mul_of_dvd_right ((pow_dvd_pow p (by decide : 3 ≤ 4)).trans h4) _

namespace Pell79

/-- Appending a binary digit to the exponent of the norm-one unit
10972685249 + 33851160√105070. -/
def unitStep (u : ℕ × ℕ) (bit : Bool) : ℕ × ℕ :=
  let x := 2*u.1^2 - 1
  let y := 2*u.1*u.2
  if bit then (10972685249*x + 105070*33851160*y, 10972685249*y + 33851160*x)
  else (x, y)

/-- Multiply 19796√14 + 855√7505 by the 39th power of its square. -/
def roots : ℕ × ℕ :=
  let u := [false, false, true, true, true].foldl unitStep (10972685249, 33851160)
  (19796*u.1 + 7505*855*u.2, 855*u.1 + 14*19796*u.2)

def candidate : ℕ := 14 * roots.1^2
def cofactor : ℕ := roots.2 / (9 * 7505)

/-- An exact reduction for this specific 817-digit integer. -/
theorem candidate_iff :
    (0 < candidate ∧ Nat.Full 2 candidate ∧ Nat.Full 3 (candidate+1)) ↔
      Nat.Full 2 cofactor := by
  have h14 : Squarefree 14 :=
    (Nat.squarefree_mul (by decide : Nat.Coprime 2 7)).mpr
      ⟨Nat.prime_two.prime.squarefree, (by decide : Nat.Prime 7).prime.squarefree⟩
  have hleft : Nat.Full 2 candidate :=
    (full_two_iff_core_dvd (s := roots.1) h14).mpr (by decide)
  have heq : candidate + 1 = (81 * 7505^3) * cofactor^2 := by decide
  have hfull : Nat.Full 3 (81 * 7505^3) := by
    rw [show (81 : ℕ) * 7505^3 = 3 * (3*7505)^3 by decide]
    intro p hmem
    obtain ⟨hp, hd, _⟩ := Nat.mem_primeFactors.mp hmem
    have hroot : p ∣ 3*7505 :=
      (hp.dvd_mul.mp hd).elim (fun h => dvd_mul_of_dvd_left h _) hp.dvd_of_dvd_pow
    exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hroot 3) _
  have hright : Nat.Full 3 (candidate+1) ↔ Nat.Full 2 cofactor := by
    rw [heq]
    exact full_three_mul_square_iff (by decide) hfull (by decide)
  exact ⟨fun h => hright.mp h.2.2, fun h => ⟨by decide, hleft, hright.mpr h⟩⟩

end Pell79

end Contribution.Erdos366.QuadraticDescent

namespace Erdos366Prime431

private theorem fast_pow {n : ℕ} (a : ZMod n) (k : ℕ) : a^k = npowBinRec k a := by
  induction k with
  | zero => rw [pow_zero, npowBinRec_zero]
  | succ k ih => rw [pow_succ, ih, npowBinRec_succ]

set_option maxRecDepth 8192 in
private theorem prime1753417 : Nat.Prime 1753417 := by
  apply lucas_primality 1753417 5 (by rw [fast_pow]; decide)
  intro q hq hd
  change q ∣ 2 * 2 * 2 * 3 * 3 * 7 * 7 * 7 * 71 at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num1 : Nat.Prime 2),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num1 : Nat.Prime 3),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num1 : Nat.Prime 7),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num1 : Nat.Prime 71)] at hd
  rcases hd with ((((((((rfl | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) <;> rw [fast_pow] <;> decide

set_option maxRecDepth 8192 in
private theorem prime385751741 : Nat.Prime 385751741 := by
  apply lucas_primality 385751741 2 (by rw [fast_pow]; decide)
  intro q hq hd
  change q ∣ 2 * 2 * 5 * 11 * 1753417 at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num1 : Nat.Prime 2),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num1 : Nat.Prime 5),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num1 : Nat.Prime 11),
    Nat.prime_dvd_prime_iff_eq hq prime1753417] at hd
  rcases hd with ((((rfl | rfl) | rfl) | rfl) | rfl) <;> rw [fast_pow] <;> decide

set_option maxRecDepth 8192 in
private theorem prime1890397 : Nat.Prime 1890397 := by
  apply lucas_primality 1890397 6 (by rw [fast_pow]; decide)
  intro q hq hd
  change q ∣ 2 * 2 * 3 * 3 * 52511 at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num1 : Nat.Prime 2),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num1 : Nat.Prime 3),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num1 : Nat.Prime 52511)] at hd
  rcases hd with ((((rfl | rfl) | rfl) | rfl) | rfl) <;> rw [fast_pow] <;> decide

set_option maxRecDepth 8192 in
private theorem prime2457516101 : Nat.Prime 2457516101 := by
  apply lucas_primality 2457516101 2 (by rw [fast_pow]; decide)
  intro q hq hd
  change q ∣ 2 * 2 * 5 * 5 * 13 * 1890397 at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num1 : Nat.Prime 2),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num1 : Nat.Prime 5),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num1 : Nat.Prime 13),
    Nat.prime_dvd_prime_iff_eq hq prime1890397] at hd
  rcases hd with (((((rfl | rfl) | rfl) | rfl) | rfl) | rfl) <;> rw [fast_pow] <;> decide

set_option maxRecDepth 8192 in
private theorem prime417777737171 : Nat.Prime 417777737171 := by
  apply lucas_primality 417777737171 2 (by rw [fast_pow]; decide)
  intro q hq hd
  change q ∣ 2 * 5 * 17 * 2457516101 at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num1 : Nat.Prime 2),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num1 : Nat.Prime 5),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num1 : Nat.Prime 17),
    Nat.prime_dvd_prime_iff_eq hq prime2457516101] at hd
  rcases hd with (((rfl | rfl) | rfl) | rfl) <;> rw [fast_pow] <;> decide

set_option maxRecDepth 8192 in
theorem prime_defect : Nat.Prime 72776407717969581951586500397 := by
  apply lucas_primality 72776407717969581951586500397 2 (by rw [fast_pow]; decide)
  intro q hq hd
  change q ∣ 2 * 2 * 3 * 431 * 87313 * 385751741 * 417777737171 at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num1 : Nat.Prime 2),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num1 : Nat.Prime 3),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num1 : Nat.Prime 431),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num1 : Nat.Prime 87313),
    Nat.prime_dvd_prime_iff_eq hq prime385751741,
    Nat.prime_dvd_prime_iff_eq hq prime417777737171] at hd
  rcases hd with ((((((rfl | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) <;> rw [fast_pow] <;> decide

end Erdos366Prime431

namespace Erdos366Remaining

open Contribution.Erdos366.QuadraticDescent

def mul (d : ℕ) (u v : ℕ × ℕ) : ℕ × ℕ :=
  (u.1 * v.1 + d * u.2 * v.2, u.1 * v.2 + u.2 * v.1)

def powerBits (d : ℕ) (u : ℕ × ℕ) (tail : List Bool) : ℕ × ℕ :=
  tail.foldl (fun v bit => if bit then mul d (mul d v v) u else mul d v v) u

private theorem left_full {a s : ℕ} (h : a ∣ s) : Nat.Full 2 (a * s^2) := by
  intro p hmem
  obtain ⟨hp, hd, _⟩ := Nat.mem_primeFactors.mp hmem
  have hps : p ∣ s := (hp.dvd_mul.mp hd).elim (fun ha => ha.trans h) hp.dvd_of_dvd_pow
  exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hps 2) _

private theorem full432 : Nat.Full 3 432 := by
  intro p hmem
  obtain ⟨hp, hd, _⟩ := Nat.mem_primeFactors.mp hmem
  change p ∣ 2 ^ 4 * 3 ^ 3 at hd
  rcases hp.dvd_mul.mp hd with h | h
  · have he := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h)
    subst p; decide
  · have he := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp (hp.dvd_of_dvd_pow h)
    subst p; decide

namespace Index431

/-- Coefficients of (863+24√1293)^215. -/
def halfUnit := powerBits 1293 (863,24) [true,false,true,false,true,true,true]

def s := halfUnit.1 + 36 * halfUnit.2
def c := (12 * halfUnit.1 + 431 * halfUnit.2) / 12
def n := 431 * s^2

theorem n_from_trace : 2*n+1 = (powerBits 1293 (863,24)
    [true,false,true,false,true,true,true,true]).1 := by decide

theorem candidate_iff : (0 < n ∧ Nat.Full 2 n ∧ Nat.Full 3 (n+1)) ↔ Nat.Full 2 c := by
  have hleft : Nat.Full 2 n := left_full (by decide : 431 ∣ s)
  have heq : n + 1 = 432 * c^2 := by decide
  have hr : Nat.Full 3 (n+1) ↔ Nat.Full 2 c := by
    rw [heq]
    exact full_three_mul_square_iff (by decide) full432 (by decide)
  exact ⟨fun h => hr.mp h.2.2, fun h => ⟨by decide, hleft, hr.mpr h⟩⟩

/-- The excluded successor has valuation exactly two at this certified prime. -/
theorem exact_obstruction :
    let p : ℕ := 72776407717969581951586500397
    Nat.Prime p ∧ p^2 ∣ n+1 ∧ ¬ p^3 ∣ n+1 := by
  exact ⟨Erdos366Prime431.prime_defect, by decide, by decide⟩

/-- The factor on the previously isolated 696-digit cofactor occurs with
multiplicity two in the right endpoint of index 431. -/
theorem not_cubefull : ¬ Nat.Full 3 (n+1) := by
  let p : ℕ := 72776407717969581951586500397
  have hp : Nat.Prime p := Erdos366Prime431.prime_defect
  have hd : p ∣ n+1 := by decide
  have h3 : ¬p^3 ∣ n+1 := by decide
  intro h
  exact h3 (h p (Nat.mem_primeFactors.mpr ⟨hp, hd, by omega⟩))

end Index431

namespace Index128

/-- The 64th power of the fundamental unit for the parameter 58254. -/
def halfUnit := powerBits 58254 (322922845377070074305,1337937710702315016)
  [false,false,false,false,false,false]

def c := halfUnit.1
def n := 58254 * halfUnit.2^2

theorem n_from_trace : 2*n+1 = (mul 58254 halfUnit halfUnit).1 := by decide

theorem candidate_iff : (0 < n ∧ Nat.Full 2 n ∧ Nat.Full 3 (n+1)) ↔ Nat.Full 2 c := by
  have hleft : Nat.Full 2 n := left_full (by decide : 58254 ∣ halfUnit.2)
  have heq : n + 1 = 1 * c^2 := by decide
  have hr : Nat.Full 3 (n+1) ↔ Nat.Full 2 c := by
    rw [heq]
    exact full_three_mul_square_iff (by decide) (Nat.Full.one_right 3) (by simp)
  exact ⟨fun h => hr.mp h.2.2, fun h => ⟨by decide, hleft, hr.mpr h⟩⟩

end Index128
/-- A squarefullness certificate for either of the two remaining cofactors supplies
an explicit witness for the unrestricted existential statement. -/
theorem witness_of_any_cofactor
    (h : Nat.Full 2 Pell79.cofactor ∨ Nat.Full 2 Index128.c) :
    True ↔ ∃ n > 0, Nat.Full 2 n ∧ Nat.Full 3 (n+1) := by
  refine ⟨fun _ => ?_, fun _ => trivial⟩
  rcases h with h | h
  · exact ⟨Pell79.candidate, Pell79.candidate_iff.mpr h⟩
  · exact ⟨Index128.n, Index128.candidate_iff.mpr h⟩

end Erdos366Remaining
