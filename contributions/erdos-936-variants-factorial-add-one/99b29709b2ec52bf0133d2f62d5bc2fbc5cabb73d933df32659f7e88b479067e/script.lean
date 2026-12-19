import Mathlib.NumberTheory.Primorial
import Mathlib.RingTheory.Radical.NatInt
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Order.Star.Basic

/-!
# Erdős 936, the factorial-plus-one variant

Every powerful value starting at n = 114 gives a specific 4/3 exception.
Finiteness of these exceptions suffices. The same hypothesis yields
simple prime divisors above every linear threshold. The abc input
is an explicit hypothesis throughout the conditional results.
-/
namespace Contribution.FactorialShift

open Nat Filter UniqueFactorizationMonoid
open scoped Nat

/-- Product of precisely the primes occurring to exponent one. -/
def simplePart (x : ℕ) := ∏ p ∈ x.primeFactors with ¬ p^2 ∣ x, p

theorem simplePart_pos (x : ℕ) : 0 < simplePart x := by
  apply Finset.prod_pos
  intro p hp
  exact (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).pos

theorem simplePart_eq_one {x : ℕ} (h : ∀ p ∈ x.primeFactors, p^2 ∣ x) :
    simplePart x = 1 := by
  unfold simplePart
  exact Finset.prod_eq_one fun p hp => False.elim
    ((Finset.mem_filter.mp hp).2 (h p (Finset.mem_filter.mp hp).1))

/-- Split the radical at exponent one without computing a factorization. -/
theorem radical_square_dvd (x : ℕ) : radical x ^ 2 ∣ x * simplePart x := by
  rw [Nat.radical_eq_prod_primeFactors,← Finset.prod_pow]
  apply Finset.prod_dvd_of_isRelPrime
  · intro p hp q hq hne
    have h := (Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp)
      (Nat.prime_of_mem_primeFactors hq)).mpr hne
    exact Nat.coprime_iff_isRelPrime.mp (h.pow 2 2)
  · intro p hp
    by_cases hd : p^2 ∣ x
    · exact dvd_mul_of_dvd_left hd _
    · have hs : p ∣ simplePart x :=
        Finset.dvd_prod_of_mem (fun a => a) (Finset.mem_filter.mpr ⟨hp,hd⟩)
      rw [sq]
      exact Nat.mul_dvd_mul (Nat.dvd_of_mem_primeFactors hp) hs

theorem radical_factorial (n : ℕ) : radical (n !) = primorial n := by
  rw [Nat.radical_eq_prod_primeFactors,primorial_eq_prod_primesLE]
  have he : (n !).primeFactors = Nat.primesLE n := by
    ext p
    rw [Nat.mem_primeFactors,Nat.mem_primesLE]
    constructor
    · exact fun h => ⟨h.1.dvd_factorial.mp h.2.1,h.1⟩
    · exact fun h => ⟨h.2,h.2.dvd_factorial.mpr h.1,(Nat.factorial_pos n).ne'⟩
  rw [he]

private theorem exp_growth (n e : ℕ) (hn : 2*(4^e)^2 ≤ n) :
    (4^n)^e < n ! + 1 := by
  let r := 4^e
  have hr : 0 < r := by unfold r; positivity
  have hm : r^2 ≤ n := by change 2*r^2 ≤ n at hn; omega
  have he : n ≤ 2*(n-r^2) := by change 2*r^2 ≤ n at hn; omega
  apply Nat.lt_succ_of_le
  calc
    _ = r^n := Nat.pow_right_comm _ _ _
    _ ≤ r^(2*(n-r^2)) := Nat.pow_le_pow_right hr he
    _ = (r^2)^(n-r^2) := pow_mul _ _ _
    _ ≤ (r^2)! * (r^2)^(n-r^2) := Nat.le_mul_of_pos_left _ (Nat.factorial_pos _)
    _ ≤ n ! := Nat.factorial_mul_pow_sub_le_factorial hm
/-- A deficient simple part forces an exceptional radical. -/
private theorem force_exception {k x R P r s : Nat}
    (hx : 0 < x) (hR : R ≤ P*r) (hr : r^2 ≤ x*s)
    (hP : P^(4*k+4) < x) (hs : s^(k+1) ≤ x^k) :
    R^(4*k+4) < x^(4*k+3) := by
  have hs' : r^(4*k+4) ≤ x^(4*k+2) := by
    calc
      _ = (r^2)^(2*(k+1)) := by rw [← Nat.pow_mul]; congr 1; omega
      _ ≤ (x*s)^(2*(k+1)) := Nat.pow_le_pow_left hr _
      _ = x^(2*(k+1)) * (s^(k+1))^2 := by
        rw [Nat.mul_pow,← Nat.pow_mul, Nat.mul_comm (k+1) 2]
      _ ≤ x^(2*(k+1)) * (x^k)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hs _)
      _ = x^(4*k+2) := by rw [← Nat.pow_mul,← Nat.pow_add]; congr 1; omega
  calc
    _ ≤ (P*r)^(4*k+4) := Nat.pow_le_pow_left hR _
    _ = P^(4*k+4)*r^(4*k+4) := Nat.mul_pow _ _ _
    _ ≤ P^(4*k+4)*x^(4*k+2) := Nat.mul_le_mul_left _ hs'
    _ < x*x^(4*k+2) := Nat.mul_lt_mul_of_pos_right hP (Nat.pow_pos hx)
    _ = x^(4*k+3) := by rw [Nat.pow_succ x (4*k+2),Nat.mul_comm]

/-- In natural powers alone, failure of the proposed lower bound gives a
specific exceptional triple with parameter 1/(4k+3). -/
theorem exceptional_of_small (n k : ℕ) (hn : 2*(4^(4*k+4))^2 ≤ n)
    (hs : simplePart (n ! + 1) ^ (k+1) ≤ (n ! + 1)^k) :
    radical (1 * n ! * (n ! + 1)) ^ (4*k+4) < (n ! + 1) ^ (4*k+3) := by
  have hx : 0 < n ! + 1 := Nat.succ_pos _
  have hR : radical (1 * n ! * (n ! + 1)) ≤ primorial n * radical (n ! + 1) := by
    rw [one_mul,← radical_factorial]
    exact Nat.le_of_dvd (Nat.mul_pos (Nat.radical_pos _) (Nat.radical_pos _)) radical_mul_dvd
  exact force_exception hx hR
    (Nat.le_of_dvd (Nat.mul_pos hx (simplePart_pos _)) (radical_square_dvd _))
    (lt_of_le_of_lt (Nat.pow_le_pow_left (primorial_le_four_pow n) _) (exp_growth n _ hn)) hs


-- A small sieve suffices on the finite interval. The upper bound stays
-- valid even if composite survivors occur beyond the interval.
private def sieve : ℕ → ℕ
  | 0 => 223092870
  | n+1 => if 23 < n+1 ∧ Nat.gcd (n+1) 223092870 = 1
    then sieve n * (n+1) else sieve n

private theorem seed : primorial 23 = 223092870 := by decide +kernel

private theorem sieve_pos (n : ℕ) : 0 < sieve n := by
  induction n with
  | zero => decide
  | succ n ih => rw [sieve]; split <;> positivity

private theorem sieve_dvd {p : ℕ} (hp : p.Prime) (n : ℕ) (hn : p ≤ n ∨ p ≤ 23) :
    p ∣ sieve n := by
  induction n with
  | zero =>
    rw [sieve,← seed]
    exact hp.dvd_primorial_iff.mpr (by omega)
  | succ n ih =>
    rw [sieve]
    by_cases h : p ≤ n ∨ p ≤ 23
    · split
      · exact dvd_mul_of_dvd_left (ih h) _
      · exact ih h
    have ep : n+1 = p := by omega
    have hcop : p.Coprime 223092870 := by
      rw [← seed,hp.coprime_iff_not_dvd,hp.dvd_primorial_iff]
      omega
    rw [ep,if_pos ⟨by omega,hcop⟩]
    exact dvd_mul_left _ _

private theorem sieve_bound (n : ℕ) : primorial n ≤ sieve n := by
  apply Nat.le_of_dvd (sieve_pos _)
  rw [primorial_eq_prod_primesLE]
  apply Finset.prod_dvd_of_isRelPrime
  · intro p hp q hq hne
    exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes
      (Nat.prime_of_mem_primesLE hp) (Nat.prime_of_mem_primesLE hq)).mpr hne)
  · intro p hp
    exact sieve_dvd (Nat.prime_of_mem_primesLE hp) n (.inl (Nat.le_of_mem_primesLE hp))

private theorem block {a b n : ℕ} (hl : a ≤ n) (hu : n ≤ b)
    (h : sieve b ^ 4 ≤ a !) : primorial n ^ 4 ≤ n ! :=
  le_trans (Nat.pow_le_pow_left (le_trans (primorial_mono hu) (sieve_bound b)) _)
    (le_trans h (Nat.factorial_le hl))

private theorem from_base {n a : ℕ} (hn : a ≤ n) (h : 256 ≤ a+1) (base : 256^a ≤ a !) :
    primorial n ^ 4 ≤ n ! := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hn
  calc
    _ ≤ (4^(a+d))^4 := Nat.pow_le_pow_left (primorial_le_four_pow _) _
    _ = 256^(a+d) := Nat.pow_right_comm 4 _ 4
    _ = 256^a*256^d := Nat.pow_add _ _ _
    _ ≤ a ! * (a+1)^d :=
      Nat.mul_le_mul base (Nat.pow_le_pow_left h d)
    _ ≤ _ := Nat.factorial_mul_pow_le_factorial

/-- The finite blocks join the uniform exponential estimate at 692. -/
theorem sharp_primorial {n : ℕ} (hn : 114 ≤ n) : primorial n ^ 4 ≤ n ! := by
  by_cases h126 : n ≤ 126
  · exact block (a := 114) (by omega) h126 (by decide +kernel)
  by_cases h138 : n ≤ 138
  · exact block (a := 127) (by omega) h138 (by decide +kernel)
  by_cases h156 : n ≤ 156
  · exact block (a := 139) (by omega) h156 (by decide +kernel)
  by_cases h178 : n ≤ 178
  · exact block (a := 157) (by omega) h178 (by decide +kernel)
  by_cases h198 : n ≤ 198
  · exact block (a := 179) (by omega) h198 (by decide +kernel)
  by_cases h232 : n ≤ 232
  · exact block (a := 199) (by omega) h232 (by decide +kernel)
  by_cases h280 : n ≤ 280
  · exact block (a := 233) (by omega) h280 (by decide +kernel)
  by_cases h352 : n ≤ 352
  · exact block (a := 281) (by omega) h352 (by decide +kernel)
  by_cases h456 : n ≤ 456
  · exact block (a := 353) (by omega) h456 (by decide +kernel)
  by_cases h616 : n ≤ 616
  · exact block (a := 457) (by omega) h616 (by decide +kernel)
  by_cases h691 : n ≤ 691
  · exact block (a := 617) (by omega) h691 (by decide +kernel)
  exact from_base (a := 692) (by omega) (by decide) (by decide +kernel)

theorem before_threshold : (113 : ℕ)! + 1 < primorial 113 ^ 4 := by decide +kernel

/-- Every powerful candidate at or above this explicit cutoff produces
a triple of quality strictly greater than 4/3. -/
theorem powerful_exception (n : ℕ) (hn : 114 ≤ n)
    (hp : ∀ p ∈ (n ! + 1).primeFactors, p^2 ∣ n ! + 1) :
    radical (1 * n ! * (n ! + 1)) ^ 4 < (n ! + 1)^3 := by
  have hR : radical (1 * n ! * (n ! + 1)) ≤ primorial n * radical (n ! + 1) := by
    rw [one_mul,← radical_factorial]
    exact Nat.le_of_dvd (Nat.mul_pos (Nat.radical_pos _) (Nat.radical_pos _)) radical_mul_dvd
  exact force_exception (k := 0) (Nat.succ_pos _) hR
    (Nat.le_of_dvd (Nat.mul_pos (Nat.succ_pos _) (simplePart_pos _)) (radical_square_dvd _))
    (Nat.lt_succ_of_le (sharp_primorial hn)) (by simp [simplePart_eq_one hp])

/-- Exact proposition used in the abc input, with the exceptional triples
as in the classical finiteness statement. -/
def Exceptions (ε : ℝ) : Set (ℕ × ℕ × ℕ) :=
  {(a,b,c) | 0 < a ∧ 0 < b ∧ 0 < c ∧ ({a,b,c} : Set ℕ).Pairwise Nat.Coprime ∧
    a+b = c ∧ (((a*b*c).primeFactors.prod id : ℕ) : ℝ)^(1+ε) < c}

private theorem real_compare {R x j : ℕ} (hj : 0 < j) (h : R^(j+1) < x^j) :
    (R : ℝ) ^ (1 + 1/(j : ℝ)) < x := by
  have hj' : (0 : ℝ) < j := by exact_mod_cast hj
  apply (pow_lt_pow_iff_left₀ (Real.rpow_nonneg (by positivity) _) (by positivity) hj.ne').mp
  rw [← Real.rpow_mul_natCast (by positivity),
    show (1 + 1/(j : ℝ)) * j = ((j+1 : ℕ) : ℝ) by push_cast; field_simp,
    Real.rpow_natCast]
  exact_mod_cast h

private theorem triple_coprime (x : ℕ) :
    ({1,x,x+1} : Set ℕ).Pairwise Nat.Coprime := by
  intro a ha b hb _
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at ha hb
  rcases ha with rfl|rfl|rfl <;> rcases hb with rfl|rfl|rfl <;>
    first | contradiction | simp

theorem exceptional_triple (n k : ℕ) (hn : 2*(4^(4*k+4))^2 ≤ n)
    (hs : simplePart (n ! + 1) ^ (k+1) ≤ (n ! + 1)^k) :
    (1, n !, n ! + 1) ∈ Exceptions (1 / ((4*k+3 : ℕ) : ℝ)) := by
  refine ⟨by decide,Nat.factorial_pos _,Nat.succ_pos _,?_,Nat.add_comm _ _,
    ?_⟩
  swap
  · have h := real_compare (j := 4*k+3) (by omega) (exceptional_of_small n k hn hs)
    rw [Nat.radical_eq_prod_primeFactors] at h
    exact h
  exact triple_coprime _

/-- The single fixed exponent suffices for each desired simple-part bound. -/
theorem large_simple_part (k : ℕ) (h : (Exceptions (1 / ((4*k+3 : ℕ) : ℝ))).Finite) :
    ∀ᶠ n : ℕ in atTop, (n ! + 1)^k < simplePart (n ! + 1) ^ (k+1) := by
  obtain ⟨M,hM⟩ := (h.image (fun t => t.2.2)).bddAbove
  filter_upwards [eventually_ge_atTop (2*(4^(4*k+4))^2),eventually_ge_atTop M] with n hn hm
  by_contra! hs
  have hc : n ! + 1 ≤ M := hM (Set.mem_image_of_mem _ (exceptional_triple n k hn hs))
  have := Nat.self_le_factorial n
  omega

/-- With a bound on the third coordinate of the exceptional triples,
one only needs to compare that bound with the factorial itself. -/
theorem cutoff {M n : ℕ} (hm : ∀ t ∈ Exceptions (1/3), t.2.2 ≤ M)
    (hn : 114 ≤ n) (h : M ≤ n !) :
    ¬ (∀ p ∈ (n ! + 1).primeFactors, p^2 ∣ n ! + 1) := by
  intro hp
  have e := real_compare (j := 3) (by decide) (powerful_exception n hn hp)
  rw [Nat.radical_eq_prod_primeFactors] at e
  have ht : (1,n !,n ! + 1) ∈ Exceptions (1/3) :=
    ⟨by decide,Nat.factorial_pos _,Nat.succ_pos _,triple_coprime _,Nat.add_comm _ _,by
      rw [show ((3 : ℕ) : ℝ) = 3 by norm_num] at e
      exact e⟩
  exact Nat.not_succ_le_self _ (le_trans (hm _ ht) h)

theorem factorial_add_one_of_third (h : (Exceptions (1/3)).Finite) :
    ∀ᶠ n : ℕ in atTop, ¬ (∀ p ∈ (n ! + 1).primeFactors, p^2 ∣ n ! + 1) := by
  obtain ⟨M,hM⟩ := (h.image (fun t => t.2.2)).bddAbove
  filter_upwards [eventually_ge_atTop 114,eventually_ge_atTop M] with n hn hm
  exact cutoff (M := M) (fun t ht => hM (Set.mem_image_of_mem _ ht)) hn
    (le_trans hm (Nat.self_le_factorial n))

private theorem simple_le {x M : ℕ}
    (h : ∀ p ∈ x.primeFactors, ¬ p^2 ∣ x → p ≤ M) :
    simplePart x ≤ primorial M := by
  rw [primorial_eq_prod_primesLE]
  apply Nat.le_of_dvd
  · exact Finset.prod_pos fun _ hp => (Nat.prime_of_mem_primesLE hp).pos
  apply Finset.prod_dvd_prod_of_subset
  intro p hp
  obtain ⟨hf,hs⟩ := Finset.mem_filter.mp hp
  exact Nat.mem_primesLE.mpr ⟨h p hf hs,Nat.prime_of_mem_primeFactors hf⟩

/-- Even the single exponent 4/3 forces a prime appearing exactly once
above any prescribed linear threshold, eventually. -/
theorem large_simple_prime (D : ℕ) (h : (Exceptions (1/3)).Finite) :
    ∀ᶠ n : ℕ in atTop, ∃ p ∈ (n ! + 1).primeFactors, D*n < p ∧ ¬ p^2 ∣ n ! + 1 := by
  obtain ⟨M,hM⟩ := (h.image (fun t => t.2.2)).bddAbove
  filter_upwards [eventually_ge_atTop (2*(4^(4+2*D))^2),eventually_ge_atTop M] with n hn hm
  by_contra hnone
  let x := n ! + 1
  have hs : simplePart x ≤ 4^(D*n) := le_trans (simple_le (M := D*n)
    (fun p hp hd => Nat.le_of_not_gt (fun ht => hnone ⟨p,hp,ht,hd⟩))) (primorial_le_four_pow _)
  have hx : 0 < x := Nat.succ_pos _
  have hr : radical x ^ 2 ≤ x * 4^(D*n) :=
    le_trans (Nat.le_of_dvd (Nat.mul_pos hx (simplePart_pos _)) (radical_square_dvd x))
      (Nat.mul_le_mul_left _ hs)
  have hR : radical (1 * n ! * x) ≤ 4^n * radical x := by
    rw [one_mul]
    apply le_trans (Nat.le_of_dvd (Nat.mul_pos (Nat.radical_pos _) (Nat.radical_pos _)) radical_mul_dvd)
    rw [radical_factorial]
    exact Nat.mul_le_mul_right _ (primorial_le_four_pow n)
  have ht : radical (1 * n ! * x)^4 < x^3 := by
    calc
      _ ≤ (4^n * radical x)^4 := Nat.pow_le_pow_left hR _
      _ = (4^n)^4 * (radical x ^ 2)^2 := by rw [mul_pow,← pow_mul (radical x)]
      _ ≤ (4^n)^4 * (x * 4^(D*n))^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hr 2)
      _ = (4^n)^(4+2*D)*x^2 := by
        rw [mul_pow x,← pow_mul,← pow_mul,← pow_mul, mul_comm (x^2),← mul_assoc,← pow_add]
        ring
      _ < x*x^2 := Nat.mul_lt_mul_of_pos_right (exp_growth n _ hn) (Nat.pow_pos hx)
      _ = x^3 := by ring
  have e := real_compare (j := 3) (by decide) ht
  rw [Nat.radical_eq_prod_primeFactors] at e
  have ht' : (1,n !,x) ∈ Exceptions (1/3) :=
    ⟨by decide,Nat.factorial_pos _,hx,triple_coprime _,Nat.add_comm _ _,by
      rw [show ((3 : ℕ) : ℝ) = 3 by norm_num] at e
      exact e⟩
  have hc : x ≤ M := hM (Set.mem_image_of_mem _ ht')
  exact Nat.not_succ_le_self _ (le_trans hc (le_trans hm (Nat.self_le_factorial n)))

theorem factorial_add_one_of_abc
    (abc : ∀ ε : ℝ, 0 < ε → (Exceptions ε).Finite) :
    ∀ᶠ n : ℕ in atTop, ¬ (∀ p ∈ (n ! + 1).primeFactors, p^2 ∣ n ! + 1) :=
  factorial_add_one_of_third (abc _ (by norm_num))

#print axioms radical_square_dvd
#print axioms radical_factorial
#print axioms exceptional_of_small
#print axioms sharp_primorial
#print axioms before_threshold
#print axioms powerful_exception
#print axioms exceptional_triple
#print axioms large_simple_part
#print axioms cutoff
#print axioms factorial_add_one_of_third
#print axioms large_simple_prime
#print axioms factorial_add_one_of_abc

end Contribution.FactorialShift
