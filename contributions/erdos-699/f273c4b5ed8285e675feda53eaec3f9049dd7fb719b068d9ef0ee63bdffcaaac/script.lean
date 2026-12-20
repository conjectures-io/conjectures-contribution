import Mathlib
import FormalConjectures.ErdosProblems.«699»

/-!
# Erdős 699: every counterexample has `n ≤ j²`, an `i = 3` bound and an `i ≥ 4` reduction

Target: `Erdos699.erdos_699`, whose statement is
`True ↔ ∀ n i j, 1 ≤ i → i < j → j ≤ n / 2 →
  ∃ p, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j)`.

A *counterexample* is `1 ≤ i < j ≤ n / 2` such that no prime `p ≥ i` divides
`g = gcd(C(n, i), C(n, j))`. This file confines the counterexamples.

* `le_sq_of_counterexample`: every counterexample has `n ≤ j²`. Erdős and Szekeres give
  `C(n, i) ∣ g · C(j, i)`, hence `g ≥ (n / j)^i`; if every prime factor of `g` is below `i` then
  `g ≤ n^{i/2}` (Kummer: `p^{v_p C(n, i)} ≤ n`, and at most `i / 2` primes lie below `i`).
  Use site: `erdos_699_iff_sq_le`, the target's right-hand side is equivalent to its restriction
  to `n ≤ j²`.
* `exclusion` (with `factorization_choose_le_maxVal`, `gcd_le_capProd`,
  `prime_le_of_counterexample`): a test that rules out a given `n` and `i` for every `j ≤ J`
  without evaluating `C(n, j)`.
* `I3.i3_bound`: every `i = 3` counterexample has `(n - 2)(n - 1)² < 18 j² (j - 1)²`, so
  `n < 18^{1/3} j^{4/3} + O(1)`. Use site: `erdos_699_three`.
* `reduction`, `false_of_seven_mul_card_le`, `seven_mul_card_primesBelow_le`: for `i ≥ 63` a
  counterexample has `n ≤ j^{7/5}` (use site: `erdos_699_of_large_i`); for `4 ≤ i < 63` the
  candidates with `j ≤ J` are reduced to a finite enumeration. `of_le_J` assembles the `i ≥ 4`,
  `j ≤ J` case from two computations taken as explicit hypotheses.

What remains open is `2j ≤ n ≤ j^{7/5}` for `i ≥ 63`, and unbounded `j` for `3 ≤ i < 63` outside
the `i = 3` range above. No finite computation covers either.
-/

namespace Contribution.Erdos699Reductions

open Finset

section Basic

/-
# Erdős Problem 699: every counterexample has `n ≤ j²`

Erdős Problem 699 asks whether for every `1 ≤ i < j ≤ n / 2` some prime `p ≥ i` divides
`g = gcd(C(n, i), C(n, j))`. This file proves that the answer is yes whenever `j² < n`.

The proof has three steps.

* `choose_dvd_gcd_mul`: the identity `C(n, j) C(j, i) = C(n, i) C(n - i, j - i)` gives
  `C(n, i) ∣ g · C(j, i)`, so `g ≥ C(n, i) / C(j, i)` (Erdős and Szekeres, 1978).
* `choose_mul_pow_le`: `C(n, i) / C(j, i) ≥ (n / j)^i`, in the form `C(j, i) n^i ≤ C(n, i) j^i`.
* `le_pow_card_of_dvd_choose`, `two_mul_card_le`: if every prime factor of `g` is below `i`,
  then `g ≤ n^c` with `2c ≤ i`. Each prime power `p^a ∥ g` satisfies `p^a ≤ n` because
  `v_p(C(n, i)) ≤ ⌊log_p n⌋` (Kummer), and there are at most `i / 2` primes below `i`.

Together, `n^i ≤ n^c j^i` with `2c ≤ i`, hence `n^i ≤ j^{2i}` and `n ≤ j²`.
-/



/-- For `j ≤ n`: `j(j-1)⋯(j-i+1) · n^i ≤ n(n-1)⋯(n-i+1) · j^i`. -/
theorem descFactorial_mul_pow_le {j n : ℕ} (hjn : j ≤ n) :
    ∀ i : ℕ, j.descFactorial i * n ^ i ≤ n.descFactorial i * j ^ i
  | 0 => by simp
  | i + 1 => by
    have ih := descFactorial_mul_pow_le hjn i
    have key : (j - i) * n ≤ (n - i) * j := by
      rw [Nat.sub_mul, Nat.sub_mul, Nat.mul_comm n j]
      exact Nat.sub_le_sub_left (Nat.mul_le_mul_left i hjn) _
    rw [Nat.descFactorial_succ, Nat.descFactorial_succ, pow_succ, pow_succ]
    calc (j - i) * j.descFactorial i * (n ^ i * n)
        = ((j - i) * n) * (j.descFactorial i * n ^ i) := by ring
      _ ≤ ((n - i) * j) * (n.descFactorial i * j ^ i) := Nat.mul_le_mul key ih
      _ = (n - i) * n.descFactorial i * (j ^ i * j) := by ring

/-- For `j ≤ n`: `C(j, i) · n^i ≤ C(n, i) · j^i`, i.e. `C(n, i) / C(j, i) ≥ (n / j)^i`. -/
theorem choose_mul_pow_le {i j n : ℕ} (hjn : j ≤ n) :
    j.choose i * n ^ i ≤ n.choose i * j ^ i := by
  have h := descFactorial_mul_pow_le hjn i
  rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_factorial_mul_choose,
    Nat.mul_assoc, Nat.mul_assoc] at h
  exact Nat.le_of_mul_le_mul_left h (Nat.factorial_pos i)

/-- The identity `C(n, j) C(j, i) = C(n, i) C(n - i, j - i)` gives
`C(n, i) ∣ gcd(C(n, i), C(n, j)) · C(j, i)` (Erdős and Szekeres). -/
theorem choose_dvd_gcd_mul {n i j : ℕ} (hij : i ≤ j) :
    n.choose i ∣ Nat.gcd (n.choose i) (n.choose j) * j.choose i := by
  rw [← Nat.gcd_mul_right]
  refine Nat.dvd_gcd (Nat.dvd_mul_right _ _) ?_
  rw [Nat.choose_mul (n := n) hij]
  exact Nat.dvd_mul_right _ _

/-- A divisor `g` of `C(n, i)`, with `i ≤ n`, is at most `n ^ ω(g)`, because
`p ^ v_p(C(n, i)) ≤ n` for every prime `p` (Kummer). -/
theorem le_pow_card_of_dvd_choose {g n i : ℕ} (hn : n ≠ 0) (hg : g ≠ 0) (hin : i ≤ n)
    (hdvd : g ∣ n.choose i) : g ≤ n ^ g.primeFactors.card := by
  have hc : n.choose i ≠ 0 := (Nat.choose_pos hin).ne'
  calc g = g.factorization.prod (fun p k => p ^ k) := (Nat.prod_factorization_pow_eq_self hg).symm
    _ = ∏ p ∈ g.primeFactors, p ^ g.factorization p := by
        rw [Finsupp.prod, Nat.support_factorization]
    _ ≤ ∏ _p ∈ g.primeFactors, n := by
        refine Finset.prod_le_prod' (fun p hp => ?_)
        have hp' : p.Prime := Nat.prime_of_mem_primeFactors hp
        calc p ^ g.factorization p ≤ p ^ (n.choose i).factorization p :=
              Nat.pow_le_pow_right hp'.pos ((Nat.factorization_le_iff_dvd hg hc).2 hdvd p)
          _ ≤ p ^ Nat.log p n := Nat.pow_le_pow_right hp'.pos Nat.factorization_choose_le_log
          _ ≤ n := Nat.pow_log_le_self p hn
    _ = n ^ g.primeFactors.card := Finset.prod_const n

/-- A set of primes below `i` has at most `i / 2` elements: `p ↦ (p - 1) / 2` is injective on
primes and maps those below `i` into `[0, i / 2)`. -/
theorem two_mul_card_le {s : Finset ℕ} {i : ℕ} (hs : ∀ p ∈ s, p.Prime ∧ p < i) :
    2 * s.card ≤ i := by
  have h : s.card ≤ (Finset.range (i / 2)).card := by
    refine Finset.card_le_card_of_injOn (fun p => (p - 1) / 2) ?_ ?_
    · intro p hp
      have hp' : p ∈ s := by simpa using hp
      obtain ⟨hpp, hpi⟩ := hs p hp'
      have := hpp.two_le
      simp only [Finset.coe_range, Set.mem_Iio]
      omega
    · intro p hp q hq hpq
      have hp' : p ∈ s := by simpa using hp
      have hq' : q ∈ s := by simpa using hq
      obtain ⟨hpp, -⟩ := hs p hp'
      obtain ⟨hqp, -⟩ := hs q hq'
      have h2p := hpp.two_le
      have h2q := hqp.two_le
      have hop := hpp.eq_two_or_odd
      have hoq := hqp.eq_two_or_odd
      simp only at hpq
      omega
  simp only [Finset.card_range] at h
  omega

/-- If no prime `p ≥ i` divides `gcd(C(n, i), C(n, j))`, with `1 ≤ i < j ≤ n / 2`, then
`n ≤ j²`. -/
theorem le_sq_of_counterexample {n i j : ℕ} (hi : 1 ≤ i) (hij : i < j) (hjn : j ≤ n / 2)
    (hcon : ∀ p : ℕ, p.Prime → i ≤ p → ¬ p ∣ Nat.gcd (n.choose i) (n.choose j)) :
    n ≤ j ^ 2 := by
  have hjn' : j ≤ n := le_trans hjn (Nat.div_le_self n 2)
  have hin : i ≤ n := by omega
  have hn0 : n ≠ 0 := by omega
  have hnpos : 0 < n := Nat.pos_of_ne_zero hn0
  have hA : 0 < n.choose i := Nat.choose_pos hin
  have hB : 0 < j.choose i := Nat.choose_pos hij.le
  set g := Nat.gcd (n.choose i) (n.choose j) with hg_def
  have hg0 : g ≠ 0 := (Nat.gcd_pos_of_pos_left _ hA).ne'
  -- `C(n, i) ≤ g · C(j, i)`
  have h1 : n.choose i ≤ g * j.choose i :=
    Nat.le_of_dvd (Nat.mul_pos (Nat.pos_of_ne_zero hg0) hB) (choose_dvd_gcd_mul hij.le)
  -- `g ≤ n ^ c` with `2c ≤ i`, since every prime factor of `g` is below `i`
  have h3 : g ≤ n ^ g.primeFactors.card :=
    le_pow_card_of_dvd_choose hn0 hg0 hin (Nat.gcd_dvd_left _ _)
  have hc : 2 * g.primeFactors.card ≤ i := by
    refine two_mul_card_le (fun p hp => ⟨Nat.prime_of_mem_primeFactors hp, ?_⟩)
    by_contra hpi
    exact hcon p (Nat.prime_of_mem_primeFactors hp) (not_lt.1 hpi)
      (Nat.dvd_of_mem_primeFactors hp)
  set c := g.primeFactors.card
  -- `C(j, i) · n^i ≤ C(n, i) · j^i`
  have h2 := choose_mul_pow_le (i := i) hjn'
  have h4 : j.choose i * n ^ i ≤ j.choose i * (n ^ c * j ^ i) :=
    calc j.choose i * n ^ i ≤ n.choose i * j ^ i := h2
      _ ≤ g * j.choose i * j ^ i := Nat.mul_le_mul_right _ h1
      _ ≤ n ^ c * j.choose i * j ^ i := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h3)
      _ = j.choose i * (n ^ c * j ^ i) := by ring
  have h5 : n ^ i ≤ n ^ c * j ^ i := Nat.le_of_mul_le_mul_left h4 hB
  have h6 : n ^ i * n ^ i ≤ n ^ i * (j ^ 2) ^ i :=
    calc n ^ i * n ^ i ≤ (n ^ c * j ^ i) * (n ^ c * j ^ i) := Nat.mul_le_mul h5 h5
      _ = n ^ (2 * c) * (j ^ 2) ^ i := by ring
      _ ≤ n ^ i * (j ^ 2) ^ i := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hnpos hc)
  have h7 : n ^ i ≤ (j ^ 2) ^ i := Nat.le_of_mul_le_mul_left h6 (Nat.pow_pos hnpos)
  exact (Nat.pow_le_pow_iff_left (by omega)).1 h7

/-- Erdős Problem 699 holds whenever `j² < n`. -/
theorem of_sq_lt :
    ∀ n i j : ℕ, 1 ≤ i → i < j → j ≤ n / 2 → j ^ 2 < n →
      ∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (Nat.choose n i) (Nat.choose n j) := by
  intro n i j hi hij hjn hsq
  by_contra hcon
  simp only [not_exists, not_and] at hcon
  have := le_sq_of_counterexample hi hij hjn hcon
  omega

end Basic

section Exclusion

/-
# Erdős Problem 699: the exclusion test behind the `n ≤ j^{3/2}` sharpening

Write `g = gcd(C(n, i), C(n, j))`. A counterexample is `1 ≤ i < j ≤ n / 2` with no prime `p ≥ i`
dividing `g`. This file proves the two facts used to rule out candidate values of `n`, and the
test that combines them.

* `factorization_choose_le_maxVal` (exponent cap): `v_p(C(n, i)) ≤ a_p(n, i)`, where
  `a_p(n, i) = max_{k < i} v_p(n - k)`. By Kummer, a borrow at position `e` when subtracting `i`
  from `n` in base `p` forces `n mod p^e < i`, so `p^e ∣ n - k` for `k = n mod p^e < i`.
* `gcd_le_capProd`: in a counterexample, `g ≤ G(n, i) = ∏_{p < i prime} p^{a_p(n, i)}`.
* `prime_le_of_counterexample` (smoothness): in a counterexample, every prime factor of
  `n (n - 1) ⋯ (n - i + 1)` is at most `j`.
* `exclusion`: if `C(n, i) > G(n, i) · C(J, i)`, or some `n - k` with `k < i` has a prime factor
  above `J`, then no `j ≤ J` gives a counterexample with this `n` and `i`.

The finite enumeration of candidate `n` (a Chinese-remainder argument on the largest prime powers
in `G(n, i)`) and the check of each candidate are computations outside this file.
-/




/-- `a_p(n, i) = max_{k < i} v_p(n - k)`. -/
def maxVal (p n i : ℕ) : ℕ := (range i).sup fun k => (n - k).factorization p

/-- `G(n, i) = ∏_{p < i, p prime} p ^ a_p(n, i)`. -/
def capProd (n i : ℕ) : ℕ := ∏ p ∈ (range i).filter Nat.Prime, p ^ maxVal p n i

/-- A borrow at position `e` when subtracting `i` from `n` in base `p` gives `e ≤ a_p(n, i)`. -/
theorem le_maxVal_of_carry {p n i e : ℕ} (hp : p.Prime) (hin : i ≤ n)
    (hcarry : p ^ e ≤ i % p ^ e + (n - i) % p ^ e) : e ≤ maxVal p n i := by
  set q := p ^ e with hq
  have hq0 : 0 < q := pow_pos hp.pos e
  have h1 : i % q < q := Nat.mod_lt _ hq0
  have h2 : (n - i) % q < q := Nat.mod_lt _ hq0
  have hsum : n % q = (i % q + (n - i) % q) % q := by
    rw [← Nat.add_mod]
    congr 1
    omega
  have h3 : (i % q + (n - i) % q) % q = i % q + (n - i) % q - q := by
    rw [Nat.mod_eq_sub_mod hcarry, Nat.mod_eq_of_lt (by omega)]
  have h4 : i % q ≤ i := Nat.mod_le _ _
  have hlt : n % q < i := by omega
  have hdvd : q ∣ n - n % q := Nat.dvd_sub_mod n
  have hne : n - n % q ≠ 0 := by omega
  have hle : e ≤ (n - n % q).factorization p := (hp.pow_dvd_iff_le_factorization hne).1 hdvd
  exact le_trans hle (le_sup (f := fun k => (n - k).factorization p) (mem_range.2 hlt))

/-- Exponent cap: `v_p(C(n, i)) ≤ a_p(n, i) = max_{k < i} v_p(n - k)`. -/
theorem factorization_choose_le_maxVal {p n i : ℕ} (hp : p.Prime) (hin : i ≤ n) :
    (n.choose i).factorization p ≤ maxVal p n i := by
  have := Fact.mk hp
  rw [Nat.factorization_def _ hp, padicValNat_choose (b := Nat.log p n + 1) hin (Nat.lt_succ_self _)]
  calc _ ≤ #(Ico 1 (maxVal p n i + 1)) := by
        apply card_le_card
        intro e he
        simp only [mem_filter, mem_Ico] at he ⊢
        exact ⟨he.1.1, Nat.lt_succ_of_le (le_maxVal_of_carry hp hin he.2)⟩
    _ = maxVal p n i := by simp

/-- In a counterexample, `gcd(C(n, i), C(n, j)) ≤ G(n, i)`. -/
theorem gcd_le_capProd {n i j : ℕ} (hin : i ≤ n)
    (hcon : ∀ p : ℕ, p.Prime → i ≤ p → ¬ p ∣ Nat.gcd (n.choose i) (n.choose j)) :
    Nat.gcd (n.choose i) (n.choose j) ≤ capProd n i := by
  set g := Nat.gcd (n.choose i) (n.choose j) with hg_def
  have hc : n.choose i ≠ 0 := (Nat.choose_pos hin).ne'
  have hg : g ≠ 0 := (Nat.gcd_pos_of_pos_left _ (Nat.choose_pos hin)).ne'
  have hsub : g.primeFactors ⊆ (range i).filter Nat.Prime := by
    intro p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    simp only [mem_filter, mem_range]
    refine ⟨?_, hpp⟩
    by_contra h
    exact hcon p hpp (not_lt.1 h) (Nat.dvd_of_mem_primeFactors hp)
  calc g = g.factorization.prod (fun p k => p ^ k) := (Nat.prod_factorization_pow_eq_self hg).symm
    _ = ∏ p ∈ g.primeFactors, p ^ g.factorization p := by
        rw [Finsupp.prod, Nat.support_factorization]
    _ ≤ ∏ p ∈ g.primeFactors, p ^ maxVal p n i := by
        refine Finset.prod_le_prod' (fun p hp => ?_)
        have hpp := Nat.prime_of_mem_primeFactors hp
        refine Nat.pow_le_pow_right hpp.pos ?_
        exact le_trans ((Nat.factorization_le_iff_dvd hg hc).2 (Nat.gcd_dvd_left _ _) p)
          (factorization_choose_le_maxVal hpp hin)
    _ ≤ capProd n i := by
        unfold capProd
        refine Finset.prod_le_prod_of_subset_of_one_le' hsub (fun p hp _ => ?_)
        exact Nat.one_le_pow _ _ (mem_filter.1 hp).2.pos

/-- If a prime `p > m` divides `n - k` with `k < m`, then `p ∣ C(n, m)`. -/
theorem prime_dvd_choose_of_dvd_sub {p n m k : ℕ} (hp : p.Prime) (hpm : m < p) (hkm : k < m)
    (hdvd : p ∣ n - k) : p ∣ n.choose m := by
  have h1 : p ∣ n.descFactorial m := by
    rw [Nat.descFactorial_eq_prod_range]
    exact hdvd.trans (dvd_prod_of_mem _ (mem_range.2 hkm))
  rw [Nat.descFactorial_eq_factorial_mul_choose] at h1
  rcases (Nat.Prime.dvd_mul hp).1 h1 with h | h
  · exact absurd ((hp.dvd_factorial).1 h) (by omega)
  · exact h

/-- Smoothness: in a counterexample, every prime factor of `n - k` with `k < i` is at most `j`. -/
theorem prime_le_of_counterexample {n i j k p : ℕ} (hij : i < j)
    (hcon : ∀ q : ℕ, q.Prime → i ≤ q → ¬ q ∣ Nat.gcd (n.choose i) (n.choose j))
    (hk : k < i) (hp : p.Prime) (hdvd : p ∣ n - k) : p ≤ j := by
  by_contra h
  push Not at h
  exact hcon p hp (by omega)
    (Nat.dvd_gcd (prime_dvd_choose_of_dvd_sub hp (by omega) hk hdvd)
      (prime_dvd_choose_of_dvd_sub hp h (by omega) hdvd))

/-- **Exclusion test.** Fix `n`, `i ≥ 1` and a bound `J`. If `C(n, i) > G(n, i) · C(J, i)`, or
some `n - k` with `k < i` has a prime factor above `J`, then Erdős Problem 699 holds for this `n`,
this `i` and every `j` with `i < j ≤ n / 2` and `j ≤ J`. -/
theorem exclusion {n i J : ℕ} (_hi : 1 ≤ i)
    (hexcl : capProd n i * J.choose i < n.choose i ∨
      ∃ k < i, ∃ p : ℕ, p.Prime ∧ p ∣ n - k ∧ J < p) :
    ∀ j : ℕ, i < j → j ≤ n / 2 → j ≤ J →
      ∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (Nat.choose n i) (Nat.choose n j) := by
  intro j hij hjn hjJ
  by_contra hcon
  simp only [not_exists, not_and] at hcon
  have hin : i ≤ n := by omega
  rcases hexcl with h | ⟨k, hk, p, hp, hdvd, hJp⟩
  · have hB : 0 < j.choose i := Nat.choose_pos hij.le
    have hg0 : 0 < Nat.gcd (n.choose i) (n.choose j) :=
      Nat.gcd_pos_of_pos_left _ (Nat.choose_pos hin)
    have h1 : n.choose i ≤ Nat.gcd (n.choose i) (n.choose j) * j.choose i :=
      Nat.le_of_dvd (Nat.mul_pos hg0 hB) (choose_dvd_gcd_mul hij.le)
    have h2 := gcd_le_capProd hin hcon
    have h3 : j.choose i ≤ J.choose i := Nat.choose_le_choose i hjJ
    have h4 : n.choose i ≤ capProd n i * J.choose i := h1.trans (Nat.mul_le_mul h2 h3)
    omega
  · have := prime_le_of_counterexample hij hcon hk hp hdvd
    omega

end Exclusion

section I3

/-
# Erdős #699, the case i = 3

Every i = 3 counterexample (3 < j, 2j ≤ n, gcd(C(n,3), C(n,j)) has no prime factor other than 2)
satisfies `(n - 2) * (n - 1)^2 < 18 * j^2 * (j - 1)^2`.

Proof (found with Fable, 9 Dec 2026; hand-checked; this file machine-checks it):
* digit lemma (Kummer): if `q^α ∣ n - k`, `k < q^α`, `q ∤ C(n,j)` then `j mod q^α ≤ k`;
* `cpart x` = `x` with all factors 2 removed and a lone factor 3 removed; then
  `cpart n ∣ j`, `cpart (n-1) ∣ j(j-1)`, `cpart (n-2) ∣ j(j-1)(j-2)`;
* Lemma 1: `4 ∣ n`; Lemma 3: with `K = j(j-1)/cpart(n-1)`, `cpart(n-2) ∣ K(K - 2t)`, and the
  three cases `K > 2t`, `K = 2t`, `K < 2t`.
-/



namespace I3

/- ### Digit lemma -/

/-- **Digit lemma.** If `q^α ∣ n - k` with `k < q^α` and `q ∤ C(n, j)`, then `j mod q^α ≤ k`. -/
theorem digit_lemma {q α n k j : ℕ} (hq : q.Prime) (hkn : k ≤ n) (hk : k < q ^ α)
    (hdvd : q ^ α ∣ n - k) (hjn : j ≤ n) (hnd : ¬ q ∣ n.choose j) : j % q ^ α ≤ k := by
  have : Fact q.Prime := ⟨hq⟩
  by_contra hlt
  push Not at hlt
  have hα : 1 ≤ α := by
    rcases Nat.eq_zero_or_pos α with h | h
    · subst h; simp only [pow_zero, Nat.mod_one] at hlt; omega
    · exact h
  set M := q ^ α with hM
  have hMpos : 0 < M := pos_of_gt hk
  have hnmod : n % M = k := by
    calc n % M = ((n - k) + k) % M := by rw [Nat.sub_add_cancel hkn]
      _ = k := by rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd hdvd, zero_add, Nat.mod_mod,
                      Nat.mod_eq_of_lt hk]
  have hcarry : M ≤ j % M + (n - j) % M := by
    by_contra hsmall
    push Not at hsmall
    have hsum : (j % M + (n - j) % M) % M = n % M := by
      rw [← Nat.add_mod, Nat.add_sub_of_le hjn]
    rw [Nat.mod_eq_of_lt hsmall, hnmod] at hsum
    omega
  have hb : Nat.log q n < max (Nat.log q n + 1) (α + 1) :=
    lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)
  have hval := padicValNat_choose (p := q) (n := n) (k := j) hjn hb
  have hpos : 1 ≤ padicValNat q (n.choose j) := by
    rw [hval]
    apply Finset.card_pos.mpr
    refine ⟨α, ?_⟩
    simp only [mem_filter, mem_Ico]
    exact ⟨⟨hα, lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _)⟩, hcarry⟩
  exact hnd (dvd_of_one_le_padicValNat hpos)

/- ### The constrained part `cpart` -/

/-- `1` when `3` divides `x` exactly once, else `0`. -/
def e3 (x : ℕ) : ℕ := if x.factorization 3 = 1 then 1 else 0

/-- `x` with every factor 2 removed, and the factor 3 removed when `3 ∥ x`. -/
def cpart (x : ℕ) : ℕ := (x / 2 ^ x.factorization 2) / 3 ^ e3 x

lemma e3_le (x : ℕ) : e3 x ≤ 1 := by unfold e3; split_ifs <;> omega

lemma three_dvd_of_e3 {x : ℕ} (h : e3 x = 1) : 3 ∣ x := by
  unfold e3 at h
  split_ifs at h with h1
  · exact Nat.dvd_of_factorization_pos (by omega)

lemma not_nine_dvd_of_e3 {x : ℕ} (hx : x ≠ 0) (h : e3 x = 1) : ¬ 9 ∣ x := by
  unfold e3 at h
  split_ifs at h with h1
  intro h9
  have : 2 ≤ x.factorization 3 :=
    (Nat.prime_three.pow_dvd_iff_le_factorization hx).mp (by norm_num; exact h9)
  omega

lemma e3_eq_zero_of_not_dvd {x : ℕ} (h : ¬ 3 ∣ x) : e3 x = 0 := by
  unfold e3
  rw [Nat.factorization_eq_zero_of_not_dvd h]
  simp

lemma three_pow_e3_dvd (x : ℕ) : 3 ^ e3 x ∣ x / 2 ^ x.factorization 2 := by
  by_cases h : e3 x = 1
  · rw [h, pow_one]
    exact Nat.dvd_ordCompl_of_dvd_not_dvd (three_dvd_of_e3 h) (by norm_num)
  · have : e3 x = 0 := by have := e3_le x; omega
    rw [this, pow_zero]; exact one_dvd _

lemma cpart_mul (x : ℕ) : cpart x * 3 ^ e3 x = x / 2 ^ x.factorization 2 :=
  Nat.div_mul_cancel (three_pow_e3_dvd x)

lemma decomp (x : ℕ) : 2 ^ x.factorization 2 * 3 ^ e3 x * cpart x = x := by
  rw [mul_assoc, mul_comm (3 ^ e3 x), cpart_mul]
  exact Nat.ordProj_mul_ordCompl_eq_self x 2

lemma cpart_dvd (x : ℕ) : cpart x ∣ x :=
  ⟨2 ^ x.factorization 2 * 3 ^ e3 x, by rw [mul_comm]; exact (decomp x).symm⟩

lemma cpart_ne_zero {x : ℕ} (hx : x ≠ 0) : cpart x ≠ 0 := by
  intro h0
  have := decomp x
  rw [h0, mul_zero] at this
  exact hx this.symm

lemma cpart_odd {x : ℕ} (hx : x ≠ 0) : ¬ 2 ∣ cpart x := by
  intro h2
  have h : 2 ∣ x / 2 ^ x.factorization 2 := by
    rw [← cpart_mul]; exact Dvd.dvd.mul_right h2 _
  exact Nat.not_dvd_ordCompl Nat.prime_two hx h

/-- If `3` divides `cpart x` then `3 ∤∥ x`, i.e. `9 ∣ x`. -/
lemma nine_dvd_of_three_dvd_cpart {x : ℕ} (hx : x ≠ 0) (h3 : 3 ∣ cpart x) : 9 ∣ x := by
  have hx3 : 3 ∣ x := h3.trans (cpart_dvd x)
  have hpos : 0 < x.factorization 3 := Nat.prime_three.factorization_pos_of_dvd hx hx3
  by_cases h1 : x.factorization 3 = 1
  · exfalso
    have he : e3 x = 1 := by unfold e3; simp [h1]
    -- then cpart x * 3 divides x / 2^v2 x, so 9 ∣ x
    have h9 : 9 ∣ x := by
      have : 3 * 3 ∣ cpart x * 3 ^ e3 x := by rw [he, pow_one]; exact Nat.mul_dvd_mul_right h3 3
      rw [cpart_mul] at this
      exact (by norm_num : (9:ℕ) = 3 * 3) ▸ this.trans (Nat.div_dvd_of_dvd (Nat.ordProj_dvd x 2))
    exact not_nine_dvd_of_e3 hx he h9
  · have : 2 ≤ x.factorization 3 := by omega
    have := (Nat.prime_three.pow_dvd_iff_le_factorization hx).mpr this
    simpa using this

lemma prime_dvd_cpart {q x : ℕ} (hq : q.Prime) (h5 : 5 ≤ q) (hqx : q ∣ x) : q ∣ cpart x := by
  rw [← decomp x] at hqx
  rcases (Nat.Prime.dvd_mul hq).mp hqx with h | h
  · exfalso
    rcases (Nat.Prime.dvd_mul hq).mp h with h' | h'
    · have := Nat.prime_two.eq_one_or_self_of_dvd q (hq.dvd_of_dvd_pow h') ; omega
    · have := Nat.prime_three.eq_one_or_self_of_dvd q (hq.dvd_of_dvd_pow h') ; omega
  · exact h

lemma cpart_eq_self {x : ℕ} (h2 : ¬ 2 ∣ x) (h3 : ¬ 3 ∣ x) : cpart x = x := by
  unfold cpart
  rw [e3_eq_zero_of_not_dvd h3, Nat.factorization_eq_zero_of_not_dvd h2]
  simp

/- ### `q ∣ C(n,3)` -/

lemma choose_three_mul (n : ℕ) : n.choose 3 * 6 = n * (n - 1) * (n - 2) := by
  have h := Nat.descFactorial_eq_factorial_mul_choose n 3
  simp [Nat.descFactorial_succ, Nat.factorial] at h
  linarith

lemma prime_dvd_choose_three {q n k : ℕ} (hq : q.Prime) (hk : k ≤ 2) (hkn : k ≤ n)
    (hx : q ∣ n - k) (h5 : 5 ≤ q ∨ (q = 3 ∧ 9 ∣ n - k)) : q ∣ n.choose 3 := by
  have hprod : n - k ∣ n * (n - 1) * (n - 2) := by
    interval_cases k
    · simp only [Nat.sub_zero]; exact ⟨(n - 1) * (n - 2), by ring⟩
    · exact ⟨n * (n - 2), by ring⟩
    · exact ⟨n * (n - 1), by ring⟩
  rcases h5 with h5 | ⟨rfl, h9⟩
  · have h6 : q ∣ n.choose 3 * 6 := by rw [choose_three_mul]; exact hx.trans hprod
    rcases (Nat.Prime.dvd_mul hq).mp h6 with h | h
    · exact h
    · have hq6 := Nat.le_of_dvd (by norm_num) h
      interval_cases q
      · norm_num at h
      · norm_num at hq
  · have h9' : 3 * 3 ∣ n.choose 3 * 2 * 3 := by
      have : 9 ∣ n.choose 3 * 6 := by rw [choose_three_mul]; exact h9.trans hprod
      simpa [mul_assoc] using this
    have := Nat.dvd_of_mul_dvd_mul_right (by norm_num) h9'
    rcases (Nat.Prime.dvd_mul Nat.prime_three).mp this with h | h
    · exact h
    · norm_num at h

/- ### The low-digit divisibilities -/

lemma cpart_dvd_prod {n j k : ℕ} (hk : k ≤ 2) (hkj : k < j) (hjn : j ≤ n)
    (hg : ∀ p : ℕ, p.Prime → p ∣ Nat.gcd (n.choose 3) (n.choose j) → p = 2) :
    cpart (n - k) ∣ ∏ r ∈ range (k + 1), (j - r) := by
  have hx : n - k ≠ 0 := by omega
  have hP : ∏ r ∈ range (k + 1), (j - r) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun r hr => by simp only [mem_range] at hr; omega)
  rw [← Nat.factorization_le_iff_dvd (cpart_ne_zero hx) hP]
  intro q
  by_cases hq : q.Prime
  swap
  · simp [Nat.factorization_eq_zero_of_not_prime _ hq]
  set α := (cpart (n - k)).factorization q with hαdef
  rcases Nat.eq_zero_or_pos α with h0 | hα
  · rw [h0]; exact Nat.zero_le _
  have hqc : q ∣ cpart (n - k) := Nat.dvd_of_factorization_pos (by omega)
  have hq2 : q ≠ 2 := by rintro rfl; exact cpart_odd hx hqc
  have hqα : q ^ α ∣ n - k := (Nat.ordProj_dvd (cpart (n - k)) q).trans (cpart_dvd _)
  have hq3 : 3 ≤ q := by have := hq.two_le; omega
  have hcase : 5 ≤ q ∨ (q = 3 ∧ 9 ∣ n - k) := by
    by_cases h3 : q = 3
    · right; subst h3; exact ⟨rfl, nine_dvd_of_three_dvd_cpart hx hqc⟩
    · left
      have h4 : q ≠ 4 := by rintro rfl; exact absurd hq (by norm_num)
      omega
  have hqC : q ∣ n.choose 3 :=
    prime_dvd_choose_three hq hk (by omega) (hqc.trans (cpart_dvd _)) hcase
  have hnd : ¬ q ∣ n.choose j := fun h => hq2 (hg q hq (Nat.dvd_gcd hqC h))
  have hkα : k < q ^ α := by
    have : q ≤ q ^ α := Nat.le_self_pow (by omega) q
    omega
  have hd := digit_lemma hq (by omega) hkα hqα hjn hnd
  have hdvdP : q ^ α ∣ ∏ r ∈ range (k + 1), (j - r) := by
    have hmem : j % q ^ α ∈ range (k + 1) := Finset.mem_range.mpr (by omega)
    exact (Nat.dvd_sub_mod j).trans (Finset.dvd_prod_of_mem _ hmem)
  exact (hq.pow_dvd_iff_le_factorization hP).mp hdvdP

/- ### Small helpers -/

lemma fact2_eq_zero {x : ℕ} (h : ¬ 2 ∣ x) : x.factorization 2 = 0 :=
  Nat.factorization_eq_zero_of_not_dvd h

lemma fact2_eq_one {x : ℕ} (hx : x ≠ 0) (h2 : 2 ∣ x) (h4 : ¬ 4 ∣ x) : x.factorization 2 = 1 := by
  have h1 : 1 ≤ x.factorization 2 :=
    (Nat.prime_two.pow_dvd_iff_le_factorization (k := 1) hx).mp (by simpa using h2)
  have h2' : ¬ 2 ≤ x.factorization 2 := fun h =>
    h4 (by simpa using (Nat.prime_two.pow_dvd_iff_le_factorization (k := 2) hx).mpr h)
  omega

/-- For odd `x`: `3^(e3 x) * cpart x = x`. -/
lemma decomp_odd {x : ℕ} (h : ¬ 2 ∣ x) : 3 ^ e3 x * cpart x = x := by
  have := decomp x
  rwa [fact2_eq_zero h, pow_zero, one_mul] at this

/-- For `x ≡ 2 mod 4`: `2 * 3^(e3 x) * cpart x = x`. -/
lemma decomp_two {x : ℕ} (hx : x ≠ 0) (h2 : 2 ∣ x) (h4 : ¬ 4 ∣ x) :
    2 * 3 ^ e3 x * cpart x = x := by
  have := decomp x
  rwa [fact2_eq_one hx h2 h4, pow_one] at this

lemma e3_cases (x : ℕ) : e3 x = 0 ∨ e3 x = 1 := by have := e3_le x; omega

/- ### Lemma 1: `4 ∣ n` -/

/-- `j = n/2` is impossible. -/
lemma not_half {n j : ℕ} (hj : 3 < j) (hn : n = 2 * j) (L1 : cpart (n - 1) ∣ j * (j - 1)) : False := by
  have hodd : ¬ 2 ∣ n - 1 := by omega
  have hc1 : cpart (n - 1) ∣ (2 * j - 1) * (2 * j - 1) := by
    have : n - 1 = 2 * j - 1 := by omega
    rw [← this]; exact Dvd.dvd.mul_right (cpart_dvd _) _
  have hid : (2 * j - 1) * (2 * j - 1) = 4 * (j * (j - 1)) + 1 := by
    have h1 : 1 ≤ j := by omega
    have h2 : 1 ≤ 2 * j := by omega
    zify [h1, h2]; ring
  rw [hid] at hc1
  have h1 : cpart (n - 1) ∣ 1 := (Nat.dvd_add_right (Dvd.dvd.mul_left L1 4)).mp hc1
  have hc : cpart (n - 1) = 1 := Nat.eq_one_of_dvd_one h1
  have hd := decomp_odd hodd
  rw [hc, mul_one] at hd
  rcases e3_cases (n - 1) with h | h <;> rw [h] at hd <;> norm_num at hd <;> omega

/-- `(a*j - b) ∣ j(j-1)` (or `j(j-1)(j-2)`) with the identities below forces `j` small. -/
lemma lemma1 {n j : ℕ} (hj : 3 < j) (hjn : 2 * j ≤ n) (L0 : cpart n ∣ j)
    (L1 : cpart (n - 1) ∣ j * (j - 1)) (L2 : cpart (n - 2) ∣ j * (j - 1) * (j - 2)) : 4 ∣ n := by
  by_contra h4
  have hn0 : n ≠ 0 := by omega
  have hc0 : cpart n ≤ j := Nat.le_of_dvd (by omega) L0
  obtain ⟨u, hu⟩ := L0
  by_cases h2 : 2 ∣ n
  · -- n ≡ 2 mod 4
    have hd := decomp_two hn0 h2 h4
    have hu1 : 1 ≤ u := by
      rcases Nat.eq_zero_or_pos u with h | h
      · rw [h, mul_zero] at hu; omega
      · exact h
    rcases e3_cases n with he | he <;> rw [he] at hd <;> norm_num at hd
    · -- n = 2c, j = c u, 2j ≤ n forces u = 1, so n = 2j
      have : u ≤ 1 := by nlinarith
      have hu' : u = 1 := by omega
      subst hu'
      exact not_half hj (by omega) L1
    · -- n = 6c, j = c u with u ∈ {1, 2, 3}
      have : u ≤ 3 := by nlinarith
      interval_cases u
      · -- n = 6j
        have hn : n = 6 * j := by omega
        have hc : cpart (n - 1) = 6 * j - 1 := by
          rw [hn, cpart_eq_self (by omega) (by omega)]
        rw [hc] at L1
        have hid : (6 * j - 1) * (6 * j - 5) = 36 * (j * (j - 1)) + 5 := by
          have h1 : 1 ≤ j := by omega
          have h5 : 5 ≤ 6 * j := by omega
          zify [h1, h5, (by omega : 1 ≤ 6 * j)]; ring
        have h5 : 6 * j - 1 ∣ 5 :=
          (Nat.dvd_add_right (Dvd.dvd.mul_left L1 36)).mp (hid ▸ Dvd.intro _ rfl)
        have := Nat.le_of_dvd (by norm_num) h5; omega
      · -- n = 3j
        have hn : n = 3 * j := by omega
        have hc : cpart (n - 1) = 3 * j - 1 := by
          rw [hn, cpart_eq_self (by omega) (by omega)]
        rw [hc] at L1
        have hid : (3 * j - 1) * (3 * j - 2) = 9 * (j * (j - 1)) + 2 := by
          have h1 : 1 ≤ j := by omega
          zify [h1, (by omega : 2 ≤ 3 * j), (by omega : 1 ≤ 3 * j)]; ring
        have h5 : 3 * j - 1 ∣ 2 :=
          (Nat.dvd_add_right (Dvd.dvd.mul_left L1 9)).mp (hid ▸ Dvd.intro _ rfl)
        have := Nat.le_of_dvd (by norm_num) h5; omega
      · exact not_half hj (by omega) L1
  · -- n odd
    have hd := decomp_odd h2
    rcases e3_cases n with he | he <;> rw [he] at hd <;> norm_num at hd
    · -- cpart n = n > j
      omega
    · -- n = 3c, c ∣ j, 2j ≤ 3c, so j = c and n = 3j
      have hu1 : u = 1 := by
        rcases Nat.lt_or_ge u 2 with h | h
        · rcases Nat.eq_zero_or_pos u with h' | h'
          · rw [h', mul_zero] at hu; omega
          · omega
        · nlinarith
      subst hu1
      have hn : n = 3 * j := by omega
      have hc : cpart (n - 2) = 3 * j - 2 := by
        rw [hn, cpart_eq_self (by omega) (by omega)]
      rw [hc] at L2
      have hid : (3 * j - 2) * (9 * j ^ 2 - 21 * j + 4) + 8 = 27 * (j * (j - 1) * (j - 2)) := by
        have h1 : 1 ≤ j := by omega
        have h2 : 2 ≤ j := by omega
        have h21 : 21 * j ≤ 9 * j ^ 2 := by nlinarith
        zify [h1, h2, h21, (by omega : 2 ≤ 3 * j)]; ring
      have h8 : 3 * j - 2 ∣ 8 :=
        (Nat.dvd_add_right (Dvd.intro _ rfl)).mp (hid ▸ Dvd.dvd.mul_left L2 27)
      have := Nat.le_of_dvd (by norm_num) h8; omega

/- ### Main theorem -/

theorem i3_bound {n j : ℕ} (hj : 3 < j) (hjn : 2 * j ≤ n)
    (hg : ∀ p : ℕ, p.Prime → p ∣ Nat.gcd (n.choose 3) (n.choose j) → p = 2) :
    (n - 2) * (n - 1) ^ 2 < 18 * j ^ 2 * (j - 1) ^ 2 := by
  have hjn' : j ≤ n := by omega
  have L0 : cpart n ∣ j := by
    have := cpart_dvd_prod (k := 0) (by norm_num) (by omega) hjn' hg
    simpa using this
  have L1 : cpart (n - 1) ∣ j * (j - 1) := by
    have := cpart_dvd_prod (k := 1) (by norm_num) (by omega) hjn' hg
    simpa [Finset.prod_range_succ] using this
  have L2 : cpart (n - 2) ∣ j * (j - 1) * (j - 2) := by
    have := cpart_dvd_prod (k := 2) (by norm_num) (by omega) hjn' hg
    simpa [Finset.prod_range_succ, mul_assoc] using this
  have h4 : 4 ∣ n := lemma1 hj hjn L0 L1 L2
  -- structure of n - 1 and n - 2
  have hodd1 : ¬ 2 ∣ n - 1 := by omega
  have hd1 := decomp_odd hodd1
  have hd2 := decomp_two (x := n - 2) (by omega) (by omega) (by omega)
  set c1 := cpart (n - 1)
  set c2 := cpart (n - 2)
  set t := 3 ^ e3 (n - 1) with ht
  set s := 2 * 3 ^ e3 (n - 2) with hs
  have hst : s * t ^ 2 ≤ 18 := by
    rcases e3_cases (n - 1) with h1 | h1
    · rcases e3_cases (n - 2) with h2 | h2 <;> simp [hs, ht, h1, h2]
    · have h3 : 3 ∣ n - 1 := three_dvd_of_e3 h1
      have h2 : e3 (n - 2) = 0 := e3_eq_zero_of_not_dvd (by omega)
      simp [hs, ht, h1, h2]
  have htpos : 0 < t := by positivity
  have hc1pos : 0 < c1 := Nat.pos_of_ne_zero (cpart_ne_zero (by omega))
  have hc2pos : 0 < c2 := Nat.pos_of_ne_zero (cpart_ne_zero (by omega))
  obtain ⟨K, hK⟩ := L1
  -- hK : j * (j - 1) = c1 * K ; hd1 : t * c1 = n - 1 ; hd2 : s * c2 = n - 2
  have hKpos : 0 < K := by
    rcases Nat.eq_zero_or_pos K with h | h
    · rw [h, mul_zero] at hK
      have : 0 < j * (j - 1) := Nat.mul_pos (by omega) (by omega)
      omega
    · exact h
  -- integer versions
  have hj1 : 1 ≤ j := by omega
  have hj2 : 2 ≤ j := by omega
  have hn2 : 2 ≤ n := by omega
  have hKeqN : (n - 1) * K = t * (j * (j - 1)) := by rw [← hd1, hK]; ring
  have hn1 : 1 ≤ n := by omega
  have hc1dvd : c1 ∣ j * (j - 1) := ⟨K, hK⟩
  -- integer forms
  have hKZ : ((n : ℤ) - 1) * K = t * (j * ((j : ℤ) - 1)) := by
    have := congrArg (Nat.cast (R := ℤ)) hKeqN
    push_cast [Nat.cast_sub hn1, Nat.cast_sub hj1] at this
    linarith
  have hDZ : (n : ℤ) - 2 = s * c2 := by
    have := congrArg (Nat.cast (R := ℤ)) hd2
    push_cast [Nat.cast_sub hn2] at this
    linarith
  have hL2Z : (c2 : ℤ) ∣ (j : ℤ) * ((j : ℤ) - 1) * ((j : ℤ) - 2) := by
    have := Int.natCast_dvd_natCast.mpr L2
    push_cast [Nat.cast_sub hj1, Nat.cast_sub hj2] at this
    exact this
  have hdivZ : (c2 : ℤ) ∣ (K : ℤ) * ((K : ℤ) - 2 * t) := by
    have hid : (K : ℤ) * ((K : ℤ) - 2 * t) =
        (t : ℤ) ^ 2 * ((j : ℤ) + 1) * ((j : ℤ) * ((j : ℤ) - 1) * ((j : ℤ) - 2)) +
        ((n : ℤ) - 2) * (((n : ℤ) - 2) * (K : ℤ) ^ 2 - 2 * K * (t * (j * ((j : ℤ) - 1))) +
          2 * t * K) := by
      linear_combination
        (-((n : ℤ) - 2) * K + K + t * (j * ((j : ℤ) - 1)) - 2 * t) * hKZ
    rw [hid]
    apply dvd_add
    · exact Dvd.dvd.mul_left hL2Z _
    · exact Dvd.dvd.mul_right ⟨(s : ℤ), by rw [hDZ]; ring⟩ _
  have hstZ : (s : ℤ) * (t : ℤ) ^ 2 ≤ 18 := by exact_mod_cast hst
  have hspos : 0 < s := by positivity
  rcases lt_trichotomy K (2 * t) with hlt | heq | hgt
  · -- K < 2t: then n ≤ 20, and the four cases fail
    have hlt' : (K : ℤ) < 2 * t := by exact_mod_cast hlt
    have hKpos' : (0 : ℤ) < K := by exact_mod_cast hKpos
    have hle : (c2 : ℤ) ≤ (K : ℤ) * (2 * t - K) := by
      have hd' : (c2 : ℤ) ∣ (K : ℤ) * (2 * t - K) := by
        have : (K : ℤ) * (2 * t - K) = -((K : ℤ) * ((K : ℤ) - 2 * t)) := by ring
        rw [this]; exact (dvd_neg).mpr hdivZ
      exact Int.le_of_dvd (by nlinarith) hd'
    have hsmall : (c2 : ℤ) ≤ (t : ℤ) ^ 2 := by nlinarith [sq_nonneg ((t : ℤ) - K)]
    have hsmallN : c2 ≤ t ^ 2 := by exact_mod_cast hsmall
    have hn20 : n - 2 ≤ 18 := by
      rw [← hd2]; exact le_trans (Nat.mul_le_mul_left _ hsmallN) hst
    have key1 : ∀ q, q.Prime → 5 ≤ q → q ∣ n - 1 → q ∣ j * (j - 1) :=
      fun q hq h5 hd => (prime_dvd_cpart hq h5 hd).trans hc1dvd
    have key2 : ∀ q, q.Prime → 5 ≤ q → q ∣ n - 2 → q ∣ j * (j - 1) * (j - 2) :=
      fun q hq h5 hd => (prime_dvd_cpart hq h5 hd).trans L2
    have hcases : n = 8 ∨ n = 12 ∨ n = 16 ∨ n = 20 := by omega
    rcases hcases with hn | hn | hn | hn
    · have h7 := key1 7 (by norm_num) (by norm_num) (by rw [hn])
      have : j ≤ 4 := by omega
      interval_cases j; omega
    · have h11 := key1 11 (by norm_num) (by norm_num) (by rw [hn])
      have : j ≤ 6 := by omega
      interval_cases j <;> omega
    · have h5 := key1 5 (by norm_num) (by norm_num) (by rw [hn]; norm_num)
      have h7 := key2 7 (by norm_num) (by norm_num) (by rw [hn]; norm_num)
      have : j ≤ 8 := by omega
      interval_cases j <;> omega
    · have h19 := key1 19 (by norm_num) (by norm_num) (by rw [hn])
      have : j ≤ 10 := by omega
      interval_cases j <;> omega
  · -- K = 2t: j(j-1) = 2(n-1); then (j+1) ∣ 4s, and the finitely many cases fail
    have hj12 : j * (j - 1) = 2 * (n - 1) := by
      have h1 : t * (j * (j - 1)) = t * (2 * (n - 1)) := by rw [← hKeqN, heq]; ring
      exact Nat.eq_of_mul_eq_mul_left htpos h1
    have hfac : (j - 2) * (j + 1) = 2 * s * c2 := by
      have a := congrArg (Nat.cast (R := ℤ)) hj12
      push_cast [Nat.cast_sub hj1, Nat.cast_sub hn1] at a
      zify [hj2]
      linear_combination a + 2 * hDZ
    have hdvd1 : (j - 2) * (j + 1) ∣ (j - 2) * (2 * s * (j * (j - 1))) := by
      have := Nat.mul_dvd_mul_left (2 * s) L2
      rw [← hfac] at this
      have e : 2 * s * (j * (j - 1) * (j - 2)) = (j - 2) * (2 * s * (j * (j - 1))) := by ring
      rwa [e] at this
    have hdvd2 : j + 1 ∣ 2 * s * (j * (j - 1)) :=
      Nat.dvd_of_mul_dvd_mul_left (by omega) hdvd1
    have e2 : 2 * s * (j * (j - 1)) = (j + 1) * (2 * s * (j - 2)) + 4 * s := by
      zify [hj1, hj2]; ring
    rw [e2] at hdvd2
    have h4s : j + 1 ∣ 4 * s := (Nat.dvd_add_right (Dvd.intro _ rfl)).mp hdvd2
    rcases e3_cases (n - 2) with he | he
    · have hs2 : s = 2 := by simp [hs, he]
      rw [hs2] at h4s
      have := Nat.le_of_dvd (by norm_num) h4s
      have hj7 : j ≤ 7 := by omega
      interval_cases j <;> omega
    · have hs6 : s = 6 := by simp [hs, he]
      rw [hs6] at h4s
      have h9 : ¬ 9 ∣ n - 2 := not_nine_dvd_of_e3 (by omega) he
      have := Nat.le_of_dvd (by norm_num) h4s
      have hj23 : j ≤ 23 := by omega
      interval_cases j <;> omega
  · -- K > 2t: the main inequality
    have hgt' : (2 * t : ℤ) < K := by exact_mod_cast hgt
    have hpos : 0 < (K : ℤ) * ((K : ℤ) - 2 * t) := by
      apply mul_pos (by exact_mod_cast hKpos); linarith
    have hle : (c2 : ℤ) ≤ (K : ℤ) * ((K : ℤ) - 2 * t) := Int.le_of_dvd hpos hdivZ
    have htZ : (0 : ℤ) < t := by exact_mod_cast htpos
    have hlt : (c2 : ℤ) < (K : ℤ) ^ 2 := by nlinarith
    have hsZ : (0 : ℤ) < s := by exact_mod_cast hspos
    have hN1 : (0 : ℤ) < (n : ℤ) - 1 := by
      have : (8 : ℤ) ≤ n := by exact_mod_cast (show 8 ≤ n by omega)
      linarith
    zify [hn2, hn1, hj1]
    calc ((n : ℤ) - 2) * ((n : ℤ) - 1) ^ 2 = s * c2 * ((n : ℤ) - 1) ^ 2 := by rw [hDZ]
      _ < s * (K : ℤ) ^ 2 * ((n : ℤ) - 1) ^ 2 := by
          apply mul_lt_mul_of_pos_right _ (by positivity)
          exact mul_lt_mul_of_pos_left hlt hsZ
      _ = s * (t * (j * ((j : ℤ) - 1))) ^ 2 := by rw [← hKZ]; ring
      _ = (s * (t : ℤ) ^ 2) * ((j : ℤ) ^ 2 * ((j : ℤ) - 1) ^ 2) := by ring
      _ ≤ 18 * ((j : ℤ) ^ 2 * ((j : ℤ) - 1) ^ 2) := by
          apply mul_le_mul_of_nonneg_right hstZ; positivity
      _ = 18 * (j : ℤ) ^ 2 * ((j : ℤ) - 1) ^ 2 := by ring

end I3

end I3

section I4

/-
# Erdős #699, the cases i ≥ 4: reduction to a finite candidate check

Fix bounds `N` and `J` with `J^7 ≤ N^5`, so a counterexample with `j ≤ J` and `n > N` has
`n > j^(7/5)`. Write `S` for the primes below `i`, `s = #S`, and `G(n, i) = ∏_{p ∈ S} p^{a_p}`
(`capProd`), where `a_p = max_{k < i} v_p(n - k)` (`maxVal`).

* `pow_lt_capProd_pow`: such a counterexample has `n^(2i) < G^7`.
* `reduction`: for every set `R ⊆ S` of primes, each `p^{a_p}` with `p ∈ R` satisfies
  `1 ≤ a_p`, `p^{a_p} ≤ n` and `n mod p^{a_p} < i`, and `n^(2i) < (∏_{p ∈ R} p^{a_p})^7 · n^(7(s - #R))`.
  Also `n ≤ J²`. These are exactly the conditions the candidate enumeration (c/enum.c) lists.
* `false_of_seven_mul_card_le`: if `7s ≤ 2i` there is no such counterexample at all.
* `seven_mul_card_primesBelow_le`: `7s ≤ 2i` for every `i ≥ 63`, by a mod-210 sieve, the
  count `φ(210) = 48` per period and a finite check for `63 ≤ i < 273`.
* `of_le_J`: Erdős #699 holds for every `i ≥ 4` and `j ≤ J`, given two computations as
  hypotheses: the direct search for `n ≤ N`, and the candidate check for the finitely many `i`
  with `7s > 2i` (all of them below 63). Nothing else is assumed.
-/




/-- The exponent `a_p` is attained: `p^{a_p}` divides some `n - k` with `k < i`. -/
theorem exists_pow_maxVal_dvd {p n i : ℕ} (hi : 1 ≤ i) :
    ∃ k < i, p ^ maxVal p n i ∣ n - k := by
  obtain ⟨k, hk, hkeq⟩ := exists_mem_eq_sup (range i) ⟨0, mem_range.2 hi⟩
    (fun k => (n - k).factorization p)
  refine ⟨k, mem_range.1 hk, ?_⟩
  have h : maxVal p n i = (n - k).factorization p := hkeq
  rw [h]
  exact Nat.ordProj_dvd (n - k) p

/-- Each prime-power factor of `G(n, i)` is at most `n`. -/
theorem pow_maxVal_le {p n i : ℕ} (hi : 1 ≤ i) (hin : i ≤ n) : p ^ maxVal p n i ≤ n := by
  obtain ⟨k, hk, hd⟩ := exists_pow_maxVal_dvd (p := p) (n := n) hi
  have : 0 < n - k := by omega
  exact (Nat.le_of_dvd this hd).trans (Nat.sub_le n k)

/-- `n mod p^{a_p} < i`: the residue is the `k < i` with `p^{a_p} ∣ n - k`. -/
theorem mod_pow_maxVal_lt {p n i : ℕ} (hi : 1 ≤ i) (hin : i ≤ n) :
    n % p ^ maxVal p n i < i := by
  obtain ⟨k, hk, hd⟩ := exists_pow_maxVal_dvd (p := p) (n := n) hi
  have h := (Nat.modEq_iff_dvd' (show k ≤ n by omega)).2 hd
  have h' : n % p ^ maxVal p n i = k % p ^ maxVal p n i := h.symm
  rw [h']
  exact lt_of_le_of_lt (Nat.mod_le _ _) hk

/-- Every prime `p < i` divides one of `n, n - 1, …, n - i + 1`, so `a_p ≥ 1`. -/
theorem one_le_maxVal {p n i : ℕ} (hp : p.Prime) (hpi : p < i) (hin : i ≤ n) :
    1 ≤ maxVal p n i := by
  have hm : n % p < p := Nat.mod_lt _ hp.pos
  have hd : p ∣ n - n % p := Nat.dvd_sub_mod n
  have hne : n - n % p ≠ 0 := by omega
  have h1 : 1 ≤ (n - n % p).factorization p := (hp.dvd_iff_one_le_factorization hne).1 hd
  exact h1.trans (le_sup (f := fun k => (n - k).factorization p) (mem_range.2 (by omega)))

/-- `G(n, i)` is the product over the primes below `i`. -/
theorem capProd_eq (n i : ℕ) : capProd n i = ∏ p ∈ Nat.primesBelow i, p ^ maxVal p n i := rfl

/-- A counterexample with `j ≤ J`, `J^7 ≤ N^5` and `N < n` has `n^(2i) < G(n, i)^7`. -/
theorem pow_lt_capProd_pow {n i j J N : ℕ} (hij : i < j) (hjn : j ≤ n / 2)
    (hcon : ∀ p : ℕ, p.Prime → i ≤ p → ¬ p ∣ Nat.gcd (n.choose i) (n.choose j))
    (hi : 1 ≤ i) (hjJ : j ≤ J) (hJN : J ^ 7 ≤ N ^ 5) (hN : N < n) :
    n ^ (2 * i) < capProd n i ^ 7 := by
  have hjn' : j ≤ n := le_trans hjn (Nat.div_le_self n 2)
  have hin : i ≤ n := by omega
  have hB : 0 < j.choose i := Nat.choose_pos hij.le
  have h1 : n.choose i ≤ Nat.gcd (n.choose i) (n.choose j) * j.choose i :=
    Nat.le_of_dvd (Nat.mul_pos (Nat.gcd_pos_of_pos_left _ (Nat.choose_pos hin)) hB)
      (choose_dvd_gcd_mul hij.le)
  have h2 := gcd_le_capProd hin hcon
  have h3 := choose_mul_pow_le (i := i) hjn'
  set G := capProd n i with hG
  have h4 : j.choose i * n ^ i ≤ j.choose i * (G * j ^ i) :=
    calc j.choose i * n ^ i ≤ n.choose i * j ^ i := h3
      _ ≤ (Nat.gcd (n.choose i) (n.choose j) * j.choose i) * j ^ i :=
          Nat.mul_le_mul_right _ h1
      _ ≤ (G * j.choose i) * j ^ i := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h2)
      _ = j.choose i * (G * j ^ i) := by ring
  have h5 : n ^ i ≤ G * j ^ i := Nat.le_of_mul_le_mul_left h4 hB
  have hnpos : 0 < n := by omega
  have hGpos : 0 < G := by
    rcases Nat.eq_zero_or_pos G with h | h
    · rw [h, zero_mul] at h5
      have := Nat.pow_pos (n := i) hnpos
      omega
    · exact h
  have hj7 : j ^ 7 < n ^ 5 :=
    calc j ^ 7 ≤ J ^ 7 := Nat.pow_le_pow_left hjJ 7
      _ ≤ N ^ 5 := hJN
      _ < n ^ 5 := Nat.pow_lt_pow_left hN (by norm_num)
  have h6 : n ^ (5 * i) * n ^ (2 * i) < n ^ (5 * i) * G ^ 7 :=
    calc n ^ (5 * i) * n ^ (2 * i) = (n ^ i) ^ 7 := by ring
      _ ≤ (G * j ^ i) ^ 7 := Nat.pow_le_pow_left h5 7
      _ = G ^ 7 * (j ^ 7) ^ i := by ring
      _ < G ^ 7 * (n ^ 5) ^ i :=
          Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left hj7 (by omega)) (Nat.pow_pos hGpos)
      _ = n ^ (5 * i) * G ^ 7 := by ring
  exact Nat.lt_of_mul_lt_mul_left h6

/-- **Reduction.** A counterexample with `j ≤ J`, `J^7 ≤ N^5` and `N < n` has `n ≤ J²`, and for
every set `R` of primes below `i`, the prime powers `p^{a_p}` (`p ∈ R`) satisfy `1 ≤ a_p`,
`p^{a_p} ≤ n`, `n mod p^{a_p} < i`, and
`n^(2i) < (∏_{p ∈ R} p^{a_p})^7 · n^(7(s - #R))`, where `s` is the number of primes below `i`. -/
theorem reduction {n i j J N : ℕ} (hi : 1 ≤ i) (hij : i < j) (hjn : j ≤ n / 2)
    (hcon : ∀ p : ℕ, p.Prime → i ≤ p → ¬ p ∣ Nat.gcd (n.choose i) (n.choose j))
    (hjJ : j ≤ J) (hJN : J ^ 7 ≤ N ^ 5) (hN : N < n) :
    n ≤ J ^ 2 ∧ ∀ R ⊆ Nat.primesBelow i,
      (∀ p ∈ R, 1 ≤ maxVal p n i ∧ p ^ maxVal p n i ≤ n ∧ n % p ^ maxVal p n i < i) ∧
      n ^ (2 * i) <
        (∏ p ∈ R, p ^ maxVal p n i) ^ 7 * n ^ (7 * ((Nat.primesBelow i).card - R.card)) := by
  have hjn' : j ≤ n := le_trans hjn (Nat.div_le_self n 2)
  have hin : i ≤ n := by omega
  refine ⟨(le_sq_of_counterexample hi hij hjn hcon).trans (Nat.pow_le_pow_left hjJ 2),
    fun R hR => ⟨fun p hp => ?_, ?_⟩⟩
  · have hpS := hR hp
    exact ⟨one_le_maxVal (Nat.prime_of_mem_primesBelow hpS) (Nat.lt_of_mem_primesBelow hpS) hin,
      pow_maxVal_le hi hin, mod_pow_maxVal_lt hi hin⟩
  · have hmain := pow_lt_capProd_pow hij hjn hcon hi hjJ hJN hN
    set S := Nat.primesBelow i
    set M := ∏ p ∈ R, p ^ maxVal p n i
    have hsplit : capProd n i = (∏ p ∈ S \ R, p ^ maxVal p n i) * M :=
      (prod_sdiff hR).symm
    have hrest : (∏ p ∈ S \ R, p ^ maxVal p n i) ≤ n ^ (S \ R).card :=
      prod_le_pow_card _ _ _ (fun p _ => pow_maxVal_le hi hin)
    have hcard : (S \ R).card + R.card = S.card := card_sdiff_add_card_eq_card hR
    have hsr : (S \ R).card = S.card - R.card := by omega
    calc n ^ (2 * i) < capProd n i ^ 7 := hmain
      _ ≤ (n ^ (S \ R).card * M) ^ 7 := by
          rw [hsplit]
          exact Nat.pow_le_pow_left (Nat.mul_le_mul_right _ hrest) 7
      _ = M ^ 7 * n ^ (7 * (S.card - R.card)) := by rw [hsr]; ring

/-- If `7s ≤ 2i` there is no counterexample with `j ≤ J` and `n > N`. -/
theorem false_of_seven_mul_card_le {n i j J N : ℕ} (hi : 1 ≤ i) (hij : i < j) (hjn : j ≤ n / 2)
    (hcon : ∀ p : ℕ, p.Prime → i ≤ p → ¬ p ∣ Nat.gcd (n.choose i) (n.choose j))
    (hjJ : j ≤ J) (hJN : J ^ 7 ≤ N ^ 5) (hN : N < n)
    (hs : 7 * (Nat.primesBelow i).card ≤ 2 * i) : False := by
  have hjn' : j ≤ n := le_trans hjn (Nat.div_le_self n 2)
  have hin : i ≤ n := by omega
  have hmain := pow_lt_capProd_pow hij hjn hcon hi hjJ hJN hN
  have hG : capProd n i ≤ n ^ (Nat.primesBelow i).card :=
    prod_le_pow_card _ _ _ (fun p _ => pow_maxVal_le hi hin)
  have h1 : capProd n i ^ 7 ≤ n ^ (2 * i) :=
    calc capProd n i ^ 7 ≤ (n ^ (Nat.primesBelow i).card) ^ 7 := Nat.pow_le_pow_left hG 7
      _ = n ^ (7 * (Nat.primesBelow i).card) := by ring
      _ ≤ n ^ (2 * i) := Nat.pow_le_pow_right (by omega) hs
  omega

/- ### `7 π(i - 1) ≤ 2i` for `i ≥ 63` -/

/-- Numbers in `[11, i)` coprime to `210 = 2·3·5·7`. -/
def cop (i : ℕ) : ℕ := ((Ico 11 i).filter (fun x => Nat.Coprime 210 x)).card

/-- The primes below `i` are 2, 3, 5, 7 and numbers in `[11, i)` coprime to 210. -/
theorem card_primesBelow_le_cop (i : ℕ) : (Nat.primesBelow i).card ≤ 4 + cop i := by
  have hsub : Nat.primesBelow i ⊆
      ({2, 3, 5, 7} : Finset ℕ) ∪ (Ico 11 i).filter (fun x => Nat.Coprime 210 x) := by
    intro p hp
    have hpp := Nat.prime_of_mem_primesBelow hp
    have hpi := Nat.lt_of_mem_primesBelow hp
    rw [mem_union, mem_filter, mem_Ico]
    by_cases h : p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7
    · left
      simp only [mem_insert, mem_singleton]
      exact h
    · right
      have h11 : 11 ≤ p := by
        by_contra h'
        have := hpp.two_le
        interval_cases p <;> first | omega | norm_num at hpp
      refine ⟨⟨h11, hpi⟩, ?_⟩
      rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd hpp]
      intro hd
      have e : (210 : ℕ) = 2 * 3 * 5 * 7 := by norm_num
      rw [e] at hd
      have hq : ∀ q : ℕ, q.Prime → p ∣ q → p = q := fun q hq hpq =>
        (Nat.prime_dvd_prime_iff_eq hpp hq).1 hpq
      rcases (Nat.Prime.dvd_mul hpp).1 hd with hd | hd
      · rcases (Nat.Prime.dvd_mul hpp).1 hd with hd | hd
        · rcases (Nat.Prime.dvd_mul hpp).1 hd with hd | hd
          · have := hq 2 Nat.prime_two hd; omega
          · have := hq 3 Nat.prime_three hd; omega
        · have := hq 5 Nat.prime_five hd; omega
      · have := hq 7 (by norm_num) hd; omega
  calc (Nat.primesBelow i).card
      ≤ (({2, 3, 5, 7} : Finset ℕ) ∪ (Ico 11 i).filter (fun x => Nat.Coprime 210 x)).card :=
        card_le_card hsub
    _ ≤ ({2, 3, 5, 7} : Finset ℕ).card + cop i := card_union_le _ _
    _ = 4 + cop i := by rfl

/-- One period of 210 adds `φ(210) = 48` numbers coprime to 210. -/
theorem cop_add_210 {i : ℕ} (hi : 11 ≤ i) : cop (i + 210) = cop i + 48 := by
  have htot : Nat.totient 210 = 48 := by decide
  have h48 := Nat.filter_coprime_Ico_eq_totient 210 i
  rw [htot] at h48
  unfold cop
  rw [← Ico_union_Ico_eq_Ico hi (show i ≤ i + 210 by omega), filter_union,
    card_union_of_disjoint (disjoint_filter_filter (Ico_disjoint_Ico_consecutive 11 i (i + 210)))]
  omega

/-- Finite check: `7 (4 + cop i) ≤ 2i` for `63 ≤ i < 273`. -/
theorem cop_check : ∀ i ∈ Ico 63 273, 7 * (4 + cop i) ≤ 2 * i := by
  decide +kernel

/-- `7 π(i - 1) ≤ 2i` for every `i ≥ 63`, i.e. `e(i) = i / (i - π(i - 1)) ≤ 7/5`. -/
theorem seven_mul_card_primesBelow_le {i : ℕ} (hi : 63 ≤ i) :
    7 * (Nat.primesBelow i).card ≤ 2 * i := by
  have key : 7 * (4 + cop i) ≤ 2 * i := by
    induction i using Nat.strong_induction_on with
    | _ i ih =>
      by_cases h : i < 273
      · exact cop_check i (mem_Ico.2 ⟨hi, h⟩)
      · have h1 := ih (i - 210) (by omega) (by omega)
        have h2 := cop_add_210 (i := i - 210) (by omega)
        rw [Nat.sub_add_cancel (by omega)] at h2
        omega
  have := card_primesBelow_le_cop i
  omega

/- ### Assembly -/

/-- **Erdős #699 for `i ≥ 4` and `j ≤ J`**, given `J^7 ≤ N^5` and two computations:

* `hsearch`: the direct search, no counterexample with `n ≤ N`;
* `hcand`: for each `i ≥ 4` with `7s > 2i` (all such `i` are below 63), some size `r ≤ s` such
  that every `n` in `(N, J²]` meeting the conditions of `reduction` for some `r`-element set of
  primes below `i` passes the exclusion test of `exclusion` with bound `J`. -/
theorem of_le_J {N J : ℕ} (hJN : J ^ 7 ≤ N ^ 5)
    (hsearch : ∀ n i j : ℕ, 4 ≤ i → i < j → j ≤ n / 2 → n ≤ N →
      ∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j))
    (hcand : ∀ i : ℕ, 4 ≤ i → 2 * i < 7 * (Nat.primesBelow i).card →
      ∃ r ≤ (Nat.primesBelow i).card, ∀ n : ℕ, N < n → n ≤ J ^ 2 →
        ∀ R ⊆ Nat.primesBelow i, R.card = r →
          (∀ p ∈ R, 1 ≤ maxVal p n i ∧ p ^ maxVal p n i ≤ n ∧ n % p ^ maxVal p n i < i) →
          n ^ (2 * i) <
            (∏ p ∈ R, p ^ maxVal p n i) ^ 7 * n ^ (7 * ((Nat.primesBelow i).card - r)) →
          capProd n i * J.choose i < n.choose i ∨
            ∃ k < i, ∃ p : ℕ, p.Prime ∧ p ∣ n - k ∧ J < p) :
    ∀ n i j : ℕ, 4 ≤ i → i < j → j ≤ n / 2 → j ≤ J →
      ∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j) := by
  intro n i j hi4 hij hjn hjJ
  by_cases hnN : n ≤ N
  · exact hsearch n i j hi4 hij hjn hnN
  push Not at hnN
  by_contra hcon
  simp only [not_exists, not_and] at hcon
  have hi : 1 ≤ i := by omega
  by_cases hs : 7 * (Nat.primesBelow i).card ≤ 2 * i
  · exact false_of_seven_mul_card_le hi hij hjn hcon hjJ hJN hnN hs
  push Not at hs
  obtain ⟨r, hrs, hr⟩ := hcand i hi4 hs
  obtain ⟨R, hRS, hRc⟩ := exists_subset_card_eq hrs
  obtain ⟨hsq, hred⟩ := reduction hi hij hjn hcon hjJ hJN hnN
  obtain ⟨hprops, hineq⟩ := hred R hRS
  rw [hRc] at hineq
  have hex := hr n hnN hsq R hRS hRc hprops hineq
  obtain ⟨p, hp, hip, hdvd⟩ := exclusion hi hex j hij hjn hjJ
  exact hcon p hp hip hdvd

end I4

section Uses

/-- **Use site.** The right-hand side of `Erdos699.erdos_699` holds as soon as it holds for every
triple with `n ≤ j²`. -/
theorem erdos_699_iff_sq_le :
    (∀ n i j : ℕ, 1 ≤ i → i < j → j ≤ n / 2 →
      ∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (Nat.choose n i) (Nat.choose n j)) ↔
    (∀ n i j : ℕ, 1 ≤ i → i < j → j ≤ n / 2 → n ≤ j ^ 2 →
      ∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (Nat.choose n i) (Nat.choose n j)) := by
  refine ⟨fun h n i j hi hij hjn _ => h n i j hi hij hjn, fun h n i j hi hij hjn => ?_⟩
  by_cases hsq : j ^ 2 < n
  · exact of_sq_lt n i j hi hij hjn hsq
  · exact h n i j hi hij hjn (not_lt.1 hsq)

/-- **Use site, `i = 3`.** Erdős 699 holds for `i = 3` whenever
`18 j² (j - 1)² ≤ (n - 2)(n - 1)²`. -/
theorem erdos_699_three (n j : ℕ) (hj : 3 < j) (hjn : j ≤ n / 2)
    (hbig : 18 * j ^ 2 * (j - 1) ^ 2 ≤ (n - 2) * (n - 1) ^ 2) :
    ∃ p : ℕ, p.Prime ∧ 3 ≤ p ∧ p ∣ Nat.gcd (Nat.choose n 3) (Nat.choose n j) := by
  by_contra hcon
  simp only [not_exists, not_and] at hcon
  have hg : ∀ p : ℕ, p.Prime → p ∣ Nat.gcd (n.choose 3) (n.choose j) → p = 2 := by
    intro p hp hdvd
    have h2 := hp.two_le
    by_contra hne
    exact hcon p hp (by omega) hdvd
  have := I3.i3_bound hj (by omega) hg
  omega

/-- **Use site, `i ≥ 63`.** Erdős 699 holds for every `i ≥ 63` once `j^7 ≤ (n - 1)^5`, i.e. a
counterexample with `i ≥ 63` has `n ≤ j^{7/5} + 1`. -/
theorem erdos_699_of_large_i (n i j : ℕ) (hi : 63 ≤ i) (hij : i < j) (hjn : j ≤ n / 2)
    (hbig : j ^ 7 ≤ (n - 1) ^ 5) :
    ∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (Nat.choose n i) (Nat.choose n j) := by
  by_contra hcon
  simp only [not_exists, not_and] at hcon
  exact false_of_seven_mul_card_le (J := j) (N := n - 1) (by omega) hij hjn hcon le_rfl hbig
    (by omega) (seven_mul_card_primesBelow_le hi)

end Uses

end Contribution.Erdos699Reductions
