/-
Copyright 2025 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/

import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.Bertrand
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-!
Erdős 317, second question. This partial result isolates the remaining
possibility of rare failures. The assertion in StrictAt follows the
Formal Conjectures statement credited above. The proofs are new adaptations
and arguments described in sources.md.
-/

namespace Contribution.HarmonicSpacing
open Nat Finset

/-- The single-index assertion inside the eventual target of Erdős 317, claim 2. -/
def StrictAt (n : ℕ) : Prop :=
  ∀ δ : Fin n → ℚ, δ '' Set.univ ⊆ {-1, 0, 1} →
    let lhs := |∑ k, (δ k / (k + 1) : ℚ)|
    lhs ≠ 0 → lhs > 1 / ((Icc 1 n).lcm id : ℕ)

private theorem index_dvd {n : ℕ} (i : Fin n) : i.val + 1 ∣ lcmUpto n :=
  dvd_lcm (f := id) (mem_Icc.mpr ⟨by omega, i.isLt⟩)

/-- Failure forces an integral signed sum equal to a unit. -/
theorem cleared {n : ℕ} (h : ¬ StrictAt n) :
    ∃ e : Fin n → ℤ, (∀ i, e i = -1 ∨ e i = 0 ∨ e i = 1) ∧
      (∑ i, e i * ((lcmUpto n / (i.val + 1) : ℕ) : ℤ)) ^ 2 = 1 := by
  simp only [StrictAt, not_forall, not_lt] at h
  obtain ⟨δ, hd, hn, hu⟩ := h
  have hd' (i : Fin n) : δ i = -1 ∨ δ i = 0 ∨ δ i = 1 := by
    have hi := hd (Set.mem_image_of_mem δ (Set.mem_univ i))
    simpa using hi
  have hl : 0 < (lcmUpto n : ℚ) := by exact_mod_cast lcmUpto_pos n
  change |∑ k, (δ k / (k + 1) : ℚ)| ≤ 1 / (lcmUpto n : ℚ) at hu
  let e (i : Fin n) : ℤ := if δ i = -1 then -1 else if δ i = 0 then 0 else 1
  have he (i : Fin n) : (e i : ℚ) = δ i := by
    rcases hd' i with hi | hi | hi <;> norm_num [e, hi]
  refine ⟨e, fun i => ?_, ?_⟩
  · unfold e
    split_ifs <;> simp
  let z := ∑ i, e i * ((lcmUpto n / (i.val + 1) : ℕ) : ℤ)
  have hz : (z : ℚ) = (∑ i, (δ i / (i + 1) : ℚ)) * lcmUpto n := by
    simp only [z, Int.cast_sum, Int.cast_mul, Int.cast_natCast, sum_mul]
    apply sum_congr rfl
    intro i _
    rw [he, Nat.cast_div (index_dvd i) (by positivity)]
    push_cast
    ring
  have hne : |(z : ℚ)| ≠ 0 := by rw [hz, abs_mul]; exact mul_ne_zero hn (by positivity)
  have hle : |(z : ℚ)| ≤ 1 := by
    rw [hz, abs_mul, abs_of_pos hl]
    exact (le_div_iff₀ hl).mp hu
  have hi : |z| ≤ 1 := by exact_mod_cast hle
  have hi' : |z| ≠ 0 := by exact_mod_cast hne
  have hnonneg := abs_nonneg z
  change z ^ 2 = 1
  rw [← sq_abs, show |z| = 1 by omega, one_pow]

/-- Only the denominator p survives modulo a prime in the upper half. -/
theorem residue {n p : ℕ} (h : ¬ StrictAt n) (hp : p.Prime) (hl : p ≤ n)
    (hu : n < 2 * p) : ((↑(lcmUpto n / p : ℕ) : ZMod p)) ^ 2 = 1 := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨e, he, hsum⟩ := cleared h
  let j : Fin n := ⟨p-1, by have := hp.pos; omega⟩
  have hj : j.val + 1 = p := Nat.sub_add_cancel hp.one_le
  have hd : p ∣ lcmUpto n := hj ▸ index_dvd j
  have hm := congrArg (fun z : ℤ => (z : ZMod p)) hsum
  simp only [Int.cast_pow, Int.cast_sum, Int.cast_mul, Int.cast_natCast, Int.cast_one] at hm
  rw [Finset.sum_eq_single j, hj] at hm
  · rcases he j with hs | hs | hs
    · simpa [hs] using hm
    · simp [hs] at hm
    · simpa [hs] using hm
  · intro i _ hij
    have hnd : ¬ p ∣ i.val + 1 := by
      rintro ⟨t, ht⟩
      have ht1 : t ≠ 0 := by rintro rfl; simp at ht
      have ht2 : t < 2 := by
        by_contra! ht2
        have := Nat.mul_le_mul_left p ht2
        rw [mul_comm p 2] at this
        omega
      have hi : i.val + 1 = p := by simpa [show t = 1 by omega] using ht
      exact hij (Fin.ext (by omega))
    have hdiv : p ∣ lcmUpto n / (i.val + 1) := by
      have hd' := hd
      rw [← Nat.mul_div_cancel' (index_dvd i)] at hd'
      exact (hp.dvd_mul.mp hd').resolve_left hnd
    rw [(ZMod.natCast_eq_zero_iff _ _).mpr hdiv, mul_zero]
  · simp

theorem lcm_mono_dvd {n m : ℕ} (hnm : n ≤ m) : lcmUpto n ∣ lcmUpto m :=
  Finset.lcm_dvd fun _ hk => dvd_lcm (f := id)
    (mem_Icc.mpr ⟨(mem_Icc.mp hk).1, (mem_Icc.mp hk).2.trans hnm⟩)

/-- Each new prime power produces a carry when n and m-n are added. -/
theorem lcm_step {n m : ℕ} (hnm : n ≤ m) (h : m ≤ 2*n) :
    lcmUpto m ∣ lcmUpto n * m.choose n := by
  rw [← factorization_prime_le_iff_dvd (lcmUpto_ne_zero _)
    (mul_ne_zero (lcmUpto_ne_zero _) (choose_ne_zero hnm))]
  intro p hp
  rw [factorization_mul (lcmUpto_ne_zero _) (choose_ne_zero hnm), Finsupp.add_apply,
      factorization_lcmUpto _ hp, factorization_lcmUpto _ hp,
      factorization_choose hp hnm (lt_succ_self (p.log m))]
  have hle : Ico (p.log n + 1) (p.log m + 1) ⊆
      (Ico 1 (p.log m + 1)).filter (fun i => p ^ i ≤ n % p ^ i + (m - n) % p ^ i) := by
    intro i hi
    obtain ⟨hi1, hi2⟩ := mem_Ico.mp hi
    have hlo : n < p ^ i :=
      (Nat.lt_pow_succ_log_self hp.one_lt n).trans_le (Nat.pow_le_pow_right hp.pos hi1)
    have hup : p ^ i ≤ m := by
      have hm : m ≠ 0 := by rintro rfl; simp at hi2; omega
      exact (Nat.pow_le_pow_right hp.pos (Nat.le_of_lt_succ hi2)).trans (Nat.pow_log_le_self _ hm)
    refine mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega,hi2⟩, ?_⟩
    rw [Nat.mod_eq_of_lt hlo, Nat.mod_eq_of_lt (show m-n < p^i by omega)]
    omega
  have hcard := card_le_card hle
  rw [Nat.card_Ico] at hcard
  simp only [Nat.succ_eq_add_one]
  omega

def highPrimes (m : ℕ) := (Ioc (m / 2) m).filter Nat.Prime
def highProduct (m : ℕ) := ∏ p ∈ highPrimes m, p

/-- Two failures with different denominators force a large binomial. -/
theorem obstruction {n m : ℕ} (hnm : n ≤ m) (h : m ≤ 2*n)
    (hn : ¬ StrictAt n) (hm : ¬ StrictAt m) (hdiff : lcmUpto n ≠ lcmUpto m) :
    highProduct m ≤ (m.choose n) ^ 3 := by
  obtain ⟨r, hr⟩ := lcm_mono_dvd hnm
  have hr0 : r ≠ 0 := by intro he; exact lcmUpto_ne_zero m (by rw [hr, he, mul_zero])
  have hr1 : r ≠ 1 := by intro he; apply hdiff; rw [hr, he, mul_one]
  have hr2 : 1 < r := by omega
  have hrch : r ∣ m.choose n := by
    have hh := lcm_step hnm h
    rw [hr] at hh
    exact Nat.dvd_of_mul_dvd_mul_left (lcmUpto_pos _) hh
  have hbig : highProduct m ∣ r * (r ^ 2 - 1) := by
    apply prod_primes_dvd _ fun p hp => (mem_filter.mp hp).2.prime
    intro p hpm
    obtain ⟨hp1, hp⟩ := mem_filter.mp hpm
    obtain ⟨hplo,hphi⟩ := mem_Ioc.mp hp1
    by_cases hpn : p ≤ n
    · have hpd : p ∣ lcmUpto n := dvd_lcm (f := id) (mem_Icc.mpr ⟨hp.one_le, hpn⟩)
      have hh := residue hm hp hphi (by omega)
      have hnp := residue hn hp hpn (by omega)
      rw [hr, mul_comm, Nat.mul_div_assoc r hpd, Nat.cast_mul, mul_pow, hnp, mul_one] at hh
      apply dvd_mul_of_dvd_right
      apply (ZMod.natCast_eq_zero_iff _ p).mp
      rw [Nat.cast_sub (by nlinarith), Nat.cast_pow, Nat.cast_one, hh, sub_self]
    · have hpd : p ∣ lcmUpto m := dvd_lcm (f := id) (mem_Icc.mpr ⟨hp.one_le, hphi⟩)
      rw [hr] at hpd
      have hnot : ¬p ∣ lcmUpto n := by
        intro hdiv
        have hmem := hp.mem_primeFactors hdiv (lcmUpto_ne_zero n)
        rw [primeFactors_lcmUpto] at hmem
        exact hpn (mem_primesLE.mp hmem).1
      exact dvd_mul_of_dvd_left ((hp.dvd_mul.mp hpd).resolve_left hnot) _
  calc
    highProduct m ≤ r * (r ^ 2 - 1) := by
      have : 1 < r^2 := by nlinarith
      exact Nat.le_of_dvd (Nat.mul_pos (by omega) (by omega)) hbig
    _ ≤ r ^ 3 := by rw [show r^3 = r*r^2 by ring]; exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)
    _ ≤ (m.choose n) ^ 3 := Nat.pow_le_pow_left (Nat.le_of_dvd (choose_pos hnm) hrch) 3

/-- Entropy bound using one term of (256 + 1)^m. -/
theorem choose_small {n m : ℕ} (hnm : n ≤ m) (hd : 256 * (m-n) ≤ m) :
    (m.choose n) ^ 24 ≤ 2 ^ m := by
  have ht : (256:ℕ)^n * m.choose n ≤ 257 ^ m := by
    have hh := Finset.single_le_sum
      (f := fun i : ℕ => (256:ℕ)^i * 1^(m-i) * (m.choose i))
      (fun _ _ => Nat.zero_le _) (mem_range.mpr (show n < m + 1 by omega))
    change (256:ℕ)^n * m.choose n ≤ (256+1)^m
    rw [add_pow]
    simpa only [one_pow, mul_one, Nat.cast_id] using hh
  have hj : (257:ℕ)^256 ≤ 3 * 256^256 := by norm_num
  have hb : (m.choose n)^256 ≤ 2^(10*m) := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < ((256:ℕ)^n)^256 by positivity)
    calc
      _ = (256^n * m.choose n)^256 := (mul_pow _ _ _).symm
      _ ≤ (257^m)^256 := Nat.pow_le_pow_left ht _
      _ = (257^256)^m := by rw [← pow_mul, ← pow_mul, mul_comm m]
      _ ≤ (3 * 256^256)^m := Nat.pow_le_pow_left hj _
      _ = 256^(256*m)*3^m := by rw [mul_pow, ← pow_mul, mul_comm]
      _ ≤ 256^(n*256+m)*4^m := by gcongr <;> omega
      _ = _ := by
        rw [pow_add, mul_assoc, ← mul_pow, pow_mul (2:ℕ) 10 m, pow_mul (256:ℕ) n 256]
        rfl
  apply (Nat.pow_le_pow_iff_left (by decide : 256 ≠ 0)).mp
  calc
    _ = ((m.choose n)^256)^24 := by rw [← pow_mul, ← pow_mul, mul_comm 24]
    _ ≤ (2^(10*m))^24 := Nat.pow_le_pow_left hb _
    _ ≤ (2^m)^256 := by
      rw [← pow_mul, ← pow_mul]
      exact Nat.pow_le_pow_right (by decide) (by omega)

/-
The central binomial estimate adapts Mathlib.NumberTheory.Bertrand
(Copyright (c) 2020 Patrick Stevens, Apache 2.0, Patrick Stevens and Bolton Bailey).
Here the surviving primes above t are kept as a product.
-/
theorem central_upper {m t : ℕ} (ht : t = m / 2) (hl : 4 ≤ t) :
    centralBinom t ≤ (2*t)^sqrt (2*t) * 4^(2*t/3) * highProduct m := by
  let S := (range (2*t+1)).filter Nat.Prime
  let f (p : ℕ) := p ^ (centralBinom t).factorization p
  have hprod : (∏ p ∈ S, f p) = centralBinom t := by
    rw [← t.prod_pow_factorization_centralBinom]
    refine prod_filter_of_ne fun p _ h => ?_
    contrapose h
    dsimp only [f]
    rw [factorization_eq_zero_of_not_prime _ h, pow_zero]
  let U := S.filter (fun p => ¬p ≤ sqrt (2*t))
  have hp (p : ℕ) (h : p ∈ S) : p.Prime := (mem_filter.mp h).2
  have hup (p : ℕ) (h : p ∈ U) : f p ≤ p := by
    obtain ⟨hs,hg⟩ := mem_filter.mp h
    exact (pow_right_mono₀ (hp _ hs).one_le
      (Nat.factorization_choose_le_one (sqrt_lt'.mp (lt_of_not_ge hg)) :
        (centralBinom t).factorization p ≤ 1)).trans (pow_one p).le
  have hsmall : (∏ p ∈ S with p ≤ sqrt (2*t), f p) ≤ (2*t)^sqrt (2*t) := by
    refine (prod_le_prod' fun p _ => (show f p ≤ 2*t from
      pow_factorization_choose_le (by omega : 0 < 2*t))).trans ?_
    rw [prod_const]
    apply Nat.pow_le_pow_right (by omega)
    have hsub : S.filter (· ≤ sqrt (2*t)) ⊆ Icc 1 (sqrt (2*t)) := by
      intro p h
      exact mem_Icc.mpr ⟨(hp _ (mem_filter.mp h).1).one_le, (mem_filter.mp h).2⟩
    simpa using card_le_card hsub
  have hmiddle : (∏ p ∈ U with p ≤ t, f p) ≤ 4^(2*t/3) := by
    let V := (U.filter (· ≤ t)).filter (· ≤ 2*t/3)
    have heq : (∏ p ∈ V, f p) = ∏ p ∈ U with p ≤ t, f p := by
      refine prod_filter_of_ne fun p h hne => ?_
      by_contra ho
      apply hne
      have hlt : 2*t < 3*p := by omega
      dsimp [f]
      rw [factorization_centralBinom_of_two_mul_self_lt_three_mul (by omega : 2 < t)
        (mem_filter.mp h).2 hlt, pow_zero]
    rw [← heq]
    apply le_trans _ (primorial_le_four_pow (2*t/3))
    apply (prod_le_prod' fun p h => hup p (mem_filter.mp (mem_filter.mp h).1).1).trans
    have hsub : V ⊆ (range (2*t/3+1)).filter Nat.Prime := by
      intro p h
      obtain ⟨hs,hi⟩ := mem_filter.mp h
      exact mem_filter.mpr ⟨mem_range.mpr (by omega), hp _ (mem_filter.mp (mem_filter.mp hs).1).1⟩
    exact prod_le_prod_of_subset_of_one_le' hsub fun p h _ => (mem_filter.mp h).2.one_le
  have hlarge : (∏ p ∈ U with ¬p ≤ t, f p) ≤ highProduct m := by
    refine (prod_le_prod' fun p h => hup p (mem_filter.mp h).1).trans ?_
    have hsub : U.filter (fun p => ¬p ≤ t) ⊆ highPrimes m := by
      intro p h
      obtain ⟨hs,hi⟩ := mem_filter.mp h
      obtain ⟨hr,pr⟩ := mem_filter.mp (mem_filter.mp hs).1
      rw [mem_range] at hr
      exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega,by omega⟩,pr⟩
    exact prod_le_prod_of_subset_of_one_le' hsub fun p h _ => (mem_filter.mp h).2.one_le
  rw [← hprod, ← prod_filter_mul_prod_filter_not S (· ≤ sqrt (2*t)), mul_assoc]
  apply Nat.mul_le_mul hsmall
  rw [← prod_filter_mul_prod_filter_not U (· ≤ t)]
  exact Nat.mul_le_mul hmiddle hlarge

private theorem grow (s : ℕ) (hs : 128 ≤ s) : (s+1)^16 ≤ 2^s := by
  induction s, hs using Nat.le_induction with
  | base => norm_num
  | succ s hs ih =>
    have h : 129 * (s+1+1) ≤ 130 * (s+1) := by omega
    apply Nat.le_of_mul_le_mul_left _ (show 0 < (129:ℕ)^16 by positivity)
    calc
      _ = (129*(s+1+1))^16 := (mul_pow _ _ _).symm
      _ ≤ (130*(s+1))^16 := Nat.pow_le_pow_left h _
      _ = 130^16 * (s+1)^16 := mul_pow _ _ _
      _ ≤ (129^16*2)*2^s := Nat.mul_le_mul (by norm_num) ih
      _ = _ := by rw [pow_succ' 2 s, mul_assoc]

private theorem overhead (t : ℕ) (ht : 8192 ≤ t) :
    (t * (2*t)^sqrt (2*t)) ^ 8 ≤ 2^(3*t) := by
  let s := sqrt (2*t)
  have hs : 128 ≤ s := Nat.le_sqrt.mpr (by omega)
  have h1 : 2*t ≤ (s+1)^2 := by
    rw [sq]
    exact (Nat.lt_succ_sqrt (2*t)).le
  have h2 : s*s ≤ 2*t := Nat.sqrt_le _
  have h3 : s*(s+1) ≤ 3*t := by nlinarith
  calc
    _ ≤ ((2*t)^(s+1))^8 := by
      rw [pow_succ' (2*t) s]
      exact Nat.pow_le_pow_left (Nat.mul_le_mul_right _ (by omega)) _
    _ ≤ (((s+1)^2)^(s+1))^8 := Nat.pow_le_pow_left (Nat.pow_le_pow_left h1 _) _
    _ = ((s+1)^16)^(s+1) := by
      rw [← pow_mul, ← pow_mul, ← pow_mul]; congr 1; ring
    _ ≤ (2^s)^(s+1) := Nat.pow_le_pow_left (grow s hs) _
    _ ≤ 2^(3*t) := by rw [← pow_mul]; exact Nat.pow_le_pow_right (by decide) h3

theorem high_product_lower (m : ℕ) (hm : 16384 ≤ m) :
    2^m < highProduct m ^ 8 := by
  let t := m / 2
  have ht : 8192 ≤ t := by unfold t; omega
  have hm' : m ≤ 2*t+1 := by unfold t; omega
  have hb := central_upper (m := m) (t := t) rfl (by omega)
  have hc := Nat.four_pow_lt_mul_centralBinom t (by omega)
  have hl : 4^t < t * (2*t)^sqrt (2*t) * 4^(2*t/3) * highProduct m := by
    exact hc.trans_le (by simpa only [mul_assoc] using Nat.mul_le_mul_left t hb)
  by_contra! h
  have hpp := Nat.pow_lt_pow_left hl (by decide : 8 ≠ 0)
  apply (not_le.mpr hpp)
  rw [mul_pow, mul_pow (t * _), show (4:ℕ) = 2^2 by decide,
      ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul]
  calc
    _ ≤ 2^(3*t) * 2^(2*(2*t/3*8)) * 2^m := Nat.mul_le_mul
      (Nat.mul_le_mul (overhead t ht) le_rfl) h
    _ ≤ 2^(2*(t*8)) := by
      rw [← pow_add, ← pow_add]
      exact Nat.pow_le_pow_right (by decide) (by omega)

/-- If the larger index is at least 16384, two exceptions in its final
1/256 segment must have exactly the same least common multiple. -/
theorem separated {n m : ℕ} (hm : 16384 ≤ m) (hnm : n ≤ m)
    (hclose : 256 * (m-n) ≤ m) (hn : ¬ StrictAt n) (hm' : ¬ StrictAt m) :
    lcmUpto n = lcmUpto m := by
  by_contra hne
  have hb := obstruction hnm (by omega) hn hm' hne
  have hh := Nat.pow_le_pow_left hb 8
  rw [← pow_mul] at hh
  exact (not_le.mpr (high_product_lower m hm)) (hh.trans (choose_small hnm hclose))

/-- A prime between two indices changes the least common multiple. -/
theorem across_prime {p n m : ℕ} (hp : p.Prime) (hpn : n < p) (hpm : p ≤ m)
    (hm : 16384 ≤ m) (hc : 256*(m-n) ≤ m) : StrictAt n ∨ StrictAt m := by
  by_contra! h
  have hd : p ∣ lcmUpto m := dvd_lcm (f := id) (mem_Icc.mpr ⟨hp.one_le, hpm⟩)
  rw [← separated hm (by omega : n ≤ m) hc h.1 h.2] at hd
  have he := hp.mem_primeFactors hd (lcmUpto_ne_zero n)
  rw [primeFactors_lcmUpto] at he
  exact (Nat.not_le.mpr hpn) (mem_primesLE.mp he).1

/-- On at least one side of every large prime a whole block succeeds. -/
theorem one_side {p : ℕ} (hp : p.Prime) (hl : 16384 ≤ p) :
    (∀ n ∈ Ico (p-p/512) p, StrictAt n) ∨
    (∀ m ∈ Icc p (p+p/512), StrictAt m) := by
  by_cases h : ∀ n ∈ Ico (p-p/512) p, StrictAt n
  · exact Or.inl h
  push Not at h
  obtain ⟨n, hn, hbad⟩ := h
  obtain ⟨hn1, hn2⟩ := mem_Ico.mp hn
  right
  intro m hmem
  obtain ⟨hm1, hm2⟩ := mem_Icc.mp hmem
  exact (across_prime hp hn2 hm1 (by omega) (by omega)).resolve_left hbad

open scoped Classical in
noncomputable def failures (m : ℕ) : Finset ℕ := (Icc 1 m).filter (fun n => ¬ StrictAt n)

theorem mem_failures {n m : ℕ} :
    n ∈ failures m ↔ 1 ≤ n ∧ n ≤ m ∧ ¬ StrictAt n := by
  simp only [failures, mem_filter, mem_Icc, and_assoc]

/-- The only analytic input needed for density zero is the availability of
primes in every fixed proportional interval for sufficiently large endpoints. -/
theorem failure_count {d r : ℕ} (hr : 16384 ≤ r) (hdr : d ≤ r)
    (hprime : ∀ m ≥ r, ∃ p ≤ m, p.Prime ∧ d * (m-p) < m) (m : ℕ) :
    d * (failures m).card ≤ 512 * m + d*r := by
  classical
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases hm : m < r
    · have hs : (failures m).card ≤ m := by
        simpa using (card_le_card (show failures m ⊆ Icc 1 m from filter_subset _ _))
      exact le_trans (Nat.mul_le_mul_left d (hs.trans hm.le)) (Nat.le_add_left _ _)
    have hmr : r ≤ m := by omega
    by_cases hbad : StrictAt m
    · have hs : failures m ⊆ failures (m-1) := by
        intro n hn
        obtain ⟨h1, h2, h3⟩ := mem_failures.mp hn
        have hne : n ≠ m := by rintro rfl; contradiction
        exact mem_failures.mpr ⟨h1, by omega, h3⟩
      exact le_trans (Nat.mul_le_mul_left d (card_le_card hs))
        ((ih (m-1) (by omega)).trans (by omega))
    obtain ⟨p, hpm, hp, hnear⟩ := hprime m hmr
    let b := m-m/256-1
    have hsub : failures m ⊆ failures b ∪ Icc p m := by
      intro n hn
      obtain ⟨h1,h2,h3⟩ := mem_failures.mp hn
      by_cases hnb : n ≤ b
      · exact mem_union_left _ (mem_failures.mpr ⟨h1,hnb,h3⟩)
      apply mem_union_right
      apply mem_Icc.mpr
      refine ⟨?_,h2⟩
      by_contra! hn1
      unfold b at hnb
      exact (across_prime hp hn1 hpm (by omega) (by omega)).elim h3 hbad
    have hs := (card_le_card hsub).trans (card_union_le _ _)
    rw [Nat.card_Icc, show m+1-p = m-p+1 by omega] at hs
    have hi := ih b (by unfold b; omega)
    apply (Nat.mul_le_mul_left d hs).trans
    rw [Nat.mul_add, Nat.mul_add, Nat.mul_one]
    unfold b at *
    omega

/-- A run of successes of length at least floor(x/1536) below each large x.
This uses only Bertrand's postulate. -/
theorem runs (x : ℕ) (hx : 49152 ≤ x) :
    ∃ a : ℕ, x / 4 ≤ a ∧ a + x/1536 ≤ x ∧
      ∀ n ∈ Ico a (a + x/1536), StrictAt n := by
  obtain ⟨p, hp, h1, h2⟩ := Nat.exists_prime_lt_and_le_two_mul (x/3) (by omega)
  rcases one_side hp (by omega) with ha | hb
  · refine ⟨p - p/512, by omega, by omega, fun n hn => ha n ?_⟩
    rw [mem_Ico] at hn ⊢
    omega
  · refine ⟨p, by omega, by omega, fun n hn => hb n ?_⟩
    rw [mem_Ico] at hn
    rw [mem_Icc]
    omega

open Filter Topology in
/-- Conditional on the usual weak proportional prime gap estimate. -/
theorem density_zero
    (h : ∀ d : ℕ, ∀ᶠ m : ℕ in atTop, ∃ p ≤ m, p.Prime ∧ d * (m-p) < m) :
    Tendsto (fun m : ℕ => ((failures m).card : ℝ) / m) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨d, hd⟩ := exists_nat_gt ((513:ℝ) / ε)
  have he : (513:ℝ) < (d:ℝ) * ε := (div_lt_iff₀ hε).mp hd
  have hdpos : (0:ℝ) < d := lt_of_le_of_lt (show (0:ℝ) ≤ 513 / ε by positivity) hd
  obtain ⟨r0, hr0⟩ := eventually_atTop.1 (h d)
  let r := max r0 (max d 16384)
  have hr : 16384 ≤ r := by unfold r; omega
  have hdr : d ≤ r := by unfold r; omega
  filter_upwards [eventually_ge_atTop (d*r + 1)] with m hm
  have hmpos : (0:ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have ht := failure_count hr hdr
    (fun n hn => hr0 n (by unfold r at hn; omega)) m
  have hreal : (d:ℝ) * (failures m).card ≤ 513 * (m:ℝ) := by
    exact_mod_cast (show d * (failures m).card ≤ 513*m by omega)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity), div_lt_iff₀ hmpos]
  apply lt_of_mul_lt_mul_left _ hdpos.le
  rw [← mul_assoc]
  exact hreal.trans_lt (mul_lt_mul_of_pos_right he hmpos)

/-- Across a whole dyadic interval, at most 256 distinct denominators
can attain the lower bound, regardless of how the signs are chosen. -/
theorem distinct_levels (x : ℕ) (hx : 16384 ≤ x) :
    (((failures (2*x-1)).filter (fun n => x ≤ n)).image lcmUpto).card ≤ 256 := by
  let bad := (failures (2*x-1)).filter (fun n => x ≤ n)
  let bin (a : ℕ) := 256*(a-x) / x
  have hbin {a : ℕ} (ha : a ∈ bad) : bin a < 256 := by
    obtain ⟨ha0,ha1⟩ := mem_filter.mp ha
    obtain ⟨_,ha2,_⟩ := mem_failures.mp ha0
    exact (Nat.div_lt_iff_lt_mul (by omega : 0 < x)).mpr (by omega)
  have hall {a b : ℕ} (ha : a ∈ bad) (hb : b ∈ bad)
      (he : bin a = bin b) (hle : a ≤ b) : lcmUpto a = lcmUpto b := by
    obtain ⟨ha0,ha1⟩ := mem_filter.mp ha
    obtain ⟨hb0,hb1⟩ := mem_filter.mp hb
    have hlo : bin a * x ≤ 256*(a-x) := Nat.div_mul_le_self _ _
    have hhi : 256*(b-x) < (bin b + 1)*x :=
      (Nat.div_lt_iff_lt_mul (by omega : 0 < x)).mp (Nat.lt_succ_self (bin b))
    rw [← he, add_mul, one_mul] at hhi
    exact separated (by omega) hle (by omega)
      (mem_failures.mp ha0).2.2 (mem_failures.mp hb0).2.2
  have hmap : ∀ a ∈ bad, ∀ b ∈ bad, bin a = bin b → lcmUpto a = lcmUpto b := by
    intro a ha b hb he
    rcases le_total a b with hl | hl
    · exact hall ha hb he hl
    · exact (hall hb ha he.symm hl).symm
  have hsub : bad.image bin ⊆ range 256 := by
    intro v hv
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hv
    exact mem_range.mpr (hbin ha)
  have key : (bad.image lcmUpto).card ≤ (bad.image bin).card := by
    classical
    have hrep : ∀ v ∈ bad.image lcmUpto, ∃ a ∈ bad, lcmUpto a = v :=
      fun _ hv => mem_image.mp hv
    choose! f hmem hf using hrep
    refine card_le_card_of_injOn (fun v => bin (f v)) ?_ ?_
    · intro v hv
      exact mem_image_of_mem bin (hmem v hv)
    · intro v hv w hw h
      exact (hf v hv).symm.trans ((hmap _ (hmem v hv) _ (hmem w hw) h).trans (hf w hw))
  exact key.trans ((card_le_card hsub).trans (card_range 256).le)

end Contribution.HarmonicSpacing
