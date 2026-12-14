/-
Copyright 2026 The Formal Conjectures Authors.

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


-- Adapted definition and boundedness proof. The construction and estimates below are added.
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Order.Lattice.Nat
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.IntervalCases

/-!
# A constructive lower bound for the sum in Erdős 400(i)

The definition and the boundedness argument follow Formal Conjectures,
ErdosProblems/400.lean at 6a786f997e18e8f095762a2830d191b7e25e505e (Apache 2.0).
The proof below uses elementary counting. It does not assume any asymptotic
digit theorem or any published or unpublished bound on g.

* Use (u+r, n-u) to gain r. Small primes require enough carries in this
  very split. A larger prime can obstruct it only by dividing both windows.
* Count exceptional pairs over a square. For small primes the two possible
  incoming carries give two different weights. A digit sum estimate controls
  their repeated use. For larger primes count pairs of multiples.
* Remove targets with many bad choices. Each remaining target has a valid
  split whose remainder also remains available. Iteration gives the factor k-1.

See density_lower, pointwise_log, lower_on_subset, linear_remainder and eventual_below.
The logarithmic order follows on combining with an upper bound. These results
do not show convergence of the normalized sum.
-/

namespace Contribution.Erdos400Sharp
open Nat Finset

/-- Same definition as Erdos400.g in the pinned Formal Conjectures file. -/
noncomputable def g (k n : ℕ) : ℕ :=
  sSup { ((∑ i, a i) - n) | (a : Fin k → ℕ) (_ : (∏ i, (a i) !) ∣ n !) }

-- Boundedness follows the pinned g_pos proof.
private theorem bounded (k n : ℕ) : BddAbove { ((∑ i, a i) - n) | (a : Fin k → ℕ) (_ : (∏ i, (a i) !) ∣ n !) } := by
  refine ⟨k * n !, ?_⟩
  rintro _ ⟨v, hv, rfl⟩
  calc
    _ ≤ ∑ i, v i := Nat.sub_le _ _
    _ ≤ ∑ i, (v i)! := sum_le_sum fun i _ => self_le_factorial _
    _ ≤ (univ : Finset (Fin k)).card • n ! := by
      apply sum_le_card_nsmul
      intro i _
      exact le_trans (single_le_prod' (fun j _ =>
        Nat.one_le_iff_ne_zero.mpr (factorial_ne_zero _))
        (mem_univ i)) (Nat.le_of_dvd (factorial_pos n) hv)
    _ = _ := by simp [smul_eq_mul]

/-- If the window avoids multiples of p^H, adding r to n has no carry
at positions H or higher. This bounds the valuation cost of the window. -/
private theorem windowCost {n p H r : ℕ} (hp : p.Prime)
    (avoid : ∀ j ∈ Icc 1 r, ¬p^H ∣ n+j) :
    (n+r)!.factorization p ≤ n.factorial.factorization p + (r.factorial.factorization p+H) := by
  have c : ((n+r).choose r).factorization p ≤ H := by
    rw [factorization_choose' hp (Nat.lt_succ_self _)]
    refine (card_le_card (t := Ico 1 H) ?_).trans (by rw [Nat.card_Ico]; omega)
    intro i hi
    obtain ⟨hi, hc⟩ := mem_filter.mp hi
    refine mem_Ico.mpr ⟨(mem_Ico.mp hi).1, ?_⟩
    by_contra! hl
    have hlt := Nat.mod_lt n (pow_pos hp.pos i)
    have hle := Nat.mod_le r (p^i)
    let j := p^i - n % p^i
    have hj : j ∈ Icc 1 r := mem_Icc.mpr (by dsimp [j]; omega)
    apply avoid j hj
    apply (pow_dvd_pow p hl).trans
    have eq : n+j = p^i * (n / p^i) + p^i := by
      have e := Nat.div_add_mod n (p^i)
      dsimp [j]
      omega
    rw [eq]
    exact Nat.dvd_add (dvd_mul_right _ _) (dvd_refl _)
  have h := congrArg (fun z : ℕ => z.factorization p)
    (Nat.add_choose_mul_factorial_mul_factorial n r)
  rw [factorization_mul (Nat.mul_ne_zero (choose_ne_zero (by omega)) (factorial_ne_zero _))
    (factorial_ne_zero _), Finsupp.add_apply, factorization_mul (choose_ne_zero (by omega))
    (factorial_ne_zero _), Finsupp.add_apply] at h
  omega

private theorem val_div {p : ℕ} (hp : p.Prime) (n : ℕ) :
    n.factorial.factorization p = n/p + (n/p).factorial.factorization p := by
  let b := log p n+1
  have hb : log p (n/p) < b := Nat.lt_succ_of_le (Nat.log_mono_right (Nat.div_le_self _ _))
  have hb' : log p n < b+1 := by unfold b; omega
  rw [factorization_factorial hp hb', factorization_factorial hp hb,
    sum_eq_sum_Ico_succ_bot (by unfold b; omega)]
  simp only [pow_one]
  congr 1
  rw [← sum_Ico_add' (fun i => n/p^i) 1 b 1]
  simp only [pow_succ', Nat.div_div_eq_div_mul]

/-- Incoming and outgoing carries are represented by 0 and 1. -/
def bit (p c i j : ℕ) : ℕ := if p ≤ i+j+c then 1 else 0

theorem bit_le (p c i j : ℕ) : bit p c i j ≤ 1 := by unfold bit; split <;> omega

/-- Carries generated by d digit additions, starting with incoming carry c. -/
def carryCount (p : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, _ => 0
  | d+1, c, a, b =>
    let e := bit p c (a%p) (b%p)
    e + carryCount p d e (a/p) (b/p)

theorem carryCount_le {p : ℕ} (hp : p.Prime) (d a b c : ℕ) (hc : c ≤ 1) :
    a.factorial.factorization p + b.factorial.factorization p + carryCount p d c a b ≤
    (a+b+c).factorial.factorization p := by
  induction d generalizing a b c with
  | zero =>
    have h : a ! * b ! ∣ (a+b+c)! := by
      apply dvd_trans _ (Nat.factorial_dvd_factorial (Nat.le_add_right (a+b) c))
      rw [← add_choose_mul_factorial_mul_factorial, mul_assoc]
      exact dvd_mul_left _ _
    have e := factorization_le_factorization_of_dvd_right (a := p) h
      (Nat.mul_ne_zero (factorial_ne_zero _) (factorial_ne_zero _)) (factorial_ne_zero _)
    simpa [carryCount, factorization_mul (factorial_ne_zero _) (factorial_ne_zero _)] using e
  | succ d ih =>
    let e := bit p c (a%p) (b%p)
    have hdiv : (a+b+c)/p = a/p+b/p+e := by
      have ha := Nat.mod_lt a hp.pos
      have hb := Nat.mod_lt b hp.pos
      have heq : a+b+c = p*(a/p+b/p)+(a%p+b%p+c) := by
        rw [Nat.mul_add]
        have := Nat.div_add_mod a p
        have := Nat.div_add_mod b p
        omega
      rw [heq, Nat.mul_add_div hp.pos]
      unfold e bit
      split
      · have he : a%p+b%p+c = p*1 + (a%p+b%p+c-p) := by omega
        rw [he, Nat.mul_add_div hp.pos, Nat.div_eq_of_lt (by omega : a%p+b%p+c-p < p), add_zero]
      · rw [Nat.div_eq_of_lt (by omega : a%p+b%p+c < p)]
    have h := ih (a/p) (b/p) e (bit_le _ _ _ _)
    rw [carryCount, val_div hp a, val_div hp b, val_div hp (a+b+c), hdiv]
    change _ + (e + carryCount p d e (a/p) (b/p)) ≤ _
    omega

def potential (p c : ℕ) := 100*(p-1)+(1-c)
def digitWeight (c : ℕ) := 101-c
def weight (p d c a b : ℕ) := 101^(d-carryCount p d c a b) * 100^(carryCount p d c a b)

/-- The two possible incoming carries have different costs. The digit sum
includes the cost of the outgoing carry as well as its weight. -/
theorem digit_sum {p c : ℕ} (hp : 2 ≤ p) (hc : c ≤ 1) :
    400*(∑ i ∈ range p, ∑ j ∈ range p, digitWeight (bit p c i j)*potential p (bit p c i j)) ≤
      potential p c*40201*(p*p) := by
  let f (i j : ℕ) := digitWeight (bit p c i j)*potential p (bit p c i j)
  have per (i : ℕ) (hi : i ∈ range p) :
      (∑ j ∈ range p, f i j) + (100*(p-1)+101)*(i+c) = (101*potential p 0)*p := by
    have e : (range p).filter (fun j => ¬p ≤ i+j+c) = range (p-(i+c)) := by
      ext j
      simp
      omega
    have eq (j : ℕ) : f i j = 10000*(p-1) + (if ¬ p ≤ i+j+c then 100*(p-1)+101 else 0) := by
      unfold f digitWeight bit potential
      split <;> simp_all <;> ring
    have := mem_range.mp hi
    simp only [eq, sum_add_distrib, sum_const, card_range, smul_eq_mul]
    rw [← sum_filter, e, sum_const, card_range, smul_eq_mul, Nat.mul_comm _ (100*(p-1)+101)]
    have he : p-(i+c)+(i+c) = p := by omega
    unfold potential
    rw [Nat.add_assoc, ← Nat.mul_add, he]
    ring
  have h := sum_congr (s₁ := range p) rfl per
  rw [sum_add_distrib, ← Finset.mul_sum, sum_add_distrib, sum_const, sum_const,
    card_range, smul_eq_mul, smul_eq_mul] at h
  have e := Finset.sum_range_id_mul_two p
  have h' : 2*p ≤ p*p := Nat.mul_le_mul_right _ hp
  rw [Nat.mul_sub, Nat.mul_one] at e
  change 400*(∑ i ∈ range p, ∑ j ∈ range p, f i j) ≤ _
  have he : (∑ i ∈ range p, i)*2+p = p*p := by omega
  let z := p-1
  have hz : z+1 = p := by unfold z; omega
  have hz' : 1 ≤ z := by unfold z; omega
  unfold potential at h ⊢
  interval_cases c <;> simp only [Nat.reduceSub, Nat.mul_zero, Nat.mul_one] at h ⊢
  · have aux : p*201 ≤ p*p*(100*z+1) := by
      have h1 : 201 ≤ p*(100*z+1) := by nlinarith
      exact (Nat.mul_le_mul_left p h1).trans_eq (by ring)
    unfold z at aux
    nlinarith only [h, aux, congrArg (fun v => (100*(p-1)+101)*v) he, congrArg (fun v => v*p) hz]
  · nlinarith only [h, h', congrArg (fun v => (100*(p-1)+101)*v) he, congrArg (fun v => v*p*p) hz, congrArg (fun v => v*p) hz]

private theorem blocks (f : ℕ → ℕ) (X p : ℕ) :
    (∑ a ∈ range (X*p), f a) = ∑ u ∈ range X, ∑ i ∈ range p, f (u*p+i) := by
  induction X with
  | zero => simp
  | succ X ih => rw [Nat.succ_mul, sum_range_add, ih, sum_range_succ]

private theorem weight_step {p : ℕ} (hp : 0 < p) (d c u v i j : ℕ)
    (hi : i ∈ range p) (hj : j ∈ range p) :
    weight p (d+1) c (u*p+i) (v*p+j) =
    digitWeight (bit p c i j) * weight p d (bit p c i j) u v := by
  have le (d c a b : ℕ) : carryCount p d c a b ≤ d := by
    induction d generalizing c a b with
    | zero => simp [carryCount]
    | succ d ih =>
      rw [carryCount]
      exact (Nat.add_le_add (bit_le _ _ _ _) (ih _ _ _)).trans_eq (Nat.add_comm 1 d)
  have hi' := mem_range.mp hi
  have hj' := mem_range.mp hj
  unfold weight digitWeight
  rw [carryCount, Nat.mul_comm u, Nat.mul_comm v, Nat.mul_add_mod, Nat.mul_add_mod,
    Nat.mod_eq_of_lt hi', Nat.mod_eq_of_lt hj', Nat.mul_add_div hp, Nat.mul_add_div hp,
    Nat.div_eq_of_lt hi', Nat.div_eq_of_lt hj', add_zero, add_zero]
  have hl := le d (bit p c i j) u v
  have he := bit_le p c i j
  generalize bit p c i j = e at *
  interval_cases e
  · rw [zero_add, show d+1-carryCount p d 0 u v = d-carryCount p d 0 u v+1 by omega, pow_succ]
    ring
  · rw [show d+1-(1+carryCount p d 1 u v) = d-carryCount p d 1 u v by omega, pow_add]
    norm_num
    ring

def mass (p d c X : ℕ) := ∑ a ∈ range X, ∑ b ∈ range X, weight p d c a b

theorem mass_step {p : ℕ} (hp : 0 < p) (d c X : ℕ) :
    mass p (d+1) c (X*p) =
    ∑ i ∈ range p, ∑ j ∈ range p, digitWeight (bit p c i j) * mass p d (bit p c i j) X := by
  unfold mass
  rw [blocks, sum_comm]
  apply sum_congr rfl
  intro i hi
  simp only [blocks (X := X) (p := p), Finset.mul_sum]
  rw [sum_comm (s := range p)]
  apply sum_congr rfl
  intro u _
  rw [sum_comm]
  apply sum_congr rfl
  intro j hj
  exact sum_congr rfl (fun v _ => weight_step hp d c u v i j hi hj)

theorem mass_bound {p : ℕ} (hp : 2 ≤ p) (d c X : ℕ) (hc : c ≤ 1) :
    400^d * mass p d c (X*p^d) ≤ potential p c * 40201^d * ((X*p^d)*(X*p^d)) := by
  induction d generalizing c with
  | zero =>
    have h : 1 ≤ potential p c := by unfold potential; omega
    simpa [mass, weight, carryCount] using Nat.mul_le_mul_right (X*X) h
  | succ d ih =>
    rw [pow_succ p, ← Nat.mul_assoc X, mass_step (by omega), pow_succ, pow_succ]
    let U := X*p^d
    have per (i j : ℕ) :
        400^d * (digitWeight (bit p c i j)*mass p d (bit p c i j) U) ≤
        digitWeight (bit p c i j)*potential p (bit p c i j)*(40201^d*(U*U)) := by
      rw [Nat.mul_left_comm]
      apply (Nat.mul_le_mul_left _ (ih _ (bit_le _ _ _ _))).trans
      unfold U
      exact le_of_eq (by ring)
    rw [Nat.mul_comm (400^d), Nat.mul_assoc]
    simp only [Finset.mul_sum]
    apply (sum_le_sum fun i _ => sum_le_sum fun j _ => Nat.mul_le_mul_left 400 (per i j)).trans
    simp only [← Finset.mul_sum, ← Finset.sum_mul]
    convert Nat.mul_le_mul_right (40201^d*(U*U)) (digit_sum hp hc) using 1 <;>
      first | rfl | (unfold U; ring)

/-- Use 100 digits per 49 required carries, plus a reserve for the union
over primes and for the initial value of the potential. -/
def steps (t H : ℕ) := 100*(t/49+1) + 200*(3*H+7)

private theorem ratio {t s : ℕ} (h : t ≤ s) :
    101^t * 100^s ≤ 100^t * 101^s := by
  obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [pow_add, pow_add]
  calc
    _ = 100^t * (101^t * 100^u) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_left (by decide : 100 ≤ 101) u))

private theorem discount {p H : ℕ} (hu : p ≤ 2^H) (t : ℕ) :
    2^(2*H) * 101^t * potential p 0 * 40201^(steps t H) ≤ 100^t*40400^(steps t H) := by
  let s := t/49+1
  let m := 3*H+7
  have a : 101^(49*s)*40201^(100*s) ≤ 100^(49*s)*40400^(100*s) := by
    rw [pow_mul, pow_mul, pow_mul, pow_mul, ← mul_pow, ← mul_pow]
    exact Nat.pow_le_pow_left (by decide) s
  have b : 101^t*40201^(100*s) ≤ 100^t*40400^(100*s) := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 100^(49*s) by positivity)
    have e := ratio (t := t) (s := 49*s) (by unfold s; omega)
    calc
      _ = (101^t * 100^(49*s))*40201^(100*s) := by ring
      _ ≤ (100^t * 101^(49*s))*40201^(100*s) := Nat.mul_le_mul_right _ e
      _ = 100^t * (101^(49*s)*40201^(100*s)) := by ring
      _ ≤ 100^t * (100^(49*s)*40400^(100*s)) := Nat.mul_le_mul_left _ a
      _ = _ := by ring
  have f : 2^(2*H) * potential p 0 ≤ 2^m := by
    rw [show m = 2*H+(7+H) by unfold m; omega, pow_add, pow_add]
    apply Nat.mul_le_mul_left
    unfold potential
    have : 0 < 2^H := by positivity
    omega
  have g : 2^m*40201^(200*m) ≤ 40400^(200*m) := by
    rw [pow_mul, pow_mul, ← mul_pow]
    exact Nat.pow_le_pow_left (by decide) m
  unfold steps
  rw [pow_add, pow_add]
  change 2^(2*H) * 101^t * potential p 0 * (40201^(100*s)*40201^(200*m)) ≤ _
  calc
    _ = (101^t*40201^(100*s)) * ((2^(2*H)*potential p 0)*40201^(200*m)) := by ac_rfl
    _ ≤ (100^t*40400^(100*s)) * 40400^(200*m) :=
      Nat.mul_le_mul b ((Nat.mul_le_mul_right _ f).trans g)
    _ = _ := by rw [Nat.mul_assoc]

def lowCarryPairs (p d t X : ℕ) :=
  ((range X) ×ˢ (range X)).filter fun z => carryCount p d 0 z.1 z.2 < t

theorem low_bound {p t H X : ℕ} (hp : 2 ≤ p) (hu : p ≤ 2^H) (hX : p^(steps t H) ≤ X) :
    2^(2*H) * (lowCarryPairs p (steps t H) t X).card ≤ 4*(X*X) := by
  let d := steps t H
  let q := p^d
  let m := X/q+1
  have hq : 0 < q := pow_pos (by omega) _
  have h1 : X ≤ m*q := by
    unfold m
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (X/q)]
    have := Nat.div_add_mod X q
    have := Nat.mod_lt X hq
    omega
  have h2 : m*q ≤ 2*X := by
    unfold m
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (X/q)]
    have := Nat.mul_div_le X q
    change q ≤ X at hX
    omega
  let A := lowCarryPairs p d t X
  have e : A.card * (100^t*101^d) ≤ 101^t * mass p d 0 (m*q) := by
    unfold mass
    rw [← sum_product', Finset.mul_sum, ← smul_eq_mul, ← sum_const]
    have sub : A ⊆ range (m*q) ×ˢ range (m*q) :=
      (filter_subset _ _).trans (product_subset_product (range_mono h1) (range_mono h1))
    apply le_trans _ (sum_le_sum_of_subset sub)
    apply sum_le_sum
    intro z hz
    let v := carryCount p d 0 z.1 z.2
    have hg : v < t := (mem_filter.mp hz).2
    change _ ≤ 101^t * (101^(d-v)*100^v)
    calc
      _ ≤ 100^t*(101^v * 101^(d-v)) := by
        rw [← pow_add]
        exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))
      _ = (101^v*100^t)*101^(d-v) := by ring
      _ ≤ (100^v*101^t)*101^(d-v) := Nat.mul_le_mul_right _ (ratio hg.le)
      _ = _ := by ring
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 100^t*40400^d by positivity)
  change 100^t*40400^d*(2^(2*H)*A.card) ≤ _
  calc
    _ = 2^(2*H)*400^d*(A.card * (100^t*101^d)) := by
      rw [show (40400 : ℕ) = 400*101 by decide, mul_pow]; ring
    _ ≤ 2^(2*H)*400^d*(101^t * mass p d 0 (m*q)) := Nat.mul_le_mul_left _ e
    _ = 2^(2*H)*101^t * (400^d * mass p d 0 (m*q)) := by ring
    _ ≤ 2^(2*H)*101^t * (potential p 0 * 40201^d * ((m*q)*(m*q))) :=
      Nat.mul_le_mul_left _ (mass_bound hp d 0 m (by decide))
    _ = 2^(2*H)*101^t*potential p 0*40201^d * ((m*q)*(m*q)) := by ring
    _ ≤ 100^t*40400^d * ((2*X)*(2*X)) := Nat.mul_le_mul (discount hu t) (Nat.mul_le_mul h2 h2)
    _ = _ := by ring

def need (p r H : ℕ) := r/(p-1)+3*H
def depth (p r H : ℕ) := steps (need p r H) H

theorem depth_le {p r H E : ℕ} (hp : 2 ≤ p) (hu : p ≤ 2^H)
    (hh : 0 < H) (he : 100*(r+1100*H*H) ≤ 49*E) : p^(depth p r H) ≤ 2^E := by
  have h : p ≤ 2^(p-1) := by
    have h := Nat.lt_two_pow_self (n := p-1)
    omega
  have h1 : p^(r/(p-1)) ≤ 2^r := by
    apply (Nat.pow_le_pow_left h _).trans
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (Nat.mul_div_le _ _)
  have hd : depth p r H * 49 ≤ (r/(p-1)+1100*H)*100 := by
    unfold depth steps need
    omega
  apply (Nat.pow_le_pow_iff_left (by decide : (49:ℕ) ≠ 0)).mp
  rw [← pow_mul, ← pow_mul]
  apply (Nat.pow_le_pow_right (by omega : 0 < p) hd).trans
  rw [pow_mul, pow_add]
  apply (Nat.pow_le_pow_left (Nat.mul_le_mul h1 (Nat.pow_le_pow_left hu (1100*H))) _).trans
  rw [← pow_mul, ← pow_add, ← pow_mul, Nat.mul_comm E, Nat.mul_comm _ 100,
    Nat.mul_left_comm H 1100]
  exact Nat.pow_le_pow_right (by decide) (by rw [Nat.mul_assoc 1100] at he; exact he)

/-- Simultaneous certificate. For large primes compare the two binomial
rows at n and n+r. If the left window is a unit, the row at n suffices.
If the right window is a unit, the row at n+r suffices. -/
theorem split_dvd {a n r H : ℕ} (hr : r ≤ a) (han : a ≤ n+r)
    (hsmall : ∀ p, p.Prime → p ≤ 2^H → need p r H ≤ carryCount p (depth p r H) 0 a (n+r-a))
    (small : ∀ p, p.Prime → p ≤ 2^H → ∀ j ∈ Icc 1 r, ¬p^(3*H) ∣ n+j)
    (large : ∀ p ∈ (a.descFactorial r).primeFactors, 2^H < p →
      ∀ j ∈ Icc 1 r, ¬p ∣ n+j) :
    a ! * (n+r-a)! ∣ n ! := by
  apply (factorization_le_iff_dvd (Nat.mul_ne_zero (factorial_ne_zero _)
    (factorial_ne_zero _)) (factorial_ne_zero _)).mp
  intro p
  by_cases hp : ¬p.Prime
  · simp [factorization_eq_zero_of_not_prime _ hp]
  replace hp := not_not.mp hp
  rw [factorization_mul (factorial_ne_zero _) (factorial_ne_zero _), Finsupp.add_apply]
  have e := carryCount_le hp (depth p r H) a (n+r-a) 0 (by decide)
  rw [add_zero, Nat.add_sub_of_le han] at e
  by_cases hs : p ≤ 2^H
  · have h := windowCost hp (small p hp hs)
    have c := hsmall p hp hs
    unfold need at c
    have hf := factorization_factorial_le_div_pred hp r
    omega
  by_cases hd : p ∣ a.descFactorial r
  · have hl : 2^H < p := by omega
    have v : (n+r)!.factorization p = n.factorial.factorization p := by
      have h := large p (mem_primeFactors.mpr ⟨hp, hd, (descFactorial_pos.mpr hr).ne'⟩) hl
      suffices ∀ s ≤ r, (n+s)!.factorization p = n.factorial.factorization p from this r le_rfl
      intro s
      induction s with
      | zero => simp
      | succ s ih =>
        intro hsr
        rw [← Nat.add_assoc, factorial_succ, factorization_mul (by omega)
          (factorial_ne_zero _), Finsupp.add_apply, factorization_eq_zero_of_not_dvd
            (show ¬p ∣ n+s+1 by rw [Nat.add_assoc]; exact h _ (by simp; omega)),
          zero_add, ih (by omega)]
    omega
  · have e := congrArg (fun z : ℕ => z.factorization p) (factorial_mul_descFactorial hr)

    rw [factorization_mul (factorial_ne_zero _) (descFactorial_pos.mpr hr).ne',
      Finsupp.add_apply, factorization_eq_zero_of_not_dvd hd, add_zero] at e
    rw [← e, show n+r-a = n-(a-r) by omega]
    rw [← Finsupp.add_apply, ← factorization_mul (factorial_ne_zero _) (factorial_ne_zero _)]
    apply factorization_le_factorization_of_dvd_right _ (Nat.mul_ne_zero
      (factorial_ne_zero _) (factorial_ne_zero _)) (factorial_ne_zero _)
    rw [← choose_mul_factorial_mul_factorial (show a-r ≤ n by omega), mul_assoc]
    exact dvd_mul_left _ _

def hits (x s q : ℕ) : Finset ℕ :=
  (Icc 1 s).biUnion fun j => (Icc 1 x).filter fun n => q ∣ n+j

theorem hits_le {x s q M : ℕ} (hm : 0 < M) (hq : M ≤ q) :
    (hits x s q).card ≤ s * ((x+s)/M) := by
  unfold hits
  apply card_biUnion_le.trans
  have h (j : ℕ) (hj : j ∈ Icc 1 s) :
      ((Icc 1 x).filter fun n => q ∣ n+j).card ≤ (x+s)/M := by
    rw [← show (Icc 1 ((x+s)/M)).card = (x+s)/M by simp]
    apply card_le_card_of_injOn (fun n => (n+j)/q)
    · intro n hn
      obtain ⟨hn, hd⟩ := mem_filter.mp hn
      obtain ⟨lo, hi⟩ := mem_Icc.mp hn
      have he := Nat.mul_div_cancel' hd
      simp only [SetLike.mem_coe, mem_Icc]
      constructor
      · exact Nat.div_pos (Nat.le_of_dvd (by omega) hd) (by omega)
      · apply (Nat.le_div_iff_mul_le hm).mpr
        rw [mul_comm]
        exact (Nat.mul_le_mul_right _ hq).trans (by rw [he]; exact Nat.add_le_add hi (mem_Icc.mp hj).2)
    · intro n hn m hm' h
      have e := Nat.mul_div_cancel' (mem_filter.mp hn).2
      have e' := Nat.mul_div_cancel' (mem_filter.mp hm').2
      change (n+j)/q = (m+j)/q at h
      rw [h, e'] at e
      omega
  simpa using sum_le_sum h

private theorem desc_hit {p a r : ℕ} (hp : p.Prime) (ha : r ≤ a)
    (hd : p ∣ a.descFactorial r) : ∃ j ∈ Icc 1 r, p ∣ a+1-j := by
  induction r with
  | zero => simp [hp.not_dvd_one] at hd
  | succ r ih =>
    rw [descFactorial_succ, hp.dvd_mul] at hd
    rcases hd with h|h
    · exact ⟨r+1, by simp, by simpa using h⟩
    · obtain ⟨j, hj, he⟩ := ih (by omega) h
      exact ⟨j, by simp at hj ⊢; omega, he⟩

def excluded (s : Finset ℕ) (x r : ℕ) (q : ℕ → ℕ) : Finset ℕ :=
  s.biUnion fun p => hits x r (q p)

theorem excluded_le {s : Finset ℕ} {x r M : ℕ} {q : ℕ → ℕ} (hm : 0 < M)
    (hq : ∀ p ∈ s, M ≤ q p) :
    M * (excluded s x r q).card ≤ s.card * r * (x+r) := by
  have h : (excluded s x r q).card ≤ s.card * (r * ((x+r)/M)) := by
    unfold excluded
    apply card_biUnion_le.trans
    simpa using sum_le_sum (s := s) (fun p hp =>
      hits_le (x := x) (s := r) hm (hq p hp))
  apply (Nat.mul_le_mul_left M h).trans
  rw [← Nat.mul_assoc s.card, Nat.mul_left_comm M]
  exact Nat.mul_le_mul_left _ (Nat.mul_div_le _ _)

def smallBases (r : ℕ) := (Icc 1 r).filter Nat.Prime

/-- Bound a sum of products of two counts of multiples by telescoping
the integer quotients of T*Y. This also bounds the sum over primes. -/
theorem telescope (T Y M : ℕ) (hm : 0 < M) (ht : M ≤ T) :
    M * (∑ p ∈ Ico M T, (T/(p+1)) * (Y/(p+1))) ≤ T*Y := by
  suffices h : (∑ p ∈ Ico M T, (T/(p+1)) * (Y/(p+1))) + T*Y/T ≤ T*Y/M by
    exact (Nat.mul_le_mul_left M ((Nat.le_add_right _ _).trans h)).trans (Nat.mul_div_le _ _)
  ·
    generalize hZ : T*Y = Z
    suffices h : ∀ U ≥ M, (∑ p ∈ Ico M U, (T/(p+1)) * (Y/(p+1))) + Z/U ≤ Z/M from h T ht
    intro U hU
    induction U, hU using Nat.le_induction with
    | base => simp
    | succ u hu ih =>
      rw [sum_Ico_succ_top hu, Nat.add_assoc]
      apply le_trans _ ih
      apply Nat.add_le_add_left
      apply (Nat.le_div_iff_mul_le (by omega : 0 < u)).mpr
      have e : T/(u+1) * (Y/(u+1)) * (u+1) ≤ Z/(u+1) := by
        apply (Nat.le_div_iff_mul_le (by omega : 0 < u+1)).mpr
        rw [← hZ]
        convert Nat.mul_le_mul (Nat.mul_div_le T (u+1)) (Nat.mul_div_le Y (u+1)) using 1
        ring
      have h := Nat.mul_div_le Z (u+1)
      rw [Nat.add_mul] at h
      rw [Nat.add_mul]
      have h' := Nat.mul_le_mul_left (T/(u+1) * (Y/(u+1))) (Nat.le_succ u)
      change _ ≤ T/(u+1) * (Y/(u+1)) * (u+1) at h'
      rw [Nat.mul_comm (Z/(u+1))]
      omega

/-- Three exceptional sets of pairs (n,u). The intended pair is (u+r,n-u). -/
def sparse (x r H : ℕ) :=
  ((smallBases (2^H)).biUnion fun p => lowCarryPairs p (depth p r H) (need p r H) (2*x)).image
    (fun z => (z.1+z.2-r, z.1-r))

def heavy (x r H : ℕ) :=
  (excluded (smallBases (2^H)) x r (fun p => p^(3*H))) ×ˢ Icc 1 x

def shared (x r H : ℕ) :=
  (Ico (2^H) (x+r)).biUnion fun i => (hits x r (i+1)) ×ˢ (hits x r (i+1))

def bad (x r H : ℕ) := (sparse x r H ∪ heavy x r H) ∪ shared x r H

theorem valid {n u x r H : ℕ} (hn : n ∈ Icc 1 x) (hu : u ∈ Icc 1 n)
    (hr : r < x) (h : (n,u) ∉ bad x r H) :
    (u+r)! * (n-u)! ∣ n ! := by
  unfold bad at h
  simp only [mem_union, not_or] at h
  have hnx := mem_Icc.mp hn
  have hun := mem_Icc.mp hu
  have hux : u ∈ Icc 1 x := mem_Icc.mpr (by omega)
  rw [show n-u = n+r-(u+r) by omega]
  apply split_dvd (H := H) (by omega) (by omega)
  · intro p pp hle
    by_contra! he
    apply h.1.1
    apply mem_image.mpr
    refine ⟨(u+r, n+r-(u+r)), ?_, ?_⟩
    · refine mem_biUnion.mpr ⟨p, mem_filter.mpr ⟨mem_Icc.mpr ⟨pp.pos, hle⟩, pp⟩,
        mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr ?_, mem_range.mpr ?_⟩, he⟩⟩ <;>
        dsimp <;> omega
    · dsimp; congr 1 <;> omega
  · intro p pp hle j hj hd
    exact h.1.2 (mem_product.mpr ⟨mem_biUnion.mpr ⟨p, mem_filter.mpr
      ⟨mem_Icc.mpr ⟨pp.pos, hle⟩, pp⟩, mem_biUnion.mpr
        ⟨j, hj, mem_filter.mpr ⟨hn, hd⟩⟩⟩, hux⟩)
  · intro p hpf hgt j hj hd
    obtain ⟨pp, hpd, _⟩ := mem_primeFactors.mp hpf
    obtain ⟨i, hi, hd'⟩ := desc_hit pp (by omega : r ≤ u+r) hpd
    have hji := mem_Icc.mp hi
    have hj' := mem_Icc.mp hj
    have hle : p ≤ n+j := Nat.le_of_dvd (by omega) hd
    apply h.2
    refine mem_biUnion.mpr ⟨p-1, mem_Ico.mpr (by omega), ?_⟩
    rw [Nat.sub_add_cancel pp.pos]
    apply mem_product.mpr
    refine ⟨mem_biUnion.mpr ⟨j, hj, mem_filter.mpr ⟨hn, hd⟩⟩, ?_⟩
    refine mem_biUnion.mpr ⟨r+1-i, mem_Icc.mpr (by omega), mem_filter.mpr ⟨hux, ?_⟩⟩
    rwa [show u+(r+1-i) = u+r+1-i by omega]

private theorem bases_card (R : ℕ) : (smallBases R).card ≤ R := by
  simpa [smallBases] using card_filter_le (Icc 1 R) Nat.Prime

theorem sparse_le {x r H E : ℕ} (hh : 0 < H) (hx : 2^E ≤ x) (he : 100*(r+1100*H*H) ≤ 49*E) :
    2^H * (sparse x r H).card ≤ 16*(x*x) := by
  have per (p : ℕ) (hp : p ∈ smallBases (2^H)) :
      2^(2*H) * (lowCarryPairs p (depth p r H) (need p r H) (2*x)).card ≤ 16*(x*x) := by
    obtain ⟨hm, pp⟩ := mem_filter.mp hp
    have hu := (mem_Icc.mp hm).2
    apply (low_bound (t := need p r H) (H := H) (X := 2*x) pp.two_le hu
      ((depth_le (r := r) pp.two_le hu hh he).trans (hx.trans (by omega)))).trans
    exact le_of_eq (by ring)
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 2^H by positivity)
  rw [← Nat.mul_assoc, ← pow_add, ← two_mul]
  unfold sparse
  apply (Nat.mul_le_mul_left _ (card_image_le.trans card_biUnion_le)).trans
  rw [Finset.mul_sum]
  apply (sum_le_sum per).trans
  rw [sum_const, smul_eq_mul]
  exact Nat.mul_le_mul_right _ (bases_card _)

theorem shared_le {x r H : ℕ} (hx : 2^H ≤ x+r) :
    2^H * (shared x r H).card ≤ r*r*((x+r)*(x+r)) := by
  have per (i : ℕ) (_ : i ∈ Ico (2^H) (x+r)) :
      ((hits x r (i+1)) ×ˢ (hits x r (i+1))).card ≤
        r*r * ((x+r)/(i+1) * ((x+r)/(i+1))) := by
    rw [card_product]
    have h := hits_le (x := x) (s := r) (Nat.succ_pos i) le_rfl
    exact (Nat.mul_le_mul h h).trans_eq (by ring)
  unfold shared
  apply (Nat.mul_le_mul_left _ (card_biUnion_le.trans (sum_le_sum per))).trans
  rw [← Finset.mul_sum, Nat.mul_left_comm]
  exact Nat.mul_le_mul_left _ (telescope (x+r) (x+r) _ (by positivity) hx)

theorem heavy_le (x r H : ℕ) :
    2^H * (heavy x r H).card ≤ r*(x+r)*x := by
  have h := excluded_le (s := smallBases (2^H)) (x := x) (r := r)
    (q := fun p => p^(3*H)) (show 0 < 2^(H+H) by positivity)
    (fun p hp => (Nat.pow_le_pow_right (by decide : 0 < 2)
      (show H+H ≤ 3*H by omega)).trans (Nat.pow_le_pow_left (mem_filter.mp hp).2.two_le _))
  rw [pow_add, Nat.mul_assoc] at h
  unfold heavy
  rw [card_product, Nat.card_Icc, Nat.add_sub_cancel, ← Nat.mul_assoc]
  apply Nat.mul_le_mul_right
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 2^H by positivity)
  apply h.trans
  rw [← Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (bases_card _))

theorem bad_le {x r H E D : ℕ} (hd : 0 < D) (hr : 0 < r) (hh : 0 < H)
    (hx : 2^E ≤ x) (he : 100*(r+1100*H*H) ≤ 49*E) (hc : 22*(D*D)*(r*r) ≤ 2^H) :
    D*D * (bad x r H).card ≤ x*x := by
  have hx' : 2^H ≤ x := by
    have h : H ≤ 1100*H*H := Nat.le_mul_of_pos_left _ (by omega)
    exact (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)).trans hx
  have hr' : r ≤ r*r := Nat.le_mul_of_pos_left _ hr
  have hdc : r*r ≤ 2^H := (Nat.le_mul_of_pos_left _ (by positivity : 0 < 22*(D*D))).trans hc
  have hxr : x+r ≤ 2*x := by omega
  let Z := r*r*(x*x)
  have hs : 2^H*(sparse x r H).card ≤ 16*Z := by
    apply (sparse_le hh hx he).trans
    exact Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (by positivity))
  have hl : 2^H*(shared x r H).card ≤ 4*Z := by
    apply (shared_le (r := r) (hx'.trans (by omega))).trans
    apply (Nat.mul_le_mul_left (r*r) (Nat.mul_le_mul hxr hxr)).trans
    unfold Z
    exact le_of_eq (by ring)
  have hm : 2^H*(heavy x r H).card ≤ 2*Z := by
    apply (heavy_le x r H).trans
    apply (Nat.mul_le_mul_right x (Nat.mul_le_mul hr' hxr)).trans
    unfold Z
    exact le_of_eq (by ring)
  have he : 2^H*(bad x r H).card ≤ 22*Z := by
    unfold bad
    apply (Nat.mul_le_mul_left _ ((card_union_le _ _).trans
      (Nat.add_le_add (card_union_le _ _) le_rfl))).trans
    rw [Nat.mul_add, Nat.mul_add]
    omega
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 2^H by positivity)
  rw [Nat.mul_left_comm]
  apply le_trans _ (Nat.mul_le_mul_right (x*x) hc)
  apply (Nat.mul_le_mul_left _ he).trans
  unfold Z
  exact le_of_eq (by ring)

/-- A maximizing tuple exists and has total at least its target for k positive. -/
private theorem attain {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    ∃ v : Fin k → ℕ, (∏ i, (v i)!) ∣ n ! ∧ (∑ i, v i) = n + g k n := by
  let S := { ((∑ i, a i) - n) | (a : Fin k → ℕ) (_ : (∏ i, (a i) !) ∣ n !) }
  have fallback : ∃ v : Fin k → ℕ, (∏ i, (v i)!) ∣ n ! ∧ (∑ i, v i) = n := by
    obtain ⟨l, rfl⟩ : ∃ l, k = l+1 := ⟨k-1, by omega⟩
    exact ⟨Fin.cons n (fun _ => 0), by simp [Fin.prod_univ_succ], by simp [Fin.sum_univ_succ]⟩
  by_cases hz : g k n = 0
  · simpa [hz] using fallback
  obtain ⟨w, hw, ew⟩ := fallback
  have hne : S.Nonempty := ⟨0, w, hw, by omega⟩
  obtain ⟨v, hv, ev⟩ := Nat.sSup_mem hne (bounded k n)
  change (∑ i, v i) - n = g k n at ev
  exact ⟨v, hv, by omega⟩

/-- Appending a split to an existing tuple preserves its full excess. -/
theorem extend {k n r u : ℕ} (hk : 1 ≤ k) (hu : u ≤ n)
    (hd : (u+r)! * (n-u)! ∣ n !) : g k (n-u)+r ≤ g (k+1) n := by
  obtain ⟨v, hv, ev⟩ := attain hk (n-u)
  apply le_csSup (bounded _ _)
  refine ⟨Fin.cons (u+r) v, ?_, ?_⟩
  · rw [Fin.prod_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    exact (Nat.mul_dvd_mul (dvd_refl _) hv).trans hd
  · rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, ev]
    omega

def row (B : Finset (ℕ × ℕ)) (n : ℕ) := B.filter fun z => z.1 = n

/-- Discard targets with at least t bad choices. Fewer than t targets are discarded. -/
def blocked (B : Finset (ℕ × ℕ)) (x t : ℕ) :=
  (Icc 1 x).filter fun n => t ≤ (row B n).card

theorem blocked_lt {B : Finset (ℕ × ℕ)} {x t : ℕ} (h : B.card < t*t) :
    (blocked B x t).card < t := by
  by_contra! he
  have lo : t*t ≤ ∑ n ∈ blocked B x t, (row B n).card := by
    apply (Nat.mul_le_mul_right t he).trans
    rw [← smul_eq_mul, ← sum_const]
    exact sum_le_sum fun n hn => (mem_filter.mp hn).2
  unfold row at lo
  rw [sum_card_fiberwise_eq_card_filter B (blocked B x t) Prod.fst] at lo
  exact Nat.not_le_of_gt h (lo.trans (card_filter_le _ _))

/-- At a surviving target, choose a split whose remainder also survives. -/
theorem next_split {B : Finset (ℕ × ℕ)} {x n t : ℕ} (h : B.card < t*t)
    (hn : n ∈ Icc 1 x) (hl : 2*t ≤ n) (hs : n ∉ blocked B x t) :
    ∃ u ∈ Icc 1 (2*t), (n,u) ∉ B ∧ n-u ∉ blocked B x t := by
  let S := Icc 1 (2*t)
  let A := S.filter fun u => (n,u) ∈ B
  let C := S.filter fun u => n-u ∈ blocked B x t
  have ha : A.card < t := by
    have he : (row B n).card < t := lt_of_not_ge fun e => hs (mem_filter.mpr ⟨hn, e⟩)
    apply lt_of_le_of_lt _ he
    apply card_le_card_of_injOn (fun u => (n,u))
    · intro u hu
      exact mem_filter.mpr ⟨(mem_filter.mp hu).2, rfl⟩
    · intro u _ v _ e
      exact congrArg Prod.snd e
  have hc : C.card < t := by
    apply lt_of_le_of_lt _ (blocked_lt (x := x) h)
    apply card_le_card_of_injOn (fun u => n-u)
    · intro u hu
      exact (mem_filter.mp hu).2
    · intro u hu v hv e
      have := (mem_Icc.mp (mem_filter.mp hu).1).2
      have := (mem_Icc.mp (mem_filter.mp hv).1).2
      change n-u = n-v at e
      omega
  by_contra! hn'
  have sub : S ⊆ A ∪ C := by
    intro u hu
    by_cases e : (n,u) ∈ B
    · exact mem_union_left _ (mem_filter.mpr ⟨hu, e⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hu, hn' u hu e⟩)
  have e := (card_le_card sub).trans (card_union_le _ _)
  rw [show S.card = 2*t by simp [S]] at e
  omega

/-- The same exceptional set works at every step. Each step uses at most 2t
from the target and adds r to the total excess. -/
theorem iterate {x r H t n : ℕ} (h : (bad x r H).card < t*t) (hr : r < x)
    (hn : n ∈ Icc 1 x) (hs : n ∉ blocked (bad x r H) x t) (m : ℕ)
    (hl : m*(2*t) < n) : m*r ≤ g (m+1) n := by
  induction m generalizing n with
  | zero => simp
  | succ m ih =>
    rw [Nat.succ_mul] at hl ⊢
    obtain ⟨u, hu, he, hs'⟩ := next_split h hn (by omega) hs
    obtain ⟨_, _⟩ := mem_Icc.mp hu
    have hn' := mem_Icc.mp hn
    have hi := ih (n := n-u) (mem_Icc.mpr (by omega)) hs' (by omega)
    exact (Nat.add_le_add_right hi r).trans
      (extend (by omega) (by omega) (valid hn (mem_Icc.mpr (by omega)) hr he))

/-- Quantitative density theorem for arbitrarily many factors. -/
theorem exceptions {x r H E D : ℕ} (m : ℕ) (hr : 0 < r) (hh : 0 < H) (hd : 0 < D)
    (hx : 2^E ≤ x) (he : 100*(r+1100*H*H) ≤ 49*E) (hc : 22*(D*D)*(r*r) ≤ 2^H)
    (hdx : D ≤ x) :
    D * ((Icc 1 x).filter fun n => g (m+1) n < m*r).card ≤ (4*m+1)*x := by
  let t := x/D+1
  have hl : x < D*t := by
    unfold t
    rw [Nat.mul_add, Nat.mul_one]
    have := Nat.div_add_mod x D
    have := Nat.mod_lt x hd
    omega
  have hu : D*t ≤ 2*x := by
    unfold t
    rw [Nat.mul_add, Nat.mul_one]
    have := Nat.mul_div_le x D
    omega
  have hb : (bad x r H).card < t*t := by
    apply Nat.lt_of_mul_lt_mul_left (a := D*D)
    apply (bad_le hd hr hh hx he hc).trans_lt
    rw [Nat.mul_mul_mul_comm]
    exact Nat.mul_lt_mul_of_lt_of_lt hl hl
  have hrx : r < x :=
    Nat.lt_two_pow_self.trans_le ((Nat.pow_le_pow_right (by decide) (by omega : r ≤ E)).trans hx)
  let T := blocked (bad x r H) x t
  have hT : T.card < t := blocked_lt hb
  have sub : ((Icc 1 x).filter fun n => g (m+1) n < m*r) ⊆ Icc 1 (m*(2*t)) ∪ T := by
    intro n hn
    obtain ⟨hn', hn''⟩ := mem_filter.mp hn
    by_cases ht : n ∈ T
    · exact mem_union_right _ ht
    · exact mem_union_left _ (mem_Icc.mpr ⟨(mem_Icc.mp hn').1,
        le_of_not_gt fun e => Nat.not_le_of_gt hn'' (iterate hb hrx hn' ht m e)⟩)
  apply (Nat.mul_le_mul_left D ((card_le_card sub).trans (card_union_le _ _))).trans
  rw [Nat.card_Icc, Nat.add_sub_cancel, Nat.mul_add, Nat.add_mul, Nat.one_mul]
  apply Nat.add_le_add
  · convert Nat.mul_le_mul_left (2*m) hu using 1 <;> first | rfl | ring
  · exact (Nat.mul_le_mul_left D (by unfold t at hT; omega : T.card ≤ x/D)).trans
      (Nat.mul_div_le _ _)

private theorem square_bound {s : ℕ} (hs : 40 ≤ s) :
    4400000*(48+6*s)*(48+6*s) ≤ 2^s := by
  induction s, hs using Nat.le_induction with
  | base => decide
  | succ s hs ih =>
    rw [pow_succ]
    have h : 40*s ≤ s*s := Nat.mul_le_mul_right _ hs
    nlinarith

/-- For 1 ≤ m ≤ floor(log₂ x), all but at most 5x/(8192 floor(log₂ x) 2^z)
targets have excess at least m times floor(0.489 floor(log₂ x)) with m+1 factors. -/
theorem density_lower {m x z : ℕ} (hz : 17600000*z*z ≤ log 2 x) (hm : 1 ≤ m) (hml : m ≤ log 2 x)
    (hx : 2^40 ≤ log 2 x) :
    8192 * log 2 x * 2^z * ((Icc 1 x).filter fun n =>
      g (m+1) n < m*(489*log 2 x/1000)).card ≤ 5*x := by
  let L := log 2 x
  let s := log 2 L
  let H := 48+6*s+2*z
  let D := 8192*m*L*2^z
  let r := 489*L/1000
  have hL : 1099511627776 ≤ L := hx
  have hs : 40 ≤ s := (Nat.le_log_iff_pow_le (by decide : 1 < 2) (by omega : L ≠ 0)).mpr hx
  have hr : 0 < r := by unfold r; omega
  have hh : 0 < H := by unfold H; omega
  have hd : 0 < D := by unfold D; positivity
  have hu : 1100000*H*H ≤ L := by
    have hA : 4400000*(48+6*s)*(48+6*s) ≤ L :=
      (square_bound hs).trans (Nat.pow_log_le_self _ (by omega))
    change 17600000*z*z ≤ L at hz
    unfold H
    nlinarith
  have hx' : x ≠ 0 := by intro e; simp [L,e] at hL
  have lo : 100*(r+1100*H*H) ≤ 49*L := by
    rw [Nat.mul_assoc 1100]
    rw [Nat.mul_assoc 1100000] at hu
    unfold r
    omega
  have hi : 22*(D*D)*(r*r) ≤ 2^H := by
    let P := 2^(s+1)
    have h : L ≤ P := (Nat.lt_pow_succ_log_self (by decide) L).le
    have h1 : r ≤ P := by unfold r; omega
    have h2 : D ≤ 8192*P*P*2^z := Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul_left _ (hml.trans h)) h)
    apply (Nat.mul_le_mul (Nat.mul_le_mul_left 22 (Nat.mul_le_mul h2 h2))
      (Nat.mul_le_mul h1 h1)).trans
    rw [show H = 42+(s+1)*6+z*2 by unfold H; omega, pow_add, pow_add, pow_mul, pow_mul]
    change _ ≤ 2^42 * P^6 * (2^z)^2
    calc
      _ = (22*8192*8192)*P^6*(2^z)^2 := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))
  have hdx : D ≤ x := by
    have h1 : D ≤ 22*(D*D)*(r*r) := by
      apply (Nat.le_mul_of_pos_left D (by decide : 0 < 22)).trans
      exact (Nat.mul_le_mul_left 22 (Nat.le_mul_of_pos_left D hd)).trans
        (Nat.le_mul_of_pos_right _ (by positivity))
    have h2 : H ≤ 1100000*H*H := Nat.le_mul_of_pos_left H (by positivity)
    exact h1.trans (hi.trans ((Nat.pow_le_pow_right (by decide) (h2.trans hu)).trans
      (Nat.pow_log_le_self _ hx')))
  have h := exceptions m hr hh hd (Nat.pow_log_le_self 2 hx') lo hi hdx
  apply Nat.le_of_mul_le_mul_left _ hm
  rw [← Nat.mul_assoc, show m*(8192*log 2 x*2^z) = D by unfold D L; ring]
  apply h.trans
  rw [← Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ (by omega)

/-- Main summatory bound for the exact maximum. No limit is asserted. -/
theorem log_lower {k x : ℕ} (hk : 2 ≤ k) (hkl : k-1 ≤ log 2 x)
    (hx : 2^40 ≤ log 2 x) :
    488*(k-1)*x*log 2 x ≤ 1000 * ∑ n ∈ Icc 1 x, g k n := by
  let m := k-1
  let r := 489*log 2 x/1000
  let S := (Icc 1 x).filter fun n => ¬ g k n < m*r
  have h := density_lower (z := 0) (by simp) (by unfold m; omega : 1 ≤ m) hkl hx
  rw [pow_zero, Nat.mul_one] at h
  rw [show m+1 = k by unfold m; omega] at h
  have ec := card_filter_add_card_filter_not (s := Icc 1 x) (fun n => g k n < m*r)
  rw [Nat.card_Icc, Nat.add_sub_cancel] at ec
  have hcard : 8187*x ≤ 8192*S.card := by
    have h1 : 8192 ≤ 8192*log 2 x := by omega
    have h2 := (Nat.mul_le_mul_right _ h1).trans h
    unfold S r at *
    omega
  have bound : S.card * (m*r) ≤ ∑ n ∈ Icc 1 x, g k n := by
    rw [← smul_eq_mul, ← sum_const]
    apply le_trans _ (sum_le_sum_of_subset (show S ⊆ Icc 1 x from filter_subset _ _))
    exact sum_le_sum (fun n hn => le_of_not_gt (mem_filter.mp hn).2)
  have he : 8192*488*log 2 x ≤ 1000*8187*r := by unfold r; omega
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 8192)
  calc
    _ = m*x*(8192*488*log 2 x) := by unfold m; ring
    _ ≤ m*x*(1000*8187*r) := Nat.mul_le_mul_left _ he
    _ = (8187*x)*(1000*(m*r)) := by ring
    _ ≤ (8192*S.card)*(1000*(m*r)) := Nat.mul_le_mul_right _ hcard
    _ = 8192*(1000*(S.card*(m*r))) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ bound)

/-- With one extra factorial the lower bound holds at every sufficiently large input. -/
theorem pointwise_log {k n : ℕ} (hk : 3 ≤ k) (hkl : k-2 ≤ log 2 n)
    (hx : 2^40 ≤ log 2 n) :
    (k-2)*(489*log 2 n/1000) ≤ g k n := by
  let m := k-2
  have h := density_lower (z := 0) (by simp) (by unfold m; omega : 1 ≤ m) hkl hx
  rw [pow_zero, Nat.mul_one] at h
  have hpos : 0 < n := Nat.pos_of_ne_zero (by intro e; simp [e] at hx)
  have ex : ∃ q ∈ Icc 1 n, m*(489*log 2 n/1000) ≤ g (m+1) q := by
    by_contra! hbad
    rw [filter_true_of_mem hbad, Nat.card_Icc, Nat.add_sub_cancel] at h
    have h' := Nat.le_of_mul_le_mul_right h hpos
    omega
  obtain ⟨q,hq,he⟩ := ex
  have hq' := (mem_Icc.mp hq).2
  have hd : (n-q+0)! * (n-(n-q))! ∣ n ! := by
    rw [add_zero, ← choose_mul_factorial_mul_factorial (Nat.sub_le n q), mul_assoc]
    exact dvd_mul_left _ _
  have ht := extend (k := m+1) (by omega) (Nat.sub_le n q) hd
  rw [show n-(n-q) = q by omega, add_zero, show m+1+1 = k by unfold m; omega] at ht
  exact he.trans ht

/-- The real summatory expression from part (i), with natural logarithm. -/
theorem real_lower {k x : ℕ} (hk : 2 ≤ k) (hkl : k-1 ≤ log 2 x)
    (hx : 2^40 ≤ log 2 x) :
    (0.704 : ℝ) * (k-1 : ℕ) * x * Real.log x ≤
      ∑ n ∈ Icc 1 x, (g k n : ℝ) := by
  have hp : 0 < x := Nat.pos_of_ne_zero (by intro e; simp [e] at hx)
  have h : (488 : ℝ)*(k-1 : ℕ)*x*(log 2 x : ℝ) ≤
      1000 * ∑ n ∈ Icc 1 x, (g k n : ℝ) := by
    exact_mod_cast log_lower hk hkl hx
  have hu : (x : ℝ) ≤ (2 : ℝ)^(log 2 x+1) := by
    exact_mod_cast (Nat.lt_pow_succ_log_self (by decide : 1 < 2) x).le
  have hl := Real.log_le_log (by exact_mod_cast hp) hu
  rw [Real.log_pow, Nat.cast_add, Nat.cast_one] at hl
  have hc : 704 * Real.log x ≤ 488 * (log 2 x : ℝ) := by
    have hL : (1099511627776 : ℝ) ≤ (log 2 x : ℝ) := by exact_mod_cast hx
    have h2 := mul_le_mul_of_nonneg_left Real.log_two_lt_d9.le
      (by positivity : 0 ≤ (log 2 x : ℝ)+1)
    linarith
  apply le_of_mul_le_mul_left _ (by norm_num : (0:ℝ) < 1000)
  apply le_trans _ h
  convert mul_le_mul_of_nonneg_left hc
    (by positivity : (0:ℝ) ≤ ((k-1 : ℕ) : ℝ) * x) using 1 <;> first | rfl | ring

/-- A lower bound of the requested order for every fixed k ≥ 2. -/
theorem eventual_real_lower {k : ℕ} (hk : 2 ≤ k) :
    ∀ᶠ x : ℕ in Filter.atTop,
      (0.704 : ℝ) * (k-1 : ℕ) * x * Real.log x ≤
        ∑ n ∈ Icc 1 x, (g k n : ℝ) := by
  let L := max (k-1) (2^40)
  apply Filter.eventually_atTop.2
  refine ⟨2^L, ?_⟩
  intro x hx
  have hp : 0 < x := lt_of_lt_of_le (by positivity : 0 < 2^L) hx
  have h : L ≤ log 2 x := (Nat.le_log_iff_pow_le (by decide : 1 < 2) hp.ne').mpr hx
  exact real_lower hk ((le_max_left _ _).trans h) ((le_max_right _ _).trans h)

/-- Two consecutive valid splits. 6!5!3! divides 10!, with excess four. -/
example : 4 ≤ g 3 10 := by
  have h₁ := extend (k := 1) (n := 6) (u := 1) (r := 2) (by decide) (by decide) (by decide)
  have h₂ := extend (k := 2) (n := 10) (u := 4) (r := 2) (by decide) (by decide) (by decide)
  change g 1 5 + 2 ≤ g 2 6 at h₁
  change g 2 6 + 2 ≤ g 3 10 at h₂
  omega

/-- Increasing the middle argument by one breaks divisibility. -/
example : ¬ (6 ! * 6 ! * 3 ! ∣ 10 !) := by decide


/-- A bound for any selected inputs, even when they are selected after seeing g.
The additive loss is proportional to x, without a factor of log x. -/
theorem lower_on_subset {k x : ℕ} (hk : 2 ≤ k) (hkl : k-1 ≤ log 2 x)
    (hx : 2^40 ≤ log 2 x) (S : Finset ℕ) (hs : S ⊆ Icc 1 x) :
    S.card * ((k-1)*(489*log 2 x/1000)) ≤
      (∑ n ∈ S, g k n) + (k-1)*x := by
  let m := k - 1
  let r := 489*log 2 x/1000
  let B := S.filter (fun n => g k n < m*r)
  let A := S.filter (fun n => ¬ g k n < m*r)
  have hc : B.card + A.card = S.card :=
    card_filter_add_card_filter_not (s := S) (fun n => g k n < m*r)
  have hsub : B ⊆ (Icc 1 x).filter (fun n => g k n < m*r) := by
    intro n hn
    exact mem_filter.mpr ⟨hs (mem_filter.mp hn).1,(mem_filter.mp hn).2⟩
  have hd := density_lower (z := 0) (by simp) (by unfold m; omega : 1 ≤ m) hkl hx
  rw [pow_zero, Nat.mul_one, show m+1 = k by unfold m; omega] at hd
  have hb : 8192*log 2 x*B.card ≤ 5*x :=
    (Nat.mul_le_mul_left _ (card_le_card hsub)).trans hd
  have he : r*B.card ≤ x := by
    have h := Nat.mul_le_mul_right B.card (show 5*r ≤ 8192*log 2 x by unfold r; omega)
    rw [Nat.mul_assoc] at h
    exact Nat.le_of_mul_le_mul_left (h.trans hb) (by decide)
  have ha : A.card * (m*r) ≤ ∑ n ∈ S, g k n := by
    rw [← smul_eq_mul, ← sum_const]
    apply le_trans _ (sum_le_sum_of_subset (show A ⊆ S from filter_subset _ _))
    exact sum_le_sum (fun n hn => le_of_not_gt (mem_filter.mp hn).2)
  calc
    _ = A.card * (m*r) + m * (r*B.card) := by
      change S.card * (m*r) = _
      rw [← hc]
      ring
    _ ≤ _ := Nat.add_le_add ha (Nat.mul_le_mul_left m he)

open Filter
noncomputable section

/-- A lower coefficient for the sum with natural logarithms. -/
def low (k : ℕ) : ℝ := 0.489 * (k-1 : ℕ) / Real.log 2

/-- The two floors together cost less than two digits per extra factor. -/
private theorem round_loss (k x : ℕ) (hx : 0 < x) :
    low k * Real.log x ≤
      (((k-1)*(489*log 2 x/1000) : ℕ) : ℝ) + 2*(k-1 : ℕ) := by
  have hu : (x : ℝ) ≤ (2 : ℝ)^(log 2 x+1) := by
    exact_mod_cast (lt_pow_succ_log_self (by decide : 1 < 2) x).le
  have hl := Real.log_le_log (by exact_mod_cast hx) hu
  rw [Real.log_pow, Nat.cast_add, Nat.cast_one] at hl
  have ht : Real.log x / Real.log 2 ≤ (log 2 x : ℝ) + 1 :=
    (div_le_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 2))).mpr hl
  have hq : (489 : ℝ) * log 2 x ≤
      1000 * ((489*log 2 x/1000 : ℕ) : ℝ) + 1000 := by
    exact_mod_cast (show 489 * log 2 x ≤ 1000 * (489*log 2 x/1000) + 1000 by omega)
  have h : (0.489 : ℝ)*(Real.log x / Real.log 2) ≤
      ((489*log 2 x/1000 : ℕ) : ℝ) + 2 := by linarith
  rw [low, Nat.cast_mul]
  calc
    _ = ((k-1 : ℕ) : ℝ) * (0.489*(Real.log x / Real.log 2)) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) (k-1))).trans_eq (by ring)

/-- Summation with a linear remainder at the original cutoff. -/
theorem linear_remainder {k x : ℕ} (hk : 2 ≤ k) (hkl : k-1 ≤ log 2 x)
    (hx : 2^40 ≤ log 2 x) :
    low k * x * Real.log x ≤ (∑ n ∈ Icc 1 x, (g k n : ℝ)) + 3*(k-1 : ℕ)*x := by
  have h := lower_on_subset hk hkl hx (Icc 1 x) (Finset.Subset.refl _)
  rw [Nat.card_Icc, Nat.add_sub_cancel] at h
  have hr : (x : ℝ) * (((k-1)*(489*log 2 x/1000) : ℕ) : ℝ) ≤
      (∑ n ∈ Icc 1 x, (g k n : ℝ)) + (k-1 : ℕ)*x := by exact_mod_cast h
  have hp : 0 < x := Nat.pos_of_ne_zero (by intro he; simp [he] at hx)
  have hs := mul_le_mul_of_nonneg_left (round_loss k x hp) (Nat.cast_nonneg (α := ℝ) x)
  linarith

/-- Every smaller coefficient holds at all sufficiently large cutoffs. -/
theorem eventual_below {k : ℕ} (hk : 2 ≤ k) {c : ℝ} (hc : c < low k) :
    ∀ᶠ x : ℕ in atTop, c*x*Real.log x ≤ ∑ n ∈ Icc 1 x, (g k n : ℝ) := by
  have hl : Tendsto (fun x : ℕ => Real.log x) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  let L := max (k-1) (2^40)
  filter_upwards [eventually_ge_atTop (2^L),
    hl.eventually (eventually_ge_atTop (3*(k-1 : ℕ)/(low k-c)))] with x hx hlog
  have hp : 0 < x := lt_of_lt_of_le (by positivity : 0 < 2^L) hx
  have h : L ≤ log 2 x := (le_log_iff_pow_le (by decide : 1 < 2) hp.ne').mpr hx
  have hs := linear_remainder hk ((le_max_left _ _).trans h) ((le_max_right _ _).trans h)
  have he := mul_le_mul_of_nonneg_left ((div_le_iff₀ (sub_pos.mpr hc)).mp hlog)
    (Nat.cast_nonneg (α := ℝ) x)
  linarith
end
end Contribution.Erdos400Sharp
