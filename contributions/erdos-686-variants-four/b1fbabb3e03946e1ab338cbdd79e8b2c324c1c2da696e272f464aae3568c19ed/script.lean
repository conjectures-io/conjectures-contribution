import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Rat.Cast.Order
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
A certificate for ratios of disjoint consecutive products via continued fractions.

Centering the two blocks makes their ratio force a rational approximation with
quadratic error, uniformly in the block length. A rational approximation to the
root gives a small determinant, so very few lattice points need to be tested.
All approximation and candidate checks below use the Lean kernel.
-/

namespace Contribution.Erdos686FourLattice

def block (k n : ℕ) := (n + 1).ascFactorial k

def center (k n : ℕ) := 2*n + (k+1)

theorem block_eq (k n : ℕ) : (∏ i ∈ Finset.Icc 1 k, (n+i)) = block k n := by
  induction k with
  | zero => simp [block]
  | succ k ih =>
    rw [Finset.prod_Icc_succ_top (by omega), ih]
    unfold block
    rw [Nat.ascFactorial_succ, Nat.mul_comm, show n+k.succ=n+1+k by omega]

private theorem paired_prod (k m q : ℕ) :
    (∏ i ∈ Finset.range k, q^2 * ((m+1+i)*(m+1+(k-1-i)))) =
    (q^k * block k m)^2 := by
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_range, Finset.prod_range_reflect (fun j => m+1+j)]
  unfold block
  rw [Nat.ascFactorial_eq_prod_range, ← pow_mul, Nat.mul_comm 2 k, pow_mul]
  ring

private theorem prod_compare {s : Finset ℕ} {f g : ℕ → ℕ}
    (h : ∀ i ∈ s, f i ≤ g i) : (∏ i ∈ s, f i) ≤ ∏ i ∈ s, g i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact Nat.mul_le_mul (h a (by simp)) (ih fun i hi => h i (by simp [hi]))

/-- Pair the first factor with the last, second with penultimate, and so on.
The common shift subtracted from the squared center is the squared separation. -/
theorem compare_blocks {k m n p q : ℕ}
    (h : ∀ t : ℕ, t ≤ (k+1)^2 →
      q^2 * center k m ^2 + p^2*t ≤ p^2 * center k n ^2 + q^2*t) :
    q^k * block k m ≤ p^k * block k n := by
  apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
  rw [← paired_prod, ← paired_prod]
  apply prod_compare
  intro i hi
  have hi' := Finset.mem_range.mp hi
  let j := k-1-i
  have hj : k+1 = (i+1)+(j+1) := by dsimp [j]; omega
  let t := (k+1)^2 - 4*(i+1)*(j+1)
  have ht : t + 4*(i+1)*(j+1) = (k+1)^2 := by
    apply Nat.sub_add_cancel
    rw [hj]
    nlinarith [sq_nonneg ((i : ℤ) - j)]
  have hid (s : ℕ) : center k s ^ 2 = 4*((s+1+i)*(s+1+j)) + t := by
    unfold center
    rw [hj] at ht ⊢
    nlinarith only [ht]
  have hc := h t (Nat.sub_le _ _)
  rw [hid m, hid n] at hc
  change q^2*((m+1+i)*(m+1+j)) ≤ p^2*((n+1+i)*(n+1+j))
  nlinarith only [hc]

/-- Every solution lies in a narrow strip just below the line of slope `P/Q`.
Only the rational inequalities are hypotheses. No real roots have to be computed. -/
theorem narrow_strip {k m n p Q C M : ℕ}
    (hm : n ≤ m) (h : block k m = 4*block k n)
    (hp : Q ≤ p) (hlo : p^k < 4*Q^k)
    (hhi : 4*Q^k < (p+1)^k)
    (hC : p*(k+1)^2 ≤ Q*(k+1)^2 + Q*C)
    (hM : center k n ≤ M) (hsize : M^2 ≤ Q) :
    Q*center k m < (p+1)*center k n ∧
    (p+1)*center k n * center k n < Q * center k m * center k n + Q*(C+1) := by
  let X := center k m
  let Y := center k n
  have hy : 0 < Y := by unfold Y center; omega
  have hxy : Y ≤ X := by unfold Y X center; omega
  have hb : 0 < block k n := by unfold block; exact Nat.ascFactorial_pos n k
  constructor
  · by_contra! hbad
    have hc : (p+1)^k * block k n ≤ Q^k * block k m := by
      apply compare_blocks
      intro t _
      have ht := Nat.mul_le_mul_right t (Nat.pow_le_pow_left (show Q ≤ p+1 by omega) 2)
      nlinarith only [ht, Nat.pow_le_pow_left hbad 2]
    rw [h] at hc
    nlinarith only [hc, Nat.mul_lt_mul_of_pos_right hhi hb]
  · have hsmall : p*Y*Y < Q*X*Y + Q*C := by
      by_contra! hbad
      have hsum : (p+Q)*Y ≤ p*Y+Q*X := by
        rw [add_mul]
        exact Nat.add_le_add_left (Nat.mul_le_mul_left Q hxy) _
      have hsq : Q^2*X^2 + (p+Q)*(Q*C) ≤ p^2*Y^2 := by
        apply Nat.le_of_mul_le_mul_left _ hy
        nlinarith only [Nat.mul_le_mul_right (p*Y+Q*X) hbad, Nat.mul_le_mul_right (Q*C) hsum]
      have hc : Q^k*block k m ≤ p^k*block k n := by
        apply compare_blocks
        intro t ht
        have haux : p*t ≤ Q*t + Q*C := by
          obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le hp
          rw [hd] at hC ⊢
          nlinarith only [hC, Nat.mul_le_mul_left d ht]
        change Q^2*X^2 + p^2*t ≤ p^2*Y^2 + Q^2*t
        nlinarith only [hsq, Nat.mul_le_mul_right (p+Q) haux]
      rw [h] at hc
      nlinarith only [hc, Nat.mul_lt_mul_of_pos_right hlo hb]
    have hy2 : Y^2 ≤ Q := (Nat.pow_le_pow_left hM 2).trans hsize
    change (p+1)*Y*Y < Q*X*Y+Q*(C+1)
    nlinarith only [hsmall, hy2]


private theorem shrink_slack {u v y h q : ℕ} (hy : y ≤ h) (hq : 0 < q)
    (huv : u*h < v*h + q) : u*y < v*y + q := by
  rcases le_total u v with h1 | h1
  · exact lt_of_le_of_lt (Nat.mul_le_mul_right y h1) (by omega)
  · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h1
    nlinarith only [huv, Nat.mul_le_mul_left d hy]

/-- A convergent a/b whose next denominator is larger than H converts the strip
into at most C/(Y/b)+2 determinants. The exact residual inequalities suffice. -/
theorem small_determinant {P Q C X Y H a b : ℕ}
    (hQ : 0 < Q) (hb : 0 < b) (hbY : b ≤ Y) (hY : Y ≤ H)
    (hl : P*b*H < Q*a*H + Q) (hu : Q*a*H < P*b*H + Q)
    (h1 : Q*X < P*Y) (h2 : P*Y*Y < Q*X*Y + Q*(C+1)) :
    ∃ t : ℕ, t < C/(Y/b)+2 ∧ a*Y = b*X + t := by
  have hlo := shrink_slack hY hQ hl
  have hhi := shrink_slack hY hQ hu
  have hn : b*X ≤ a*Y := by
    have hh : Q*(b*X) < Q*(a*Y+1) := by
      nlinarith only [hlo, Nat.mul_lt_mul_of_pos_right h1 hb]
    have := Nat.lt_of_mul_lt_mul_left hh
    omega
  obtain ⟨t,ht⟩ := Nat.exists_eq_add_of_le hn
  refine ⟨t, ?_, ht⟩
  have hy : 0 < Y := lt_of_lt_of_le hb hbY
  have hh : Q*(Y*t) < Q*(b*(C+1)+Y) := by
    nlinarith only [Nat.mul_lt_mul_of_pos_right hhi hy, Nat.mul_lt_mul_of_pos_right h2 hb,
      congrArg (fun z => Q*Y*z) ht]
  have hcut := Nat.lt_of_mul_lt_mul_left hh
  have hu : 0 < Y/b := Nat.div_pos hbY hb
  have hnonneg := Nat.zero_le (C/(Y/b))
  by_cases ht0 : t = 0
  · omega
  have hbnd : (t-1)*(Y/b) < C+1 := by
    obtain ⟨s,hs⟩ := Nat.exists_eq_add_of_le (show 1 ≤ t by omega)
    rw [hs] at hcut ⊢
    rw [Nat.add_sub_cancel_left]
    apply Nat.lt_of_mul_lt_mul_left (a := b)
    nlinarith only [hcut, Nat.mul_le_mul_right s (Nat.mul_div_le Y b)]
  have hs : t-1 ≤ C/(Y/b) := (Nat.le_div_iff_mul_le hu).mpr (by omega)
  omega

/-- Recover the two centers from a small determinant and a short quotient. -/
theorem recover_centers {a b X Y inv t : ℕ} (hb : 0 < b)
    (hi : inv*a % b = 1 % b) (ht : a*Y = b*X+t) :
    (inv*t)%b + b*(Y/b) = Y ∧ (a*Y - t)/b = X := by
  constructor
  · have hh : (inv*t)%b = Y%b := by
      calc
        _ = (inv*t + b*(inv*X))%b := (Nat.add_mul_mod_self_left _ _ _).symm
        _ = ((inv*a)*Y)%b := by rw [mul_assoc, ht]; ring_nf
        _ = (1*Y)%b := by rw [Nat.mul_mod, hi, ← Nat.mul_mod]
        _ = Y%b := by rw [one_mul]
    rw [hh, Nat.mod_add_div]
  · rw [ht, Nat.add_sub_cancel, Nat.mul_div_cancel_left _ hb]

def row (k a b inv t u : ℕ) : Prop :=
  let Y := (inv*t)%b + b*u
  let X := (a*Y-t)/b
  let m := (X-(k+1))/2
  let n := (Y-(k+1))/2
  center k m = X → center k n = Y → n+k ≤ m → block k m ≠ 4*block k n

instance rowDecidable (k a b inv t u : ℕ) : Decidable (row k a b inv t u) := by
  unfold row
  infer_instance

/-- A slab starts at the denominator b and ends at H. It is checked without
ever enumerating all the offsets in the slab. -/
def slab (k P Q C a b H inv : ℕ) : Prop :=
  0 < b ∧ P*b*H < Q*a*H+Q ∧ Q*a*H < P*b*H+Q ∧ inv*a % b = 1 % b ∧
  ∀ u : Fin (H/b), ∀ t : Fin (C/(u.val+1)+2), row k a b inv t (u.val+1)

instance slabDecidable (k P Q C a b H inv : ℕ) : Decidable (slab k P Q C a b H inv) := by
  unfold slab
  infer_instance

theorem slab_exclusion {k m n P Q C a b H inv : ℕ}
    (hm : n+k ≤ m) (hQ : 0 < Q) (h1 : Q*center k m < P*center k n)
    (h2 : P*center k n * center k n < Q * center k m * center k n + Q*(C+1))
    (hs : slab k P Q C a b H inv) (hlo : b ≤ center k n) (hhi : center k n ≤ H) :
    block k m ≠ 4 * block k n := by
  obtain ⟨hb,hl,hu,hi,hf⟩ := hs
  obtain ⟨t,ht,hdet⟩ := small_determinant hQ hb hlo hhi hl hu h1 h2
  obtain ⟨hy,hx⟩ := recover_centers hb hi hdet
  have hdiv : center k n/b ≤ H/b := Nat.div_le_div_right hhi
  have hpos : 0 < center k n/b := Nat.div_pos hlo hb
  let u : Fin (H/b) := ⟨center k n/b-1, by omega⟩
  have hu : u.val+1 = center k n/b := by dsimp [u]; omega
  have hr := hf u ⟨t,by rw [hu]; exact ht⟩
  change row k a b inv t (u.val+1) at hr
  rw [hu] at hr
  unfold row at hr
  dsimp only at hr
  rw [hy,hx] at hr
  have hrec (s : ℕ) : (center k s - (k+1))/2 = s := by unfold center; omega
  rw [hrec,hrec] at hr
  exact hr rfl rfl hm

/-- Sufficient large-offset condition. The approximants have incompatible
residues for a ratio of two. Errors smaller than a single square gap then contradict ratio four. -/
theorem square_exclusion {k m n : ℕ} {D : ℕ} {A E : ℕ → ℕ}
    (hm : A m ^ 2 = D * block k m + E m)
    (hn : A n ^ 2 = D * block k n + E n)
    (hem : 2*E m < A m) (hen : 2*E n < A n) (hsep : A m ≠ 2*A n) :
    block k m ≠ 4 * block k n := by
  intro h
  have heq : A m ^ 2 + 4*E n = (2*A n)^2 + E m := by rw [hm, mul_pow, hn, h]; ring
  rcases lt_or_gt_of_ne hsep with hlt | hgt
  · nlinarith only [heq, hen, Nat.mul_le_mul_left (A m) hlt.le,
      Nat.mul_le_mul_left (2*A n) (Nat.succ_le_of_lt hlt), Nat.zero_le (E m)]
  · nlinarith only [heq, hem, Nat.mul_le_mul_left (2*A n) hgt.le,
      Nat.mul_le_mul_left (A m) (Nat.succ_le_of_lt hgt), Nat.zero_le (E n), Nat.zero_le (E m)]


def covers (k P Q C M : ℕ) : List (ℕ × ℕ × ℕ × ℕ) → ℕ → Bool
  | [], L => decide (M < L)
  | (a,b,H,inv)::rest, L =>
    decide (b ≤ L ∧ slab k P Q C a b H inv) && covers k P Q C M rest (H+1)

theorem covered_exclusion {k m n P Q C M : ℕ} (hm : n+k ≤ m) (hQ : 0 < Q)
    (h1 : Q*center k m < P*center k n)
    (h2 : P*center k n * center k n < Q * center k m * center k n + Q*(C+1))
    (hM : center k n ≤ M) (rs : List (ℕ × ℕ × ℕ × ℕ)) (L : ℕ)
    (hl : L ≤ center k n) (hr : covers k P Q C M rs L = true) :
    block k m ≠ 4*block k n := by
  induction rs generalizing L with
  | nil =>
    simp only [covers, decide_eq_true_eq] at hr
    omega
  | cons r rs ih =>
    obtain ⟨a,b,H,inv⟩ := r
    simp only [covers, Bool.and_eq_true, decide_eq_true_eq] at hr
    by_cases h : center k n ≤ H
    · exact slab_exclusion hm hQ h1 h2 hr.1.2 (hr.1.1.trans hl) h
    · exact ih (H+1) (by omega) hr.2

def certificate (k N p Q C : ℕ) (rs : List (ℕ × ℕ × ℕ × ℕ)) : Prop :=
  Q ≤ p ∧ 0 < Q ∧ p^k < 4*Q^k ∧ 4*Q^k < (p+1)^k ∧
  p*(k+1)^2 ≤ Q*(k+1)^2 + Q*C ∧ (center k N)^2 ≤ Q ∧
  covers k (p+1) Q C (center k N) rs 1 = true

instance certificateDecidable (k N p Q C : ℕ) (rs : List (ℕ × ℕ × ℕ × ℕ)) :
    Decidable (certificate k N p Q C rs) := by
  unfold certificate
  infer_instance

/-- Kernel-checkable bound for the whole interval [0,N] and all m ≥ n+k. -/
theorem finite_exclusion {k N p Q C m n : ℕ} {rs : List (ℕ × ℕ × ℕ × ℕ)}
    (hc : certificate k N p Q C rs) (hn : n ≤ N) (hm : n+k ≤ m) :
    block k m ≠ 4*block k n := by
  intro h
  obtain ⟨hp,hq,hl,hu,hc,hs,hr⟩ := hc
  have hM : center k n ≤ center k N := by unfold center; omega
  obtain ⟨h1,h2⟩ := narrow_strip (by omega) h hp hl hu hc hM hs
  exact covered_exclusion hm hq h1 h2 hM rs 1 (by unfold center; omega) hr h

theorem no_ratio {k N p Q C : ℕ} {rs : List (ℕ × ℕ × ℕ × ℕ)}
    (hc : certificate k N p Q C rs) {A E : ℕ → ℕ} {D : ℕ}
    (hid : ∀ s, A s ^ 2 = D * block k s + E s)
    (he : ∀ s, N ≤ s → 2*E s < A s) (ho : ∀ m n, A m ≠ 2*A n)
    (m n : ℕ) (hm : n+k ≤ m) :
    (4 : ℚ) ≠ (∏ i ∈ Finset.Icc 1 k, (m+i)) / (∏ i ∈ Finset.Icc 1 k, (n+i)) := by
  intro h
  rw [block_eq, block_eq] at h
  have hd : (block k n : ℚ) ≠ 0 := by
    exact_mod_cast (Nat.ascFactorial_pos n k).ne'
  have hb : block k m = 4*block k n := by exact_mod_cast ((eq_div_iff hd).mp h).symm
  rcases le_total n N with hn | hn
  · exact finite_exclusion hc hn hm hb
  · exact square_exclusion (hid m) (hid n) (he m (by omega)) (he n hn) (ho m n) hb


theorem finite_ratio {k N p Q C : ℕ} {rs : List (ℕ × ℕ × ℕ × ℕ)}
    (hc : certificate k N p Q C rs)
    (m n : ℕ) (hm : n+k ≤ m) (hn : n ≤ N) :
    (4 : ℚ) ≠ (∏ i ∈ Finset.Icc 1 k, (m+i)) / (∏ i ∈ Finset.Icc 1 k, (n+i)) := by
  intro h
  rw [block_eq, block_eq] at h
  have hd : (block k n : ℚ) ≠ 0 := by
    exact_mod_cast (Nat.ascFactorial_pos n k).ne'
  apply finite_exclusion hc hn hm
  exact_mod_cast ((eq_div_iff hd).mp h).symm

namespace Length2

theorem no_ratio_four (m n : ℕ) :
    (4 : ℚ) ≠ (∏ i ∈ Finset.Icc 1 2, (m+i)) / (∏ i ∈ Finset.Icc 1 2, (n+i)) := by
  intro h
  rw [block_eq, block_eq] at h
  have hd : (block 2 n : ℚ) ≠ 0 := by
    exact_mod_cast (Nat.ascFactorial_pos n 2).ne'
  have hb : block 2 m = 4*block 2 n := by exact_mod_cast ((eq_div_iff hd).mp h).symm
  have hid (s : ℕ) : (2*s+3)^2 = 4*block 2 s + 1 := by
    unfold block
    norm_num [Nat.ascFactorial_succ]
    ring
  exact square_exclusion (A := fun s => 2*s+3) (E := fun _ => 1)
    (hid m) (hid n) (by dsimp; omega) (by dsimp; omega) (by dsimp; omega) hb

end Length2

namespace Length4

private def approx (n : ℕ) := 5 + 5*n + n^2
private def err (_n : ℕ) := 1

private theorem identity (n : ℕ) :
    approx n ^ 2 = 1 * block 4 n + err n := by
  unfold approx block err
  norm_num [Nat.ascFactorial_succ]
  ring

private theorem small_error (n : ℕ) (hn : 2000 ≤ n) : 2*err n < approx n := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hn
  unfold err approx
  ring_nf
  omega

private theorem approx_residue (n : ℕ) : approx n % 2 = 1 := by
  have hr : ∀ i : Fin 2, approx i % 2 = 1 := by decide +kernel
  have hc : approx (n%2) ≡ approx n [MOD 2] := by
    unfold approx
    gcongr <;> exact Nat.mod_modEq _ _
  exact Eq.trans (Eq.symm hc) (hr ⟨n%2, Nat.mod_lt _ (by decide)⟩)

private theorem separate (m n : ℕ) : approx m ≠ 2*approx n := by
  have hm := approx_residue m
  have hn := approx_residue n
  omega

-- 10 denominator intervals and 186 lattice points cover n ≤ 2000.
private theorem finite_cert : certificate 4 2000
    141421356 100000000 11
    [(1,1,1,0),
    (3,2,4,1),
    (7,5,11,3),
    (17,12,28,5),
    (41,29,69,17),
    (99,70,168,29),
    (239,169,407,99),
    (577,408,984,169),
    (1393,985,2377,577),
    (3363,2378,4005,985)] := by decide +kernel

/-- Ratio four is impossible for length 4 for all disjoint blocks. -/
theorem no_ratio_four (m n : ℕ) (hm : n+4 ≤ m) :
    (4 : ℚ) ≠ (∏ i ∈ Finset.Icc 1 4, (m+i)) / (∏ i ∈ Finset.Icc 1 4, (n+i)) :=
  no_ratio finite_cert identity small_error separate m n hm

end Length4

namespace Length6

private def approx (n : ℕ) := 441 + 518*n + 168*n^2 + 16*n^3
private def err (n : ℕ) := 10161 + 5292*n + 756*n^2

private theorem identity (n : ℕ) :
    approx n ^ 2 = 256 * block 6 n + err n := by
  unfold approx block err
  norm_num [Nat.ascFactorial_succ]
  ring

private theorem small_error (n : ℕ) (hn : 2000 ≤ n) : 2*err n < approx n := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hn
  unfold err approx
  ring_nf
  omega

private theorem approx_residue (n : ℕ) : approx n % 2 = 1 := by
  have hr : ∀ i : Fin 2, approx i % 2 = 1 := by decide +kernel
  have hc : approx (n%2) ≡ approx n [MOD 2] := by
    unfold approx
    gcongr <;> exact Nat.mod_modEq _ _
  exact Eq.trans (Eq.symm hc) (hr ⟨n%2, Nat.mod_lt _ (by decide)⟩)

private theorem separate (m n : ℕ) : approx m ≠ 2*approx n := by
  have hm := approx_residue m
  have hn := approx_residue n
  omega

-- 9 denominator intervals and 215 lattice points cover n ≤ 2000.
private theorem finite_cert : certificate 6 2000
    125992104 100000000 13
    [(1,1,2,0),
    (4,3,3,1),
    (5,4,22,1),
    (29,23,26,4),
    (34,27,49,4),
    (63,50,226,27),
    (286,227,276,177),
    (349,277,503,227),
    (635,504,4007,227)] := by decide +kernel

/-- Ratio four is impossible for length 6 for all disjoint blocks. -/
theorem no_ratio_four (m n : ℕ) (hm : n+6 ≤ m) :
    (4 : ℚ) ≠ (∏ i ∈ Finset.Icc 1 6, (m+i)) / (∏ i ∈ Finset.Icc 1 6, (n+i)) :=
  no_ratio finite_cert identity small_error separate m n hm

end Length6

namespace Length8

private def approx (n : ℕ) := 204 + 270*n + 111*n^2 + 18*n^3 + n^4
private def err (n : ℕ) := 1296 + 576*n + 64*n^2

private theorem identity (n : ℕ) :
    approx n ^ 2 = 1 * block 8 n + err n := by
  unfold approx block err
  norm_num [Nat.ascFactorial_succ]
  ring

private theorem small_error (n : ℕ) (hn : 2000 ≤ n) : 2*err n < approx n := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hn
  unfold err approx
  ring_nf
  omega

private theorem approx_residue (n : ℕ) : approx n % 8 = 4 := by
  have hr : ∀ i : Fin 8, approx i % 8 = 4 := by decide +kernel
  have hc : approx (n%8) ≡ approx n [MOD 8] := by
    unfold approx
    gcongr <;> exact Nat.mod_modEq _ _
  exact Eq.trans (Eq.symm hc) (hr ⟨n%8, Nat.mod_lt _ (by decide)⟩)

private theorem separate (m n : ℕ) : approx m ≠ 2*approx n := by
  have hm := approx_residue m
  have hn := approx_residue n
  omega

-- 6 denominator intervals and 270 lattice points cover n ≤ 2000.
private theorem finite_cert : certificate 8 2000
    118920711 100000000 16
    [(1,1,4,0),
    (6,5,15,1),
    (19,16,20,11),
    (25,21,36,16),
    (44,37,1500,16),
    (1785,1501,4009,37)] := by decide +kernel

/-- Ratio four is impossible for length 8 for all disjoint blocks. -/
theorem no_ratio_four (m n : ℕ) (hm : n+8 ≤ m) :
    (4 : ℚ) ≠ (∏ i ∈ Finset.Icc 1 8, (m+i)) / (∏ i ∈ Finset.Icc 1 8, (n+i)) :=
  no_ratio finite_cert identity small_error separate m n hm

end Length8

namespace Length10

private def approx (n : ℕ) := 496705 + 707894*n + 338800*n^2 + 72160*n^3 + 7040*n^4 + 256*n^5
private def err (n : ℕ) := 8898820225 + 6670427500*n + 1862866500*n^2 + 228448000*n^3 + 10384000*n^4

private theorem identity (n : ℕ) :
    approx n ^ 2 = 65536 * block 10 n + err n := by
  unfold approx block err
  norm_num [Nat.ascFactorial_succ]
  ring

private theorem small_error (n : ℕ) (hn : 200000 ≤ n) : 2*err n < approx n := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hn
  unfold err approx
  ring_nf
  omega

private theorem approx_residue (n : ℕ) : approx n % 2 = 1 := by
  have hr : ∀ i : Fin 2, approx i % 2 = 1 := by decide +kernel
  have hc : approx (n%2) ≡ approx n [MOD 2] := by
    unfold approx
    gcongr <;> exact Nat.mod_modEq _ _
  exact Eq.trans (Eq.symm hc) (hr ⟨n%2, Nat.mod_lt _ (by decide)⟩)

private theorem separate (m n : ℕ) : approx m ≠ 2*approx n := by
  have hm := approx_residue m
  have hn := approx_residue n
  omega

-- 13 denominator intervals and 471 lattice points cover n ≤ 200000.
private theorem finite_cert : certificate 10 200000
    1148698354997 1000000000000 18
    [(1,1,5,0),
    (7,6,6,1),
    (8,7,19,1),
    (23,20,26,7),
    (31,27,46,7),
    (54,47,73,27),
    (85,74,268,27),
    (309,269,6798,74),
    (7810,6799,7067,6530),
    (8119,7068,35070,6799),
    (40286,35071,112280,28003),
    (128977,112281,371913,35071),
    (427217,371914,400011,259633)] := by decide +kernel

/-- Ratio four is impossible for length 10 for all disjoint blocks. -/
theorem no_ratio_four (m n : ℕ) (hm : n+10 ≤ m) :
    (4 : ℚ) ≠ (∏ i ∈ Finset.Icc 1 10, (m+i)) / (∏ i ∈ Finset.Icc 1 10, (n+i)) :=
  no_ratio finite_cert identity small_error separate m n hm

end Length10

namespace Length12

private def approx (n : ℕ) := 44343 + 67431*n + 35945*n^2 + 9126*n^3 + 1196*n^4 + 78*n^5 + 2*n^6
private def err (n : ℕ) := 50295249 + 34414146*n + 8519823*n^2 + 903474*n^3 + 34749*n^4

private theorem identity (n : ℕ) :
    approx n ^ 2 = 4 * block 12 n + err n := by
  unfold approx block err
  norm_num [Nat.ascFactorial_succ]
  ring

private theorem small_error (n : ℕ) (hn : 2000 ≤ n) : 2*err n < approx n := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hn
  unfold err approx
  ring_nf
  omega

private theorem approx_residue (n : ℕ) : approx n % 2 = 1 := by
  have hr : ∀ i : Fin 2, approx i % 2 = 1 := by decide +kernel
  have hc : approx (n%2) ≡ approx n [MOD 2] := by
    unfold approx
    gcongr <;> exact Nat.mod_modEq _ _
  exact Eq.trans (Eq.symm hc) (hr ⟨n%2, Nat.mod_lt _ (by decide)⟩)

private theorem separate (m n : ℕ) : approx m ≠ 2*approx n := by
  have hm := approx_residue m
  have hn := approx_residue n
  omega

-- 5 denominator intervals and 319 lattice points cover n ≤ 2000.
private theorem finite_cert : certificate 12 2000
    112246204 100000000 21
    [(1,1,7,0),
    (9,8,48,1),
    (55,49,1526,41),
    (1714,1527,1575,49),
    (1769,1576,4013,49)] := by decide +kernel

/-- Ratio four is impossible for length 12 for all disjoint blocks. -/
theorem no_ratio_four (m n : ℕ) (hm : n+12 ≤ m) :
    (4 : ℚ) ≠ (∏ i ∈ Finset.Icc 1 12, (m+i)) / (∏ i ∈ Finset.Icc 1 12, (n+i)) :=
  no_ratio finite_cert identity small_error separate m n hm

end Length12

namespace Length14

private def approx (n : ℕ) := 613439925 + 976901390*n + 565661880*n^2 + 162900528*n^3 + 25872000*n^4 + 2302720*n^5 + 107520*n^6 + 2048*n^7
private def err (n : ℕ) := 10656286090680825 + 9599532243354060*n + 3510662528655604*n^2 + 667630188825600*n^3 + 69732844155520*n^4 + 3798280362240*n^5 + 84406230272*n^6

private theorem identity (n : ℕ) :
    approx n ^ 2 = 4194304 * block 14 n + err n := by
  unfold approx block err
  norm_num [Nat.ascFactorial_succ]
  ring

private theorem small_error (n : ℕ) (hn : 200000000 ≤ n) : 2*err n < approx n := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hn
  unfold err approx
  ring_nf
  omega

private theorem approx_residue (n : ℕ) : approx n % 2 = 1 := by
  have hr : ∀ i : Fin 2, approx i % 2 = 1 := by decide +kernel
  have hc : approx (n%2) ≡ approx n [MOD 2] := by
    unfold approx
    gcongr <;> exact Nat.mod_modEq _ _
  exact Eq.trans (Eq.symm hc) (hr ⟨n%2, Nat.mod_lt _ (by decide)⟩)

private theorem separate (m n : ℕ) : approx m ≠ 2*approx n := by
  have hm := approx_residue m
  have hn := approx_residue n
  omega

-- 19 denominator intervals and 926 lattice points cover n ≤ 200000000.
private theorem finite_cert : certificate 14 200000000
    1104089513673812337 1000000000000000000 24
    [(1,1,8,0),
    (10,9,9,1),
    (11,10,18,1),
    (21,19,28,10),
    (32,29,47,10),
    (53,48,268,29),
    (297,269,12421,221),
    (13715,12422,12690,269),
    (14012,12691,50494,269),
    (55751,50495,113680,12691),
    (125514,113681,164175,63186),
    (181265,164176,277856,113681),
    (306779,277857,997746,113681),
    (1101602,997747,1275603,277857),
    (1408381,1275604,2273350,277857),
    (2509983,2273351,5822305,1275604),
    (6428347,5822306,8095656,3548955),
    (8938330,8095657,183926759,5822306),
    (203071607,183926760,400000015,175831103)] := by decide +kernel

/-- Ratio four is impossible for length 14 for all disjoint blocks. -/
theorem no_ratio_four (m n : ℕ) (hm : n+14 ≤ m) :
    (4 : ℚ) ≠ (∏ i ∈ Finset.Icc 1 14, (m+i)) / (∏ i ∈ Finset.Icc 1 14, (n+i)) :=
  no_ratio finite_cert identity small_error separate m n hm

end Length14

namespace Length16

private def approx (n : ℕ) := 4625088 + 7689712*n + 4756124*n^2 + 1508580*n^3 + 275281*n^4 + 30056*n^5 + 1938*n^6 + 68*n^7 + n^8
private def err (n : ℕ) := 468649119744 + 396906995712*n + 134409883648*n^2 + 23329226752*n^3 + 2195427328*n^4 + 106536960*n^5 + 2088960*n^6

private theorem identity (n : ℕ) :
    approx n ^ 2 = 1 * block 16 n + err n := by
  unfold approx block err
  norm_num [Nat.ascFactorial_succ]
  ring

private theorem small_error (n : ℕ) (hn : 5000 ≤ n) : 2*err n < approx n := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hn
  unfold err approx
  ring_nf
  omega

private theorem approx_residue (n : ℕ) : approx n % 128 = 64 := by
  have hr : ∀ i : Fin 128, approx i % 128 = 64 := by decide +kernel
  have hc : approx (n%128) ≡ approx n [MOD 128] := by
    unfold approx
    gcongr <;> exact Nat.mod_modEq _ _
  exact Eq.trans (Eq.symm hc) (hr ⟨n%128, Nat.mod_lt _ (by decide)⟩)

private theorem separate (m n : ℕ) : approx m ≠ 2*approx n := by
  have hm := approx_residue m
  have hn := approx_residue n
  omega

-- 5 denominator intervals and 415 lattice points cover n ≤ 5000.
private theorem finite_cert : certificate 16 5000
    1090507732 1000000000 27
    [(1,1,10,0),
    (12,11,220,1),
    (241,221,231,210),
    (253,232,452,221),
    (494,453,10017,221)] := by decide +kernel

/-- Ratio four is impossible for length 16 for all disjoint blocks. -/
theorem no_ratio_four (m n : ℕ) (hm : n+16 ≤ m) :
    (4 : ℚ) ≠ (∏ i ∈ Finset.Icc 1 16, (m+i)) / (∏ i ∈ Finset.Icc 1 16, (n+i)) :=
  no_ratio finite_cert identity small_error separate m n hm

end Length16

namespace Length18

private def approx (n : ℕ) := 5307071229657 + 9118536091686*n + 5956643926368*n^2 + 2041266291392*n^3 + 414485482752*n^4 + 52502803968*n^5 + 4191989760*n^6 + 204988416*n^7 + 5603328*n^8 + 65536*n^9
private def err (n : ℕ) := 667019353780974164849649 + 677009203218703719069804*n + 290868000399770428349028*n^2 + 69242133184017966420480*n^3 + 10013341920589400424192*n^4 + 902779425262954543104*n^5 + 49648911684133828608*n^6 + 1525293661046833152*n^7 + 20069653434826752*n^8

private theorem identity (n : ℕ) :
    approx n ^ 2 = 4294967296 * block 18 n + err n := by
  unfold approx block err
  norm_num [Nat.ascFactorial_succ]
  ring

private theorem small_error (n : ℕ) (hn : 1000000000000 ≤ n) : 2*err n < approx n := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hn
  unfold err approx
  ring_nf
  omega

private theorem approx_residue (n : ℕ) : approx n % 2 = 1 := by
  have hr : ∀ i : Fin 2, approx i % 2 = 1 := by decide +kernel
  have hc : approx (n%2) ≡ approx n [MOD 2] := by
    unfold approx
    gcongr <;> exact Nat.mod_modEq _ _
  exact Eq.trans (Eq.symm hc) (hr ⟨n%2, Nat.mod_lt _ (by decide)⟩)

private theorem separate (m n : ℕ) : approx m ≠ 2*approx n := by
  have hm := approx_residue m
  have hn := approx_residue n
  omega

-- 19 denominator intervals and 1492 lattice points cover n ≤ 1000000000000.
private theorem finite_cert : certificate 18 1000000000000
    10800597388923061698729308 10000000000000000000000000 29
    [(1,1,11,0),
    (13,12,24,1),
    (27,25,661,13),
    (715,662,2010,25),
    (2172,2011,6694,1349),
    (7231,6695,15400,2011),
    (16634,15401,22095,8706),
    (23865,22096,103784,15401),
    (112094,103785,1059945,81689),
    (1144805,1059946,17062920,103785),
    (18428974,17062921,18122866,16002975),
    (19573779,18122867,107677255,17062921),
    (116297869,107677256,125800122,89554389),
    (135871648,125800123,13065089924,107677256),
    (14111077613,13065089925,39321069897,12939289802),
    (42469104487,39321069898,91707229720,13065089925),
    (99049286587,91707229721,314442759060,52386159823),
    (339616964248,314442759061,406149988781,91707229721),
    (438666250835,406149988782,2000000000019,91707229721)] := by decide +kernel

/-- Ratio four is impossible for length 18 for all disjoint blocks. -/
theorem no_ratio_four (m n : ℕ) (hm : n+18 ≤ m) :
    (4 : ℚ) ≠ (∏ i ∈ Finset.Icc 1 18, (m+i)) / (∏ i ∈ Finset.Icc 1 18, (n+i)) :=
  no_ratio finite_cert identity small_error separate m n hm

end Length18

namespace Length20

private def approx (n : ℕ) := 12600410375 + 22346899575*n + 15287793983*n^2 + 5584725300*n^3 + 1235553440*n^4 + 175544460*n^5 + 16385684*n^6 + 999600*n^7 + 38360*n^8 + 840*n^9 + 8*n^10
private def err (n : ℕ) := 3064613095102680625 + 2971536155083781250*n + 1208252210641671875*n^2 + 269655256407206250*n^3 + 36239851977065625*n^4 + 3012284016000000*n^5 + 151648415450000*n^6 + 4238138100000*n^7 + 50454025000*n^8

private theorem identity (n : ℕ) :
    approx n ^ 2 = 64 * block 20 n + err n := by
  unfold approx block err
  norm_num [Nat.ascFactorial_succ]
  ring

private theorem small_error (n : ℕ) (hn : 300000 ≤ n) : 2*err n < approx n := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hn
  unfold err approx
  ring_nf
  omega

private theorem approx_residue (n : ℕ) : approx n % 2 = 1 := by
  have hr : ∀ i : Fin 2, approx i % 2 = 1 := by decide +kernel
  have hc : approx (n%2) ≡ approx n [MOD 2] := by
    unfold approx
    gcongr <;> exact Nat.mod_modEq _ _
  exact Eq.trans (Eq.symm hc) (hr ⟨n%2, Nat.mod_lt _ (by decide)⟩)

private theorem separate (m n : ℕ) : approx m ≠ 2*approx n := by
  have hm := approx_residue m
  have hn := approx_residue n
  omega

-- 13 denominator intervals and 773 lattice points cover n ≤ 300000.
private theorem finite_cert : certificate 20 300000
    1071773462536 1000000000000 32
    [(1,1,12,0),
    (14,13,13,1),
    (15,14,194,1),
    (209,195,208,14),
    (224,209,1448,14),
    (1553,1449,3106,209),
    (3330,3107,4555,1658),
    (4883,4556,7662,3107),
    (8213,7663,19881,3107),
    (21309,19882,47426,7663),
    (50831,47427,114735,27545),
    (122971,114736,391634,47427),
    (419744,391635,600021,276899)] := by decide +kernel

/-- Ratio four is impossible for length 20 for all disjoint blocks. -/
theorem no_ratio_four (m n : ℕ) (hm : n+20 ≤ m) :
    (4 : ℚ) ≠ (∏ i ∈ Finset.Icc 1 20, (m+i)) / (∏ i ∈ Finset.Icc 1 20, (n+i)) :=
  no_ratio finite_cert identity small_error separate m n hm

end Length20

namespace Length22

private def approx (n : ℕ) := 17760863021043351 + 32304278478537114*n + 22999979480992888*n^2 + 8869036606320176*n^3 + 2106541458196736*n^4 + 328270535740928*n^5 + 34588341573632*n^6 + 2482115981312*n^7 + 119554473984*n^8 + 3697475584*n^9 + 66322432*n^10 + 524288*n^11
private def err (n : ℕ) := 6485287797223628996668891389201 + 7179115992356841305883337178028*n + 3449921423500003624165919352372*n^2 + 950187349314742235769443855616*n^3 + 166559997574644989767952828416*n^4 + 19465085383880161381674427648*n^5 + 1539262547429512188687278336*n^6 + 81482627020846183050772480*n^7 + 2767851868818462993121280*n^8 + 54555685226985637150720*n^9 + 474397262843353366528*n^10

private theorem identity (n : ℕ) :
    approx n ^ 2 = 274877906944 * block 22 n + err n := by
  unfold approx block err
  norm_num [Nat.ascFactorial_succ]
  ring

private theorem small_error (n : ℕ) (hn : 3000000000000000 ≤ n) : 2*err n < approx n := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hn
  unfold err approx
  ring_nf
  omega

private theorem approx_residue (n : ℕ) : approx n % 2 = 1 := by
  have hr : ∀ i : Fin 2, approx i % 2 = 1 := by decide +kernel
  have hc : approx (n%2) ≡ approx n [MOD 2] := by
    unfold approx
    gcongr <;> exact Nat.mod_modEq _ _
  exact Eq.trans (Eq.symm hc) (hr ⟨n%2, Nat.mod_lt _ (by decide)⟩)

private theorem separate (m n : ℕ) : approx m ≠ 2*approx n := by
  have hm := approx_residue m
  have hn := approx_residue n
  omega

-- 29 denominator intervals and 2854 lattice points cover n ≤ 3000000000000000.
private theorem finite_cert : certificate 22 3000000000000000
    106504108943996267819059259539820 100000000000000000000000000000000 35
    [(1,1,14,0),
    (16,15,30,1),
    (33,31,45,16),
    (49,46,122,31),
    (131,123,18495,77),
    (19699,18496,92602,123),
    (98626,92603,111098,74107),
    (118325,111099,203701,92603),
    (216951,203702,722204,92603),
    (769178,722205,925906,203702),
    (986129,925907,10907181,203702),
    (11616597,10907182,11833088,925907),
    (12602726,11833089,22740270,925907),
    (24219323,22740271,80053901,11833089),
    (85260695,80053902,102794172,57313631),
    (109480018,102794173,285642247,80053902),
    (304220731,285642248,2102289908,182848075),
    (2239025135,2102289909,2387932156,285642248),
    (2543245866,2387932157,6878154222,285642248),
    (7325516867,6878154223,23022394825,2387932157),
    (24519796467,23022394826,98967733526,16144240603),
    (105404702735,98967733527,121990128352,23022394826),
    (129924499202,121990128353,40721680475075,23022394826),
    (43370262937001,40721680475076,40843670603428,121990128353),
    (43500187436203,40843670603429,81565351078504,121990128353),
    (86870450373204,81565351078505,122409021681933,40843670603429),
    (130370637809407,122409021681934,448792416124306,40843670603429),
    (477982363801425,448792416124307,571201437806240,122409021681934),
    (608353001610832,571201437806241,6000000000000023,122409021681934)] := by decide +kernel

/-- Ratio four is impossible for length 22 for all disjoint blocks. -/
theorem no_ratio_four (m n : ℕ) (hm : n+22 ≤ m) :
    (4 : ℚ) ≠ (∏ i ∈ Finset.Icc 1 22, (m+i)) / (∏ i ∈ Finset.Icc 1 22, (n+i)) :=
  no_ratio finite_cert identity small_error separate m n hm

end Length22

namespace Length24

private def approx (n : ℕ) := 794607628320 + 1481539410000*n + 1092316001400*n^2 + 441322479000*n^3 + 111319262080*n^4 + 18729311250*n^5 + 2176227275*n^6 + 177212250*n^7 + 10092435*n^8 + 393750*n^9 + 10025*n^10 + 150*n^11 + n^12
private def err (n : ℕ) := 10952881251095826662400 + 11697817286705616000000*n + 5388904601929980000000*n^2 + 1413416081753240428800*n^3 + 234450456761819808576*n^4 + 25774511381418240000*n^5 + 1906948613107843200*n^6 + 93980104332192000*n^7 + 2958883183321920*n^8 + 53842190400000*n^9 + 430737523200*n^10

private theorem identity (n : ℕ) :
    approx n ^ 2 = 1 * block 24 n + err n := by
  unfold approx block err
  norm_num [Nat.ascFactorial_succ]
  ring

private theorem small_error (n : ℕ) (hn : 2000000 ≤ n) : 2*err n < approx n := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hn
  unfold err approx
  ring_nf
  omega

private theorem approx_residue (n : ℕ) : approx n % 64 = 32 := by
  have hr : ∀ i : Fin 64, approx i % 64 = 32 := by decide +kernel
  have hc : approx (n%64) ≡ approx n [MOD 64] := by
    unfold approx
    gcongr <;> exact Nat.mod_modEq _ _
  exact Eq.trans (Eq.symm hc) (hr ⟨n%64, Nat.mod_lt _ (by decide)⟩)

private theorem separate (m n : ℕ) : approx m ≠ 2*approx n := by
  have hm := approx_residue m
  have hn := approx_residue n
  omega

-- 15 denominator intervals and 1025 lattice points cover n ≤ 2000000.
private theorem finite_cert : certificate 24 2000000
    105946309435929 100000000000000 38
    [(1,1,15,0),
    (17,16,16,1),
    (18,17,83,1),
    (89,84,184,17),
    (196,185,1378,101),
    (1461,1379,1563,185),
    (1657,1564,2942,185),
    (3118,2943,7449,1564),
    (7893,7450,17842,4507),
    (18904,17843,132350,7450),
    (140221,132351,547246,114508),
    (579788,547247,679597,132351),
    (720009,679598,1906442,132351),
    (2019806,1906443,2586040,679598),
    (2739815,2586041,4000025,679598)] := by decide +kernel

/-- Ratio four is impossible for length 24 for all disjoint blocks. -/
theorem no_ratio_four (m n : ℕ) (hm : n+24 ≤ m) :
    (4 : ℚ) ≠ (∏ i ∈ Finset.Icc 1 24, (m+i)) / (∏ i ∈ Finset.Icc 1 24, (n+i)) :=
  no_ratio finite_cert identity small_error separate m n hm

end Length24

namespace Length26

private def approx (n : ℕ) := 170023148193746634813 + 323518173717921957534*n + 246042370646020834704*n^2 + 103549599433456139808*n^3 + 27510398002309622400*n^4 + 4939575297635586816*n^5 + 622563213105819648*n^6 + 56158176790929408*n^7 + 3645202148130816*n^8 + 168881165107200*n^9 + 5447326629888*n^10 + 116181172224*n^11 + 1472200704*n^12 + 8388608*n^13
private def err (n : ℕ) := 528757264658291859198011012966207544969 + 626141578366742322571342590252537022284*n + 327419934207614649176680035548371021860*n^2 + 100240657812864618278068779799031527680*n^3 + 20067832258755145136776265116884197760*n^4 + 2774827529237016158531216663065503744*n^5 + 272354605184096540073566041354020864*n^6 + 19157619452517222882010951326105600*n^7 + 960123050043007961780132525670400*n^8 + 33485198056560848261680245964800*n^9 + 772421527944156068397973831680*n^10 + 10593596440838042794170777600*n^11 + 65392570622457054285004800*n^12

private theorem identity (n : ℕ) :
    approx n ^ 2 = 70368744177664 * block 26 n + err n := by
  unfold approx block err
  norm_num [Nat.ascFactorial_succ]
  ring

private theorem small_error (n : ℕ) (hn : 30000000000000000000 ≤ n) : 2*err n < approx n := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hn
  unfold err approx
  ring_nf
  omega

private theorem approx_residue (n : ℕ) : approx n % 2 = 1 := by
  have hr : ∀ i : Fin 2, approx i % 2 = 1 := by decide +kernel
  have hc : approx (n%2) ≡ approx n [MOD 2] := by
    unfold approx
    gcongr <;> exact Nat.mod_modEq _ _
  exact Eq.trans (Eq.symm hc) (hr ⟨n%2, Nat.mod_lt _ (by decide)⟩)

private theorem separate (m n : ℕ) : approx m ≠ 2*approx n := by
  have hm := approx_residue m
  have hn := approx_residue n
  omega

-- 41 denominator intervals and 3139 lattice points cover n ≤ 30000000000000000000.
private theorem finite_cert : certificate 26 30000000000000000000
    10547660764816466736791909578267296748202 10000000000000000000000000000000000000000 40
    [(1,1,17,0),
    (19,18,54,1),
    (58,55,72,37),
    (77,73,419,55),
    (443,420,492,347),
    (520,493,2884,420),
    (3043,2885,6262,2392),
    (6606,6263,15410,2885),
    (16255,15411,206605,9148),
    (217921,206606,222016,15411),
    (234176,222017,428622,15411),
    (452097,428623,4508246,222017),
    (4755146,4508247,4936869,4079624),
    (5207243,4936870,14381986,4508247),
    (15169632,14381987,19318856,9445117),
    (20376875,19318857,207570556,14381987),
    (218938382,207570557,2925306654,188251700),
    (3085514223,2925306655,6058183866,207570557),
    (6389966828,6058183867,8983490521,3132877212),
    (9475481051,8983490522,15041674388,6058183867),
    (15865447879,15041674389,24025164910,6058183867),
    (25340928930,24025164911,39066839299,15041674389),
    (41206376809,39066839300,219359361410,15041674389),
    (231372812975,219359361411,2671379176231,39066839300),
    (2817680132509,2671379176232,16247634418802,2452019814821),
    (17137453608029,16247634418803,35166648013837,2671379176232),
    (37092587348567,35166648013838,86580930446478,18919013595035),
    (91322628305163,86580930446479,121747578460316,35166648013838),
    (128415215653730,121747578460317,330076087367112,35166648013838),
    (348153059612623,330076087367113,2432280190030107,121747578460317),
    (2565486632942091,2432280190030108,2762356277397220,2102204102662995),
    (2913639692554714,2762356277397221,5194636467427328,2432280190030108),
    (5479126325496805,5194636467427329,18346265679679207,2432280190030108),
    (19351018669045129,18346265679679208,23540902147106536,5194636467427329),
    (24830144994541934,23540902147106537,136050776415211892,5194636467427329),
    (143501743641754799,136050776415211893,431693231392742215,23540902147106537),
    (455335375919806331,431693231392742216,567744007807954108,295642454977530323),
    (598837119561561130,567744007807954109,1567181247008650433,431693231392742216),
    (1653009615042928591,1567181247008650434,2134925254816604542,999437239200696325),
    (2251846734604489721,2134925254816604543,3702106501825254976,1567181247008650434),
    (3904856349647418312,3702106501825254977,60000000000000000027,1567181247008650434)] := by decide +kernel

/-- Ratio four is impossible for length 26 for all disjoint blocks. -/
theorem no_ratio_four (m n : ℕ) (hm : n+26 ≤ m) :
    (4 : ℚ) ≠ (∏ i ∈ Finset.Icc 1 26, (m+i)) / (∏ i ∈ Finset.Icc 1 26, (n+i)) :=
  no_ratio finite_cert identity small_error separate m n hm

end Length26

namespace Length28

private def approx (n : ℕ) := 8905389004033963 + 17290882181572811*n + 13520459685062185*n^2 + 5899857521553394*n^3 + 1640274416360972*n^4 + 311527712327650*n^5 + 42072116087358*n^6 + 4132721472768*n^7 + 298292341896*n^8 + 15810080104*n^9 + 607819352*n^10 + 16483600*n^11 + 298816*n^12 + 3248*n^13 + 16*n^14
private def err (n : ℕ) := 1254537092570271181101833485369 + 1442802767805364785234697799986*n + 729336557835250724238561860031*n^2 + 214786185814569790438587448914*n^3 + 41164612451052730253897918565*n^4 + 5424375441321231761267105400*n^5 + 505231416124516351584961500*n^6 + 33590899783232184719917416*n^7 + 1585438892279367259496292*n^8 + 51900693647829929077000*n^9 + 1120375773608084034916*n^10 + 14340563423458080984*n^11 + 82417031169299316*n^12

private theorem identity (n : ℕ) :
    approx n ^ 2 = 256 * block 28 n + err n := by
  unfold approx block err
  norm_num [Nat.ascFactorial_succ]
  ring

private theorem small_error (n : ℕ) (hn : 300000000 ≤ n) : 2*err n < approx n := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hn
  unfold err approx
  ring_nf
  omega

private theorem approx_residue (n : ℕ) : approx n % 2 = 1 := by
  have hr : ∀ i : Fin 2, approx i % 2 = 1 := by decide +kernel
  have hc : approx (n%2) ≡ approx n [MOD 2] := by
    unfold approx
    gcongr <;> exact Nat.mod_modEq _ _
  exact Eq.trans (Eq.symm hc) (hr ⟨n%2, Nat.mod_lt _ (by decide)⟩)

private theorem separate (m n : ℕ) : approx m ≠ 2*approx n := by
  have hm := approx_residue m
  have hn := approx_residue n
  omega

-- 15 denominator intervals and 1399 lattice points cover n ≤ 300000000.
private theorem finite_cert : certificate 28 300000000
    1050756638653219424 1000000000000000000 43
    [(1,1,18,0),
    (20,19,19,1),
    (21,20,58,1),
    (62,59,137,20),
    (145,138,196,79),
    (207,197,925,138),
    (973,926,1122,729),
    (1180,1123,3171,926),
    (3333,3172,16982,2049),
    (17845,16983,173001,3172),
    (181783,173002,3477022,156019),
    (3653505,3477023,14081093,173002),
    (14795803,14081094,59801398,10604071),
    (62836717,59801399,372889487,14081094),
    (391816105,372889488,600000029,313088089)] := by decide +kernel

/-- Ratio four is impossible for length 28 for all disjoint blocks. -/
theorem no_ratio_four (m n : ℕ) (hm : n+28 ≤ m) :
    (4 : ℚ) ≠ (∏ i ∈ Finset.Icc 1 28, (m+i)) / (∏ i ∈ Finset.Icc 1 28, (n+i)) :=
  no_ratio finite_cert identity small_error separate m n hm

end Length28

namespace Length30

private def approx (n : ℕ) := 1102137178951835174170125 + 2176470838454322392041950*n + 1745206702260843074471640*n^2 + 786612821768373133773936*n^3 + 227674315016365734998400*n^4 + 45421086278753900145920*n^5 + 6511717865699384601600*n^6 + 687759547137156257792*n^7 + 54238699313487052800*n^8 + 3207178382221967360*n^9 + 141513679672442880*n^10 + 4588813675921408*n^11 + 106108865740800*n^12 + 1655198187520*n^13 + 15602810880*n^14 + 67108864*n^15
private def err (n : ℕ) := 20113680618767485191798779956517487376362515625 + 25156474204748978087948002145497556897894287500*n + 14067951540586054144127424024801879579377872500*n^2 + 4674472314101694120536608041417221885448000000*n^3 + 1033949823205705212330318811508473919079600000*n^4 + 161467227720538664862447499431765925303200000*n^5 + 18401500657043618742771456142652527003680000*n^6 + 1557841674047583288768201629556664320000000*n^7 + 98622687568335215511374527298311065600000*n^8 + 4653385603718274407327449996501401600000*n^9 + 161305517149173474134988691469352960000*n^10 + 3988161128100460908157783179264000000*n^11 + 66554211707460026599064784076800000*n^12 + 671649903905155210059094425600000*n^13 + 3095160847489194516401356800000*n^14

private theorem identity (n : ℕ) :
    approx n ^ 2 = 4503599627370496 * block 30 n + err n := by
  unfold approx block err
  norm_num [Nat.ascFactorial_succ]
  ring

private theorem small_error (n : ℕ) (hn : 200000000000000000000000 ≤ n) : 2*err n < approx n := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hn
  unfold err approx
  ring_nf
  omega

private theorem approx_residue (n : ℕ) : approx n % 2 = 1 := by
  have hr : ∀ i : Fin 2, approx i % 2 = 1 := by decide +kernel
  have hc : approx (n%2) ≡ approx n [MOD 2] := by
    unfold approx
    gcongr <;> exact Nat.mod_modEq _ _
  exact Eq.trans (Eq.symm hc) (hr ⟨n%2, Nat.mod_lt _ (by decide)⟩)

private theorem separate (m n : ℕ) : approx m ≠ 2*approx n := by
  have hm := approx_residue m
  have hn := approx_residue n
  omega

-- 39 denominator intervals and 4241 lattice points cover n ≤ 200000000000000000000000.
private theorem finite_cert : certificate 30 200000000000000000000000
    1047294122820626717891597012090968577113077882807 1000000000000000000000000000000000000000000000000 46
    [(1,1,20,0),
    (22,21,126,1),
    (133,127,147,106),
    (155,148,2050,127),
    (2148,2051,2198,1903),
    (2303,2199,4249,2051),
    (4451,4250,44698,2051),
    (46813,44699,227744,4250),
    (238516,227745,500188,183046),
    (523845,500189,1728311,227745),
    (1810051,1728312,2228500,1228123),
    (2333896,2228501,8413814,1728312),
    (8811739,8413815,27469945,6185314),
    (28769113,27469946,35883760,8413815),
    (37580852,35883761,63353706,8413815),
    (66349965,63353707,732774537,35883761),
    (767430467,732774538,13253295390,669420831),
    (13880098371,13253295391,27239365319,732774538),
    (28527627209,27239365320,558040601790,13986069929),
    (584432642551,558040601791,59737583756956,27239365320),
    (62562820380166,59737583756957,120033208115704,59179543155166),
    (125710073402883,120033208115705,419837208104071,59737583756957),
    (439693040588815,419837208104072,539870416219776,299803999988367),
    (565403113991698,539870416219777,32812062181290691,419837208104072),
    (34363879880090695,32812062181290692,66163994778801160,32272191765070915),
    (69293162874173088,66163994778801161,363632036075296496,32812062181290692),
    (380829694250956135,363632036075296497,429796030854097657,297468041296495336),
    (450122857125129223,429796030854097658,1223224097783491812,363632036075296497),
    (1281075408501214581,1223224097783491813,15108485204255999413,793428066929394155),
    (15823027759139704195,15108485204255999414,16331709302039491226,1223224097783491813),
    (17104103167640918776,16331709302039491227,31440194506295490640,1223224097783491813),
    (32927130926780622971,31440194506295490641,47771903808334981867,16331709302039491227),
    (50031234094421541747,47771903808334981868,79212098314630472508,16331709302039491227),
    (82958365021202164718,79212098314630472509,206196100437595926885,47771903808334981868),
    (215947964136825871183,206196100437595926886,491604299189822326280,126984002122965454377),
    (514854293294853907084,491604299189822326281,697800399627418253166,206196100437595926886),
    (730802257431679778267,697800399627418253167,9563009494346259617451,206196100437595926886),
    (10015283639906691024555,9563009494346259617452,10260809893973677870618,697800399627418253167),
    (10746085897338370802822,10260809893973677870619,400000000000000000000031,697800399627418253167)] := by decide +kernel

/-- Ratio four is impossible for length 30 for all disjoint blocks. -/
theorem no_ratio_four (m n : ℕ) (hm : n+30 ≤ m) :
    (4 : ℚ) ≠ (∏ i ∈ Finset.Icc 1 30, (m+i)) / (∏ i ∈ Finset.Icc 1 30, (n+i)) :=
  no_ratio finite_cert identity small_error separate m n hm

end Length30

/-- All disjoint even lengths up to 30 are impossible without an offset bound. -/
theorem no_ratio_four_even_le_thirty (k m n : ℕ) (hk : 2 ≤ k) (hle : k ≤ 30)
    (he : Even k) (hm : n+k ≤ m) :
    (4 : ℚ) ≠ (∏ i ∈ Finset.Icc 1 k, (m+i)) / (∏ i ∈ Finset.Icc 1 k, (n+i)) := by
  obtain ⟨j,hj⟩ := he
  have cases : k = 2 ∨ k = 4 ∨ k = 6 ∨ k = 8 ∨ k = 10 ∨ k = 12 ∨ k = 14 ∨ k = 16 ∨ k = 18 ∨ k = 20 ∨ k = 22 ∨ k = 24 ∨ k = 26 ∨ k = 28 ∨ k = 30 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Length2.no_ratio_four m n
  · exact Length4.no_ratio_four m n hm
  · exact Length6.no_ratio_four m n hm
  · exact Length8.no_ratio_four m n hm
  · exact Length10.no_ratio_four m n hm
  · exact Length12.no_ratio_four m n hm
  · exact Length14.no_ratio_four m n hm
  · exact Length16.no_ratio_four m n hm
  · exact Length18.no_ratio_four m n hm
  · exact Length20.no_ratio_four m n hm
  · exact Length22.no_ratio_four m n hm
  · exact Length24.no_ratio_four m n hm
  · exact Length26.no_ratio_four m n hm
  · exact Length28.no_ratio_four m n hm
  · exact Length30.no_ratio_four m n hm

namespace Length3

-- 60 denominator intervals and 2066 lattice points cover n ≤ 10^30.
private theorem finite_cert : certificate 3 1000000000000000000000000000000
    15874010519681994747517056392723082603914933278998530098082857 10000000000000000000000000000000000000000000000000000000000000 10
    [(1,1,0,0),
    (2,1,1,0),
    (3,2,4,1),
    (8,5,11,2),
    (19,12,16,7),
    (27,17,62,12),
    (100,63,142,46),
    (227,143,491,63),
    (781,492,634,349),
    (1008,635,2396,492),
    (3805,2397,3031,1762),
    (4813,3032,93356,2397),
    (148195,93357,96388,90325),
    (153008,96389,478912,93357),
    (760227,478913,575301,382524),
    (913235,575302,1629516,478913),
    (2586697,1629517,15240954,1054215),
    (24193508,15240955,93075246,1629517),
    (147747745,93075247,387541942,77834292),
    (615184488,387541943,480617189,93075247),
    (762932233,480617190,868159132,93075247),
    (1378116721,868159133,2216935455,480617190),
    (3519165675,2216935456,16386707324,1348776323),
    (26012276446,16386707325,34990350105,2216935456),
    (55543718567,34990350106,121357757642,18603642781),
    (192643432147,121357757643,277705865391,34990350106),
    (440830582861,277705865392,399063623034,156348107749),
    (633474015008,399063623035,2672087603601,277705865392),
    (4241674672909,2672087603602,3071151226636,2273023980567),
    (4875148687917,3071151226637,5743238830238,2672087603602),
    (9116823360826,5743238830239,8814390056875,2672087603602),
    (13991972048743,8814390056876,226102990252138,5743238830239),
    (358916124579401,226102990252139,234917380309014,217288600195263),
    (372908096628144,234917380309015,1870524652415243,226102990252139),
    (2969272800976409,1870524652415244,13328589947215722,1635607272106229),
    (21157817703463007,13328589947215723,15199114599630966,1870524652415244),
    (24127090504439416,15199114599630967,28527704546846689,1870524652415244),
    (45284908207902423,28527704546846690,43726819146477656,15199114599630967),
    (69411998712341839,43726819146477657,72254523693324346,15199114599630967),
    (114696906920244262,72254523693324347,19263430121570753958,43726819146477657),
    (30578789239497315531,19263430121570753959,19335684645264078305,19191175597877429612),
    (30693486146417559793,19335684645264078306,77270484057362988876,19263430121570753959),
    (122659247678749994910,77270484057362988877,173876652759990056059,57934799412098910571),
    (276011981503917549613,173876652759990056060,251147136817353044936,77270484057362988877),
    (398671229182667544523,251147136817353044937,927318063212049190870,77270484057362988877),
    (1472025669051920183182,927318063212049190871,55890230929540304497196,251147136817353044937),
    (88720211372297878535443,55890230929540304497197,56817548992752353688067,54962912866328255306326),
    (90192237041349798718625,56817548992752353688068,339977975893302072937536,55890230929540304497197),
    (539681396579046872128568,339977975893302072937537,396795524886054426625604,283160426900549719249469),
    (629873633620396670847193,396795524886054426625605,3514342174981737485942376,339977975893302072937537),
    (5578670465542220238906112,3514342174981737485942377,17968506399794741856337489,3117546650095683059316772),
    (28523225961331497865377753,17968506399794741856337490,111325380573750188623967316,3514342174981737485942377),
    (176718026233531207431172630,111325380573750188623967317,129293886973544930480304806,93356874173955446767629827),
    (205241252194862705296550383,129293886973544930480304807,628500928467929910545186544,111325380573750188623967317),
    (997683035012982028617374162,628500928467929910545186545,12699312456332143141384035706,499207041494384980064881738),
    (20158901952454503277644033623,12699312456332143141384035707,13327813384800073051929222251,628500928467929910545186545),
    (21156584987467485306261407785,13327813384800073051929222252,66010565995532435349100924714,628500928467929910545186545),
    (104785241902324444502689664763,66010565995532435349100924715,79338379380332508401030146966,13327813384800073051929222252),
    (125941826889791929808951072548,79338379380332508401030146967,145348945375864943750131071681,13327813384800073051929222252),
    (230727068792116374311640737311,145348945375864943750131071682,2000000000000000000000000000004,79338379380332508401030146967)] := by decide +kernel

/-- Ratio four is impossible for disjoint blocks of length 3 when n ≤ 10^30. -/
theorem no_ratio_four (m n : ℕ) (hm : n+3 ≤ m) (hn : n ≤ 10^30) :
    (4 : ℚ) ≠ (∏ i ∈ Finset.Icc 1 3, (m+i)) / (∏ i ∈ Finset.Icc 1 3, (n+i)) :=
  finite_ratio finite_cert m n hm (by norm_num at hn; exact hn)

end Length3

namespace Length5

-- 64 denominator intervals and 1943 lattice points cover n ≤ 10^30.
private theorem finite_cert : certificate 5 1000000000000000000000000000000
    13195079107728942593740019712296401330334690131934186815058077 10000000000000000000000000000000000000000000000000000000000000 12
    [(1,1,2,0),
    (4,3,21,1),
    (29,22,24,19),
    (33,25,71,22),
    (95,72,168,47),
    (223,169,240,72),
    (318,241,650,72),
    (859,651,2844,241),
    (3754,2845,159970,2194),
    (211083,159971,162815,2845),
    (214837,162816,2439394,2845),
    (3218801,2439395,5041605,162816),
    (6652439,5041606,7481000,2602211),
    (9871240,7481001,12522606,5041606),
    (16523679,12522607,45048821,5041606),
    (59442277,45048822,237766716,12522607),
    (313735064,237766717,1471649123,192717895),
    (1941852661,1471649124,3181064964,237766717),
    (4197440386,3181064965,4652714088,1709415841),
    (6139293047,4652714089,7833779053,3181064965),
    (10336733433,7833779054,20320272196,3181064965),
    (26812759913,20320272197,28154051250,7833779054),
    (37149493346,28154051251,48474323447,7833779054),
    (63962253259,48474323448,415948638834,28154051251),
    (548847519418,415948638835,464422962282,367474315387),
    (612809772677,464422962283,1344794563400,415948638835),
    (1774467064772,1344794563401,3154012089084,880371601118),
    (4161743902221,3154012089085,4498806652485,1344794563401),
    (5936210966993,4498806652486,25648045351514,1344794563401),
    (33842798737186,25648045351515,30146852004000,4498806652486),
    (39779009704179,30146852004001,146235453367518,4498806652486),
    (192958837553902,146235453367519,176382305371519,30146852004001),
    (232737847258081,176382305371520,322617758739038,30146852004001),
    (425696684811983,322617758739039,1144235581588636,176382305371520),
    (1509827901694030,1144235581588637,3755324503504949,821617822849598),
    (4955180389894073,3755324503504950,4899560085093586,1144235581588637),
    (6465008291588103,4899560085093587,8654884588598536,1144235581588637),
    (11420188681482176,8654884588598537,30864213850889197,4899560085093587),
    (40725574336034631,30864213850889198,224704381544822922,22209329262290661),
    (296499209033724593,224704381544822923,929681740030180889,30864213850889198),
    (1226722410470933003,929681740030180890,1154386121575003812,704977358485357967),
    (1523221619504657596,1154386121575003813,12473542955780219019,929681740030180890),
    (16458938605517508963,12473542955780219020,13627929077355222832,11319156834205215207),
    (17982160225022166559,13627929077355222833,39729401110490664685,12473542955780219020),
    (52423259055561842081,39729401110490664686,53357330187845887518,26101472033135441853),
    (70405419280584008640,53357330187845887519,466588042613257764837,39729401110490664686),
    (615666613300233911201,466588042613257764838,986533415414361417194,413230712425411877319),
    (1301738645881051831042,986533415414361417195,4412721704270703433617,466588042613257764838),
    (5822621196824441235369,4412721704270703433618,5399255119685064850812,3426188288856342016423),
    (7124359842705493066411,5399255119685064850813,9811976823955768284430,4412721704270703433618),
    (12946981039529934301780,9811976823955768284431,93707046535286979410691,4412721704270703433618),
    (123647189198474901782431,93707046535286979410692,197226069894529727105814,9811976823955768284431),
    (260241359436479737866642,197226069894529727105815,488159186324346433622321,103519023359242747695123),
    (644129908071434377515715,488159186324346433622322,1173544442543222594350458,197226069894529727105815),
    (1548501175579348492898072,1173544442543222594350459,1661703628867569027972780,685385256218876160728137),
    (2192631083650782870413787,1661703628867569027972781,4496951700278360650296020,1173544442543222594350459),
    (5933763342880914233725646,4496951700278360650296021,6158655329145929678268801,2835248071410791622323240),
    (8126394426531697104139433,6158655329145929678268802,10655607029424290328564822,4496951700278360650296021),
    (14060157769412611337865079,10655607029424290328564823,16814262358570220006833624,4496951700278360650296021),
    (22186552195944308442004512,16814262358570220006833625,1557567744017884530957258322,10655607029424290328564823),
    (2055222959796288988002280183,1557567744017884530957258323,1574382006376454750964091947,1540753481659314310950424698),
    (2077409511992233296444284695,1574382006376454750964091948,42491499909805708056023648970,1557567744017884530957258323),
    (56067870271594354695553682253,42491499909805708056023648971,171540381645599286975058687831,40917117903429253305059557023),
    (226348890598369652078659013707,171540381645599286975058687832,2000000000000000000000000000006,42491499909805708056023648971)] := by decide +kernel

/-- Ratio four is impossible for disjoint blocks of length 5 when n ≤ 10^30. -/
theorem no_ratio_four (m n : ℕ) (hm : n+5 ≤ m) (hn : n ≤ 10^30) :
    (4 : ℚ) ≠ (∏ i ∈ Finset.Icc 1 5, (m+i)) / (∏ i ∈ Finset.Icc 1 5, (n+i)) :=
  finite_ratio finite_cert m n hm (by norm_num at hn; exact hn)

end Length5

namespace Length7

-- 57 denominator intervals and 2483 lattice points cover n ≤ 10^30.
private theorem finite_cert : certificate 7 1000000000000000000000000000000
    12190136542044754409116910025925608572774119358599608065909715 10000000000000000000000000000000000000000000000000000000000000 15
    [(1,1,3,0),
    (5,4,4,1),
    (6,5,8,1),
    (11,9,31,5),
    (39,32,104,23),
    (128,105,241,32),
    (295,242,588,137),
    (718,589,830,242),
    (1013,831,2250,242),
    (2744,2251,3081,831),
    (3757,3082,11496,831),
    (14015,11497,49069,3082),
    (59817,49070,60566,37573),
    (73832,60567,170203,49070),
    (207481,170204,4485870,109637),
    (5468338,4485871,4656074,170204),
    (5675819,4656075,9141945,170204),
    (11144157,9141946,77791642,4656075),
    (94829075,77791643,398100160,68649697),
    (485289532,398100161,18788499209,77791643),
    (22903437079,18788499210,19186599370,18390399049),
    (23388726611,19186599371,37975098580,18788499210),
    (46292163690,37975098581,57161697951,18788499210),
    (69680890301,57161697952,209460192436,37975098581),
    (255334834593,209460192437,266621890388,152298494485),
    (325015724894,266621890389,1275947753992,209460192437),
    (1555397734169,1275947753993,1542569644381,1009325863604),
    (1880413459063,1542569644382,5903656687138,1275947753993),
    (7196638111358,5903656687139,19253539705798,4361087042757),
    (23470327793137,19253539705799,159931974333530,5903656687139),
    (194959260456454,159931974333531,179185514039329,140678434627732),
    (218429588249591,179185514039330,4460384311277450,159931974333531),
    (5437269378446638,4460384311277451,9099954136594231,4281198797238121),
    (11092968345142867,9099954136594232,313858824955481338,4460384311277451),
    (382598193113304116,313858824955481339,322958779092075570,304758870818887107),
    (393691161458446983,322958779092075571,636817604047556909,313858824955481339),
    (776289354571751099,636817604047556910,2870229195282303210,313858824955481339),
    (3498848579745451379,2870229195282303211,6377275994612163331,636817604047556910),
    (7773986514062653857,6377275994612163332,1278325428117714969610,3507046799329860121),
    (1558296151392276222779,1278325428117714969611,20459584125878051677107,6377275994612163332),
    (24940512408790482218321,20459584125878051677108,1331151293610191073981630,19181258697760336707497),
    (1622691602722773620413644,1331151293610191073981631,1351610877736069125658738,20459584125878051677108),
    (1647632115131564102631965,1351610877736069125658739,4034373049082329325299108,20459584125878051677108),
    (4917955832985901825677574,4034373049082329325299109,5385983926818398450957847,1351610877736069125658739),
    (6565587948117465928309539,5385983926818398450957848,9420356975900727776256956,1351610877736069125658739),
    (11483543781103367753987113,9420356975900727776256957,14806340902719126227214804,5385983926818398450957848),
    (18049131729220833682296652,14806340902719126227214805,39033038781338980230686566,5385983926818398450957848),
    (47581807239545035118580417,39033038781338980230686567,209971534809414027380647639,14806340902719126227214805),
    (255958167926946009275198737,209971534809414027380647640,249004573590753007611334206,170938496028075047149961073),
    (303539975166491044393779154,249004573590753007611334207,458976108400167034991981846,209971534809414027380647640),
    (559498143093437053668977891,458976108400167034991981847,707980681990920042603316053,209971534809414027380647640),
    (863038118259928098062757045,707980681990920042603316054,3998879518354767248008562116,458976108400167034991981847),
    (4874688734393077543982763116,3998879518354767248008562117,4706860200345687290611878170,3290898836363847205405246063),
    (5737726852653005642045520161,4706860200345687290611878171,51067481521811640154127343826,3998879518354767248008562117),
    (62251957260923133964437964726,51067481521811640154127343827,106841823243968967598866565824,46360621321465952863515465656),
    (130241641374499273570921449613,106841823243968967598866565825,264751128009749575351860475476,51067481521811640154127343827),
    (322735240009921681106280863952,264751128009749575351860475477,2000000000000000000000000000008,157909304765780607752993909652)] := by decide +kernel

/-- Ratio four is impossible for disjoint blocks of length 7 when n ≤ 10^30. -/
theorem no_ratio_four (m n : ℕ) (hm : n+7 ≤ m) (hn : n ≤ 10^30) :
    (4 : ℚ) ≠ (∏ i ∈ Finset.Icc 1 7, (m+i)) / (∏ i ∈ Finset.Icc 1 7, (n+i)) :=
  finite_ratio finite_cert m n hm (by norm_num at hn; exact hn)

end Length7

namespace Length9

-- 50 denominator intervals and 3597 lattice points cover n ≤ 10^30.
private theorem finite_cert : certificate 9 1000000000000000000000000000000
    11665290395761165808936926346606680614179091538988983549092657 10000000000000000000000000000000000000000000000000000000000000 17
    [(1,1,5,0),
    (7,6,1206,1),
    (1408,1207,1212,1201),
    (1415,1213,3632,1207),
    (4238,3633,1280028,2420),
    (1493191,1280029,1283661,3633),
    (1497429,1283662,2563690,3633),
    (2990620,2563691,14102116,1283662),
    (16450529,14102117,30767924,11538426),
    (35891678,30767925,44870041,14102117),
    (52342207,44870042,75637966,14102117),
    (88233885,75637967,15096825474,44870042),
    (17610885322,15096825475,166140718191,15021187508),
    (193807972427,166140718192,347378261858,15096825475),
    (405226830176,347378261859,860897241909,181237543667),
    (1004261632779,860897241910,1208275503768,347378261859),
    (1409488462955,1208275503769,2069172745678,347378261859),
    (2413750095734,2069172745679,3277448249447,1208275503769),
    (3823238558689,3277448249448,110224964977462,1208275503769),
    (128580622532471,110224964977463,113502413226910,3277448249448),
    (132403861091160,113502413226911,564234617885106,3277448249448),
    (658196066897111,564234617885107,677737031112017,113502413226911),
    (790599927988271,677737031112018,25640504769029772,113502413226911),
    (29910393402463138,25640504769029773,51958746569171563,677737031112018),
    (60611386732914547,51958746569171564,337392984184059156,26318241800141791),
    (393578713799950420,337392984184059157,389351730753230720,51958746569171564),
    (454190100532864967,389351730753230721,4230910291716366366,51958746569171564),
    (4935479719128600090,4230910291716366367,8851172314185963454,389351730753230721),
    (10325149538790065147,8851172314185963455,57337944176832147096,4620262022469597088),
    (66886376951868990972,57337944176832147097,66189116491018110551,8851172314185963455),
    (77211526490659056119,66189116491018110552,189716177158868368200,8851172314185963455),
    (221309429933187103210,189716177158868368201,3291364128191780369968,66189116491018110552),
    (3839471835354839810689,3291364128191780369969,3481080305350648738169,3101647951032912001768),
    (4060781265288026913899,3481080305350648738170,121648094510113837467748,3291364128191780369969),
    (141906034855147754883255,121648094510113837467749,11316753869745937533238826,118167014204763188729579),
    (13201322022794029231056614,11316753869745937533238827,11438401964256051370706575,121648094510113837467749),
    (13343228057649176985939869,11438401964256051370706576,22755155834001988903945402,121648094510113837467749),
    (26544550080443206216996483,22755155834001988903945403,34193557798258040274651978,11438401964256051370706576),
    (39887778138092383202936352,34193557798258040274651979,56948713632260029178597381,11438401964256051370706576),
    (66432328218535589419932835,56948713632260029178597382,91142271430518069453249360,34193557798258040274651979),
    (106320106356627972622869187,91142271430518069453249361,421517799354332306991594825,34193557798258040274651979),
    (491712753645047479911409583,421517799354332306991594826,512660070784850376444844186,91142271430518069453249361),
    (598032860001675452534278770,512660070784850376444844187,934177870139182683436439012,91142271430518069453249361),
    (1089745613646722932445688353,934177870139182683436439013,1446837940924033059881283199,512660070784850376444844187),
    (1687778473648398384979967123,1446837940924033059881283200,3827853751987248803199005412,512660070784850376444844187),
    (4465302560943519702405622599,3827853751987248803199005413,39725375460796521091871337329,1446837940924033059881283200),
    (46340804083083595409036193113,39725375460796521091871337330,639433861124731586273140402692,35897521708809272288672331917),
    (745918167890281046246984712407,639433861124731586273140402693,679159236585528107365011740022,39725375460796521091871337330),
    (792258971973364641656020905520,679159236585528107365011740023,1318593097710259693638152142715,39725375460796521091871337330),
    (1538177139863645687903005617927,1318593097710259693638152142716,2000000000000000000000000000010,679159236585528107365011740023)] := by decide +kernel

/-- Ratio four is impossible for disjoint blocks of length 9 when n ≤ 10^30. -/
theorem no_ratio_four (m n : ℕ) (hm : n+9 ≤ m) (hn : n ≤ 10^30) :
    (4 : ℚ) ≠ (∏ i ∈ Finset.Icc 1 9, (m+i)) / (∏ i ∈ Finset.Icc 1 9, (n+i)) :=
  finite_ratio finite_cert m n hm (by norm_num at hn; exact hn)

end Length9

namespace Length11

-- 59 denominator intervals and 4044 lattice points cover n ≤ 10^30.
private theorem finite_cert : certificate 11 1000000000000000000000000000000
    11343125221954625809924977329171191389383019207966959620161926 10000000000000000000000000000000000000000000000000000000000000 20
    [(1,1,6,0),
    (8,7,14,1),
    (17,15,66,8),
    (76,67,885,15),
    (1005,886,952,819),
    (1081,953,5650,886),
    (6410,5651,12254,4698),
    (13901,12255,17905,5651),
    (20311,17906,30160,5651),
    (34212,30161,48066,17906),
    (54523,48067,222428,17906),
    (252304,222429,1605069,48067),
    (1820651,1605070,3432568,1382641),
    (3893606,3432569,22200483,1605070),
    (25182287,22200484,70034020,18767915),
    (79440467,70034021,92234504,22200484),
    (104622754,92234505,162268525,22200484),
    (184063221,162268526,254503030,92234505),
    (288685975,254503031,671274587,92234505),
    (761435171,671274588,1597052206,254503031),
    (1811556317,1597052207,2268326794,925777619),
    (2572991488,2268326795,8402032591,1597052207),
    (9530530781,8402032592,61082554938,6133705797),
    (69286706955,61082554939,130567142469,8402032592),
    (148103944691,130567142470,713918267288,69484587531),
    (809806430410,713918267289,5127995013492,130567142470),
    (5816748957561,5127995013493,57121863415711,4414076746204),
    (64794044963581,57121863415712,290737312092052,5127995013493),
    (329786973775466,290737312092053,347859175507764,233615448676341),
    (394581018739047,347859175507765,2030033189630877,290737312092053),
    (2302692067470701,2030033189630878,2377892365138642,1682174014123113),
    (2697273086209748,2377892365138643,30564741571294593,2030033189630878),
    (34669969101987677,30564741571294594,32942633936433236,28186849206155951),
    (37367242188197425,32942633936433237,26351729256781450956,30564741571294594),
    (29891096477471730252,26351729256781450957,131791588917843688021,26318786622845017720),
    (149492849629546848685,131791588917843688022,158143318174625138978,26351729256781450957),
    (179383946107018578937,158143318174625138979,2345798043362595633727,26351729256781450957),
    (2660868095127806953803,2345798043362595633728,4849739404899816406434,158143318174625138979),
    (5501120136362632486543,4849739404899816406435,7195537448262412040162,2503941361537220772707),
    (8161988231490439440346,7195537448262412040163,12045276853162228446597,4849739404899816406435),
    (13663108367853071926889,12045276853162228446598,19240814301424640486760,4849739404899816406435),
    (21825096599343511367235,19240814301424640486761,473824820087353600128861,12045276853162228446598),
    (537465426752097344740529,473824820087353600128862,493065634388778240615622,454584005785928959642101),
    (559290523351440856107764,493065634388778240615623,1459956088864910081360107,473824820087353600128862),
    (1656046473454979056956057,1459956088864910081360108,1953021723253688321975730,966890454476131840744485),
    (2215336996806419913063821,1953021723253688321975731,3412977812118598403335838,1459956088864910081360108),
    (3871383470261398970019878,3412977812118598403335839,12191955159609483531983247,1459956088864910081360108),
    (13829487407590616823123455,12191955159609483531983248,27796888131337565467302334,3412977812118598403335839),
    (31530358285442632616266788,27796888131337565467302335,39988843290947048999285582,15604932971728081935319087),
    (45359845693033249439390243,39988843290947048999285583,347707634458913957461586998,27796888131337565467302335),
    (394409123829708628131388732,347707634458913957461586999,2473942284503344751230394575,307718791167966908462301416),
    (2806223712500993646359111367,2473942284503344751230394576,2821649918962258708691981574,347707634458913957461586999),
    (3200632836330702274490500099,2821649918962258708691981575,5295592203465603459922376150,347707634458913957461586999),
    (6006856548831695920849611466,5295592203465603459922376151,8117242122427862168614357725,2821649918962258708691981575),
    (9207489385162398195340111565,8117242122427862168614357726,21530076448321327797151091602,2821649918962258708691981575),
    (24421835319156492311529834596,21530076448321327797151091603,244948083053962467937276365358,8117242122427862168614357726),
    (277847677895883813622168292121,244948083053962467937276365359,266478159502283795734427456961,223418006605641140140125273756),
    (302269513215040305933698126717,266478159502283795734427456962,1044382561560813855140558736244,244948083053962467937276365359),
    (1184656217541004731423262672272,1044382561560813855140558736245,2000000000000000000000000000012,777904402058530059406131279283)] := by decide +kernel

/-- Ratio four is impossible for disjoint blocks of length 11 when n ≤ 10^30. -/
theorem no_ratio_four (m n : ℕ) (hm : n+11 ≤ m) (hn : n ≤ 10^30) :
    (4 : ℚ) ≠ (∏ i ∈ Finset.Icc 1 11, (m+i)) / (∏ i ∈ Finset.Icc 1 11, (n+i)) :=
  finite_ratio finite_cert m n hm (by norm_num at hn; exact hn)

end Length11

namespace Length13

-- 53 denominator intervals and 2824 lattice points cover n ≤ 10^30.
private theorem finite_cert : certificate 13 1000000000000000000000000000000
    11125314760964869202620889771493913538450531781804820972118048 10000000000000000000000000000000000000000000000000000000000000 23
    [(1,1,7,0),
    (9,8,8,1),
    (10,9,70,1),
    (79,71,79,9),
    (89,80,390,9),
    (435,391,5162,80),
    (5744,5163,88161,4772),
    (98083,88162,181486,5163),
    (201910,181487,269648,93325),
    (299993,269649,451135,181487),
    (501903,451136,3427600,181487),
    (3813314,3427601,3878736,451136),
    (4315217,3878737,15063811,451136),
    (16758965,15063812,34006360,3878737),
    (37833147,34006361,185095616,18942549),
    (205924700,185095617,404197594,34006361),
    (449682547,404197595,589293211,219101978),
    (655607247,589293212,993490806,404197595),
    (1105289794,993490807,3569765632,404197595),
    (3971476629,3569765633,68819037833,993490807),
    (76563345745,68819037834,347664954802,65249272201),
    (386788205354,347664954803,5631458314681,68819037834),
    (6265174631409,5631458314682,5979123269484,5283793359879),
    (6651962836763,5979123269485,11610581584166,5631458314682),
    (12917137468172,11610581584167,17589704853651,5631458314682),
    (19569100304935,17589704853652,64379696145122,11610581584167),
    (71624438382977,64379696145123,275108489434143,46789991291471),
    (306066853836843,275108489434144,339488185579266,64379696145123),
    (377691292219820,339488185579267,2312037602909745,64379696145123),
    (2572214607155763,2312037602909746,7275600994308504,339488185579267),
    (8094335113687109,7275600994308505,89619249534611805,4963563391398759),
    (99704235971401071,89619249534611806,186514100063532116,7275600994308505),
    (207502807056489251,186514100063532117,649161549725208156,96894850528920311),
    (722212657140868824,649161549725208157,4081483398414781058,186514100063532117),
    (4540778749901702195,4081483398414781059,53708445729117361923,3432321848689572902),
    (59752336405862997359,53708445729117361924,57789929127532142982,4081483398414781059),
    (64293115155764699554,57789929127532142983,227078233111713790872,4081483398414781059),
    (252631681873157096021,227078233111713790873,284868162239245933855,57789929127532142983),
    (316924797028921795575,284868162239245933856,511946395350959724728,57789929127532142983),
    (569556478902078891596,511946395350959724729,13083528046013239052080,284868162239245933856),
    (14555836769580894085475,13083528046013239052081,157514282947509828349700,12571581650662279327352),
    (175239597713872807917296,157514282947509828349701,328112093941032895751482,13083528046013239052081),
    (365035032197326509920067,328112093941032895751483,813738470829575619852666,170597810993523067401782),
    (905309662108525827757430,813738470829575619852667,1955589035600184135456816,328112093941032895751483),
    (2175654356414378165434927,1955589035600184135456817,12547272684430680432593568,1141850564770608515604150),
    (13959235800594794820366992,12547272684430680432593569,77239225142184266731018230,1955589035600184135456817),
    (85931069159983147087636879,77239225142184266731018231,707700298964089081011757647,64691952457753586298424662),
    (787338858240443118609098903,707700298964089081011757648,7861942513747164157860352358,77239225142184266731018231),
    (8746658509804857451787724812,7861942513747164157860352359,8569642812711253238872110006,7154242214783075076848594711),
    (9533997368045300570396823715,8569642812711253238872110007,42140513764592177113348792386,7861942513747164157860352359),
    (46882647981986059733375019672,42140513764592177113348792387,1188504028221292212412638296842,33570870951880923874476682380),
    (1322248140863654973104897374531,1188504028221292212412638296843,1230644541985884389525987089229,42140513764592177113348792387),
    (1369130788845641032838272394203,1230644541985884389525987089230,2000000000000000000000000000014,42140513764592177113348792387)] := by decide +kernel

/-- Ratio four is impossible for disjoint blocks of length 13 when n ≤ 10^30. -/
theorem no_ratio_four (m n : ℕ) (hm : n+13 ≤ m) (hn : n ≤ 10^30) :
    (4 : ℚ) ≠ (∏ i ∈ Finset.Icc 1 13, (m+i)) / (∏ i ∈ Finset.Icc 1 13, (n+i)) :=
  finite_ratio finite_cert m n hm (by norm_num at hn; exact hn)

end Length13

namespace Length15

-- 59 denominator intervals and 3255 lattice points cover n ≤ 10^30.
private theorem finite_cert : certificate 15 1000000000000000000000000000000
    10968249796946259606814717780288033878278473215271423500420265 10000000000000000000000000000000000000000000000000000000000000 25
    [(1,1,9,0),
    (11,10,30,1),
    (34,31,629,21),
    (691,630,3180,31),
    (3489,3181,3810,2551),
    (4180,3811,418579,3181),
    (459109,418580,1678130,414769),
    (1840616,1678131,12165496,418580),
    (13343421,12165497,26009124,10487366),
    (28527458,26009125,64183746,12165497),
    (70398337,64183747,90192871,38174622),
    (98925795,90192872,605340978,64183747),
    (663953107,605340979,12802353430,515148107),
    (14041941042,12802353431,115826521857,605340979),
    (127041422485,115826521858,128628875288,103024168427),
    (141083363527,128628875289,758970898302,115826521858),
    (832458240120,758970898303,887599773591,630342023014),
    (973541603647,887599773592,6084569539854,758970898303),
    (6673707862002,6084569539855,13056738853301,5196969766263),
    (14320957327651,13056738853302,19141308393156,6084569539855),
    (20994665189653,19141308393157,32198047246458,6084569539855),
    (35315622517304,32198047246459,51339355639615,19141308393157),
    (56310287706957,51339355639616,494252248003002,19141308393157),
    (542108211879917,494252248003003,1039843851645621,51339355639616),
    (1140526711466791,1039843851645622,2573939951294246,545591603642619),
    (2823161634813499,2573939951294247,55092582828824808,1039843851645622),
    (60426921042550270,55092582828824809,167851688437768673,52518642877530562),
    (184103924762464309,167851688437768674,390795959704362156,55092582828824809),
    (428634770567478888,390795959704362157,558647648142130830,222944271266593483),
    (612738695329943197,558647648142130831,949443607846492987,390795959704362157),
    (1041373465897422085,949443607846492988,17648632589379004614,390795959704362157),
    (19357461081483540727,17648632589379004615,18598076197225497602,949443607846492988),
    (20398834547380962812,18598076197225497603,73442861181055497423,949443607846492988),
    (80553964723626429163,73442861181055497424,92040937378280995026,18598076197225497603),
    (100952799271007391975,92040937378280995027,165483798559336492450,18598076197225497603),
    (181506763994633821138,165483798559336492451,257524735937617487477,92040937378280995027),
    (282459563265641213113,257524735937617487478,1710632214185041417318,92040937378280995027),
    (1876264143588481099816,1710632214185041417319,5389421378492741739434,257524735937617487478),
    (5911251994031084512561,5389421378492741739435,7100053592677783156753,3678789164307700322116),
    (7787516137619565612377,7100053592677783156754,133190386046692838561006,5389421378492741739435),
    (146086542471183265535347,133190386046692838561007,539861597779449137400781,126090332454015055404253),
    (592133686022352627753765,539861597779449137400782,673051983826141975961788,133190386046692838561007),
    (738220228493535893289112,673051983826141975961789,1885965565431733089324359,133190386046692838561007),
    (2068574143009424414331989,1885965565431733089324360,2559017549257875065286148,673051983826141975961789),
    (2806794371502960307621101,2559017549257875065286149,9563018213205358285182806,673051983826141975961789),
    (10488957257518305337195292,9563018213205358285182807,21685053975668591635651762,2559017549257875065286149),
    (23784708886539570982011685,21685053975668591635651763,117988288091548316463441621,12122035762463233350468956),
    (129412501690216160247253717,117988288091548316463441622,257661630158765224562535006,21685053975668591635651763),
    (282609712266971891476519119,257661630158765224562535007,1663958069044139663838651663,139673342067216908099093385),
    (1825070775292047509106368431,1663958069044139663838651664,3585577768247044552239838334,257661630158765224562535007),
    (3932751262851066909689255981,3585577768247044552239838335,5249535837291184216078489998,1921619699202904888401186671),
    (5757822038143114418795624412,5249535837291184216078489999,8835113605538228768318328333,3585577768247044552239838335),
    (9690573300994181328484880393,8835113605538228768318328334,14084649442829412984396818332,3585577768247044552239838335),
    (15448395339137295747280504805,14084649442829412984396818333,22919763048367641752715146666,8835113605538228768318328334),
    (25138968640131477075765385198,22919763048367641752715146667,128683464684667621747972551667,8835113605538228768318328334),
    (141143238539794681126107430795,128683464684667621747972551668,280286692417702885248660250002,22919763048367641752715146667),
    (307425445719720839327980246788,280286692417702885248660250003,408970157102370506996632801670,151603227733035263500687698335),
    (448568684259515520454087677583,408970157102370506996632801671,689256849520073392245293051673,280286692417702885248660250003),
    (755994129979236359782067924371,689256849520073392245293051674,2000000000000000000000000000016,280286692417702885248660250003)] := by decide +kernel

/-- Ratio four is impossible for disjoint blocks of length 15 when n ≤ 10^30. -/
theorem no_ratio_four (m n : ℕ) (hm : n+15 ≤ m) (hn : n ≤ 10^30) :
    (4 : ℚ) ≠ (∏ i ∈ Finset.Icc 1 15, (m+i)) / (∏ i ∈ Finset.Icc 1 15, (n+i)) :=
  finite_ratio finite_cert m n hm (by norm_num at hn; exact hn)

end Length15

namespace Length17

-- 63 denominator intervals and 3589 lattice points cover n ≤ 10^30.
private theorem finite_cert : certificate 17 1000000000000000000000000000000
    10849639136436371296670775238754548476116863694776507752380692 10000000000000000000000000000000000000000000000000000000000000 28
    [(1,1,10,0),
    (12,11,11,1),
    (13,12,46,1),
    (51,47,105,12),
    (115,106,152,59),
    (166,153,1788,106),
    (1941,1789,1941,1636),
    (2107,1942,11498,1789),
    (12476,11499,13440,9557),
    (14583,13441,24939,11499),
    (27059,24940,138140,11499),
    (149878,138141,163080,24940),
    (176937,163081,953545,24940),
    (1034563,953546,1116626,163081),
    (1211500,1116627,5420053,163081),
    (5880563,5420054,6536680,1116627),
    (7092063,6536681,273423974,1116627),
    (296655146,273423975,279960655,6536681),
    (303747209,279960656,833345286,6536681),
    (904149564,833345287,1946651229,279960656),
    (2112046337,1946651230,6673298976,1113305943),
    (7240288575,6673298977,28639847137,1946651230),
    (31073200637,28639847138,149872534666,21966548161),
    (162606291760,149872534667,328384916471,28639847138),
    (356285784157,328384916472,806642367610,178512381805),
    (875177860074,806642367611,1941669651693,328384916472),
    (2106641504305,1941669651694,2748312019304,1135027284083),
    (2981819364379,2748312019305,18431541767523,1941669651694),
    (19997557690579,18431541767524,21179853786828,15683229748219),
    (22979377054958,21179853786829,166690518275326,18431541767524),
    (180853197075285,166690518275327,1188013481714117,145510664488498),
    (1288951756581953,1188013481714118,3730730963417680,166690518275327),
    (4047708466821144,3730730963417681,172801637798927443,2542717481703563),
    (187483541230354577,172801637798927444,867738919958054900,3730730963417681),
    (941465414618594029,867738919958054901,4511496237589201948,694937282159127457),
    (4894810614323324722,4511496237589201949,5379235157547256849,867738919958054901),
    (5836276028941918751,5379235157547256850,15269966552683715648,867738919958054901),
    (16567362672207162224,15269966552683715649,66459101368282119445,5379235157547256850),
    (72105726717770567647,66459101368282119446,81729067920965835094,51189134815598403797),
    (88673089389977729871,81729067920965835095,148188169289247954540,66459101368282119446),
    (160778816107748297518,148188169289247954541,4230997808019908562242,66459101368282119446),
    (4590479940406930060375,4230997808019908562243,4379185977309156516783,148188169289247954541),
    (4751258756514678357893,4379185977309156516784,8610183785329065079026,148188169289247954541),
    (9341738696921608418268,8610183785329065079027,56040288689283546990945,4379185977309156516784),
    (60801690938044328867501,56040288689283546990946,64650472474612612069972,47430104903954481911919),
    (70143429634965937285769,64650472474612612069973,120690761163896159060918,56040288689283546990946),
    (130945120573010266153270,120690761163896159060919,185341233638508771130891,56040288689283546990946),
    (201088550207976203439039,185341233638508771130892,306031994802404930191810,120690761163896159060919),
    (332033670780986469592309,306031994802404930191811,491373228440913701322702,120690761163896159060919),
    (533122220988962673031348,491373228440913701322703,7676630421416110450032355,306031994802404930191811),
    (8328866985615426565062529,7676630421416110450032356,8168003649857024151355058,7185257192975196748709653),
    (8861989206604389238093877,8168003649857024151355059,15844634071273134601387414,7676630421416110450032356),
    (17190856192219815803156406,15844634071273134601387415,39857271792403293354129888,7676630421416110450032356),
    (43243701591044020844406689,39857271792403293354129889,175273721240886308017906970,15844634071273134601387415),
    (190165662556395899180783162,175273721240886308017906971,390404714274175909389943830,135416449448483014663777082),
    (423575026703835819205973013,390404714274175909389943831,5250535006805173130087176773,175273721240886308017906971),
    (5696641009706261548858432331,5250535006805173130087176774,5640939721079349039477120604,4860130292530997220697232943),
    (6120216036410097368064405344,5640939721079349039477120605,10891474727884522169564297378,5250535006805173130087176774),
    (11816857046116358916922837675,10891474727884522169564297379,16532414448963871209041417983,5250535006805173130087176774),
    (17937073082526456284987243019,16532414448963871209041417984,126618375870631620632854223266,10891474727884522169564297379),
    (137376368623801552911833538808,126618375870631620632854223267,143150790319595491841895641250,110085961421667749423812805283),
    (155313441706328009196820781827,143150790319595491841895641251,269769166190227112474749864517,126618375870631620632854223267),
    (292689810330129562108654320635,269769166190227112474749864518,2000000000000000000000000000018,126618375870631620632854223267)] := by decide +kernel

/-- Ratio four is impossible for disjoint blocks of length 17 when n ≤ 10^30. -/
theorem no_ratio_four (m n : ℕ) (hm : n+17 ≤ m) (hn : n ≤ 10^30) :
    (4 : ℚ) ≠ (∏ i ∈ Finset.Icc 1 17, (m+i)) / (∏ i ∈ Finset.Icc 1 17, (n+i)) :=
  finite_ratio finite_cert m n hm (by norm_num at hn; exact hn)

end Length17

namespace Length19

-- 60 denominator intervals and 3990 lattice points cover n ≤ 10^30.
private theorem finite_cert : certificate 19 1000000000000000000000000000000
    10756905862201824742314007764640921351337599033556401994204123 10000000000000000000000000000000000000000000000000000000000000 31
    [(1,1,12,0),
    (14,13,52,1),
    (57,53,65,40),
    (71,66,184,53),
    (199,185,250,119),
    (270,251,435,185),
    (469,436,686,185),
    (739,687,1122,436),
    (1208,1123,1809,436),
    (1947,1810,24652,1123),
    (26519,24653,26462,22843),
    (28466,26463,51115,24653),
    (54985,51116,179810,24653),
    (193421,179811,770359,51116),
    (828669,770360,1720530,590549),
    (1850759,1720531,308745408,770360),
    (332114530,308745409,310465939,307024878),
    (333965289,310465940,619211348,308745409),
    (666079819,619211349,929677288,308745409),
    (1000045108,929677289,3408243215,619211349),
    (3666215143,3408243216,11154406936,2478565927),
    (11998690537,11154406937,25717057089,3408243216),
    (27663596217,25717057090,36871464026,14562650153),
    (39662286754,36871464027,947503657764,25717057090),
    (1019220765067,947503657765,10459411699441,910632193738),
    (11251090702491,10459411699442,21866327056648,947503657765),
    (23521402170049,21866327056649,32325738756090,11406915357207),
    (34772492872540,32325738756091,312797975861467,21866327056649),
    (336473838022909,312797975861468,345123714617558,280472237105377),
    (371246330895449,345123714617559,2728663978184380,312797975861468),
    (2935198154291052,2728663978184381,16717107583723844,2383540263566822),
    (17982435256641761,16717107583723845,103031309480527450,2728663978184381),
    (110829809694141618,103031309480527451,222779726544778746,86314201896803606),
    (239642054644924997,222779726544778747,325811036025306197,103031309480527451),
    (350471864339066615,325811036025306198,548590762570084944,103031309480527451),
    (590113918983991612,548590762570084945,874401798595391142,325811036025306198),
    (940585783323058227,874401798595391143,4920599755547040659,325811036025306198),
    (5293042835599282747,4920599755547040660,10715601309689472462,874401798595391143),
    (11526671454521623721,10715601309689472463,37067403684615458048,5795001554142431803),
    (39873057199164153910,37067403684615458049,121917812363535846609,10715601309689472463),
    (131145843052014085451,121917812363535846610,646656465502294691098,84850408678920388561),
    (695602272459234581165,646656465502294691099,1415230743368125228807,121917812363535846610),
    (1522350387970483247781,1415230743368125228808,3477117952238545148714,768574277865830537709),
    (3740303048400201076727,3477117952238545148715,4892348695606670377522,1415230743368125228808),
    (5262653436370684324508,4892348695606670377523,42615907517091908168898,1415230743368125228808),
    (45841530539365675672791,42615907517091908168899,90124163729790486715320,4892348695606670377523),
    (96945714515102035670090,90124163729790486715321,493236726166044341745503,47508256212698578546422),
    (530570103114875854023241,493236726166044341745504,7488675056220455612897880,90124163729790486715321),
    (8055497261238239846018705,7488675056220455612897881,112823362569472878535213718,6995438330054411271152377),
    (121363029021688473544303816,112823362569472878535213719,345958762764639091218539037,7488675056220455612897881),
    (372144584326303660478930153,345958762764639091218539038,458782125334111969753752756,233135400195166212683325319),
    (493507613347992134023233969,458782125334111969753752757,1722305138766975000479797308,345958762764639091218539038),
    (1852667424370280062548632060,1722305138766975000479797309,3903392402868061970713347374,1263523013432863030726044552),
    (4198842462088552259120498089,3903392402868061970713347375,5625697541635036971193144683,1722305138766975000479797309),
    (6051509886458832321669130149,5625697541635036971193144684,60160367819218431682644794214,1722305138766975000479797309),
    (64713941326676875475811799579,60160367819218431682644794215,65786065360853468653837938898,5625697541635036971193144684),
    (70765451213135707797480929728,65786065360853468653837938899,125946433180071900336482733113,5625697541635036971193144684),
    (135479392539812583273292729307,125946433180071900336482733114,191732498540925368990320672012,65786065360853468653837938899),
    (206244843752948291070773659035,191732498540925368990320672013,892876427343773376297765421165,65786065360853468653837938899),
    (960458767551605747556387365447,892876427343773376297765421166,2000000000000000000000000000020,191732498540925368990320672013)] := by decide +kernel

/-- Ratio four is impossible for disjoint blocks of length 19 when n ≤ 10^30. -/
theorem no_ratio_four (m n : ℕ) (hm : n+19 ≤ m) (hn : n ≤ 10^30) :
    (4 : ℚ) ≠ (∏ i ∈ Finset.Icc 1 19, (m+i)) / (∏ i ∈ Finset.Icc 1 19, (n+i)) :=
  finite_ratio finite_cert m n hm (by norm_num at hn; exact hn)

end Length19

namespace Length21

-- 60 denominator intervals and 4138 lattice points cover n ≤ 10^30.
private theorem finite_cert : certificate 21 1000000000000000000000000000000
    10682416908144022200136068970692324723032911776705817221763376 10000000000000000000000000000000000000000000000000000000000000 34
    [(1,1,13,0),
    (15,14,14,1),
    (16,15,28,1),
    (31,29,43,15),
    (47,44,336,15),
    (360,337,380,44),
    (407,381,11766,44),
    (12570,11767,35681,381),
    (38117,35682,83130,23915),
    (88804,83131,1033253,35682),
    (1103765,1033254,1116384,950123),
    (1192569,1116385,5498793,1033254),
    (5874041,5498794,6615178,4382409),
    (7066610,6615179,12113972,5498794),
    (12940651,12113973,55071070,5498794),
    (58829214,55071071,122256114,12113973),
    (130599079,122256115,666351645,67185044),
    (711824609,666351646,4786717636,122256115),
    (5113371342,4786717637,5453069282,4120365991),
    (5825195951,5453069283,26598994768,4786717637),
    (28414155146,26598994769,244844022203,21145925486),
    (261552592265,244844022204,516287039176,26598994769),
    (551519339676,516287039177,761131061380,271443016973),
    (813071931941,761131061381,1277418100557,516287039177),
    (1364591271617,1277418100558,7148221564170,516287039177),
    (7636028290026,7148221564171,37018525921412,1277418100558),
    (39544732721747,37018525921413,81185273406996,29870304357242),
    (86725493733520,81185273406997,118203799328409,37018525921413),
    (126270226455267,118203799328410,1145019467362686,37018525921413),
    (1223157531830923,1145019467362687,4698281668779157,118203799328410),
    (5018900353778959,4698281668779158,5843301136141844,3553262201416471),
    (6242057885609882,5843301136141845,10541582804921002,4698281668779158),
    (11260958239388841,10541582804921003,90175963575509868,4698281668779158),
    (96329723800720610,90175963575509869,1633708927164098644,10541582804921003),
    (1745195986652359821,1633708927164098645,1723884890739608513,1543532963588588776),
    (1841525710453080431,1723884890739608514,5081478708643315672,1633708927164098645),
    (5428247407558520683,5081478708643315673,16968321016669555532,3357593817903707159),
    (18126267933128642480,16968321016669555533,140828046841999759936,5081478708643315673),
    (150438390872587660523,140828046841999759937,298624414700669075406,123859725825330204404),
    (319003049678303963526,298624414700669075407,738076876243337910750,140828046841999759937),
    (788444490229195587575,738076876243337910751,1036701290944006986157,439452461542668835344),
    (1107447539907499551101,1036701290944006986158,1774778167187344896908,738076876243337910751),
    (1895892030136695138676,1774778167187344896909,8135813959693386573793,738076876243337910751),
    (8691015660454280105805,8135813959693386573794,26182220046267504618290,1774778167187344896909),
    (27968939011499535456091,26182220046267504618291,34318034005960891192084,18046406086574118044497),
    (36659954671953815561896,34318034005960891192085,94818288058189287002460,26182220046267504618291),
    (101288848355407166579883,94818288058189287002461,129136322064150178194545,60500254052228395810376),
    (137948803027360982141779,129136322064150178194546,482227254250639821586098,94818288058189287002461),
    (515135257437490113005220,482227254250639821586099,611363576314789999780644,353090932186489643391553),
    (653084060464851095146999,611363576314789999780645,2927681559509799820708678,482227254250639821586099),
    (3127471499296894493593216,2927681559509799820708679,18177452933373588924032718,2316317983195009820928034),
    (19417913056246218056706295,18177452933373588924032719,166524757959872100137003149,2927681559509799820708679),
    (177888689005512857003949871,166524757959872100137003150,184702210893245689061035868,148347305026498511212970431),
    (197306602061759075060656166,184702210893245689061035869,535929179746363478259074887,166524757959872100137003150),
    (572501893129031007125262203,535929179746363478259074888,25373373658972329167237555604,351226968853117789198039019),
    (27104895579126216409947979707,25373373658972329167237555605,102029423815635680147209297307,535929179746363478259074888),
    (108992084209633896646917181031,102029423815635680147209297308,127402797474608009314446852912,76656050156663350979971741703),
    (136096979788760113056865160738,127402797474608009314446852913,739043411188675726719443561872,102029423815635680147209297308),
    (789476983153434461931242984721,739043411188675726719443561873,1605489619851959462753333976658,611640613714067717404996708960),
    (1715050946095629036919351130180,1605489619851959462753333976659,2000000000000000000000000000022,739043411188675726719443561873)] := by decide +kernel

/-- Ratio four is impossible for disjoint blocks of length 21 when n ≤ 10^30. -/
theorem no_ratio_four (m n : ℕ) (hm : n+21 ≤ m) (hn : n ≤ 10^30) :
    (4 : ℚ) ≠ (∏ i ∈ Finset.Icc 1 21, (m+i)) / (∏ i ∈ Finset.Icc 1 21, (n+i)) :=
  finite_ratio finite_cert m n hm (by norm_num at hn; exact hn)

end Length21

namespace Length23

-- 60 denominator intervals and 4431 lattice points cover n ≤ 10^30.
private theorem finite_cert : certificate 23 1000000000000000000000000000000
    10621271768626909158005241534115987510072434590635981401516768 10000000000000000000000000000000000000000000000000000000000000 36
    [(1,1,15,0),
    (17,16,160,1),
    (171,161,337,145),
    (359,338,836,161),
    (889,837,2011,499),
    (2137,2012,6872,837),
    (7300,6873,8884,4861),
    (9437,8885,24642,6873),
    (26174,24643,33527,15758),
    (35611,33528,58170,24643),
    (61785,58171,149869,24643),
    (159181,149870,208040,58171),
    (220966,208041,565951,58171),
    (601113,565952,4735656,208041),
    (5029870,4735657,24244236,4169705),
    (25750463,24244237,198689552,4735657),
    (211033574,198689553,2209829319,174445316),
    (2347119777,2209829320,4618348192,198689553),
    (4905273128,4618348193,6828177512,2408518873),
    (7252392905,6828177513,11446525705,4618348193),
    (12157666033,11446525706,18274703218,4618348193),
    (19410058938,18274703219,47995932143,11446525706),
    (50977783909,47995932144,114266567506,29721228925),
    (121365626756,114266567507,162262499650,47995932144),
    (172343410665,162262499651,276529067157,47995932144),
    (293709037421,276529067158,2927553171230,162262499651),
    (3109433784875,2927553171231,9059188580850,2651024104073),
    (9622010392046,9059188580851,11986741752081,2927553171231),
    (12731444176921,11986741752082,33032672085014,2927553171231),
    (35084898745888,33032672085015,177150102177156,11986741752082),
    (188155937906361,177150102177157,1095933285147956,144117430092142),
    (1164020526184054,1095933285147957,1273083387325113,177150102177157),
    (1352176464090415,1273083387325114,7461350221773526,177150102177157),
    (7924902846636129,7461350221773527,8734433609098640,1273083387325114),
    (9277079310726544,8734433609098641,42399084658168090,1273083387325114),
    (45033220089542305,42399084658168091,51133518267266731,8734433609098641),
    (54310299400268849,51133518267266732,1934339260547037174,8734433609098641),
    (2054514297899489718,1934339260547037175,5854151299908378256,51133518267266732),
    (6217853193098738003,5854151299908378257,25350944460180550202,3919812039361341082),
    (26925927070294441730,25350944460180550203,183310762521172229677,5854151299908378257),
    (194699342685159830113,183310762521172229678,391972469502525009558,157959818060991679475),
    (416324612440614101956,391972469502525009559,1751200640531272267913,183310762521172229678),
    (1859997792447616237937,1751200640531272267914,2143173110033797277472,1359228171028747258355),
    (2276322404888230339893,2143173110033797277473,3894373750565069545386,1751200640531272267914),
    (4136320197335846577830,3894373750565069545387,6037546860598866822859,1751200640531272267914),
    (6412642602224076917723,6037546860598866822860,22007014332361670013966,3894373750565069545387),
    (23374248004008077330999,22007014332361670013967,94065604190045546878727,15969467471762803191107),
    (99909634618256386241719,94065604190045546878728,962663056232817138801246,22007014332361670013967),
    (1022470594186571939748189,962663056232817138801247,1056728660422862685679974,868597452042771591922519),
    (1122380228804828325989908,1056728660422862685679975,2019391716655679824481221,962663056232817138801247),
    (2144850822991400265738097,2019391716655679824481222,3076120377078542510161196,962663056232817138801247),
    (3267231051796228591728005,3076120377078542510161197,26628354733284019905770797,2019391716655679824481222),
    (28282699237361228999562137,26628354733284019905770798,189474603510066681850556782,23552234356205477395609601),
    (201246125713324831588662964,189474603510066681850556783,216102958243350701756327580,26628354733284019905770798),
    (229528824950686060588225101,216102958243350701756327581,1269989394726820190632194687,26628354733284019905770798),
    (1348890250466755134529788469,1269989394726820190632194688,2756081747696991083020716956,216102958243350701756327581),
    (2927309325884196329647802039,2756081747696991083020716957,4026071142423811273652911644,1486092352970170892388522269),
    (4276199576350951464177590508,4026071142423811273652911645,18860366317392236177632363536,2756081747696991083020716957),
    (20032107631288002186358164071,18860366317392236177632363537,22886437459816047451285275181,14834295174968424903979451892),
    (24308307207638953650535754579,22886437459816047451285275182,2000000000000000000000000000024,18860366317392236177632363537)] := by decide +kernel

/-- Ratio four is impossible for disjoint blocks of length 23 when n ≤ 10^30. -/
theorem no_ratio_four (m n : ℕ) (hm : n+23 ≤ m) (hn : n ≤ 10^30) :
    (4 : ℚ) ≠ (∏ i ∈ Finset.Icc 1 23, (m+i)) / (∏ i ∈ Finset.Icc 1 23, (n+i)) :=
  finite_ratio finite_cert m n hm (by norm_num at hn; exact hn)

end Length23

namespace Length25

-- 59 denominator intervals and 5240 lattice points cover n ≤ 10^30.
private theorem finite_cert : certificate 25 1000000000000000000000000000000
    10570180405613803744994942140861143098913937842918230418709550 10000000000000000000000000000000000000000000000000000000000000 39
    [(1,1,16,0),
    (18,17,17,1),
    (19,18,34,1),
    (37,35,227,18),
    (241,228,8698,193),
    (9195,8699,8926,228),
    (9436,8927,17625,228),
    (18631,17626,44178,8927),
    (46698,44179,61804,26553),
    (65329,61805,291398,44179),
    (308014,291399,644602,229594),
    (681357,644603,79577567,291399),
    (84114925,79577568,159799738,78932965),
    (168911207,159799739,239377306,79577568),
    (253026132,239377307,399177045,79577568),
    (421937339,399177046,2235262536,239377307),
    (2362712827,2235262537,7104964656,1836085491),
    (7510075820,7104964657,16445191850,2235262537),
    (17382864467,16445191851,23550156507,9340227194),
    (24892940287,23550156508,39995348358,16445191851),
    (42275804754,39995348359,63545504866,16445191851),
    (67168745041,63545504867,230631862959,39995348359),
    (243782039877,230631862960,986072956706,167086358093),
    (1042296904549,986072956707,1216704819666,230631862960),
    (1286078944426,1216704819667,28970283809047,230631862960),
    (30622112626347,28970283809048,30186988628714,1216704819667),
    (31908191570773,30186988628715,7304034543329362,1216704819667),
    (7720496281182640,7304034543329363,7334221531958077,30186988628715),
    (7752404472753413,7334221531958078,29306699139203596,30186988628715),
    (30977709699442879,29306699139203597,36640920671161674,7334221531958078),
    (38730114172196292,36640920671161675,65947619810365271,7334221531958078),
    (69707823871639171,65947619810365272,102588540481526946,36640920671161675),
    (108437938043835463,102588540481526947,271124700773419165,36640920671161675),
    (286583699959310097,271124700773419166,915962642801784444,102588540481526947),
    (968189037921765754,915962642801784445,41489443626853719190,644837942028365279),
    (43855090406438769027,41489443626853719191,83894849896509222826,915962642801784445),
    (88678369850799303808,83894849896509222827,293173993316381387671,42405406269655503636),
    (309890199958836680451,293173993316381387672,1256590823162034773514,83894849896509222827),
    (1328239169686146025612,1256590823162034773515,90767713260982885080751,963416829845653385843),
    (95943110417361350524515,90767713260982885080752,92024304084144919854266,1256590823162034773515),
    (97271349587047496550127,92024304084144919854267,182792017345127804935018,1256590823162034773515),
    (193214460004408847074642,182792017345127804935019,457608338774400529724304,92024304084144919854267),
    (483700269595865190699411,457608338774400529724305,640400356119528334659323,274816321429272724789286),
    (676914729600274037774053,640400356119528334659324,2378809407132985533702276,457608338774400529724305),
    (2514444458396687304021570,2378809407132985533702277,3019209763252513868361600,1738409051013457199042953),
    (3191359187996961341795623,3019209763252513868361601,29551697276405610348956685,2378809407132985533702277),
    (31236677150369339380182177,29551697276405610348956686,62122604316063734566274972,26532487513153096480595085),
    (65664713488735640102159977,62122604316063734566274973,402287323172788017746606523,29551697276405610348956686),
    (425224958082783179993142039,402287323172788017746606524,464409927488851752312881496,340164718856724283180331551),
    (490889671571518820095302016,464409927488851752312881497,866697250661639770059488020,402287323172788017746606524),
    (916114629654302000088444055,866697250661639770059488021,5664593431458690372669809622,402287323172788017746606524),
    (5987577449497330820625966346,5664593431458690372669809623,17860477545037710888068916889,866697250661639770059488021),
    (18878846978146294461966343093,17860477545037710888068916890,23525070976496401260738726512,12195884113579020515399107267),
    (24866424427643625282592309439,23525070976496401260738726513,88435690474526914670285096428,17860477545037710888068916890),
    (93478120261077170309743271410,88435690474526914670285096429,111960761451023315931023822941,64910619498030513409546369916),
    (118344544688720795592335580849,111960761451023315931023822942,312357213376573546532332742312,88435690474526914670285096429),
    (330167209638518761494414433108,312357213376573546532332742313,424317974827596862463356565254,200396451925550230601308919371),
    (448511754327239557086750013957,424317974827596862463356565255,1585311137859364133922402438077,312357213376573546532332742313),
    (1675702472620237432754664474979,1585311137859364133922402438078,2000000000000000000000000000026,1160993163031767271459045872823)] := by decide +kernel

/-- Ratio four is impossible for disjoint blocks of length 25 when n ≤ 10^30. -/
theorem no_ratio_four (m n : ℕ) (hm : n+25 ≤ m) (hn : n ≤ 10^30) :
    (4 : ℚ) ≠ (∏ i ∈ Finset.Icc 1 25, (m+i)) / (∏ i ∈ Finset.Icc 1 25, (n+i)) :=
  finite_ratio finite_cert m n hm (by norm_num at hn; exact hn)

end Length25

namespace Length27

-- 59 denominator intervals and 6279 lattice points cover n ≤ 10^30.
private theorem finite_cert : certificate 27 1000000000000000000000000000000
    10526852026389556806691967240317867455111130226331797383917109 10000000000000000000000000000000000000000000000000000000000000 42
    [(1,1,17,0),
    (19,18,18,1),
    (20,19,967,1),
    (1019,968,986,19),
    (1039,987,2941,19),
    (3097,2942,6870,987),
    (7233,6871,30425,3929),
    (32029,30426,37296,6871),
    (39262,37297,328801,6871),
    (346125,328802,366098,37297),
    (385387,366099,1060999,37297),
    (1116899,1061000,14159098,366099),
    (14905074,14159099,15220098,13098099),
    (16021973,15220099,29379197,14159099),
    (30927047,29379198,661562454,14159099),
    (696417007,661562455,690941652,29379198),
    (727344054,690941653,4807212372,29379198),
    (5060481331,4807212373,10305366398,690941653),
    (10848306716,10305366399,46028677968,5498154026),
    (48453708195,46028677969,56334044367,10305366399),
    (59302014911,56334044368,215030811072,10305366399),
    (226359752928,215030811073,486395666513,56334044368),
    (512021520767,486395666514,1674217810614,271364855441),
    (1762424315229,1674217810615,2160613477128,486395666514),
    (2274445835996,2160613477129,8156058242001,486395666514),
    (8585761823217,8156058242002,10316671719130,2160613477129),
    (10860207659213,10316671719131,28789401680263,2160613477129),
    (30306177141643,28789401680264,96684876759922,10316671719131),
    (101778739084142,96684876759923,222159155200109,67895475079659),
    (233863655309927,222159155200110,541003187160142,96684876759923),
    (569506049703996,541003187160143,1304165529520395,318844031960033),
    (1372875754717919,1304165529520396,1845168716680538,541003187160143),
    (1942381804421915,1845168716680539,12375177829603629,541003187160143),
    (13027166581249409,12375177829603630,14220346546284168,1845168716680539),
    (14969548385671324,14220346546284169,40815870922171967,1845168716680539),
    (42966263352592057,40815870922171968,55036217468456136,14220346546284169),
    (57935811738263381,55036217468456137,371033175732908789,14220346546284169),
    (390581133782172343,371033175732908790,426069393201364926,55036217468456137),
    (448516945520435724,426069393201364927,797102568934273716,55036217468456137),
    (839098079302608067,797102568934273717,1223171962135638643,426069393201364927),
    (1287615024823043791,1223171962135638644,10582478266019382868,426069393201364927),
    (11140018277886958395,10582478266019382869,22388128494174404381,1223171962135638644),
    (23567651580596960581,22388128494174404382,15525555524728881619594,11805650228155021513),
    (16343522563631580641028,15525555524728881619595,31073499177951937643571,22388128494174404382),
    (32710612778843758242637,31073499177951937643572,77672553880632756906738,15547943653223056023977),
    (81764748121319097126302,77672553880632756906739,186418606939217451457049,31073499177951937643572),
    (196240109021481952495241,186418606939217451457050,1009765588576720014191988,108746053058584694550311),
    (1062965293228728859602507,1009765588576720014191989,35528214207124417948176664,186418606939217451457050),
    (37400025372026992038582986,35528214207124417948176665,36537979795701137962368653,34518448618547697933984676),
    (38462990665255720898185493,36537979795701137962368654,72066194002825555910545318,35528214207124417948176665),
    (75863016037282712936768479,72066194002825555910545319,252736561804177805694004610,35528214207124417948176665),
    (266052038777103859708490930,252736561804177805694004611,324802755807003361604549929,72066194002825555910545319),
    (341915054814386572645259409,324802755807003361604549930,2851158608260204698530404050,72066194002825555910545319),
    (3001372477292196440870566202,2851158608260204698530404051,3175961364067208060134953980,324802755807003361604549930),
    (3343287532106583013515825611,3175961364067208060134953981,6027119972327412758665358031,324802755807003361604549930),
    (6344660009398779454386391813,6027119972327412758665358032,21257321281049446336131028076,3175961364067208060134953981),
    (22377267560302921376675001050,21257321281049446336131028077,601232115841711910170334144187,15230201308722033577465670045),
    (632908151697880578001286421213,601232115841711910170334144188,1223721552964473266676799316452,21257321281049446336131028077),
    (1288193570956064077379247843476,1223721552964473266676799316453,2000000000000000000000000000028,622489437122761356506465172265)] := by decide +kernel

/-- Ratio four is impossible for disjoint blocks of length 27 when n ≤ 10^30. -/
theorem no_ratio_four (m n : ℕ) (hm : n+27 ≤ m) (hn : n ≤ 10^30) :
    (4 : ℚ) ≠ (∏ i ∈ Finset.Icc 1 27, (m+i)) / (∏ i ∈ Finset.Icc 1 27, (n+i)) :=
  finite_ratio finite_cert m n hm (by norm_num at hn; exact hn)

end Length27

namespace Length29

-- 55 denominator intervals and 7354 lattice points cover n ≤ 10^30.
private theorem finite_cert : certificate 29 1000000000000000000000000000000
    10489642553230344971368901641430409092270754439517414408816618 10000000000000000000000000000000000000000000000000000000000000 45
    [(1,1,19,0),
    (21,20,40,1),
    (43,41,101,21),
    (107,102,142,41),
    (150,143,387,41),
    (407,388,530,143),
    (557,531,50832,143),
    (53322,50833,102196,531),
    (107201,102197,766211,51364),
    (803729,766212,1634620,102197),
    (1714659,1634621,2400832,868409),
    (2518388,2400833,28043783,1634621),
    (29416927,28043784,30444616,25642951),
    (31935315,30444617,271600719,28043784),
    (284899447,271600720,302045336,241156103),
    (316834762,302045337,573646056,271600720),
    (601734209,573646057,1449337450,271600720),
    (1520303180,1449337451,2022983507,573646057),
    (2122037389,2022983508,3472320958,573646057),
    (3642340569,3472320959,5495304466,2022983508),
    (5764377958,5495304467,8967625425,2022983508),
    (9406718527,8967625426,10040268156160,5495304467),
    (10531882409671,10040268156161,20089503937747,10031300530735),
    (21073171537869,20089503937748,50219276031656,10040268156161),
    (52678225485409,50219276031657,70308779969404,30129772093909),
    (73751397023278,70308779969405,190836835970466,50219276031657),
    (200181019531965,190836835970467,1406166631762673,120528056001062),
    (1475018533747033,1406166631762674,1597003467733140,190836835970467),
    (1675199553278998,1597003467733141,12585190905894660,190836835970467),
    (13201415406700019,12585190905894661,14182194373627801,1597003467733141),
    (14876614959979017,14182194373627802,55131774026778066,1597003467733141),
    (57831260286637070,55131774026778067,69313968400405868,14182194373627802),
    (72707875246616087,69313968400405869,263073679227995673,14182194373627802),
    (275954886026485331,263073679227995674,332387647628401542,69313968400405869),
    (348662761273101418,332387647628401543,1592624269741601845,69313968400405869),
    (1670605931118891003,1592624269741601846,11480757535819614464,332387647628401543),
    (12042904279105338439,11480757535819614465,13073381805561216310,9888133266078012619),
    (13713510210224229442,13073381805561216311,129141193785870561263,11480757535819614465),
    (135464496171123403417,129141193785870561264,529638156949043461366,116067811980309344953),
    (555571494894717843110,529638156949043461367,22903581942594739400044,129141193785870561264),
    (24025038776643990657147,22903581942594739400045,23433220099543782861411,22373943785645695938678),
    (24580610271538708500257,23433220099543782861412,186936122639401219429928,22903581942594739400045),
    (196089310677414950158946,186936122639401219429929,3388283427608765732600133,163502902539857436568517),
    (3554188202465007811361285,3388283427608765732600134,3575219550248166952030062,186936122639401219429929),
    (3750277513142422761520231,3575219550248166952030063,49866137580834936108990952,186936122639401219429929),
    (52307795873316503711124288,49866137580834936108990953,103307494711918039170011968,3575219550248166952030063),
    (108365869259775430183768807,103307494711918039170011969,256481127004671014449014890,53441357131083103061021016),
    (269039534392867364078661902,256481127004671014449014891,1129232002730602096966071532,103307494711918039170011969),
    (1184524006831244886498416415,1129232002730602096966071533,1385713129735273111415086423,872750875725931082517056642),
    (1453563541224112250577078317,1385713129735273111415086424,2514945132465875208381157956,1129232002730602096966071533),
    (2638087548055357137075494732,2514945132465875208381157957,11445493659598773944939718251,1129232002730602096966071533),
    (12005913733445540798879057245,11445493659598773944939718252,25405932451663423098260594460,2514945132465875208381157957),
    (26649915014946438734833609222,25405932451663423098260594461,240098885724569581829285068400,13960438792064649153320876209),
    (251855148867963489412381540243,240098885724569581829285068401,1225900361074511332244685936465,25405932451663423098260594461),
    (1285925659354763885796741310437,1225900361074511332244685936466,2000000000000000000000000000030,985801475349941750415400868065)] := by decide +kernel

/-- Ratio four is impossible for disjoint blocks of length 29 when n ≤ 10^30. -/
theorem no_ratio_four (m n : ℕ) (hm : n+29 ≤ m) (hn : n ≤ 10^30) :
    (4 : ℚ) ≠ (∏ i ∈ Finset.Icc 1 29, (m+i)) / (∏ i ∈ Finset.Icc 1 29, (n+i)) :=
  finite_ratio finite_cert m n hm (by norm_num at hn; exact hn)

end Length29

/-- A potential witness of length at most 30 must have odd length and must start
strictly beyond 10^30. There is no upper bound hypothesis on m. -/
theorem remaining_witness {k m n : ℕ} (hk : 2 ≤ k) (hm : n+k ≤ m)
    (h : (4 : ℚ) = (∏ i ∈ Finset.Icc 1 k, (m+i)) / (∏ i ∈ Finset.Icc 1 k, (n+i))) :
    30 < k ∨ (Odd k ∧ 10^30 < n) := by
  by_cases hle : k ≤ 30
  · have ho : Odd k := by
      by_contra hn
      exact no_ratio_four_even_le_thirty k m n hk hle (Nat.not_odd_iff_even.mp hn) hm h
    right
    refine ⟨ho, ?_⟩
    by_contra! hsmall
    obtain ⟨j,hj⟩ := ho
    have cases : k = 3 ∨ k = 5 ∨ k = 7 ∨ k = 9 ∨ k = 11 ∨ k = 13 ∨ k = 15 ∨ k = 17 ∨ k = 19 ∨ k = 21 ∨ k = 23 ∨ k = 25 ∨ k = 27 ∨ k = 29 := by omega
    rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Length3.no_ratio_four m n hm hsmall h
    · exact Length5.no_ratio_four m n hm hsmall h
    · exact Length7.no_ratio_four m n hm hsmall h
    · exact Length9.no_ratio_four m n hm hsmall h
    · exact Length11.no_ratio_four m n hm hsmall h
    · exact Length13.no_ratio_four m n hm hsmall h
    · exact Length15.no_ratio_four m n hm hsmall h
    · exact Length17.no_ratio_four m n hm hsmall h
    · exact Length19.no_ratio_four m n hm hsmall h
    · exact Length21.no_ratio_four m n hm hsmall h
    · exact Length23.no_ratio_four m n hm hsmall h
    · exact Length25.no_ratio_four m n hm hsmall h
    · exact Length27.no_ratio_four m n hm hsmall h
    · exact Length29.no_ratio_four m n hm hsmall h
  · exact Or.inl (by omega)

end Contribution.Erdos686FourLattice

namespace Contribution.Erdos686FourGap

open Finset

/-- Kummer's carry formula supplies an actual factor in the short block
carrying the entire specified prime power in the binomial coefficient. -/
theorem hit {n k p r : ℕ} (hk : 0 < k) (hp : p.Prime)
    (h : p^r ∣ (n+k).choose k) :
    ∃ i : ℕ, 1 ≤ i ∧ i ≤ k ∧ p^r ∣ n+i := by
  by_cases hr : r = 0
  · exact ⟨1,by omega,hk,by simp [hr]⟩
  have hc := (hp.pow_dvd_iff_le_factorization (Nat.choose_ne_zero (show k ≤ n+k by omega))).mp h
  rw [Nat.factorization_choose' hp (Nat.lt_add_one _)] at hc
  have hx : ∃ t : ℕ, r ≤ t ∧ p^t ≤ k % p^t + n % p^t := by
    by_contra! hno
    have hs : {i ∈ Ico 1 (Nat.log p (n+k)+1) | p^i ≤ k % p^i + n % p^i} ⊆ Ico 1 r := by
      intro i hi
      obtain ⟨hi,hcarry⟩ := mem_filter.mp hi
      exact mem_Ico.mpr ⟨(mem_Ico.mp hi).1, Decidable.byContradiction fun hbad =>
        (hno i (Nat.le_of_not_gt hbad)).not_ge hcarry⟩
    have hh := card_le_card hs
    rw [Nat.card_Ico] at hh
    omega
  obtain ⟨t,ht,hcarry⟩ := hx
  have hm := Nat.mod_lt n (show 0 < p^t from pow_pos hp.pos _)
  have hlo := Nat.mod_le k (p^t)
  refine ⟨p^t - n%p^t,by omega,by omega, dvd_trans (Nat.pow_dvd_pow p ht) ?_⟩
  rw [Nat.dvd_iff_mod_eq_zero, ← Nat.mod_add_mod]
  rw [Nat.add_sub_of_le hm.le, Nat.mod_self]

/-- Every integer between g+1 and g+w divides one common multiple. -/
theorem cover {g w z : ℕ} (hz : g < z) (hu : z ≤ g+w) :
    z ∣ Nat.lcmUpto w * (g+w).choose w := by
  have hch := Nat.choose_ne_zero (show w ≤ g+w by omega)
  apply (Nat.factorization_prime_le_iff_dvd (show z ≠ 0 by omega)
    (mul_ne_zero (Nat.lcmUpto_ne_zero _) hch)).mp
  intro p hp
  rw [Nat.factorization_mul (Nat.lcmUpto_ne_zero _) hch, Finsupp.add_apply,
    Nat.factorization_lcmUpto _ hp, Nat.factorization_choose' hp (Nat.lt_add_one _)]
  have hs : Ico (Nat.log p w+1) (z.factorization p+1) ⊆
      {i ∈ Ico 1 (Nat.log p (g+w)+1) | p^i ≤ w % p^i + g % p^i} := by
    intro i hi
    obtain ⟨hil,hih⟩ := mem_Ico.mp hi
    have hd := (hp.pow_dvd_iff_le_factorization (show z ≠ 0 by omega)).mpr
      (show i ≤ z.factorization p by omega)
    have hpow : w < p^i := Nat.lt_pow_of_log_lt hp.one_lt (by omega)
    have hpl := Nat.le_of_dvd (show 0 < z by omega) hd
    refine mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega,?_⟩,?_⟩
    · by_contra! hh
      have hh' := Nat.lt_pow_of_log_lt hp.one_lt (show Nat.log p (g+w) < i by omega)
      omega
    · rw [Nat.mod_eq_of_lt hpow]
      by_contra! hbad
      have hdz : (g%p^i + (z-g))%p^i = 0 := by
        rw [Nat.mod_add_mod, Nat.add_sub_of_le hz.le, ← Nat.dvd_iff_mod_eq_zero]
        exact hd
      rw [Nat.mod_eq_of_lt (show g%p^i+(z-g) < p^i by omega)] at hdz
      exact (Nat.ne_of_gt (show 0 < g%p^i+(z-g) by have hmod := Nat.zero_le (g%p^i); omega)) hdz
  have hc := card_le_card hs
  rw [Nat.card_Ico] at hc
  omega

/-- The interval [1,n] splits at its rounded-up midpoint. -/
theorem lcm_bound (n : ℕ) : Nat.lcmUpto n ≤ 4^n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n ≤ 1
    · exact (Nat.le_of_dvd (Nat.factorial_pos n) (Nat.lcmUpto_dvd_factorial n)).trans
        (by interval_cases n <;> decide)
    let w := n/2
    let g := n-w
    have he : n = g+w := by dsimp [g,w]; omega
    have hj : Nat.lcmUpto n ∣ Nat.lcmUpto g * n.choose w := by
      unfold Nat.lcmUpto
      apply Finset.lcm_dvd
      intro z hz
      obtain ⟨hl,hu⟩ := mem_Icc.mp hz
      change z ∣ Nat.lcmUpto g * n.choose w
      by_cases hg : z ≤ g
      · exact dvd_mul_of_dvd_left (Finset.dvd_lcm (f := id) (mem_Icc.mpr ⟨hl,hg⟩)) _
      · have hv := cover (g := g) (w := w) (z := z) (by omega) (by omega)
        rw [← he] at hv
        have hle : Nat.lcmUpto w ∣ Nat.lcmUpto g := by
          unfold Nat.lcmUpto
          apply Finset.lcm_dvd
          intro i hi
          exact Finset.dvd_lcm (f := id) (mem_Icc.mpr ⟨(mem_Icc.mp hi).1, by
            have := (mem_Icc.mp hi).2
            dsimp [w,g] at *
            omega⟩)
        exact dvd_trans hv (Nat.mul_dvd_mul hle (dvd_refl _))
    have hc : n.choose w ≤ 2^(n-1) := by
      simpa [Nat.sub_add_cancel (show 1 ≤ n by omega)] using Nat.choose_succ_le_two_pow (n-1) w
    have hw : w ≤ n := by omega
    calc
      _ ≤ Nat.lcmUpto g * n.choose w := Nat.le_of_dvd
        (Nat.mul_pos (Nat.lcmUpto_pos g) (Nat.choose_pos hw)) hj
      _ ≤ 4^g * 2^(n-1) := Nat.mul_le_mul (ih g (by dsimp [g,w]; omega)) hc
      _ = 2^(2*g+(n-1)) := by rw [pow_add, pow_mul]; norm_num
      _ ≤ 2^(2*n) := Nat.pow_le_pow_right (by decide) (by dsimp [g,w]; omega)
      _ = 4^n := by rw [pow_mul]; norm_num


/-- The gap interval must contain a multiple of each prime power dividing
the smaller binomial coefficient. This also applies to every integer multiplier. -/
theorem difference_hit {k m n p r : ℕ} (hk : 0 < k) (hm : n+k ≤ m)
    (h : (n+k).choose k ∣ (m+k).choose k) (hp : p.Prime)
    (hd : p^r ∣ (n+k).choose k) :
    ∃ z, m-n-k < z ∧ z < m-n+k ∧ p^r ∣ z := by
  obtain ⟨i,hi,hi',hdi⟩ := hit hk hp hd
  obtain ⟨j,hj,hj',hdj⟩ := hit hk hp (dvd_trans hd h)
  exact ⟨m+j-(n+i), by omega, by omega, Nat.dvd_sub hdj hdi⟩

/-- The gap stencil has just 2k-1 elements. Checking this integer divisibility
can reject a proposed offset without expanding either full product. -/
theorem stencil {k m n : ℕ} (hk : 0 < k) (hm : n+k ≤ m)
    (h : (n+k).choose k ∣ (m+k).choose k) :
    (n+k).choose k ∣ (Ioo (m-n-k) (m-n+k)).lcm id := by
  have hn := Nat.choose_ne_zero (show k ≤ n+k by omega)
  have hz : (Ioo (m-n-k) (m-n+k)).lcm id ≠ 0 := by
    apply Finset.lcm_ne_zero_iff.mpr
    intro i hi
    exact (lt_of_le_of_lt (Nat.zero_le _) (mem_Ioo.mp hi).1).ne'
  apply (Nat.factorization_prime_le_iff_dvd hn hz).mp
  intro p hp
  obtain ⟨z,hl,hu,hd⟩ := difference_hit hk hm h hp
    ((hp.pow_dvd_iff_le_factorization hn).mpr le_rfl)
  exact (hp.pow_dvd_iff_le_factorization hz).mp
    (dvd_trans hd (Finset.dvd_lcm (f := id) (mem_Ioo.mpr ⟨hl,hu⟩)))

/-- Enlarge the stencil by one term to obtain a symmetric product bound. -/
theorem window {k m n : ℕ} (hk : 0 < k) (hm : n+k ≤ m)
    (h : (n+k).choose k ∣ (m+k).choose k) :
    (n+k).choose k ∣ Nat.lcmUpto (k+k) * (m-n+k).choose (k+k) := by
  apply dvd_trans (stencil hk hm h)
  apply Finset.lcm_dvd
  intro z hz
  obtain ⟨hl,hu⟩ := mem_Ioo.mp hz
  have hc := cover (g := m-n-k) (w := k+k) hl (by omega)
  rwa [show m-n-k+(k+k)=m-n+k by omega] at hc

private theorem prod_compare {s : Finset ℕ} {f g : ℕ → ℕ}
    (h : ∀ i ∈ s, f i ≤ g i) : (∏ i ∈ s, f i) ≤ ∏ i ∈ s, g i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact Nat.mul_le_mul (h a (by simp)) (ih fun i hi => h i (by simp [hi]))

private theorem paired {d k : ℕ} (hd : k ≤ d) :
    (k+k).factorial * (d+k).choose (k+k) ≤ (d*(d+1))^k := by
  have he : d-k+(k+k) = d+k := by omega
  rw [← he, ← Nat.ascFactorial_eq_factorial_mul_choose, Nat.ascFactorial_eq_prod_range,
    Finset.prod_range_add]
  let f := fun i : ℕ => d-k+1+(k+i)
  rw [← Finset.prod_range_reflect f, ← Finset.prod_mul_distrib]
  calc
    _ ≤ ∏ _i ∈ Finset.range k, d*(d+1) := by
      apply prod_compare
      intro i hi
      have h := Finset.mem_range.mp hi
      let j := k-1-i
      have he1 : d-k+1+i+j = d := by dsimp [j]; omega
      have he2 : f j = d+1+j := by unfold f; omega
      change (d-k+1+i)*f j ≤ d*(d+1)
      rw [he2]
      nlinarith only [congrArg (fun x => x*(d+1+j)) he1, Nat.zero_le j, Nat.zero_le (j*j)]
    _ = _ := by simp

private theorem lower_block (n k : ℕ) :
    (n+1)^k ≤ k.factorial * (n+k).choose k := by
  rw [← Nat.ascFactorial_eq_factorial_mul_choose, Nat.ascFactorial_eq_prod_range]
  calc
    _ = ∏ _i ∈ Finset.range k, (n+1) := by simp
    _ ≤ _ := by apply prod_compare; intros; omega

/-- A completely explicit size obstruction applying to every length, with
no hidden threshold for large k. -/
theorem offset_bound {k m n : ℕ} (hk : 0 < k) (hm : n+k ≤ m)
    (h : (n+k).choose k ∣ (m+k).choose k) :
    (k+1)*(n+1) ≤ 16*((m-n)*(m-n+1)) := by
  let d := m-n
  have hd : k ≤ d := by dsimp [d]; omega
  have hc : (n+k).choose k ≤ Nat.lcmUpto (k+k) * (d+k).choose (k+k) :=
    Nat.le_of_dvd (Nat.mul_pos (Nat.lcmUpto_pos _) (Nat.choose_pos (by omega))) (window hk hm h)
  apply (Nat.pow_le_pow_iff_left hk.ne').mp
  calc
    _ = (k+1)^k * (n+1)^k := by rw [mul_pow]
    _ ≤ (k+1)^k * (k.factorial * (n+k).choose k) := Nat.mul_le_mul_left _ (lower_block n k)
    _ = (k.factorial * (k+1)^k) * (n+k).choose k := by ring
    _ ≤ (k+k).factorial * (Nat.lcmUpto (k+k) * (d+k).choose (k+k)) :=
      Nat.mul_le_mul Nat.factorial_mul_pow_le_factorial hc
    _ = Nat.lcmUpto (k+k) * ((k+k).factorial * (d+k).choose (k+k)) := by ring
    _ ≤ 4^(k+k) * (d*(d+1))^k := Nat.mul_le_mul (lcm_bound _) (paired hd)
    _ = (16*(d*(d+1)))^k := by rw [← two_mul, pow_mul, mul_pow 16]; norm_num

private theorem bernoulli (y d k : ℕ) :
    (2*y^2 + 2*k*y*d + k*(k-1)*d^2)*y^k ≤ 2*y^2*(y+d)^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ y k, pow_succ (y+d) k, Nat.succ_sub_one]
    have hk : k*(k-1) + k = k*k := by
      cases k with
      | zero => simp
      | succ k => rw [Nat.succ_sub_one]; ring
    nlinarith only [Nat.mul_le_mul_right (y+d) ih,
      congrArg (fun z => z*d^2*y*y^k) hk, Nat.zero_le (k*(k-1)*d^3*y^k)]

theorem ratio_growth {y d k : ℕ} (hy : 0 < y) (hk : 2 ≤ k)
    (h : (y+d)^k ≤ 4*y^k) : k*d ≤ 2*y := by
  have hb : 2*y^2 + 2*k*y*d + k*(k-1)*d^2 ≤ 8*y^2 := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < y^k by positivity)
    exact (bernoulli y d k).trans (by nlinarith only [Nat.mul_le_mul_left (2*y^2) h])
  by_contra! hbad
  have hh : k ≤ 2*(k-1) := by omega
  nlinarith only [hb, Nat.mul_lt_mul_of_pos_left hbad hy, Nat.pow_lt_pow_left hbad (by decide : 2 ≠ 0),
    Nat.mul_le_mul_left (k*d^2) hh]

theorem power_bound {k m n : ℕ} (hm : n+k ≤ m)
    (h : (m+1).ascFactorial k = 4*(n+1).ascFactorial k) :
    (n+k+(m-n))^k ≤ 4*(n+k)^k := by
  rw [show n+k+(m-n) = m+k by omega]
  apply Nat.le_of_mul_le_mul_left _ (Nat.ascFactorial_pos n k)
  calc
    _ = ∏ i ∈ Finset.range k, ((n+1+i)*(m+k)) := by
      rw [prod_mul_distrib, prod_const, card_range, Nat.ascFactorial_eq_prod_range]
    _ ≤ ∏ i ∈ Finset.range k, ((m+1+i)*(n+k)) := by
      apply prod_compare
      intro i hi
      have hi' := mem_range.mp hi
      have hmn : n ≤ m := by omega
      nlinarith only [Nat.mul_le_mul_right (k-(i+1)) hmn,
        congrArg (fun z => n*z) (Nat.sub_add_cancel hi'),
        congrArg (fun z => m*z) (Nat.sub_add_cancel hi')]
    _ = _ := by
      rw [prod_mul_distrib, prod_const, card_range, ← Nat.ascFactorial_eq_prod_range, h]
      ring

theorem scale_bound {k m n : ℕ} (hk : 2 ≤ k) (hm : n+k ≤ m)
    (h : (m+1).ascFactorial k = 4*(n+1).ascFactorial k) :
    k*(m-n) ≤ 2*(n+k) :=
  ratio_growth (by omega) hk (power_bound hm h)

private theorem eq_asc {k m n : ℕ}
    (h : (4 : ℚ) = (∏ i ∈ Finset.Icc 1 k, (m+i)) / (∏ i ∈ Finset.Icc 1 k, (n+i))) :
    (m+1).ascFactorial k = 4*(n+1).ascFactorial k := by
  have he (a b : ℕ) : (∏ i ∈ Finset.Icc 1 b, (a+i)) = (a+1).ascFactorial b := by
    induction b with
    | zero => simp
    | succ b ih =>
      rw [Finset.prod_Icc_succ_top (by omega), ih]
      rw [Nat.ascFactorial_succ, Nat.mul_comm, show a+b.succ=a+1+b by omega]
  rw [he, he] at h
  have hd : ((n+1).ascFactorial k : ℚ) ≠ 0 := by
    exact_mod_cast (Nat.ascFactorial_pos n k).ne'
  exact_mod_cast ((eq_div_iff hd).mp h).symm

/-- Uniform quadratic gap obstruction, with all constants explicit. -/
theorem witness_bounds {k m n : ℕ} (hk : 2 ≤ k) (hm : n+k ≤ m)
    (h : (4 : ℚ) = (∏ i ∈ Finset.Icc 1 k, (m+i)) / (∏ i ∈ Finset.Icc 1 k, (n+i))) :
    k*(k-1) ≤ 32*(m-n+1) ∧ k*(m-n) ≤ 2*(n+k) ∧
    (n+k).choose k ∣ Nat.lcmUpto (k+k) * (m-n+k).choose (k+k) := by
  have he := eq_asc h
  have hscale := scale_bound hk hm he
  rw [Nat.ascFactorial_eq_factorial_mul_choose, Nat.ascFactorial_eq_factorial_mul_choose,
    mul_left_comm 4] at he
  have hdiv : (n+k).choose k ∣ (m+k).choose k := by
    rw [Nat.eq_of_mul_eq_mul_left (Nat.factorial_pos k) he]
    exact dvd_mul_left _ _
  have ho := offset_bound (by omega) hm hdiv
  refine ⟨?_, hscale, window (by omega) hm hdiv⟩
  let d := m-n
  have hd : k ≤ d := by dsimp [d]; omega
  apply Nat.le_of_mul_le_mul_right _ (show 0 < d by omega)
  change k*(k-1)*d ≤ 32*(d+1)*d
  have hsub : k-1+1=k := by omega
  change (k+1)*(n+1) ≤ 16*(d*(d+1)) at ho
  change k*d ≤ 2*(n+k) at hscale
  nlinarith only [ho, Nat.mul_le_mul_left (k+1) hscale,
    Nat.mul_le_mul_left k hd, congrArg (fun t => k*t*d) hsub]


private theorem sharp_scale {y d k : ℕ} (hy : 0 < y)
    (h : (y+d)^k ≤ 4*y^k) : 5*k*d ≤ 7*(y+d) := by
  have h₁ : ((y:ℝ)+d)^k ≤ 4*(y:ℝ)^k := by exact_mod_cast h
  have h₂ := Real.log_le_log (by positivity) h₁
  rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow, Real.log_pow] at h₂
  have h₃ : Real.log 4 < 7/5 := by
    rw [show (4:ℝ) = 2*2 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
    linarith [Real.log_two_lt_d9]
  have h₄ := Real.log_le_sub_one_of_pos
    (show (0:ℝ) < y / ((y:ℝ)+d) by positivity)
  rw [Real.log_div (by positivity) (by positivity)] at h₄
  have h₅ : (k:ℝ) * (d/((y:ℝ)+d)) ≤ 7/5 := by
    have he : (d:ℝ)/((y:ℝ)+d) = 1 - y/((y:ℝ)+d) := by field_simp; ring
    rw [he]
    nlinarith only [h₂,h₃,mul_le_mul_of_nonneg_left h₄ (Nat.cast_nonneg k)]
  rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by norm_num)] at h₅
  have hw : (5:ℝ)*k*d ≤ 7*((y:ℝ)+d) := by linarith
  exact_mod_cast hw

private theorem factorial_pair (k : ℕ) :
    (7*k)^k ≤ 5^k * (k+1).ascFactorial k := by
  apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
  rw [mul_pow (5^k), ← pow_mul (7*k), ← pow_mul 5, Nat.mul_comm k 2,
    pow_mul (7*k), pow_mul 5]
  have h : (2*k^2)^k ≤ ((k+1).ascFactorial k)^2 := by
    rw [pow_two ((k+1).ascFactorial k), Nat.ascFactorial_eq_prod_range]
    let f := fun i : ℕ => k+1+i
    have he := Finset.prod_range_reflect f k
    calc
      _ = ∏ _i ∈ Finset.range k, (2*k^2) := by simp
      _ ≤ ∏ i ∈ Finset.range k, (f i * f (k-1-i)) := by
        apply prod_compare
        intro i hi
        have hi' := mem_range.mp hi
        let j := k-1-i
        have he : i+j+1=k := by dsimp [j]; omega
        change 2*k^2 ≤ (k+1+i)*(k+1+j)
        nlinarith only [congrArg (fun x => k*x) he, Nat.zero_le (i*j), Nat.zero_le k,
          Nat.zero_le i, Nat.zero_le j]
      _ = _ := by rw [prod_mul_distrib, he]
  calc
    _ ≤ (5^2*(2*k^2))^k := Nat.pow_le_pow_left (by nlinarith [sq_nonneg (k:ℤ)]) k
    _ ≤ _ := by rw [mul_pow]; exact Nat.mul_le_mul_left _ h

theorem sharp_offset_bound {k m n : ℕ} (hk : 0 < k) (hm : n+k ≤ m)
    (h : (n+k).choose k ∣ (m+k).choose k) :
    7*k*(n+1) ≤ 80*((m-n)*(m-n+1)) := by
  let d := m-n
  have hd : k ≤ d := by dsimp [d]; omega
  have hc : (n+k).choose k ≤ Nat.lcmUpto (k+k) * (d+k).choose (k+k) :=
    Nat.le_of_dvd (Nat.mul_pos (Nat.lcmUpto_pos _) (Nat.choose_pos (by omega))) (window hk hm h)
  apply (Nat.pow_le_pow_iff_left hk.ne').mp
  calc
    _ = (7*k)^k * (n+1)^k := by rw [mul_pow]
    _ ≤ (5^k*(k+1).ascFactorial k) * (k.factorial * (n+k).choose k) :=
      Nat.mul_le_mul (factorial_pair k) (lower_block n k)
    _ = 5^k * (k+k).factorial * (n+k).choose k := by rw [← Nat.factorial_mul_ascFactorial]; ring
    _ ≤ 5^k * (k+k).factorial * (Nat.lcmUpto (k+k) * (d+k).choose (k+k)) :=
      Nat.mul_le_mul_left _ hc
    _ = 5^k * Nat.lcmUpto (k+k) * ((k+k).factorial * (d+k).choose (k+k)) := by ring
    _ ≤ 5^k * 4^(k+k) * (d*(d+1))^k :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (lcm_bound _)) (paired hd)
    _ = (80*(d*(d+1)))^k := by
      rw [← two_mul, pow_mul, ← mul_pow, ← mul_pow]
      norm_num


/-- The gap grows at least quadratically and the lower offset at least cubically,
uniformly for every length. All the quantities are natural numbers. -/
theorem gap_and_offset {k m n : ℕ} (hk : 2 ≤ k) (hm : n+k ≤ m)
    (h : (4 : ℚ) = (∏ i ∈ Finset.Icc 1 k, (m+i)) / (∏ i ∈ Finset.Icc 1 k, (n+i))) :
    5*k^2 ≤ 80*(m-n+1)+14*k ∧ 5*k^3 ≤ 160*n+240*k+14*k^2 := by
  let d := m-n
  have hd : k ≤ d := by dsimp [d]; omega
  have he := eq_asc h
  have hs : 5*k*d ≤ 7*(n+k+d) :=
    sharp_scale (by omega) (power_bound hm he)
  have hc : k*d ≤ 2*(n+k) := scale_bound hk hm he
  rw [Nat.ascFactorial_eq_factorial_mul_choose, Nat.ascFactorial_eq_factorial_mul_choose,
    mul_left_comm 4] at he
  have hdiv : (n+k).choose k ∣ (m+k).choose k := by
    rw [Nat.eq_of_mul_eq_mul_left (Nat.factorial_pos k) he]
    exact dvd_mul_left _ _
  have ho : 7*k*(n+1) ≤ 80*(d*(d+1)) := sharp_offset_bound (by omega) hm hdiv
  have hgap : 5*k^2 ≤ 80*(d+1)+14*k := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < d by omega)
    nlinarith only [ho, Nat.mul_le_mul_left k hs, Nat.mul_le_mul_left k hd, Nat.zero_le k]
  exact ⟨hgap, by nlinarith only [Nat.mul_le_mul_right k hgap, hc]⟩


/-- A direct use site for the ratio-four target. The lower-offset bound is
stronger at large k than the one in gap_and_offset. -/
theorem witness_obstructions {k m n : ℕ} (hk : 2 ≤ k) (hm : n+k ≤ m)
    (h : (4 : ℚ) = (∏ i ∈ Finset.Icc 1 k, (m+i)) / (∏ i ∈ Finset.Icc 1 k, (n+i))) :
    5*k^2 ≤ 80*(m-n+1)+14*k ∧
    25*k^3 + 560 ≤ 560*n + 862*k + 105*k^2 ∧
    (n+k).choose k ∣ (Ioo (m-n-k) (m-n+k)).lcm id := by
  have he := eq_asc h
  have hs : 5*k*(m-n) ≤ 7*(n+k+(m-n)) :=
    sharp_scale (by omega) (power_bound hm he)
  rw [Nat.ascFactorial_eq_factorial_mul_choose, Nat.ascFactorial_eq_factorial_mul_choose,
    mul_left_comm 4] at he
  have hdiv : (n+k).choose k ∣ (m+k).choose k := by
    rw [Nat.eq_of_mul_eq_mul_left (Nat.factorial_pos k) he]
    exact dvd_mul_left _ _
  have hg := (gap_and_offset hk hm h).1
  refine ⟨hg, ?_, stencil (by omega) hm hdiv⟩
  have hq : 7 + (5*k-7) = 5*k := by omega
  have hu := Nat.mul_le_mul_left (5*k-7) hg
  nlinarith only [hu, hs, congrArg (fun z => z*(5*k^2)) hq,
    congrArg (fun z => z*(80*(m-n+1)+14*k)) hq]

/-- Every disjoint ratio-four witness has lower offset at least 1132 and
length at most the cube root of 27 times that offset, with no bound assumed. -/
theorem all_lengths {k m n : ℕ} (hk : 2 ≤ k) (hm : n+k ≤ m)
    (h : (4 : ℚ) = (∏ i ∈ Finset.Icc 1 k, (m+i)) / (∏ i ∈ Finset.Icc 1 k, (n+i)))
    :
    1132 ≤ n ∧ k^3 ≤ 27*n := by
  have hr := Contribution.Erdos686FourLattice.remaining_witness hk hm h
  by_cases hsmall : k ≤ 30
  · have hn := (hr.resolve_left (by omega)).2
    have hu := Nat.pow_le_pow_left hsmall 3
    norm_num at hn hu
    omega
  have hk31 : 31 ≤ k := by omega
  obtain ⟨hg,hc,_⟩ := witness_obstructions hk hm h
  have he := eq_asc h
  have hs : 5*k*(m-n) ≤ 7*(n+k+(m-n)) :=
    sharp_scale (by omega) (power_bound hm he)
  rw [Nat.ascFactorial_eq_factorial_mul_choose, Nat.ascFactorial_eq_factorial_mul_choose,
    mul_left_comm 4] at he
  have hdiv : (n+k).choose k ∣ (m+k).choose k := by
    rw [Nat.eq_of_mul_eq_mul_left (Nat.factorial_pos k) he]
    exact dvd_mul_left _ _
  have ho := sharp_offset_bound (by omega) hm hdiv
  have hd : 54 ≤ m-n := by
    nlinarith only [hg, Nat.mul_le_mul_right k hk31, hk31]
  have hd55 : 55 ≤ m-n := by
    by_contra! hlow
    have h54 : m-n=54 := by omega
    rw [h54] at hs ho
    nlinarith only [hs,ho,hk31,Nat.mul_le_mul_right n hk31]
  have hn : 1132 ≤ n := by
    obtain ⟨d,hde⟩ := Nat.exists_eq_add_of_le hd55
    obtain ⟨j,hje⟩ := Nat.exists_eq_add_of_le hk31
    rw [hde,hje] at hs
    have haux : 7923 ≤ 7*n := by
      nlinarith only [hs, Nat.zero_le d, Nat.zero_le j, Nat.zero_le (d*j)]
    omega
  refine ⟨hn, ?_⟩
  by_cases heq : k=31
  · rw [heq]; norm_num; omega
  obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le (show 32 ≤ k by omega)
  rw [hj] at hc ⊢
  nlinarith only [hc, Nat.zero_le j, Nat.zero_le (j^2), Nat.zero_le (j^3)]

end Contribution.Erdos686FourGap
