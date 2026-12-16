import Mathlib

/-!
Prime-power products in the ratio-four problem. The initial centered
comparison, small-length certificates and carry calculation come from
the length-30 work. Only lengths 2 through 7 are needed here.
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

private theorem separate (m n : ℕ) : approx m ≠ 2*approx n := by
  have approx_residue (n : ℕ) : approx n % 2 = 1 := by
    have hr : ∀ i : Fin 2, approx i % 2 = 1 := by decide +kernel
    have hc : approx (n%2) ≡ approx n [MOD 2] := by
      unfold approx
      gcongr <;> exact Nat.mod_modEq _ _
    exact Eq.trans (Eq.symm hc) (hr ⟨n%2, Nat.mod_lt _ (by decide)⟩)
  have hm := approx_residue m
  have hn := approx_residue n
  omega

/-- Ratio four is impossible for length 4 for all disjoint blocks. -/
theorem no_ratio_four (m n : ℕ) (hm : n+4 ≤ m) :
    (4 : ℚ) ≠ (∏ i ∈ Finset.Icc 1 4, (m+i)) / (∏ i ∈ Finset.Icc 1 4, (n+i)) := by
  -- 10 denominator intervals and 186 lattice points cover n ≤ 2000.
  have finite_cert : certificate 4 2000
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
  exact no_ratio finite_cert identity small_error separate m n hm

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

private theorem separate (m n : ℕ) : approx m ≠ 2*approx n := by
  have approx_residue (n : ℕ) : approx n % 2 = 1 := by
    have hr : ∀ i : Fin 2, approx i % 2 = 1 := by decide +kernel
    have hc : approx (n%2) ≡ approx n [MOD 2] := by
      unfold approx
      gcongr <;> exact Nat.mod_modEq _ _
    exact Eq.trans (Eq.symm hc) (hr ⟨n%2, Nat.mod_lt _ (by decide)⟩)
  have hm := approx_residue m
  have hn := approx_residue n
  omega

/-- Ratio four is impossible for length 6 for all disjoint blocks. -/
theorem no_ratio_four (m n : ℕ) (hm : n+6 ≤ m) :
    (4 : ℚ) ≠ (∏ i ∈ Finset.Icc 1 6, (m+i)) / (∏ i ∈ Finset.Icc 1 6, (n+i)) := by
  -- 9 denominator intervals and 215 lattice points cover n ≤ 2000.
  have finite_cert : certificate 6 2000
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
  exact no_ratio finite_cert identity small_error separate m n hm

end Length6

namespace Length3

/-- Ratio four is impossible for disjoint blocks of length 3 when n ≤ 10^30. -/
theorem no_ratio_four (m n : ℕ) (hm : n+3 ≤ m) (hn : n ≤ 10^30) :
    (4 : ℚ) ≠ (∏ i ∈ Finset.Icc 1 3, (m+i)) / (∏ i ∈ Finset.Icc 1 3, (n+i)) := by
  -- 60 denominator intervals and 2066 lattice points cover n ≤ 10^30.
  have finite_cert : certificate 3 1000000000000000000000000000000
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
  exact finite_ratio finite_cert m n hm (by norm_num at hn; exact hn)

end Length3

namespace Length5

/-- Ratio four is impossible for disjoint blocks of length 5 when n ≤ 10^30. -/
theorem no_ratio_four (m n : ℕ) (hm : n+5 ≤ m) (hn : n ≤ 10^30) :
    (4 : ℚ) ≠ (∏ i ∈ Finset.Icc 1 5, (m+i)) / (∏ i ∈ Finset.Icc 1 5, (n+i)) := by
  -- 64 denominator intervals and 1943 lattice points cover n ≤ 10^30.
  have finite_cert : certificate 5 1000000000000000000000000000000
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
  exact finite_ratio finite_cert m n hm (by norm_num at hn; exact hn)

end Length5

namespace Length7

/-- Ratio four is impossible for disjoint blocks of length 7 when n ≤ 10^30. -/
theorem no_ratio_four (m n : ℕ) (hm : n+7 ≤ m) (hn : n ≤ 10^30) :
    (4 : ℚ) ≠ (∏ i ∈ Finset.Icc 1 7, (m+i)) / (∏ i ∈ Finset.Icc 1 7, (n+i)) := by
  -- 57 denominator intervals and 2483 lattice points cover n ≤ 10^30.
  have finite_cert : certificate 7 1000000000000000000000000000000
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
  exact finite_ratio finite_cert m n hm (by norm_num at hn; exact hn)

end Length7

end Contribution.Erdos686FourLattice

namespace Contribution.Erdos686FourGap

open Finset

private theorem prod_compare {s : Finset ℕ} {f g : ℕ → ℕ}
    (h : ∀ i ∈ s, f i ≤ g i) : (∏ i ∈ s, f i) ≤ ∏ i ∈ s, g i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact Nat.mul_le_mul (h a (by simp)) (ih fun i hi => h i (by simp [hi]))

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

end Contribution.Erdos686FourGap

namespace Contribution.Erdos686FourInverse

open Contribution.Erdos686FourLattice
open Contribution.Erdos686FourGap

abbrev ratio (k m n : ℕ) : Prop :=
  (4 : ℚ) = (∏ i ∈ Finset.Icc 1 k, (m+i)) / (∏ i ∈ Finset.Icc 1 k, (n+i))

theorem ratio_iff (k m n : ℕ) : ratio k m n ↔ block k m = 4*block k n := by
  unfold ratio
  rw [block_eq, block_eq]
  have hd : (block k n : ℚ) ≠ 0 := by
    exact_mod_cast (show block k n ≠ 0 from (Nat.ascFactorial_pos n k).ne')
  rw [eq_div_iff hd, eq_comm]
  norm_cast

theorem center_bounds {k m n : ℕ} (hk : 2 ≤ k) (hm : n+k ≤ m) (hs : k^2 ≤ n) :
    (2*m+k+1)^k * block k n ≤ (2*n+k+1)^k * block k m ∧
    (2*n+k)^k * block k m ≤ (2*m+k)^k * block k n := by
  have ht : (k+1)^2 ≤ 2*n+k+1 := by
    nlinarith only [hs,Nat.mul_le_mul_right k hk,Nat.zero_le k]
  constructor
  · apply compare_blocks
    intro t _
    simp only [center, ← Nat.add_assoc]
    have hxy : 2*n+k+1 ≤ 2*m+k+1 := by omega
    nlinarith only [Nat.mul_le_mul_right t (Nat.pow_le_pow_left hxy 2)]
  · apply compare_blocks
    intro t hu
    simp only [center, ← Nat.add_assoc]
    obtain ⟨e,heq⟩ := Nat.exists_eq_add_of_le (show 2*n+k ≤ 2*m+k by omega)
    rw [heq]
    nlinarith only [Nat.mul_le_mul_right (e*(2*(2*n+k)+e)) (hu.trans ht),
      Nat.zero_le (e^2*(2*n+k))]

/-- At each candidate the power comparison switches between two consecutive
natural numbers. Both inequalities use only powers of integers. -/
theorem unit_strip {k m n : ℕ} (hk : 2 ≤ k) (hm : n+k ≤ m)
    (h : ratio k m n) (hsn : k^2 ≤ n) :
    (2*m+k+1)^k ≤ 4*(2*n+k+1)^k ∧ 4*(2*n+k)^k ≤ (2*m+k)^k := by
  obtain ⟨hl,hu⟩ := center_bounds hk hm hsn
  have he := (ratio_iff k m n).mp h
  have hb : 0 < block k n := Nat.ascFactorial_pos n k
  rw [he] at hl hu
  exact ⟨Nat.le_of_mul_le_mul_right (by nlinarith only [hl]) hb,
    Nat.le_of_mul_le_mul_right (by nlinarith only [hu]) hb⟩

/-- A sharp upper bound in terms of the gap alone. -/
theorem upper_from_power {y k d : ℕ} (hy : 0 < y)
    (h : 4*y^k ≤ (y+2*d)^k) : 693*y < 1000*k*d := by
  have hp : 4*(y:ℝ)^k ≤ ((y:ℝ)+2*d)^k := by exact_mod_cast h
  have hl := Real.log_le_log (by positivity) hp
  rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow, Real.log_pow] at hl
  have h4 : 693/500 < Real.log 4 := by
    rw [show (4:ℝ)=2*2 by norm_num,Real.log_mul (by norm_num) (by norm_num)]
    linarith [Real.log_two_gt_d9]
  have hx := Real.log_le_sub_one_of_pos
    (show (0:ℝ) < ((y:ℝ)+2*d)/y by positivity)
  rw [Real.log_div (by positivity) (by positivity)] at hx
  have hy' : (0:ℝ) < y := by exact_mod_cast hy
  have ht : (693:ℝ)/500 < k * (2*(d:ℝ)/y) := by
    have hu : 2*(d:ℝ)/y = ((y:ℝ)+2*d)/y-1 := by field_simp; ring
    rw [hu]
    nlinarith only [hl,h4,mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg k)]
  rw [← mul_div_assoc, div_lt_div_iff₀ (by norm_num) hy'] at ht
  have ht' : (693:ℝ)*y < 1000*k*d := by linarith
  exact_mod_cast ht'

end Contribution.Erdos686FourInverse


namespace Contribution.Erdos686FourDeterminant

open Finset
open Contribution.Erdos686FourGap
open Contribution.Erdos686FourInverse

/-- The factor k supplies exactly the levels excluded from Kummer's carry
count at the bottom of the p-adic expansion. -/
def weight (k n : ℕ) := k * (n+k).choose k

theorem weight_hit {n k p r : ℕ} (hk : 0 < k) (hp : p.Prime)
    (h : p^r ∣ weight k n) : ∃ i : ℕ, 1 ≤ i ∧ i ≤ k ∧ p^r ∣ n+i := by
  let e := k.factorization p
  have he : p^e ∣ k := (hp.pow_dvd_iff_le_factorization hk.ne').mpr le_rfl
  by_cases hr : r ≤ e
  · have hd : p^r ∣ k := dvd_trans (Nat.pow_dvd_pow p hr) he
    have hu := Nat.le_of_dvd hk hd
    have hm := Nat.mod_lt n (show 0 < p^r from pow_pos hp.pos _)
    refine ⟨p^r - n%p^r,by omega,(Nat.sub_le _ _).trans hu,?_⟩
    rw [Nat.dvd_iff_mod_eq_zero, ← Nat.mod_add_mod]
    rw [Nat.add_sub_of_le hm.le,Nat.mod_self]
  unfold weight at h
  have hb := Nat.choose_ne_zero (show k ≤ n+k by omega)
  have hc := (hp.pow_dvd_iff_le_factorization (mul_ne_zero hk.ne' hb)).mp h
  rw [Nat.factorization_mul hk.ne' hb, Finsupp.add_apply,
      Nat.factorization_choose' hp (Nat.lt_add_one _)] at hc
  have hx : ∃ t : ℕ, r ≤ t ∧ p^t ≤ k % p^t + n % p^t := by
    by_contra! hno
    have hs : {i ∈ Ico 1 (Nat.log p (n+k)+1) | p^i ≤ k % p^i + n % p^i} ⊆ Ico (e+1) r := by
      intro i hi
      have hh := (mem_filter.mp hi).2
      have hlo : e < i := by
        by_contra! he'
        rw [Nat.mod_eq_zero_of_dvd (dvd_trans (Nat.pow_dvd_pow p he') he),zero_add] at hh
        exact (Nat.mod_lt n (pow_pos hp.pos i)).not_ge hh
      exact mem_Ico.mpr ⟨hlo, Nat.lt_of_not_ge (fun hh' => (hno i hh').not_ge hh)⟩
    have hh := card_le_card hs
    rw [Nat.card_Ico] at hh
    dsimp [e] at *
    omega
  obtain ⟨t,ht,hcarry⟩ := hx
  have hm := Nat.mod_lt n (show 0 < p^t from pow_pos hp.pos _)
  have hlo := Nat.mod_le k (p^t)
  refine ⟨p^t - n%p^t,by omega,by omega, dvd_trans (Nat.pow_dvd_pow p ht) ?_⟩
  rw [Nat.dvd_iff_mod_eq_zero, ← Nat.mod_add_mod]
  rw [Nat.add_sub_of_le hm.le, Nat.mod_self]

def Match (k d n q i j : ℕ) : Prop :=
  1 ≤ i ∧ i ≤ k ∧ 1 ≤ j ∧ j ≤ k ∧ q ∣ n+i ∧ q ∣ n+d+j

theorem weighted_match {k d n p r : ℕ} (hk : 0 < k)
    (h : weight k n ∣ weight k (n+d)) (hp : p.Prime)
    (hd : p^r ∣ weight k n) : ∃ i j, Match k d n (p^r) i j := by
  obtain ⟨i,hi,hi',hdi⟩ := weight_hit hk hp hd
  obtain ⟨j,hj,hj',hdj⟩ := weight_hit hk hp (dvd_trans hd h)
  exact ⟨i,j,hi,hi',hj,hj',hdi,hdj⟩

theorem weight_dvd {k d n : ℕ} (h : ratio k (n+d) n) :
    weight k n ∣ weight k (n+d) := by
  have he := (ratio_iff _ _ _).mp h
  unfold Contribution.Erdos686FourLattice.block at he
  rw [Nat.ascFactorial_eq_factorial_mul_choose, Nat.ascFactorial_eq_factorial_mul_choose,
    mul_left_comm 4] at he
  exact Nat.mul_dvd_mul_left _ (dvd_of_mul_left_eq _ (Nat.eq_of_mul_eq_mul_left
    (Nat.factorial_pos k) he).symm)

theorem determinant_bound {k n d : ℕ} (hk : 2 ≤ k) (hd : k ≤ d)
    (h : ratio k (n+d) n) (hreg : k^2 ≤ n ∧ k^2 ≤ d) :
    2*(k-1)*(2*n+d+2*k) < 3*k^2*d := by
  have hu := (unit_strip hk (show n+k ≤ n+d by omega) h hreg.1).2
  rw [show 2*(n+d)+k=2*n+k+2*d by ring] at hu
  have ht := upper_from_power (by omega) hu
  have hx : 9*(2*n+d+2*k) < (13*k+18)*d := by nlinarith only [ht,hd,Nat.zero_le (k*d)]
  have he : k-1+1=k := by omega
  have hs : 2*(k-1)*(13*k+18) ≤ 27*k^2 := by
    nlinarith only [congrArg (fun x => x*(13*k+18)) he, Nat.zero_le k,
      show 10*k ≤ k^2+25 by nlinarith [sq_nonneg ((k:ℤ)-5)]]
  nlinarith only [Nat.mul_lt_mul_of_pos_left hx (show 0 < k-1 by omega),
    Nat.mul_le_mul_right d hs]

private theorem det_zero {x y w : ℕ} (hx : w ∣ x) (hy : w ∣ y)
    (h₁ : x < y+w) (h₂ : y < x+w) : x=y := by
  rcases lt_trichotomy x y with h|h|h
  · have := Nat.le_of_dvd (show 0 < y-x by omega) (Nat.dvd_sub hy hx)
    omega
  · exact h
  · have := Nat.le_of_dvd (show 0 < x-y by omega) (Nat.dvd_sub hx hy)
    omega

/-- The product of two matching moduli divides a small determinant.
Above the cutoff the two pairs must be proportional. -/
theorem aligned {k n d q r i j u v : ℕ} (hk : 2 ≤ k) (hd : k ≤ d)
    (h : ratio k (n+d) n) (hreg : k^2 ≤ n ∧ k^2 ≤ d) (hx : Match k d n q i j) (hy : Match k d n r u v)
    (hb : 3*k^2*d < 2*(q*r)) :
    (n+i)*(n+d+v) = (n+u)*(n+d+j) := by
  obtain ⟨hi,hik,hj,hjk,h₁,h₂⟩ := hx
  obtain ⟨hu,huk,hv,hvk,h₃,h₄⟩ := hy
  have ht := determinant_bound hk hd h hreg
  have hh : (n+k)*(n+d+k) < (n+1)*(n+d+1)+q*r := by
    have he : k-1+1=k := by omega
    nlinarith only [ht,hb,congrArg (fun x => x*(2*n+d+2*k)) he,
      Nat.mul_le_mul_left (k-1) (show 1 ≤ k by omega),he]
  apply det_zero (Nat.mul_dvd_mul h₁ h₄)
  · rw [mul_comm (n+u)]
    exact Nat.mul_dvd_mul h₂ h₃
  · exact (Nat.mul_le_mul (by omega : n+i ≤ n+k) (by omega : n+d+v ≤ n+d+k)).trans_lt
      (hh.trans_le (Nat.add_le_add_right
        (Nat.mul_le_mul (by omega : n+1 ≤ n+u) (by omega : n+d+1 ≤ n+d+j)) _))
  · exact (Nat.mul_le_mul (by omega : n+u ≤ n+k) (by omega : n+d+j ≤ n+d+k)).trans_lt
      (hh.trans_le (Nat.add_le_add_right
        (Nat.mul_le_mul (by omega : n+1 ≤ n+i) (by omega : n+d+1 ≤ n+d+v)) _))

theorem Match.divisor_le {k n d q i j : ℕ} (hx : Match k d n q i j) (hd : k ≤ d) :
    q ≤ d+k-1 := by
  obtain ⟨_,_,_,_,hi,hj⟩ := hx
  have ht := Nat.le_of_dvd (show 0 < (n+d+j)-(n+i) by omega) (Nat.dvd_sub hj hi)
  omega

private theorem spacing {k n d : ℕ} (hk : 2 ≤ k) (hd : k ≤ d)
    (h : ratio k (n+d) n) (hreg : k^2 ≤ n ∧ k^2 ≤ d) :
    (k-1)*(d+k-1) < 2*(n+1) := by

  have hs := scale_bound hk (show n+k ≤ n+d by omega) ((ratio_iff _ _ _).mp h)
  rw [Nat.add_sub_cancel_left] at hs
  have he : k-1+1=k := by omega
  have he' : d+k-1+1=d+k := by omega
  nlinarith only [hs,hreg.2,congrArg (fun x => x*(d+k-1)) he,
    congrArg (fun x => x*(k-1)) he',he,he',congrArg (fun x => x*(d+k)) he]

theorem distinct_rows {k n d q r i j u v : ℕ} (hk : 2 ≤ k) (hd : k ≤ d)
    (h : ratio k (n+d) n) (hreg : k^2 ≤ n ∧ k^2 ≤ d) (hx : Match k d n q i j) (hy : Match k d n r u v)
    (hb : 3*k^2*d < 2*(q*r)) (hcop : Nat.Coprime q r) : i ≠ u := by
  have he := aligned hk hd h hreg hx hy hb
  obtain ⟨_,_,_,_,hi,hj⟩ := hx
  obtain ⟨_,_,_,_,hu,hv⟩ := hy
  rintro rfl
  have := Nat.eq_of_mul_eq_mul_left (show 0 < n+i by omega) he
  have hjv : j=v := by omega
  subst v
  have ht := Nat.le_of_dvd (show 0 < (n+d+j)-(n+i) by omega)
    (hcop.mul_dvd_of_dvd_of_dvd (Nat.dvd_sub hj hi) (Nat.dvd_sub hv hu))
  nlinarith only [hb,Nat.mul_le_mul_right d (Nat.pow_le_pow_left hk 2),hd,ht,
    show n+d+j-(n+i) ≤ d+k by omega]

/-- A sufficiently large pair on different rows forces an exact integer step. The lower
indices are in opposite halves of the block. -/
theorem slope_strict {k n d q r i j u v : ℕ} (hk : 2 ≤ k) (hd : k ≤ d)
    (h : ratio k (n+d) n) (hreg : k^2 ≤ n ∧ k^2 ≤ d) (hx : Match k d n q i j) (hy : Match k d n r u v)
    (hb : 3*k^2*d < 2*(q*r)) (hiu : i < u) :
    k-1 < 2*(u-i) ∧ v-j = u-i+1 ∧ (u-i+1)*(n+i) = (u-i)*(n+d+j) := by
  have he := aligned hk hd h hreg hx hy hb
  have hs := spacing hk hd h hreg
  obtain ⟨_,_,_,_,_,_⟩ := hx
  obtain ⟨_,_,_,_,_,_⟩ := hy
  let a := u-i
  let t := n+d+j-(n+i)
  have ha : i+a=u := by dsimp [a]; omega
  have ht : n+i+t=n+d+j := by dsimp [t]; omega
  have hta : (n+i)*(v-j) = a*(n+d+j) := by
    have hl : j ≤ v := by
      by_contra! hbad
      nlinarith only [he,
        Nat.mul_lt_mul_of_pos_left (show n+d+v < n+d+j by omega) (show 0 < n+i by omega),
        Nat.mul_le_mul_right (n+d+j) (show n+i ≤ n+u by omega)]
    nlinarith only [he,congrArg (fun z => z*(n+d+j)) ha,
      congrArg (fun z => z*(n+i)) (show v-j+j=v by omega)]
  have heq : v-j > a := by
    apply Nat.lt_of_mul_lt_mul_left (a := n+i)
    rw [hta]
    nlinarith only [Nat.mul_lt_mul_of_pos_left (show n+i < n+d+j by omega)
      (show 0 < a by dsimp [a]; omega)]
  have hxt : a*t < 2*(n+i) := by
    exact (Nat.mul_le_mul (by omega : a ≤ k-1)
      (by dsimp [t]; omega : t ≤ d+k-1)).trans_lt (by omega)
  have hb' : v-j=a+1 := by
    by_contra! hz
    have hv : a+2 ≤ v-j := by omega
    nlinarith only [hxt,hta,Nat.mul_le_mul_left (n+i) hv,congrArg (fun z => z*a) ht]
  rw [hb'] at hta
  have ha' : k-1 < 2*a := by
    by_contra! hu
    have hl := Nat.mul_le_mul hu (show t ≤ d+k-1 by dsimp [t]; omega)
    nlinarith only [hl,hs,hta,congrArg (fun z => z*a) ht,show 1 ≤ i by omega]
  exact ⟨ha',hb',by rw [mul_comm (u-i+1)];exact hta⟩

/-- A pair of adjacent differences selected by one matching divisor. -/
def adjacent (k i z : ℕ) := z * (if 2*i ≤ k then z+1 else max 1 (z-1))

theorem neighbor_dvd {k n d q r i j u v : ℕ} (hk : 2 ≤ k) (hd : k ≤ d)
    (h : ratio k (n+d) n) (hreg : k^2 ≤ n ∧ k^2 ≤ d) (hx : Match k d n q i j) (hy : Match k d n r u v)
    (hb : 3*k^2*d < 2*(q*r)) :
    r ∣ adjacent k i (d+j-i) := by
  have hi := hx.1
  have hi' := hx.2.1
  have hj := hx.2.2.1
  have hj' := hx.2.2.2.1
  have hu := hy.1
  have hu' := hy.2.1
  have hv := hy.2.2.1
  have hv' := hy.2.2.2.1
  have hr : r ∣ d+v-u := by
    rw [show d+v-u=(n+d+v)-(n+u) by omega]
    exact Nat.dvd_sub hy.2.2.2.2.2 hy.2.2.2.2.1
  unfold adjacent
  rcases lt_trichotomy i u with hlo|heq|hhi
  · obtain ⟨h₁,h₂,_⟩ := slope_strict hk hd h hreg hx hy hb hlo
    split
    · rw [← show d+v-u=d+j-i+1 by omega]
      exact dvd_mul_of_dvd_right hr _
    · omega
  · subst u
    have hu := Nat.eq_of_mul_eq_mul_left (show 0 < n+i by omega) (aligned hk hd h hreg hx hy hb)
    rw [show v=j by omega] at hr
    exact dvd_mul_of_dvd_left hr _
  · rw [mul_comm q r] at hb
    obtain ⟨h₁,h₂,_⟩ := slope_strict hk hd h hreg hy hx hb hhi
    split
    · omega
    · rw [show max 1 (d+j-i-1)=d+v-u by omega]
      exact dvd_mul_of_dvd_right hr _

theorem adjacent_bounds {k d n q i j : ℕ} (hd : k ≤ d) (hx : Match k d n q i j) :
    0 < adjacent k i (d+j-i) ∧ adjacent k i (d+j-i) ≤ (d+k)^2 := by
  obtain ⟨_,_,_,_,_,_⟩ := hx
  unfold adjacent
  have hp : 0 < d+j-i := by omega
  rw [pow_two]
  exact ⟨Nat.mul_pos hp (by split <;> omega),Nat.mul_le_mul (by omega) (by split <;> omega)⟩

theorem weight_lower {k n d : ℕ} (hk : 2 ≤ k) (hd : k ≤ d)
    (h : ratio k (n+d) n) (hg : 6 ≤ d) : k*d^k ≤ 3^k * weight k n := by
  have hscale := scale_bound hk (show n+k ≤ n+d by omega) ((ratio_iff _ _ _).mp h)
  rw [Nat.add_sub_cancel_left] at hscale
  have hs : k*d ≤ 3*(n+1) := by nlinarith only [hscale,Nat.mul_le_mul_left k hg]
  have hlo : (n+1)^k ≤ k^k * (n+k).choose k := by
    apply le_trans _ (Nat.mul_le_mul_right _ (Nat.factorial_le_pow k))
    rw [← Nat.ascFactorial_eq_factorial_mul_choose, Nat.ascFactorial_eq_prod_range]
    calc
      _ = ∏ _i ∈ Finset.range k, (n+1) := by simp
      _ ≤ _ := by gcongr 1; omega
  apply Nat.le_of_mul_le_mul_left _ (pow_pos (show 0 < k by omega) k)
  calc
    _ = k*(k*d)^k := by rw [mul_pow]; ring
    _ ≤ k*(3*(n+1))^k := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hs _)
    _ = k*3^k*(n+1)^k := by rw [mul_pow,mul_assoc]
    _ ≤ k*3^k*(k^k * (n+k).choose k) := Nat.mul_le_mul_left _ hlo
    _ = _ := by unfold weight; ring

end Contribution.Erdos686FourDeterminant

namespace Contribution.CrossRatio686
open Finset

/-- Scaled lower and upper powers separated from the root by 1/S. -/
def bracket (S T k a b c d : ℕ) : Prop :=
  0 < b ∧ a ≤ 2*b ∧ 0 < d ∧ c ≤ 2*d ∧ d ≤ S*c ∧ b*c = a*d+1 ∧ T < b+d ∧
  (S*a+b)^k < 4*(S*b)^k ∧ 4*(S*d)^k < (S*c-d)^k

instance decideBracket (S T k a b c d : ℕ) : Decidable (bracket S T k a b c d) := by
  unfold bracket
  infer_instance

private theorem cmp_prod {s : Finset ℕ} {f g : ℕ → ℕ}
    (h : ∀ i ∈ s, f i ≤ g i) : (∏ i ∈ s, f i) ≤ ∏ i ∈ s, g i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [prod_insert ha, prod_insert ha]
    exact Nat.mul_le_mul (h a (by simp)) (ih fun i hi => h i (by simp [hi]))

private theorem scale_prod (m n k A B : ℕ)
    (h : ∀ t ∈ Icc 1 k, A*(m+t) ≤ B*(n+t)) :
    A^k * (∏ i ∈ Icc 1 k, (m+i)) ≤ B^k * (∏ i ∈ Icc 1 k, (n+i)) := by
  have he := cmp_prod (s := Icc 1 k) (f := fun t => A*(m+t)) (g := fun t => B*(n+t)) h
  simpa only [prod_mul_distrib, prod_const, Nat.card_Icc, Nat.add_sub_cancel] using he

/-- A single displacement of at most k in each coordinate preserves a strict
inequality after allowing a 1/S margin. -/
private theorem move {X Y u v A B S k : ℕ}
    (hu : u ≤ X+k) (hv : Y ≤ v+k) (ha : A ≤ 2*B) (hb : 0 < B)
    (hn : 3*S*k < v) (hle : B*X ≤ A*Y) :
    S*B*u < (S*A+B)*v := by
  have he : B*u ≤ A*v + (A+B)*k := by
    nlinarith only [hle, Nat.mul_le_mul_left B hu, Nat.mul_le_mul_left A hv]
  nlinarith only [Nat.mul_le_mul_left S he, Nat.mul_le_mul_left (S*k) ha,
    Nat.mul_lt_mul_of_pos_left hn hb]

theorem between {k n m i j S T a b c d : ℕ}
    (hb : bracket S T k a b c d) (hn : 3*S*k < n) (hi : i ≤ k) (hj : j ≤ k)
    (hw : (∏ t ∈ Icc 1 k, (m+t)) = 4 * (∏ t ∈ Icc 1 k, (n+t))) :
    a*(n+i) < b*(m+j) ∧ d*(m+j) < c*(n+i) := by
  obtain ⟨hb0, ha, hd, hc, hdc, _, _, hl, hr⟩ := hb
  have hp : 0 < ∏ t ∈ Icc 1 k, (n+t) :=
    prod_pos fun i h => Nat.add_pos_right _ (mem_Icc.mp h).1
  constructor
  · by_contra! h
    have hu := scale_prod m n k (S*b) (S*a+b) fun t ht =>
      (move (by have := (mem_Icc.mp ht).2; omega : m+t ≤ m+j+k)
        (by omega : n+i ≤ n+t+k) ha hb0 (by omega : 3*S*k < n+t) h).le
    rw [hw] at hu
    nlinarith only [hu, Nat.mul_lt_mul_of_pos_right hl hp]
  · by_contra! h
    have hu := scale_prod n m k (S*c-d) (S*d) fun t ht => by
      have ht' := (mem_Icc.mp ht).2
      have hx : c*(n+t) ≤ d*(m+t) + (c+d)*k := by
        nlinarith only [h, Nat.mul_le_mul_left c (show n+t ≤ n+i+k by omega),
          Nat.mul_le_mul_left d (show m+j ≤ m+t+k by omega)]
      nlinarith only [Nat.mul_le_mul_left S hx, Nat.mul_le_mul_left (S*k) hc,
        Nat.mul_lt_mul_of_pos_left (show 3*S*k < n+t by omega) hd,
        congrArg (fun z : ℕ => z*(n+t)) (Nat.sub_add_cancel hdc)]
    rw [hw] at hu
    nlinarith only [hu, Nat.mul_lt_mul_of_pos_right hr hp]

/-- Every common divisor of an upper and a lower term leaves more than T
in the lower term. No coprimality assumption is needed. -/
theorem cofactor {k n m i j S T a b c d q : ℕ}
    (hb : bracket S T k a b c d) (hn : 3*S*k < n) (hi : i ≤ k) (hj : j ≤ k)
    (hw : (∏ t ∈ Icc 1 k, (m+t)) = 4 * (∏ t ∈ Icc 1 k, (n+t)))
    (hq : q ∣ n+i) (hr : q ∣ m+j) : T*q < n+i := by
  obtain ⟨hl, hu⟩ := between hb hn hi hj hw
  obtain ⟨hb0, _, hd, _, _, he, ht, _⟩ := hb
  obtain ⟨v,hv⟩ := hq
  obtain ⟨u,hu'⟩ := hr
  have hq0 : 0 < q := by
    by_contra! h
    rw [show q = 0 by omega, zero_mul] at hv
    omega
  rw [hv, hu', mul_left_comm, mul_left_comm b] at hl
  rw [hv, hu', mul_left_comm, mul_left_comm c] at hu
  have hv1 : a*v+1 ≤ b*u := Nat.lt_of_mul_lt_mul_left hl
  have hv2 : d*u+1 ≤ c*v := Nat.lt_of_mul_lt_mul_left hu
  have ht' : T < v := by
    nlinarith only [ht, Nat.mul_le_mul_left d hv1, Nat.mul_le_mul_left b hv2,
      congrArg (fun z : ℕ => z*v) he]
  rw [hv,mul_comm T]
  exact Nat.mul_lt_mul_of_pos_left ht' hq0

def check (S T : ℕ) : ℕ → List (ℕ × ℕ × ℕ × ℕ) → Bool
  | _, [] => true
  | k, (a,b,c,d)::xs => decide (bracket S T k a b c d ∧ 1001*b ≤ 1000*a) && check S T (k+1) xs

theorem extract {S T k : ℕ} (xs : List (ℕ × ℕ × ℕ × ℕ)) (r : ℕ)
    (h : check S T r xs = true) (lo : r ≤ k) (hi : k < r + xs.length) :
    ∃ a b c d, bracket S T k a b c d ∧ 1001*b ≤ 1000*a := by
  induction xs generalizing r with
  | nil => simp at hi; omega
  | cons x xs ih =>
    obtain ⟨a,b,c,d⟩ := x
    simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
    by_cases hr : r = k
    · subst k
      exact ⟨a,b,c,d,h.1⟩
    · simp only [List.length_cons] at hi
      exact ih (r+1) h.2 (by omega) (by omega)

end Contribution.CrossRatio686

namespace Contribution.CrossRatio686
open Finset

private theorem span0 {k : ℕ} (h1 : 3 ≤ k) (h2 : k ≤ 42) :
    ∃ a b c d, bracket (10^10) (1000) k a b c d ∧ 1001*b ≤ 1000*a := by
  let rows : List (ℕ × ℕ × ℕ × ℕ) :=
    [(781,492,1008,635),
    (1393,985,577,408),
    (1177,892,859,651),
    (635,504,984,781),
    (1013,831,718,589),
    (44,37,1169,983),
    (1163,997,7,6),
    (1012,881,309,269),
    (1005,886,1081,953),
    (55,49,1109,988),
    (959,862,435,391),
    (297,269,944,855),
    (725,661,691,630),
    (494,453,747,685),
    (945,871,166,153),
    (742,687,715,662),
    (469,436,739,687),
    (224,209,881,822),
    (407,381,767,718),
    (131,123,966,907),
    (889,837,359,338),
    (196,185,873,824),
    (241,228,1001,947),
    (963,913,520,493),
    (1039,987,1019,968),
    (973,926,207,197),
    (557,531,964,919),
    (908,867,155,148),
    (343,328,846,809),
    (401,384,684,655),
    (1021,979,316,303),
    (851,817,876,841),
    (953,916,103,99),
    (953,917,450,433),
    (843,812,707,681),
    (977,942,642,619),
    (315,304,859,829),
    (411,397,910,879),
    (752,727,391,378),
    (154,149,893,864)]
  have hl : rows.length = 40 := rfl
  have hc : check (10^10) (1000) 3 rows = true := by
    unfold rows
    decide +kernel
  exact extract rows 3 hc h1 (by rw [hl]; omega)

private theorem span1 {k : ℕ} (h1 : 43 ≤ k) (h2 : k ≤ 82) :
    ∃ a b c d, bracket (10^10) (1000) k a b c d ∧ 1001*b ≤ 1000*a := by
  let rows : List (ℕ × ℕ × ℕ × ℕ) :=
    [(725,702,788,763),
    (129,125,935,906),
    (923,895,890,863),
    (539,523,640,621),
    (929,902,172,167),
    (808,785,281,273),
    (717,697,466,453),
    (256,249,841,818),
    (895,871,261,254),
    (1027,1000,38,37),
    (736,717,581,566),
    (947,923,434,423),
    (683,666,924,901),
    (409,399,777,758),
    (874,853,541,528),
    (974,951,127,124),
    (689,673,732,715),
    (613,599,1007,984),
    (935,914,89,87),
    (995,973,407,398),
    (873,854,827,809),
    (887,868,140,137),
    (237,232,853,835),
    (433,424,914,895),
    (293,287,830,813),
    (446,437,991,971),
    (905,887,553,542),
    (51,50,1019,999),
    (931,913,362,355),
    (472,463,839,823),
    (319,313,1010,991),
    (916,899,431,423),
    (983,965,273,268),
    (166,163,885,869),
    (1009,991,56,55),
    (738,725,965,948),
    (115,113,977,960),
    (815,801,291,286),
    (884,869,825,811),
    (179,176,1014,997)]
  have hl : rows.length = 40 := rfl
  have hc : check (10^10) (1000) 43 rows = true := by
    unfold rows
    decide +kernel
  exact extract rows 43 hc h1 (by rw [hl]; omega)

private theorem span2 {k : ℕ} (h1 : 83 ≤ k) (h2 : k ≤ 122) :
    ∃ a b c d, bracket (10^10) (1000) k a b c d ∧ 1001*b ≤ 1000*a := by
  let rows : List (ℕ × ℕ × ℕ × ℕ) :=
    [(483,475,664,653),
    (611,601,672,661),
    (680,669,989,973),
    (813,800,938,923),
    (949,934,253,249),
    (64,63,959,944),
    (453,446,647,637),
    (458,451,785,773),
    (860,847,463,456),
    (1003,988,468,461),
    (338,333,811,799),
    (205,202,888,875),
    (967,953,69,68),
    (907,894,279,275),
    (141,139,916,903),
    (356,351,783,772),
    (863,851,791,780),
    (799,788,581,573),
    (807,796,220,217),
    (889,877,963,950),
    (374,369,673,664),
    (982,969,151,149),
    (305,301,991,978),
    (77,76,1000,987),
    (1010,997,233,230),
    (941,929,392,387),
    (554,547,633,625),
    (559,552,479,473),
    (564,557,725,716),
    (813,803,569,562),
    (985,973,82,81),
    (331,327,910,899),
    (167,165,918,907),
    (926,915,505,499),
    (849,839,764,755),
    (685,677,428,423),
    (950,939,259,256),
    (958,947,87,86),
    (439,434,790,781),
    (974,963,177,175)]
  have hl : rows.length = 40 := rfl
  have hc : check (10^10) (1000) 83 rows = true := by
    unfold rows
    decide +kernel
  exact extract rows 83 hc h1 (by rw [hl]; omega)

private theorem span3 {k : ℕ} (h1 : 123 ≤ k) (h2 : k ≤ 162) :
    ∃ a b c d, bracket (10^10) (1000) k a b c d ∧ 1001*b ≤ 1000*a := by
  let rows : List (ℕ × ℕ × ℕ × ℕ) :=
    [(357,353,803,794),
    (90,89,989,978),
    (907,897,272,269),
    (457,452,731,723),
    (737,729,829,820),
    (650,643,557,551),
    (842,833,187,185),
    (660,653,377,373),
    (95,94,949,939),
    (383,379,670,663),
    (868,859,675,668),
    (583,577,680,673),
    (881,872,783,775),
    (789,781,493,488),
    (298,295,993,983),
    (1001,991,100,99),
    (907,898,403,399),
    (203,201,913,904),
    (920,911,511,506),
    (103,102,926,917),
    (311,308,829,821),
    (835,827,313,310),
    (946,937,105,104),
    (635,629,529,524),
    (959,950,213,211),
    (751,744,429,425),
    (108,107,971,962),
    (761,754,326,323),
    (766,759,547,542),
    (661,655,771,764),
    (887,879,776,769),
    (558,553,781,774),
    (337,334,786,779),
    (905,897,113,112),
    (569,564,455,451),
    (229,227,801,794),
    (576,571,691,685),
    (116,115,927,919),
    (350,347,933,925),
    (939,931,352,349)]
  have hl : rows.length = 40 := rfl
  have hc : check (10^10) (1000) 123 rows = true := by
    unfold rows
    decide +kernel
  exact extract rows 123 hc h1 (by rw [hl]; omega)

private theorem span4 {k : ℕ} (h1 : 163 ≤ k) (h2 : k ≤ 202) :
    ∃ a b c d, bracket (10^10) (1000) k a b c d ∧ 1001*b ≤ 1000*a := by
  let rows : List (ℕ × ℕ × ℕ × ℕ) :=
    [(945,937,118,117),
    (713,707,594,589),
    (837,830,239,237),
    (481,477,601,596),
    (121,120,967,959),
    (852,845,365,362),
    (857,850,612,607),
    (862,855,985,977),
    (867,860,743,737),
    (623,618,872,865),
    (376,373,877,870),
    (883,876,126,125),
    (507,503,887,880),
    (255,253,892,885),
    (641,636,769,763),
    (129,128,902,895),
    (389,386,648,643),
    (652,647,391,388),
    (918,911,131,130),
    (659,654,527,523),
    (928,921,265,263),
    (533,529,666,661),
    (134,133,937,930),
    (943,936,404,401),
    (677,672,406,403),
    (953,946,136,135),
    (958,951,821,815),
    (963,956,275,273),
    (968,961,553,549),
    (139,138,972,965),
    (559,555,978,971),
    (281,279,983,976),
    (847,841,988,981),
    (142,141,993,986),
    (428,425,713,708),
    (430,427,1003,996),
    (865,859,144,143),
    (724,719,579,575),
    (291,289,727,722),
    (585,581,731,726)]
  have hl : rows.length = 40 := rfl
  have hc : check (10^10) (1000) 163 rows = true := by
    unfold rows
    decide +kernel
  exact extract rows 163 hc h1 (by rw [hl]; omega)

private theorem span5 {k : ℕ} (h1 : 203 ≤ k) (h2 : k ≤ 242) :
    ∃ a b c d, bracket (10^10) (1000) k a b c d ∧ 1001*b ≤ 1000*a := by
  let rows : List (ℕ × ℕ × ℕ × ℕ) :=
    [(147,146,881,875),
    (443,440,738,733),
    (742,737,445,442),
    (895,889,149,148),
    (899,893,749,744),
    (753,748,301,299),
    (454,451,605,601),
    (152,151,911,905),
    (611,607,458,455),
    (307,305,767,762),
    (925,919,154,153),
    (155,154,929,923),
    (778,773,311,309),
    (469,466,625,621),
    (943,937,157,156),
    (789,784,631,627),
    (317,315,792,787),
    (796,791,955,949),
    (160,159,959,953),
    (482,479,803,798),
    (807,802,484,481),
    (973,967,162,161),
    (977,971,814,809),
    (818,813,327,325),
    (657,653,821,816),
    (165,164,989,983),
    (663,659,497,494),
    (333,331,832,827),
    (1003,997,167,166),
    (168,167,839,834),
    (843,838,337,335),
    (508,505,677,673),
    (851,846,170,169),
    (683,679,512,509),
    (343,341,857,852),
    (861,856,172,171),
    (173,172,864,859),
    (521,518,868,863),
    (872,867,523,520),
    (876,871,175,174)]
  have hl : rows.length = 40 := rfl
  have hc : check (10^10) (1000) 203 rows = true := by
    unfold rows
    decide +kernel
  exact extract rows 203 hc h1 (by rw [hl]; omega)

private theorem span6 {k : ℕ} (h1 : 243 ≤ k) (h2 : k ≤ 282) :
    ∃ a b c d, bracket (10^10) (1000) k a b c d ∧ 1001*b ≤ 1000*a := by
  let rows : List (ℕ × ℕ × ℕ × ℕ) :=
    [(879,874,703,699),
    (883,878,353,351),
    (709,705,886,881),
    (178,177,889,884),
    (715,711,536,533),
    (897,892,538,535),
    (901,896,180,179),
    (181,180,904,899),
    (908,903,363,361),
    (547,544,729,725),
    (916,911,183,182),
    (735,731,551,548),
    (369,367,922,917),
    (926,921,185,184),
    (186,185,929,924),
    (560,557,933,928),
    (562,559,749,745),
    (941,936,188,187),
    (944,939,755,751),
    (379,377,947,942),
    (761,757,951,946),
    (191,190,954,949),
    (575,572,958,953),
    (962,957,577,574),
    (966,961,193,192),
    (194,193,969,964),
    (973,968,389,387),
    (586,583,781,777),
    (196,195,979,974),
    (787,783,590,587),
    (395,393,987,982),
    (991,986,198,197),
    (199,198,994,989),
    (998,993,399,397),
    (601,598,801,797),
    (805,801,201,200),
    (202,201,807,803),
    (405,403,607,604),
    (813,809,203,202),
    (204,203,815,811)]
  have hl : rows.length = 40 := rfl
  have hc : check (10^10) (1000) 243 rows = true := by
    unfold rows
    decide +kernel
  exact extract rows 243 hc h1 (by rw [hl]; omega)

private theorem span7 {k : ℕ} (h1 : 283 ≤ k) (h2 : k ≤ 322) :
    ∃ a b c d, bracket (10^10) (1000) k a b c d ∧ 1001*b ≤ 1000*a := by
  let rows : List (ℕ × ℕ × ℕ × ℕ) :=
    [(614,611,409,407),
    (411,409,616,613),
    (825,821,206,205),
    (207,206,827,823),
    (623,620,415,413),
    (833,829,208,207),
    (209,208,835,831),
    (839,835,629,626),
    (421,419,631,628),
    (845,841,211,210),
    (212,211,847,843),
    (638,635,425,423),
    (640,637,853,849),
    (857,853,214,213),
    (859,855,644,641),
    (431,429,646,643),
    (865,861,216,215),
    (217,216,867,863),
    (653,650,435,433),
    (437,435,655,652),
    (877,873,219,218),
    (220,219,879,875),
    (662,659,441,439),
    (885,881,221,220),
    (222,221,887,883),
    (891,887,668,665),
    (447,445,670,667),
    (897,893,224,223),
    (225,224,899,895),
    (677,674,451,449),
    (679,676,905,901),
    (909,905,227,226),
    (911,907,683,680),
    (457,455,685,682),
    (917,913,229,228),
    (230,229,919,915),
    (692,689,461,459),
    (694,691,925,921),
    (929,925,232,231),
    (233,232,931,927)]
  have hl : rows.length = 40 := rfl
  have hc : check (10^10) (1000) 283 rows = true := by
    unfold rows
    decide +kernel
  exact extract rows 283 hc h1 (by rw [hl]; omega)

private theorem span8 {k : ℕ} (h1 : 323 ≤ k) (h2 : k ≤ 362) :
    ∃ a b c d, bracket (10^10) (1000) k a b c d ∧ 1001*b ≤ 1000*a := by
  let rows : List (ℕ × ℕ × ℕ × ℕ) :=
    [(467,465,700,697),
    (937,933,234,233),
    (235,234,939,935),
    (707,704,471,469),
    (473,471,709,706),
    (949,945,237,236),
    (238,237,951,947),
    (716,713,477,475),
    (718,715,957,953),
    (240,239,959,955),
    (963,959,722,719),
    (483,481,724,721),
    (969,965,242,241),
    (243,242,971,967),
    (731,728,487,485),
    (733,730,977,973),
    (981,977,245,244),
    (246,245,983,979),
    (493,491,739,736),
    (989,985,247,246),
    (248,247,991,987),
    (746,743,497,495),
    (499,497,748,745),
    (1001,997,250,249),
    (251,250,1003,999),
    (755,752,503,501),
    (757,754,252,251),
    (253,252,758,755),
    (254,253,761,758),
    (509,507,763,760),
    (766,763,255,254),
    (256,255,767,764),
    (770,767,513,511),
    (772,769,257,256),
    (775,772,258,257),
    (259,258,776,773),
    (519,517,778,775),
    (781,778,260,259),
    (261,260,782,779),
    (785,782,523,521)]
  have hl : rows.length = 40 := rfl
  have hc : check (10^10) (1000) 323 rows = true := by
    unfold rows
    decide +kernel
  exact extract rows 323 hc h1 (by rw [hl]; omega)

private theorem span9 {k : ℕ} (h1 : 363 ≤ k) (h2 : k ≤ 402) :
    ∃ a b c d, bracket (10^10) (1000) k a b c d ∧ 1001*b ≤ 1000*a := by
  let rows : List (ℕ × ℕ × ℕ × ℕ) :=
    [(525,523,787,784),
    (790,787,263,262),
    (264,263,791,788),
    (794,791,529,527),
    (796,793,265,264),
    (266,265,797,794),
    (267,266,800,797),
    (535,533,802,799),
    (805,802,268,267),
    (269,268,806,803),
    (809,806,539,537),
    (811,808,270,269),
    (814,811,271,270),
    (272,271,815,812),
    (545,543,817,814),
    (820,817,273,272),
    (274,273,821,818),
    (824,821,549,547),
    (551,549,826,823),
    (829,826,276,275),
    (277,276,830,827),
    (555,553,832,829),
    (835,832,278,277),
    (279,278,836,833),
    (839,836,559,557),
    (561,559,841,838),
    (844,841,281,280),
    (282,281,845,842),
    (848,845,565,563),
    (850,847,283,282),
    (284,283,851,848),
    (285,284,854,851),
    (571,569,856,853),
    (859,856,286,285),
    (287,286,860,857),
    (863,860,575,573),
    (865,862,288,287),
    (868,865,289,288),
    (290,289,869,866),
    (581,579,871,868)]
  have hl : rows.length = 40 := rfl
  have hc : check (10^10) (1000) 363 rows = true := by
    unfold rows
    decide +kernel
  exact extract rows 363 hc h1 (by rw [hl]; omega)

private theorem span10 {k : ℕ} (h1 : 403 ≤ k) (h2 : k ≤ 442) :
    ∃ a b c d, bracket (10^10) (1000) k a b c d ∧ 1001*b ≤ 1000*a := by
  let rows : List (ℕ × ℕ × ℕ × ℕ) :=
    [(874,871,291,290),
    (292,291,875,872),
    (878,875,585,583),
    (587,585,880,877),
    (883,880,294,293),
    (295,294,884,881),
    (887,884,591,589),
    (889,886,296,295),
    (297,296,890,887),
    (298,297,893,890),
    (597,595,895,892),
    (898,895,299,298),
    (300,299,899,896),
    (902,899,601,599),
    (904,901,301,300),
    (907,904,302,301),
    (303,302,908,905),
    (607,605,910,907),
    (913,910,304,303),
    (305,304,914,911),
    (917,914,611,609),
    (613,611,919,916),
    (922,919,307,306),
    (308,307,923,920),
    (926,923,617,615),
    (928,925,309,308),
    (310,309,929,926),
    (311,310,932,929),
    (623,621,934,931),
    (937,934,312,311),
    (313,312,938,935),
    (941,938,627,625),
    (943,940,314,313),
    (946,943,315,314),
    (316,315,947,944),
    (633,631,949,946),
    (952,949,317,316),
    (318,317,953,950),
    (956,953,637,635),
    (639,637,958,955)]
  have hl : rows.length = 40 := rfl
  have hc : check (10^10) (1000) 403 rows = true := by
    unfold rows
    decide +kernel
  exact extract rows 403 hc h1 (by rw [hl]; omega)

private theorem span11 {k : ℕ} (h1 : 443 ≤ k) (h2 : k ≤ 482) :
    ∃ a b c d, bracket (10^10) (1000) k a b c d ∧ 1001*b ≤ 1000*a := by
  let rows : List (ℕ × ℕ × ℕ × ℕ) :=
    [(961,958,320,319),
    (321,320,962,959),
    (643,641,964,961),
    (967,964,322,321),
    (323,322,968,965),
    (971,968,647,645),
    (649,647,973,970),
    (976,973,325,324),
    (326,325,977,974),
    (980,977,653,651),
    (982,979,327,326),
    (328,327,983,980),
    (329,328,986,983),
    (659,657,988,985),
    (991,988,330,329),
    (331,330,992,989),
    (995,992,663,661),
    (997,994,332,331),
    (1000,997,333,332),
    (334,333,1001,998),
    (669,667,1003,1000),
    (671,669,335,334),
    (336,335,671,669),
    (337,336,673,671),
    (675,673,337,336),
    (677,675,338,337),
    (339,338,677,675),
    (340,339,679,677),
    (681,679,340,339),
    (341,340,681,679),
    (342,341,683,681),
    (685,683,342,341),
    (687,685,343,342),
    (344,343,687,685),
    (345,344,689,687),
    (691,689,345,344),
    (693,691,346,345),
    (347,346,693,691),
    (695,693,347,346),
    (697,695,348,347)]
  have hl : rows.length = 40 := rfl
  have hc : check (10^10) (1000) 443 rows = true := by
    unfold rows
    decide +kernel
  exact extract rows 443 hc h1 (by rw [hl]; omega)

private theorem span12 {k : ℕ} (h1 : 483 ≤ k) (h2 : k ≤ 522) :
    ∃ a b c d, bracket (10^10) (1000) k a b c d ∧ 1001*b ≤ 1000*a := by
  let rows : List (ℕ × ℕ × ℕ × ℕ) :=
    [(349,348,697,695),
    (350,349,699,697),
    (701,699,350,349),
    (703,701,351,350),
    (352,351,703,701),
    (353,352,705,703),
    (707,705,353,352),
    (354,353,707,705),
    (355,354,709,707),
    (711,709,355,354),
    (713,711,356,355),
    (357,356,713,711),
    (358,357,715,713),
    (717,715,358,357),
    (719,717,359,358),
    (360,359,719,717),
    (721,719,360,359),
    (723,721,361,360),
    (362,361,723,721),
    (363,362,725,723),
    (727,725,363,362),
    (729,727,364,363),
    (365,364,729,727),
    (366,365,731,729),
    (733,731,366,365),
    (367,366,733,731),
    (368,367,735,733),
    (737,735,368,367),
    (739,737,369,368),
    (370,369,739,737),
    (371,370,741,739),
    (743,741,371,370),
    (372,371,743,741),
    (373,372,745,743),
    (747,745,373,372),
    (749,747,374,373),
    (375,374,749,747),
    (376,375,751,749),
    (753,751,376,375),
    (755,753,377,376)]
  have hl : rows.length = 40 := rfl
  have hc : check (10^10) (1000) 483 rows = true := by
    unfold rows
    decide +kernel
  exact extract rows 483 hc h1 (by rw [hl]; omega)

private theorem span13 {k : ℕ} (h1 : 523 ≤ k) (h2 : k ≤ 562) :
    ∃ a b c d, bracket (10^10) (1000) k a b c d ∧ 1001*b ≤ 1000*a := by
  let rows : List (ℕ × ℕ × ℕ × ℕ) :=
    [(378,377,755,753),
    (757,755,378,377),
    (759,757,379,378),
    (380,379,759,757),
    (381,380,761,759),
    (763,761,381,380),
    (765,763,382,381),
    (383,382,765,763),
    (384,383,767,765),
    (769,767,384,383),
    (385,384,769,767),
    (386,385,771,769),
    (773,771,386,385),
    (775,773,387,386),
    (388,387,775,773),
    (389,388,777,775),
    (779,777,389,388),
    (781,779,390,389),
    (391,390,781,779),
    (783,781,391,390),
    (785,783,392,391),
    (393,392,785,783),
    (394,393,787,785),
    (789,787,394,393),
    (791,789,395,394),
    (396,395,791,789),
    (397,396,793,791),
    (795,793,397,396),
    (398,397,795,793),
    (399,398,797,795),
    (799,797,399,398),
    (801,799,400,399),
    (401,400,801,799),
    (402,401,803,801),
    (805,803,402,401),
    (807,805,403,402),
    (404,403,807,805),
    (809,807,404,403),
    (811,809,405,404),
    (406,405,811,809)]
  have hl : rows.length = 40 := rfl
  have hc : check (10^10) (1000) 523 rows = true := by
    unfold rows
    decide +kernel
  exact extract rows 523 hc h1 (by rw [hl]; omega)

private theorem span14 {k : ℕ} (h1 : 563 ≤ k) (h2 : k ≤ 602) :
    ∃ a b c d, bracket (10^10) (1000) k a b c d ∧ 1001*b ≤ 1000*a := by
  let rows : List (ℕ × ℕ × ℕ × ℕ) :=
    [(407,406,813,811),
    (815,813,407,406),
    (817,815,408,407),
    (409,408,817,815),
    (410,409,819,817),
    (821,819,410,409),
    (411,410,821,819),
    (412,411,823,821),
    (825,823,412,411),
    (827,825,413,412),
    (414,413,827,825),
    (415,414,829,827),
    (831,829,415,414),
    (416,415,831,829),
    (417,416,833,831),
    (835,833,417,416),
    (837,835,418,417),
    (419,418,837,835),
    (420,419,839,837),
    (841,839,420,419),
    (843,841,421,420),
    (422,421,843,841),
    (845,843,422,421),
    (847,845,423,422),
    (424,423,847,845),
    (425,424,849,847),
    (851,849,425,424),
    (853,851,426,425),
    (427,426,853,851),
    (428,427,855,853),
    (857,855,428,427),
    (429,428,857,855),
    (430,429,859,857),
    (861,859,430,429),
    (863,861,431,430),
    (432,431,863,861),
    (433,432,865,863),
    (867,865,433,432),
    (869,867,434,433),
    (435,434,869,867)]
  have hl : rows.length = 40 := rfl
  have hc : check (10^10) (1000) 563 rows = true := by
    unfold rows
    decide +kernel
  exact extract rows 563 hc h1 (by rw [hl]; omega)

private theorem span15 {k : ℕ} (h1 : 603 ≤ k) (h2 : k ≤ 642) :
    ∃ a b c d, bracket (10^10) (1000) k a b c d ∧ 1001*b ≤ 1000*a := by
  let rows : List (ℕ × ℕ × ℕ × ℕ) :=
    [(871,869,435,434),
    (873,871,436,435),
    (437,436,873,871),
    (438,437,875,873),
    (877,875,438,437),
    (879,877,439,438),
    (440,439,879,877),
    (441,440,881,879),
    (883,881,441,440),
    (442,441,883,881),
    (443,442,885,883),
    (887,885,443,442),
    (889,887,444,443),
    (445,444,889,887),
    (446,445,891,889),
    (893,891,446,445),
    (895,893,447,446),
    (448,447,895,893),
    (897,895,448,447),
    (899,897,449,448),
    (450,449,899,897),
    (451,450,901,899),
    (903,901,451,450),
    (905,903,452,451),
    (453,452,905,903),
    (454,453,907,905),
    (909,907,454,453),
    (455,454,909,907),
    (456,455,911,909),
    (913,911,456,455),
    (915,913,457,456),
    (458,457,915,913),
    (459,458,917,915),
    (919,917,459,458),
    (460,459,919,917),
    (461,460,921,919),
    (923,921,461,460),
    (925,923,462,461),
    (463,462,925,923),
    (464,463,927,925)]
  have hl : rows.length = 40 := rfl
  have hc : check (10^10) (1000) 603 rows = true := by
    unfold rows
    decide +kernel
  exact extract rows 603 hc h1 (by rw [hl]; omega)

private theorem span16 {k : ℕ} (h1 : 643 ≤ k) (h2 : k ≤ 682) :
    ∃ a b c d, bracket (10^10) (1000) k a b c d ∧ 1001*b ≤ 1000*a := by
  let rows : List (ℕ × ℕ × ℕ × ℕ) :=
    [(929,927,464,463),
    (931,929,465,464),
    (466,465,931,929),
    (933,931,466,465),
    (935,933,467,466),
    (468,467,935,933),
    (469,468,937,935),
    (939,937,469,468),
    (941,939,470,469),
    (471,470,941,939),
    (472,471,943,941),
    (945,943,472,471),
    (473,472,945,943),
    (474,473,947,945),
    (949,947,474,473),
    (951,949,475,474),
    (476,475,951,949),
    (477,476,953,951),
    (955,953,477,476),
    (957,955,478,477),
    (479,478,957,955),
    (959,957,479,478),
    (961,959,480,479),
    (481,480,961,959),
    (482,481,963,961),
    (965,963,482,481),
    (967,965,483,482),
    (484,483,967,965),
    (485,484,969,967),
    (971,969,485,484),
    (486,485,971,969),
    (487,486,973,971),
    (975,973,487,486),
    (977,975,488,487),
    (489,488,977,975),
    (490,489,979,977),
    (981,979,490,489),
    (983,981,491,490),
    (492,491,983,981),
    (985,983,492,491)]
  have hl : rows.length = 40 := rfl
  have hc : check (10^10) (1000) 643 rows = true := by
    unfold rows
    decide +kernel
  exact extract rows 643 hc h1 (by rw [hl]; omega)

private theorem span17 {k : ℕ} (h1 : 683 ≤ k) (h2 : k ≤ 722) :
    ∃ a b c d, bracket (10^10) (1000) k a b c d ∧ 1001*b ≤ 1000*a := by
  let rows : List (ℕ × ℕ × ℕ × ℕ) :=
    [(987,985,493,492),
    (494,493,987,985),
    (495,494,989,987),
    (991,989,495,494),
    (993,991,496,495),
    (497,496,993,991),
    (498,497,995,993),
    (997,995,498,497),
    (499,498,997,995),
    (500,499,999,997),
    (1001,999,500,499),
    (502,501,501,500),
    (502,501,501,500),
    (503,502,502,501),
    (504,503,503,502),
    (505,504,504,503),
    (505,504,504,503),
    (506,505,505,504),
    (507,506,506,505),
    (507,506,506,505),
    (508,507,507,506),
    (509,508,508,507),
    (510,509,509,508),
    (510,509,509,508),
    (511,510,510,509),
    (512,511,511,510),
    (512,511,511,510),
    (513,512,512,511),
    (514,513,513,512),
    (515,514,514,513),
    (515,514,514,513),
    (516,515,515,514),
    (517,516,516,515),
    (517,516,516,515),
    (518,517,517,516),
    (519,518,518,517),
    (520,519,519,518),
    (520,519,519,518),
    (521,520,520,519),
    (522,521,521,520)]
  have hl : rows.length = 40 := rfl
  have hc : check (10^10) (1000) 683 rows = true := by
    unfold rows
    decide +kernel
  exact extract rows 683 hc h1 (by rw [hl]; omega)

private theorem span18 {k : ℕ} (h1 : 723 ≤ k) (h2 : k ≤ 762) :
    ∃ a b c d, bracket (10^10) (1000) k a b c d ∧ 1001*b ≤ 1000*a := by
  let rows : List (ℕ × ℕ × ℕ × ℕ) :=
    [(523,522,522,521),
    (523,522,522,521),
    (524,523,523,522),
    (525,524,524,523),
    (525,524,524,523),
    (526,525,525,524),
    (527,526,526,525),
    (528,527,527,526),
    (528,527,527,526),
    (529,528,528,527),
    (530,529,529,528),
    (530,529,529,528),
    (531,530,530,529),
    (532,531,531,530),
    (533,532,532,531),
    (533,532,532,531),
    (534,533,533,532),
    (535,534,534,533),
    (536,535,535,534),
    (536,535,535,534),
    (537,536,536,535),
    (538,537,537,536),
    (538,537,537,536),
    (539,538,538,537),
    (540,539,539,538),
    (541,540,540,539),
    (541,540,540,539),
    (542,541,541,540),
    (543,542,542,541),
    (543,542,542,541),
    (544,543,543,542),
    (545,544,544,543),
    (546,545,545,544),
    (546,545,545,544),
    (547,546,546,545),
    (548,547,547,546),
    (549,548,548,547),
    (549,548,548,547),
    (550,549,549,548),
    (551,550,550,549)]
  have hl : rows.length = 40 := rfl
  have hc : check (10^10) (1000) 723 rows = true := by
    unfold rows
    decide +kernel
  exact extract rows 723 hc h1 (by rw [hl]; omega)

private theorem span19 {k : ℕ} (h1 : 763 ≤ k) (h2 : k ≤ 802) :
    ∃ a b c d, bracket (10^10) (1000) k a b c d ∧ 1001*b ≤ 1000*a := by
  let rows : List (ℕ × ℕ × ℕ × ℕ) :=
    [(551,550,550,549),
    (552,551,551,550),
    (553,552,552,551),
    (554,553,553,552),
    (554,553,553,552),
    (555,554,554,553),
    (556,555,555,554),
    (556,555,555,554),
    (557,556,556,555),
    (558,557,557,556),
    (559,558,558,557),
    (559,558,558,557),
    (560,559,559,558),
    (561,560,560,559),
    (561,560,560,559),
    (562,561,561,560),
    (563,562,562,561),
    (564,563,563,562),
    (564,563,563,562),
    (565,564,564,563),
    (566,565,565,564),
    (567,566,566,565),
    (567,566,566,565),
    (568,567,567,566),
    (569,568,568,567),
    (569,568,568,567),
    (570,569,569,568),
    (571,570,570,569),
    (572,571,571,570),
    (572,571,571,570),
    (573,572,572,571),
    (574,573,573,572),
    (574,573,573,572),
    (575,574,574,573),
    (576,575,575,574),
    (577,576,576,575),
    (577,576,576,575),
    (578,577,577,576),
    (579,578,578,577),
    (580,579,579,578)]
  have hl : rows.length = 40 := rfl
  have hc : check (10^10) (1000) 763 rows = true := by
    unfold rows
    decide +kernel
  exact extract rows 763 hc h1 (by rw [hl]; omega)

private theorem span20 {k : ℕ} (h1 : 803 ≤ k) (h2 : k ≤ 842) :
    ∃ a b c d, bracket (10^10) (1000) k a b c d ∧ 1001*b ≤ 1000*a := by
  let rows : List (ℕ × ℕ × ℕ × ℕ) :=
    [(580,579,579,578),
    (581,580,580,579),
    (582,581,581,580),
    (582,581,581,580),
    (583,582,582,581),
    (584,583,583,582),
    (585,584,584,583),
    (585,584,584,583),
    (586,585,585,584),
    (587,586,586,585),
    (587,586,586,585),
    (588,587,587,586),
    (589,588,588,587),
    (590,589,589,588),
    (590,589,589,588),
    (591,590,590,589),
    (592,591,591,590),
    (593,592,592,591),
    (593,592,592,591),
    (594,593,593,592),
    (595,594,594,593),
    (595,594,594,593),
    (596,595,595,594),
    (597,596,596,595),
    (598,597,597,596),
    (598,597,597,596),
    (599,598,598,597),
    (600,599,599,598),
    (600,599,599,598),
    (601,600,600,599),
    (602,601,601,600),
    (603,602,602,601),
    (603,602,602,601),
    (604,603,603,602),
    (605,604,604,603),
    (605,604,604,603),
    (606,605,605,604),
    (607,606,606,605),
    (608,607,607,606),
    (608,607,607,606)]
  have hl : rows.length = 40 := rfl
  have hc : check (10^10) (1000) 803 rows = true := by
    unfold rows
    decide +kernel
  exact extract rows 803 hc h1 (by rw [hl]; omega)

private theorem span21 {k : ℕ} (h1 : 843 ≤ k) (h2 : k ≤ 882) :
    ∃ a b c d, bracket (10^10) (1000) k a b c d ∧ 1001*b ≤ 1000*a := by
  let rows : List (ℕ × ℕ × ℕ × ℕ) :=
    [(609,608,608,607),
    (610,609,609,608),
    (611,610,610,609),
    (611,610,610,609),
    (612,611,611,610),
    (613,612,612,611),
    (613,612,612,611),
    (614,613,613,612),
    (615,614,614,613),
    (616,615,615,614),
    (616,615,615,614),
    (617,616,616,615),
    (618,617,617,616),
    (618,617,617,616),
    (619,618,618,617),
    (620,619,619,618),
    (621,620,620,619),
    (621,620,620,619),
    (622,621,621,620),
    (623,622,622,621),
    (624,623,623,622),
    (624,623,623,622),
    (625,624,624,623),
    (626,625,625,624),
    (626,625,625,624),
    (627,626,626,625),
    (628,627,627,626),
    (629,628,628,627),
    (629,628,628,627),
    (630,629,629,628),
    (631,630,630,629),
    (631,630,630,629),
    (632,631,631,630),
    (633,632,632,631),
    (634,633,633,632),
    (634,633,633,632),
    (635,634,634,633),
    (636,635,635,634),
    (637,636,636,635),
    (637,636,636,635)]
  have hl : rows.length = 40 := rfl
  have hc : check (10^10) (1000) 843 rows = true := by
    unfold rows
    decide +kernel
  exact extract rows 843 hc h1 (by rw [hl]; omega)

private theorem span22 {k : ℕ} (h1 : 883 ≤ k) (h2 : k ≤ 922) :
    ∃ a b c d, bracket (10^10) (1000) k a b c d ∧ 1001*b ≤ 1000*a := by
  let rows : List (ℕ × ℕ × ℕ × ℕ) :=
    [(638,637,637,636),
    (639,638,638,637),
    (639,638,638,637),
    (640,639,639,638),
    (641,640,640,639),
    (642,641,641,640),
    (642,641,641,640),
    (643,642,642,641),
    (644,643,643,642),
    (644,643,643,642),
    (645,644,644,643),
    (646,645,645,644),
    (647,646,646,645),
    (647,646,646,645),
    (648,647,647,646),
    (649,648,648,647),
    (649,648,648,647),
    (650,649,649,648),
    (651,650,650,649),
    (652,651,651,650),
    (652,651,651,650),
    (653,652,652,651),
    (654,653,653,652),
    (655,654,654,653),
    (655,654,654,653),
    (656,655,655,654),
    (657,656,656,655),
    (657,656,656,655),
    (658,657,657,656),
    (659,658,658,657),
    (660,659,659,658),
    (660,659,659,658),
    (661,660,660,659),
    (662,661,661,660),
    (662,661,661,660),
    (663,662,662,661),
    (664,663,663,662),
    (665,664,664,663),
    (665,664,664,663),
    (666,665,665,664)]
  have hl : rows.length = 40 := rfl
  have hc : check (10^10) (1000) 883 rows = true := by
    unfold rows
    decide +kernel
  exact extract rows 883 hc h1 (by rw [hl]; omega)

private theorem span23 {k : ℕ} (h1 : 923 ≤ k) (h2 : k ≤ 962) :
    ∃ a b c d, bracket (10^10) (1000) k a b c d ∧ 1001*b ≤ 1000*a := by
  let rows : List (ℕ × ℕ × ℕ × ℕ) :=
    [(667,666,666,665),
    (668,667,667,666),
    (668,667,667,666),
    (669,668,668,667),
    (670,669,669,668),
    (670,669,669,668),
    (671,670,670,669),
    (672,671,671,670),
    (673,672,672,671),
    (673,672,672,671),
    (674,673,673,672),
    (675,674,674,673),
    (675,674,674,673),
    (676,675,675,674),
    (677,676,676,675),
    (678,677,677,676),
    (678,677,677,676),
    (679,678,678,677),
    (680,679,679,678),
    (681,680,680,679),
    (681,680,680,679),
    (682,681,681,680),
    (683,682,682,681),
    (683,682,682,681),
    (684,683,683,682),
    (685,684,684,683),
    (686,685,685,684),
    (686,685,685,684),
    (687,686,686,685),
    (688,687,687,686),
    (688,687,687,686),
    (689,688,688,687),
    (690,689,689,688),
    (691,690,690,689),
    (691,690,690,689),
    (692,691,691,690),
    (693,692,692,691),
    (693,692,692,691),
    (694,693,693,692),
    (695,694,694,693)]
  have hl : rows.length = 40 := rfl
  have hc : check (10^10) (1000) 923 rows = true := by
    unfold rows
    decide +kernel
  exact extract rows 923 hc h1 (by rw [hl]; omega)

private theorem span24 {k : ℕ} (h1 : 963 ≤ k) (h2 : k ≤ 1000) :
    ∃ a b c d, bracket (10^10) (1000) k a b c d ∧ 1001*b ≤ 1000*a := by
  let rows : List (ℕ × ℕ × ℕ × ℕ) :=
    [(696,695,695,694),
    (696,695,695,694),
    (697,696,696,695),
    (698,697,697,696),
    (699,698,698,697),
    (699,698,698,697),
    (700,699,699,698),
    (701,700,700,699),
    (701,700,700,699),
    (702,701,701,700),
    (703,702,702,701),
    (704,703,703,702),
    (704,703,703,702),
    (705,704,704,703),
    (706,705,705,704),
    (706,705,705,704),
    (707,706,706,705),
    (708,707,707,706),
    (709,708,708,707),
    (709,708,708,707),
    (710,709,709,708),
    (711,710,710,709),
    (712,711,711,710),
    (712,711,711,710),
    (713,712,712,711),
    (714,713,713,712),
    (714,713,713,712),
    (715,714,714,713),
    (716,715,715,714),
    (717,716,716,715),
    (717,716,716,715),
    (718,717,717,716),
    (719,718,718,717),
    (719,718,718,717),
    (720,719,719,718),
    (721,720,720,719),
    (722,721,721,720),
    (722,721,721,720)]
  have hl : rows.length = 38 := rfl
  have hc : check (10^10) (1000) 963 rows = true := by
    unfold rows
    decide +kernel
  exact extract rows 963 hc h1 (by rw [hl]; omega)

theorem all_brackets {k : ℕ} (hk : 3 ≤ k) (hu : k ≤ 1000) :
    ∃ a b c d, bracket (10^10) (1000) k a b c d ∧ 1001*b ≤ 1000*a := by
  by_cases h0 : k ≤ 42
  · exact span0 (by omega) h0
  by_cases h1 : k ≤ 82
  · exact span1 (by omega) h1
  by_cases h2 : k ≤ 122
  · exact span2 (by omega) h2
  by_cases h3 : k ≤ 162
  · exact span3 (by omega) h3
  by_cases h4 : k ≤ 202
  · exact span4 (by omega) h4
  by_cases h5 : k ≤ 242
  · exact span5 (by omega) h5
  by_cases h6 : k ≤ 282
  · exact span6 (by omega) h6
  by_cases h7 : k ≤ 322
  · exact span7 (by omega) h7
  by_cases h8 : k ≤ 362
  · exact span8 (by omega) h8
  by_cases h9 : k ≤ 402
  · exact span9 (by omega) h9
  by_cases h10 : k ≤ 442
  · exact span10 (by omega) h10
  by_cases h11 : k ≤ 482
  · exact span11 (by omega) h11
  by_cases h12 : k ≤ 522
  · exact span12 (by omega) h12
  by_cases h13 : k ≤ 562
  · exact span13 (by omega) h13
  by_cases h14 : k ≤ 602
  · exact span14 (by omega) h14
  by_cases h15 : k ≤ 642
  · exact span15 (by omega) h15
  by_cases h16 : k ≤ 682
  · exact span16 (by omega) h16
  by_cases h17 : k ≤ 722
  · exact span17 (by omega) h17
  by_cases h18 : k ≤ 762
  · exact span18 (by omega) h18
  by_cases h19 : k ≤ 802
  · exact span19 (by omega) h19
  by_cases h20 : k ≤ 842
  · exact span20 (by omega) h20
  by_cases h21 : k ≤ 882
  · exact span21 (by omega) h21
  by_cases h22 : k ≤ 922
  · exact span22 (by omega) h22
  by_cases h23 : k ≤ 962
  · exact span23 (by omega) h23
  exact span24 (by omega) hu
end Contribution.CrossRatio686

namespace Contribution.Erdos686Joint

open Finset

private lemma nat_prod_le_const {ι : Type*} {s : Finset ι} {f : ι → ℕ} {B : ℕ}
    (h : ∀ i ∈ s, f i ≤ B) : (∏ i ∈ s, f i) ≤ ∏ _i ∈ s, B := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [prod_insert hi, prod_insert hi]
    exact Nat.mul_le_mul (h i (by simp)) (ih fun j hj => h j (mem_insert_of_mem hj))

/-- Multiply the pair bounds over all ordered pairs of distinct indices.
Each weight occurs twice for each of the other indices. -/
theorem prod_sq_le_pow_card {ι : Type*} (s : Finset ι) (f : ι → ℕ) {B : ℕ}
    (hs : 2 ≤ s.card) (hpair : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → f i * f j ≤ B) :
    (∏ i ∈ s, f i) ^ 2 ≤ B ^ s.card := by
  classical
  have hrow (i : ι) (hi : i ∈ s) :
      f i ^ (s.card - 2) * (∏ j ∈ s, f j) ≤ B ^ (s.card - 1) := by
    have h : (∏ j ∈ s.erase i, f i * f j) ≤ ∏ _j ∈ s.erase i, B := by
      apply nat_prod_le_const
      intro j hj
      obtain ⟨hne, hj'⟩ := mem_erase.mp hj
      exact hpair i hi j hj' hne.symm
    rw [prod_mul_distrib, prod_const, prod_const, card_erase_of_mem hi] at h
    have he : f i ^ (s.card - 1) = f i ^ (s.card - 2) * f i := by
      rw [← pow_succ, show s.card - 2 + 1 = s.card - 1 by omega]
    rw [he, mul_assoc, mul_prod_erase s f hi] at h
    exact h
  have hall : (∏ i ∈ s, f i ^ (s.card - 2) * (∏ j ∈ s, f j)) ≤
      ∏ _i ∈ s, B ^ (s.card - 1) := nat_prod_le_const hrow
  rw [prod_mul_distrib, prod_pow, prod_const, prod_const, ← pow_add, ← pow_mul] at hall
  apply (Nat.pow_le_pow_iff_left (by omega : s.card - 1 ≠ 0)).mp
  rw [← pow_mul, ← pow_mul, Nat.mul_comm s.card (s.card - 1),
    show 2 * (s.card - 1) = s.card - 2 + s.card by omega]
  exact hall

/-- Specialization to the maximal prime powers dividing a positive integer. -/
theorem primeFactors_sq_le_pow_card {W B : ℕ} (hW : 0 < W)
    (hs : 2 ≤ W.primeFactors.card)
    (hpair : ∀ p ∈ W.primeFactors, ∀ q ∈ W.primeFactors, p ≠ q →
      p ^ W.factorization p * q ^ W.factorization q ≤ B) :
    W ^ 2 ≤ B ^ W.primeFactors.card := by
  have h := prod_sq_le_pow_card W.primeFactors (fun p => p ^ W.factorization p) hs hpair
  rw [← Nat.prod_primeFactors_pow_factorization hW.ne'] at h
  exact h

/-- The empty product is automatic. Only the single-prime case needs a
separate hypothesis when the cardinality assumption is removed. -/
theorem primeFactors_sq_le_pow_card_of_single {W B : ℕ} (hW : 0 < W)
    (hsingle : W.primeFactors.card = 1 → W ^ 2 ≤ B)
    (hpair : ∀ p ∈ W.primeFactors, ∀ q ∈ W.primeFactors, p ≠ q →
      p ^ W.factorization p * q ^ W.factorization q ≤ B) :
    W ^ 2 ≤ B ^ W.primeFactors.card := by
  by_cases hs : 2 ≤ W.primeFactors.card
  · exact primeFactors_sq_le_pow_card hW hs hpair
  by_cases he : W.primeFactors.card = 1
  · rw [he, pow_one]
    exact hsingle he
  have hz : W.primeFactors = ∅ := card_eq_zero.mp (by omega)
  have hone := Nat.prod_primeFactors_pow_factorization hW.ne'
  rw [hz, prod_empty] at hone
  rw [hz, card_empty, pow_zero, hone, one_pow]

end Contribution.Erdos686Joint

namespace Contribution.Erdos686Joint

open Finset

private lemma prod_le_fixed_power {ι : Type*} {s : Finset ι} {f : ι → ℕ} {B : ℕ}
    (h : ∀ i ∈ s, f i ≤ B) : (∏ i ∈ s, f i) ≤ B ^ s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [prod_insert hi, card_insert_of_notMem hi, pow_succ']
    exact Nat.mul_le_mul (h i (by simp)) (ih fun j hj => h j (mem_insert_of_mem hj))

/-- Every large weight can be paired with a smaller one if enough small
weights are available. Otherwise the hypothesis bounds the entire product
by the square of the product of the small weights. -/
theorem prod_sq_le_pow_card_split {ι : Type*} (s : Finset ι) (f : ι → ℕ) {B Q : ℕ}
    (hB : 0 < B) (hmax : ∀ i ∈ s, f i ≤ Q)
    (hheavy : (∏ i ∈ s.filter (fun i => B < Q * f i), f i) ^ 2 ≤ ∏ i ∈ s, f i) :
    (∏ i ∈ s, f i) ^ 2 ≤ B ^ s.card := by
  classical
  let H := s.filter (fun i => B < Q * f i)
  let L := s.filter (fun i => ¬ B < Q * f i)
  have hcard : H.card + L.card = s.card :=
    card_filter_add_card_filter_not (s := s) (fun i => B < Q * f i)
  have hprod : (∏ i ∈ H, f i) * (∏ i ∈ L, f i) = ∏ i ∈ s, f i :=
    prod_filter_mul_prod_filter_not s (fun i => B < Q * f i) f
  have hlow (i : ι) (hi : i ∈ L) : Q * f i ≤ B :=
    le_of_not_gt (mem_filter.mp hi).2
  have hsq (T : Finset ι) (ht : T ⊆ L) : (∏ i ∈ T, f i) ^ 2 ≤ B ^ T.card := by
    rw [← prod_pow]
    apply prod_le_fixed_power
    intro i hi
    rw [sq]
    exact (Nat.mul_le_mul_right _ (hmax i (mem_filter.mp (ht hi)).1)).trans (hlow i (ht hi))
  change (∏ i ∈ H, f i) ^ 2 ≤ ∏ i ∈ s, f i at hheavy
  rw [← hprod] at hheavy ⊢
  rw [← hcard]
  by_cases h : H.card ≤ L.card
  · obtain ⟨T, ht, he⟩ := exists_subset_card_eq h
    have hH : (∏ i ∈ H, f i) ≤ Q ^ T.card := by
      rw [he]
      exact prod_le_fixed_power fun i hi => hmax i (mem_filter.mp hi).1
    have hT : (∏ i ∈ T, Q * f i) ≤ B ^ T.card :=
      prod_le_fixed_power fun i hi => hlow i (ht hi)
    rw [prod_mul_distrib, prod_const] at hT
    have hp := (Nat.mul_le_mul_right _ hH).trans hT
    have heq : H.card + L.card = (L \ T).card + T.card * 2 := by
      rw [card_sdiff_of_subset ht]
      omega
    have hsplit : (∏ i ∈ L \ T, f i) * (∏ i ∈ T, f i) = ∏ i ∈ L, f i :=
      prod_sdiff ht
    rw [← hsplit, mul_left_comm, mul_pow, heq, pow_add, pow_mul]
    exact Nat.mul_le_mul (hsq _ sdiff_subset) (Nat.pow_le_pow_left hp 2)
  · have hbal : (∏ i ∈ H, f i) ≤ ∏ i ∈ L, f i := by
      by_cases hz : (∏ i ∈ H, f i) = 0
      · rw [hz]
        exact Nat.zero_le _
      rw [sq] at hheavy
      exact Nat.le_of_mul_le_mul_left hheavy (Nat.pos_of_ne_zero hz)
    have hp : (∏ i ∈ H, f i) * (∏ i ∈ L, f i) ≤ B ^ L.card := by
      refine (Nat.mul_le_mul_right _ hbal).trans ?_
      rw [← sq]
      exact hsq L (Subset.refl _)
    refine (Nat.pow_le_pow_left hp 2).trans ?_
    rw [← pow_mul]
    exact Nat.pow_le_pow_right hB (by omega)

/-- For a subset of the prime divisors, the corresponding full prime powers
are pairwise coprime. Individual divisibility therefore implies joint divisibility. -/
theorem prod_primePowers_dvd {W Z : ℕ} {s : Finset ℕ} (hs : s ⊆ W.primeFactors)
    (hd : ∀ p ∈ s, p ^ W.factorization p ∣ Z) :
    (∏ p ∈ s, p ^ W.factorization p) ∣ Z := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p s hp ih =>
    rw [prod_insert hp]
    have hs' : s ⊆ W.primeFactors := fun _ h => hs (mem_insert_of_mem h)
    refine Nat.Coprime.mul_dvd_of_dvd_of_dvd ?_ (hd p (mem_insert_self _ _))
      (ih hs' fun q hq => hd q (mem_insert_of_mem hq))
    apply Nat.coprime_prod_right_iff.mpr
    intro q hq
    exact Nat.coprime_pow_primes _ _
      (Nat.prime_of_mem_primeFactors (hs (mem_insert_self _ _)))
      (Nat.prime_of_mem_primeFactors (hs' hq)) (by intro h; exact hp (h ▸ hq))

end Contribution.Erdos686Joint

namespace Contribution.Erdos686Joint

open Finset
open Contribution.Erdos686FourInverse Contribution.Erdos686FourGap
open Contribution.Erdos686FourDeterminant Contribution.CrossRatio686

def cap (k d : ℕ) := 3*k^2*d/2

theorem cap_pos {k d : ℕ} (hk : 2 ≤ k) (hd : k ≤ d) : 0 < cap k d := by
  have hk0 : 0 < k := by omega
  have he : 0 < 3*k^2 := by positivity
  unfold cap
  nlinarith [Nat.mul_le_mul_right d (show 1 ≤ 3*k^2 by omega), Nat.div_add_mod (3*k^2*d) 2,
    Nat.mod_lt (3*k^2*d) (by decide : 0 < 2)]

/-- The denominator of any reduced cross-block fraction exceeds 1000.
The powers in the rational certificates are tested by kernel reduction. -/
theorem wide_cofactor {k n d i j q : ℕ} (hk : 3 ≤ k) (hu : k ≤ 1000)
    (hn : 3*10^13 < n) (h : ratio k (n+d) n)
    (hx : Match k d n q i j) : 1000*q < n+i := by
  have he := (ratio_iff k (n+d) n).mp h
  rw [← Contribution.Erdos686FourLattice.block_eq,
    ← Contribution.Erdos686FourLattice.block_eq] at he
  obtain ⟨a,b,c,e,hb,_⟩ := all_brackets hk hu
  obtain ⟨_,hi,_,hj,hx,hy⟩ := hx
  exact cofactor hb (by omega) hi hj he hx hy

theorem large_regime {k n d : ℕ} (hk : 3 ≤ k) (hu : k ≤ 1000)
    (hd : k ≤ d) (hn : 3*10^13 < n) (h : ratio k (n+d) n) :
    k^2 ≤ n ∧ k^2 ≤ d := by
  have hs : k^2 ≤ n := (Nat.pow_le_pow_left hu 2).trans (by omega)
  have he := (unit_strip (by omega) (show n+k ≤ n+d by omega) h hs).2
  rw [show 2*(n+d)+k=2*n+k+2*d by ring] at he
  have hv := upper_from_power (by omega) he
  rw [mul_assoc] at hv
  exact ⟨hs,(Nat.pow_le_pow_left hu 2).trans (by
    have := Nat.mul_le_mul_right d hu
    omega)⟩

private theorem ordered_pair {k n d q r i j u v : ℕ} (hk : 3 ≤ k) (hu : k ≤ 1000)
    (hd : k ≤ d) (hn : 3*10^13 < n) (h : ratio k (n+d) n)
    (hx : Match k d n q i j) (hy : Match k d n r u v)
    (hb : 3*k^2*d < 2*(q*r)) (hord : i < u) : False := by
  have hs := large_regime hk hu hd hn h
  obtain ⟨_,_,he⟩ := slope_strict (by omega) hd h hs hx hy hb hord
  obtain ⟨hi,hik,hj,hjk,_,_⟩ := hx
  let z := d+j-i
  have hz : n+d+j = n+i+z := by unfold z; omega
  rw [hz] at he
  have hdiv : n+i = (u-i)*z := by
    rw [add_mul, one_mul, mul_add _ (n+i) z] at he
    omega
  have hq : z ∣ n+i := by rw [hdiv]; exact dvd_mul_left _ _
  have hx' : Match k d n z i j :=
    ⟨hi,hik,hj,hjk,hq,by rw [hz]; exact dvd_add hq (dvd_refl z)⟩
  have hc := wide_cofactor hk hu hn h hx'
  have hv := Nat.mul_le_mul_right z (show u-i ≤ 1000 by have := hy.2.1; omega)
  omega

/-- Two coprime matches cannot be exceptional anywhere in this range. -/
theorem pair_bound {k n d q r i j u v : ℕ} (hk : 3 ≤ k) (hu : k ≤ 1000)
    (hd : k ≤ d) (hn : 3*10^13 < n) (h : ratio k (n+d) n)
    (hx : Match k d n q i j) (hy : Match k d n r u v)
    (hc : Nat.Coprime q r) : q*r ≤ cap k d := by
  by_contra! hbig
  unfold cap at hbig
  have hb : 3*k^2*d < 2*(q*r) := by omega
  have hne := distinct_rows (by omega) hd h (large_regime hk hu hd hn h) hx hy hb hc
  rcases hne.lt_or_gt with hlo|hhi
  · exact ordered_pair hk hu hd hn h hx hy hb hlo
  · rw [mul_comm q r] at hb
    exact ordered_pair hk hu hd hn h hy hx hb hhi

theorem weight_pos {k : ℕ} (hk : 2 ≤ k) (n : ℕ) : 0 < weight k n :=
  Nat.mul_pos (by omega) (Nat.choose_pos (by omega))

theorem factor_match {k n d p : ℕ} (hk : 2 ≤ k) (h : ratio k (n+d) n)
    (hp : p ∈ (weight k n).primeFactors) :
    ∃ i j, Match k d n (p^(weight k n).factorization p) i j := by
  have hp' := (Nat.mem_primeFactors.mp hp).1
  exact weighted_match (by omega) (weight_dvd h) hp'
    ((hp'.pow_dvd_iff_le_factorization (weight_pos hk n).ne').mpr le_rfl)

theorem power_pair {k n d p r : ℕ} (hk : 3 ≤ k) (hu : k ≤ 1000)
    (hd : k ≤ d) (hn : 3*10^13 < n) (h : ratio k (n+d) n)
    (hp : p ∈ (weight k n).primeFactors) (hr : r ∈ (weight k n).primeFactors)
    (hne : p ≠ r) :
    p^(weight k n).factorization p * r^(weight k n).factorization r ≤ cap k d := by
  obtain ⟨i,j,hx⟩ := factor_match (by omega) h hp
  obtain ⟨u,v,hy⟩ := factor_match (by omega) h hr
  have hc := (Nat.coprime_primes (Nat.mem_primeFactors.mp hp).1
    (Nat.mem_primeFactors.mp hr).1).mpr hne
  exact pair_bound hk hu hd hn h hx hy (hc.pow _ _)

end Contribution.Erdos686Joint

namespace Contribution.Erdos686Joint

open Finset
open Contribution.Erdos686FourInverse Contribution.Erdos686FourGap
open Contribution.Erdos686FourLattice Contribution.Erdos686FourDeterminant

/-- The selected prime powers above the threshold determined by any fixed
match divide a product of two neighboring differences, simultaneously. -/
theorem cluster {k n d Q i j : ℕ} (hk : 2 ≤ k) (hd : k ≤ d)
    (h : ratio k (n+d) n) (hreg : k^2 ≤ n ∧ k^2 ≤ d) (hx : Match k d n Q i j)
    (s : Finset ℕ) (hs : s ⊆ (weight k n).primeFactors) :
    (∏ p ∈ s.filter (fun p => cap k d < Q * p ^ (weight k n).factorization p),
      p ^ (weight k n).factorization p) ∣ adjacent k i (d+j-i) := by
  refine prod_primePowers_dvd (fun _ hp => hs (mem_filter.mp hp).1) ?_
  intro p hp
  obtain ⟨hp',hb⟩ := mem_filter.mp hp
  obtain ⟨u,v,hy⟩ := factor_match hk h (hs hp')
  exact neighbor_dvd hk hd h hreg hx hy (by unfold cap at hb; omega)

/-- A support bound also holds after discarding arbitrary primes,
provided the product of those retained still reaches the indicated size. -/
theorem selected_bound {k n d : ℕ} (hk : 2 ≤ k) (hd : k ≤ d)
    (h : ratio k (n+d) n) (hreg : k^2 ≤ n ∧ k^2 ≤ d)
    (s : Finset ℕ) (hs : s ⊆ (weight k n).primeFactors)
    (hm : (d+k)^4 ≤ ∏ p ∈ s, p^(weight k n).factorization p) :
    (∏ p ∈ s, p^(weight k n).factorization p)^2 ≤ (cap k d)^s.card := by
  rcases s.eq_empty_or_nonempty with h0|hne
  · simp [h0]
  obtain ⟨p,hp,hmax⟩ := exists_max_image s (fun p => p^(weight k n).factorization p) hne
  obtain ⟨i,j,hx⟩ := factor_match hk h (hs hp)
  apply prod_sq_le_pow_card_split s _ (cap_pos hk hd) hmax
  obtain ⟨hpos,hub⟩ := adjacent_bounds hd hx
  have hc := (Nat.le_of_dvd hpos (cluster hk hd h hreg hx s hs)).trans hub
  refine (Nat.pow_le_pow_left hc 2).trans ?_
  rw [← pow_mul]
  exact hm

private theorem scale {k n d : ℕ} (hk : 2 ≤ k) (hd : k ≤ d)
    (h : ratio k (n+d) n) : k*d ≤ 2*(n+k) := by
  simpa only [Nat.add_sub_cancel_left] using
    scale_bound hk (show n+k ≤ n+d by omega) ((ratio_iff _ _ _).mp h)

/-- When d reaches k², the entire weight is large enough to absorb the
square of the exceptional product. -/
theorem enough_weight {k n d : ℕ} (hk : 8 ≤ k) (hd : k ≤ d)
    (h : ratio k (n+d) n) (hg : k^2 ≤ d) : (d+k)^4 ≤ weight k n := by
  have h18 : 18 ≤ d := (show 18 ≤ 8^2 by decide).trans ((Nat.pow_le_pow_left hk 2).trans hg)
  have he : 3^k * 2^4 ≤ d^(k-4) := by
    calc
      _ ≤ 3^(2*(k-4)) * 2^(k-4) :=
        Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (by omega))
          (Nat.pow_le_pow_right (by decide) (by omega))
      _ = 18^(k-4) := by rw [pow_mul, ← mul_pow]; norm_num
      _ ≤ _ := Nat.pow_le_pow_left h18 _
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 3^k by positivity)
  calc
    _ ≤ 3^k * (2*d)^4 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
    _ = 3^k * 2^4 * d^4 := by rw [mul_pow, mul_assoc]
    _ ≤ d^(k-4)*d^4 := Nat.mul_le_mul_right _ he
    _ = d^k := by rw [← pow_add, Nat.sub_add_cancel (by omega)]
    _ ≤ k*d^k := Nat.le_mul_of_pos_left _ (by omega)
    _ ≤ _ := weight_lower (by omega) hd h (by omega)

private theorem short_gap {k n d : ℕ} (hk : 8 ≤ k) (hd : k ≤ d)
    (h : ratio k (n+d) n) (hg : d < k^2) :
    (weight k n)^2 ≤ (cap k d)^(weight k n).primeFactors.card := by
  let W := weight k n
  have hW : W ≠ 0 := (weight_pos (by omega) n).ne'
  have he : (d+k)^2 ≤ cap k d := by
    unfold cap
    apply (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr
    nlinarith only [Nat.mul_le_mul_right d hg.le, Nat.mul_le_mul_right k hd,
      Nat.mul_le_mul_right (k*d) hk, Nat.zero_le (k*d)]
  unfold W at hW
  conv_lhs => rw [Nat.prod_primeFactors_pow_factorization hW, ← prod_pow]
  have hh {s : Finset ℕ} {f : ℕ → ℕ} {B : ℕ}
      (hl : ∀ i ∈ s, f i ≤ B) : (∏ i ∈ s, f i) ≤ B ^ s.card := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [prod_insert ha, card_insert_of_notMem ha, pow_succ']
      exact Nat.mul_le_mul (hl a (by simp)) (ih fun i hi => hl i (mem_insert_of_mem hi))
  apply hh
  intro p hp
  obtain ⟨i,j,hx⟩ := factor_match (by omega) h hp
  exact (Nat.pow_le_pow_left ((hx.divisor_le hd).trans (Nat.sub_le _ _)) 2).trans he

theorem long_length {k n d : ℕ} (hk : 8 ≤ k) (hd : k ≤ d)
    (h : ratio k (n+d) n) :
    (weight k n)^2 ≤ (cap k d)^(weight k n).primeFactors.card := by
  rcases lt_or_ge d (k^2) with hsmall|hg
  · exact short_gap hk hd h hsmall
  have hs : k^2 ≤ n := by
    nlinarith only [scale (by omega) hd h,Nat.mul_le_mul_left k hg,
      Nat.mul_le_mul_right (k^2) hk,Nat.mul_le_mul_right k hk,Nat.zero_le k]
  have hw := enough_weight hk hd h hg
  have hW := (weight_pos (by omega : 2 ≤ k) n).ne'
  have hm := Nat.prod_primeFactors_pow_factorization hW
  have he := selected_bound (by omega) hd h ⟨hs,hg⟩ (weight k n).primeFactors
    (Finset.Subset.refl _) (by rwa [← hm])
  rwa [← hm] at he

theorem two_primes {k n d : ℕ} (hk : 3 ≤ k) (hd : k ≤ d) (hg : 9 ≤ d)
    (h : ratio k (n+d) n) : 2 ≤ (weight k n).primeFactors.card := by
  have hw := weight_lower (by omega) hd h (by omega)
  have hf : 2*d < weight k n := by
    apply Nat.lt_of_mul_lt_mul_left (a := 3^k)
    apply lt_of_lt_of_le _ hw
    have hg' : 0 < d := by omega
    have hp : 3^k * 2 < k*d^(k-1) := by
      calc
        _ ≤ 3^(2*(k-1)) * 2 := Nat.mul_le_mul_right _
          (Nat.pow_le_pow_right (by decide) (by omega))
        _ ≤ d^(k-1)*2 := by rw [pow_mul]; exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hg _)
        _ < _ := by rw [mul_comm k]; exact Nat.mul_lt_mul_of_pos_left hk (by positivity)
    have hs := Nat.mul_lt_mul_of_pos_right hp hg'
    rw [mul_assoc k, ← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ k), mul_assoc] at hs
    exact hs
  have hW := (weight_pos (by omega : 2 ≤ k) n).ne'
  have he := Nat.prod_primeFactors_pow_factorization hW
  by_contra! hsmall
  rcases (weight k n).primeFactors.eq_empty_or_nonempty with h0|hne
  · rw [h0,prod_empty] at he
    omega
  obtain ⟨p,hp⟩ := card_eq_one.mp (show (weight k n).primeFactors.card = 1 by
    have := card_pos.mpr hne
    omega)
  have hmem : p ∈ (weight k n).primeFactors := by rw [hp]; simp
  obtain ⟨i,j,hx⟩ := factor_match (by omega) h hmem
  rw [hp, prod_singleton] at he
  have hle := hx.divisor_le hd
  omega

theorem small_length {k n d : ℕ} (hk : 2 ≤ k) (hu : k ≤ 7) (hd : k ≤ d)
    (h : ratio k (n+d) n) : 3 ≤ k ∧ 3*10^13 < n := by
  have hm : n+k ≤ n+d := by omega
  have h3 : 3 ≤ k := by
    by_contra! hz
    obtain rfl : k = 2 := by omega
    exact Length2.no_ratio_four _ _ h
  refine ⟨h3, ?_⟩
  by_contra! hn
  have hs : n ≤ 10^30 := by omega
  interval_cases k
  · exact Length3.no_ratio_four _ _ hm hs h
  · exact Length4.no_ratio_four _ _ hm h
  · exact Length5.no_ratio_four _ _ hm hs h
  · exact Length6.no_ratio_four _ _ hm h
  · exact Length7.no_ratio_four _ _ hm hs h

/-- Every disjoint ratio-four witness obeys the simultaneous bound.
There is no cutoff on k, d or n, and no exceptional-pair hypothesis. -/
theorem joint_bound {k n d : ℕ} (hk : 2 ≤ k) (hd : k ≤ d)
    (h : ratio k (n+d) n) :
    (weight k n)^2 ≤ (cap k d)^(weight k n).primeFactors.card := by
  rcases le_or_gt k 7 with hu|hl
  · obtain ⟨hk3,hn⟩ := small_length hk hu hd h
    have hreg := large_regime hk3 (by omega) hd hn h
    have hg : 9 ≤ d := (Nat.pow_le_pow_left hk3 2).trans hreg.2
    exact primeFactors_sq_le_pow_card (weight_pos hk n) (two_primes hk3 hd hg h)
      (fun _ hp _ hr hne => power_pair hk3 (by omega) hd hn h hp hr hne)
  exact long_length hl hd h

end Contribution.Erdos686Joint

namespace Contribution.Erdos686FourGap
open Finset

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

end Contribution.Erdos686FourGap

namespace Contribution.Erdos686Joint
open Finset
open Contribution.Erdos686FourInverse Contribution.Erdos686FourGap
open Contribution.Erdos686FourDeterminant

/-- Count a prime once if its full power in W exceeds the block length.
This condition on the power does not require the prime itself to exceed k. -/
def active (k n : ℕ) : Finset ℕ :=
  (weight k n).primeFactors.filter (fun p => k < p^(weight k n).factorization p)

def retained (k n : ℕ) : ℕ :=
  ∏ p ∈ active k n, p^(weight k n).factorization p

theorem strip_small_powers {k n : ℕ} (hk : 2 ≤ k) :
    weight k n ≤ 4^k * retained k n := by
  let W := weight k n
  let f := fun p : ℕ => p^W.factorization p
  let small := W.primeFactors.filter (fun p => ¬ k < f p)
  have he : retained k n * (∏ p ∈ small, f p) = W :=
    (prod_filter_mul_prod_filter_not W.primeFactors (fun p => k < f p) f).trans
      (Nat.prod_primeFactors_pow_factorization (weight_pos hk n).ne').symm
  have hd : (∏ p ∈ small, f p) ∣ Nat.lcmUpto k := by
    refine prod_primePowers_dvd (W := W) (s := small) (fun _ hp => (mem_filter.mp hp).1) ?_
    intro p hp
    obtain ⟨hm,hu⟩ := mem_filter.mp hp
    have hl := pow_pos (Nat.prime_of_mem_primeFactors hm).pos (W.factorization p)
    exact Finset.dvd_lcm (f := id) (mem_Icc.mpr ⟨hl, le_of_not_gt hu⟩)
  have hu := (Nat.le_of_dvd (Nat.lcmUpto_pos k) hd).trans (lcm_bound k)
  change W ≤ _
  rw [← he, mul_comm (retained k n)]
  exact Nat.mul_le_mul_right _ hu

theorem retained_lower {k n d : ℕ} (hk : 8 ≤ k) (hd : k ≤ d)
    (h : ratio k (n+d) n) : d^k ≤ 12^k * retained k n := by
  calc
    _ ≤ k*d^k := Nat.le_mul_of_pos_left _ (by omega)
    _ ≤ 3^k * weight k n := weight_lower (by omega) hd h (by omega)
    _ ≤ 3^k * (4^k * retained k n) :=
      Nat.mul_le_mul_left _ (strip_small_powers (by omega))
    _ = _ := by rw [← mul_assoc, ← mul_pow]; norm_num

theorem retained_large {k n d : ℕ} (hk : 8 ≤ k) (hd : k ≤ d)
    (h : ratio k (n+d) n) (hg : 288 ≤ d) : (d+k)^4 ≤ retained k n := by
  have he : 12^k * 2^4 ≤ d^(k-4) := by
    calc
      _ ≤ 12^(2*(k-4)) * 2^(k-4) :=
        Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (by omega))
          (Nat.pow_le_pow_right (by decide) (by omega))
      _ = 288^(k-4) := by rw [pow_mul, ← mul_pow]; norm_num
      _ ≤ _ := Nat.pow_le_pow_left hg _
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 12^k by positivity)
  calc
    _ ≤ 12^k * (2*d)^4 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
    _ = 12^k * 2^4 * d^4 := by rw [mul_pow, mul_assoc]
    _ ≤ d^(k-4)*d^4 := Nat.mul_le_mul_right _ he
    _ = d^k := by rw [← pow_add, Nat.sub_add_cancel (by omega)]
    _ ≤ _ := retained_lower hk hd h

/-- Uniform inequality for the number of large prime powers. -/
theorem active_bound {k n d : ℕ} (hk : 8 ≤ k) (hd : k ≤ d)
    (h : ratio k (n+d) n) (hg : k^2 ≤ d) (hg' : 288 ≤ d) :
    d^(2*k) ≤ 144^k * (cap k d)^(active k n).card := by
  have hm := scale_bound (by omega) (show n+k ≤ n+d by omega) ((ratio_iff _ _ _).mp h)
  rw [Nat.add_sub_cancel_left] at hm
  have hs : k^2 ≤ n := by
    nlinarith only [hm,Nat.mul_le_mul_left k hg,
      Nat.mul_le_mul_right (k^2) hk,Nat.mul_le_mul_right k hk,Nat.zero_le k]
  have ht : (retained k n)^2 ≤ (cap k d)^(active k n).card :=
    selected_bound (by omega) hd h ⟨hs,hg⟩ _ (filter_subset _ _) (retained_large hk hd h hg')
  calc
    _ = (d^k)^2 := by rw [← pow_mul, mul_comm k]
    _ ≤ (12^k * retained k n)^2 := Nat.pow_le_pow_left (retained_lower hk hd h) 2
    _ = 144^k * (retained k n)^2 := by
      rw [mul_pow, ← pow_mul, mul_comm k, pow_mul]; norm_num
    _ ≤ _ := Nat.mul_le_mul_left _ ht

/-- When the gap exceeds 216 k², the number of distinct primes with
a full prime power above k strictly exceeds the length. -/
theorem active_gt_length {k n d : ℕ} (hk : 8 ≤ k) (hd : k ≤ d)
    (h : ratio k (n+d) n) (hg : 216*k^2 < d) : k < (active k n).card := by
  have h8 := Nat.pow_le_pow_left hk 2
  have hu := active_bound hk hd h (by omega) (by omega)
  by_contra! hsmall
  have hh : (d^2)^k ≤ (144 * cap k d)^k := by
    rw [← pow_mul,mul_pow]
    exact hu.trans (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_right (cap_pos (by omega) hd) hsmall))
  have he := (Nat.pow_le_pow_iff_left (by omega : k ≠ 0)).mp hh
  unfold cap at he
  nlinarith only [he, Nat.div_mul_le_self (3*k^2*d) 2,
    Nat.mul_lt_mul_of_pos_right hg (show 0 < d by omega)]

/-- An arbitrary deficit of r from 2k distinct large prime powers forces
an explicit bound on d^r. -/
theorem deficit {k n d r : ℕ} (hk : 8 ≤ k) (hd : k ≤ d)
    (h : ratio k (n+d) n) (hg : k^2 ≤ d) (hg' : 288 ≤ d)
    (hr : (active k n).card + r ≤ 2*k) :
    d^r ≤ 144^k * (2*k^2)^(2*k-r) := by
  have hcap : cap k d ≤ 2*k^2*d := by
    unfold cap
    apply le_of_mul_le_mul_right _ (by decide : 0 < (2 : ℕ))
    nlinarith only [Nat.div_mul_le_self (3*k^2*d) 2,Nat.zero_le (k^2*d)]
  apply Nat.le_of_mul_le_mul_right _ (pow_pos (show 0 < d by omega) (2*k-r))
  calc
    _ = d^(2*k) := by rw [← pow_add,show r+(2*k-r)=2*k by omega]
    _ ≤ _ := active_bound hk hd h hg hg'
    _ ≤ 144^k * (2*k^2*d)^(2*k-r) := by
      apply Nat.mul_le_mul_left
      exact (Nat.pow_le_pow_right (cap_pos (by omega) hd)
        (show (active k n).card ≤ 2*k-r by omega)).trans (Nat.pow_le_pow_left hcap _)
    _ = _ := by rw [mul_pow, mul_assoc]

end Contribution.Erdos686Joint

namespace Contribution.Erdos686Joint
open Finset
open Contribution.Erdos686FourInverse Contribution.Erdos686FourGap
open Contribution.Erdos686FourDeterminant

/-- All pairs of positions whose terms have a common divisor greater than k. -/
def links (k n d : ℕ) : Finset (ℕ × ℕ) :=
  ((Icc 1 k) ×ˢ (Icc 1 k)).filter (fun x => k < Nat.gcd (n+x.1) (n+d+x.2))

private theorem coprime_dvd {ι : Type*} {s : Finset ι} {f : ι → ℕ} {Z : ℕ}
    (hp : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Nat.Coprime (f i) (f j))
    (hd : ∀ i ∈ s, f i ∣ Z) : (∏ i ∈ s, f i) ∣ Z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [prod_insert ha]
    have hm : ∀ i ∈ s, i ∈ insert a s := fun i hi => mem_insert_of_mem hi
    have hc : Nat.Coprime (f a) (∏ i ∈ s, f i) := by
      apply Nat.coprime_prod_right_iff.mpr
      exact fun i hi => hp _ (mem_insert_self _ _) i (hm i hi) (by intro h; exact ha (h ▸ hi))
    exact hc.mul_dvd_of_dvd_of_dvd (hd _ (mem_insert_self _ _))
      (ih (fun i hi j hj => hp i (hm i hi) j (hm j hj)) (fun i hi => hd i (hm i hi)))

/-- The factors may be composite. In particular, different primes meeting
at the same position can be treated as one factor. -/
theorem packed_bound {ι : Type*} (s : Finset ι) (f : ι → ℕ)
    {k n d : ℕ} (hk : 2 ≤ k) (hd : k ≤ d) (h : ratio k (n+d) n)
    (hreg : k^2 ≤ n ∧ k^2 ≤ d)
    (hm : ∀ x ∈ s, ∃ i j, Match k d n (f x) i j)
    (hp : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → Nat.Coprime (f x) (f y))
    (hl : (d+k)^4 ≤ ∏ x ∈ s, f x) :
    (∏ x ∈ s, f x)^2 ≤ (cap k d)^s.card := by
  rcases s.eq_empty_or_nonempty with h0|hne
  · simp [h0]
  obtain ⟨x,hx,hmax⟩ := exists_max_image s f hne
  obtain ⟨i,j,hij⟩ := hm x hx
  apply prod_sq_le_pow_card_split s f (cap_pos hk hd) hmax
  let H := s.filter (fun y => cap k d < f x * f y)
  have hc : (∏ y ∈ H, f y) ∣ adjacent k i (d+j-i) := by
    refine coprime_dvd (fun u hu v hv => hp u (mem_filter.mp hu).1 v (mem_filter.mp hv).1) ?_
    intro y hy
    obtain ⟨hy',hb⟩ := mem_filter.mp hy
    obtain ⟨u,v,hy''⟩ := hm y hy'
    exact neighbor_dvd hk hd h hreg hij hy'' (by unfold cap at hb; omega)
  obtain ⟨hpos,hub⟩ := adjacent_bounds hd hij
  refine (Nat.pow_le_pow_left ((Nat.le_of_dvd hpos hc).trans hub) 2).trans ?_
  rw [← pow_mul]
  exact hl

/-- Group the prime powers by the pair of positions they divide. -/
theorem links_bound {k n d : ℕ} (hk : 8 ≤ k) (hd : k ≤ d)
    (h : ratio k (n+d) n) (hg : k^2 ≤ d) (hg' : 288 ≤ d) :
    d^(2*k) ≤ 144^k * (cap k d)^(links k n d).card := by
  classical
  have hm := scale_bound (by omega) (show n+k ≤ n+d by omega) ((ratio_iff _ _ _).mp h)
  rw [Nat.add_sub_cancel_left] at hm
  have hs : k^2 ≤ n := by
    nlinarith only [hm,Nat.mul_le_mul_left k hg,
      Nat.mul_le_mul_right (k^2) hk,Nat.mul_le_mul_right k hk,Nat.zero_le k]
  let S := active k n
  let f := fun p : ℕ => p ^ (weight k n).factorization p
  have hp : ∀ p ∈ S, p ∈ (weight k n).primeFactors := fun p hp => (mem_filter.mp hp).1
  have hmap : ∀ p ∈ S, ∃ e : ℕ × ℕ, e ∈ links k n d ∧ Match k d n (f p) e.1 e.2 := by
    intro p hp'
    obtain ⟨i,j,hx⟩ := factor_match (by omega) h (hp p hp')
    refine ⟨(i,j),?_,hx⟩
    obtain ⟨hi,hik,hj,hjk,ha,hb⟩ := hx
    have hpos : 0 < Nat.gcd (n+i) (n+d+j) := Nat.gcd_pos_of_pos_left _ (by omega)
    exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_Icc.mpr ⟨hi,hik⟩,mem_Icc.mpr ⟨hj,hjk⟩⟩,
      lt_of_lt_of_le (mem_filter.mp hp').2 (Nat.le_of_dvd hpos (Nat.dvd_gcd ha hb))⟩
  choose! g hgmem hgmatch using hmap
  let fiber := fun e => S.filter (fun p => g p = e)
  let F := fun e => ∏ p ∈ fiber e, f p
  have hprod : (∏ e ∈ links k n d, F e) = retained k n :=
    prod_fiberwise_of_maps_to hgmem f
  have hp' : ∀ e, fiber e ⊆ (weight k n).primeFactors :=
    fun e _ h' => hp _ (mem_filter.mp h').1
  have hcell : ∀ e ∈ links k n d, ∃ i j, Match k d n (F e) i j := by
    intro e he
    obtain ⟨hi,hj⟩ := mem_product.mp (mem_filter.mp he).1
    have hb : ∀ p ∈ fiber e, Match k d n (f p) e.1 e.2 := by
      intro p hp''
      obtain ⟨h1,h2⟩ := mem_filter.mp hp''
      rw [← h2]
      exact hgmatch p h1
    exact ⟨e.1,e.2,(mem_Icc.mp hi).1,(mem_Icc.mp hi).2,(mem_Icc.mp hj).1,(mem_Icc.mp hj).2,
      prod_primePowers_dvd (hp' e) (fun p h' => (hb p h').2.2.2.2.1),
      prod_primePowers_dvd (hp' e) (fun p h' => (hb p h').2.2.2.2.2)⟩
  have hcop : ∀ x ∈ links k n d, ∀ y ∈ links k n d, x ≠ y → Nat.Coprime (F x) (F y) := by
    intro x _ y _ hxy
    apply Nat.coprime_prod_left_iff.mpr
    intro p hx
    apply Nat.coprime_prod_right_iff.mpr
    intro q hy
    apply Nat.coprime_pow_primes _ _ (Nat.prime_of_mem_primeFactors (hp' x hx))
      (Nat.prime_of_mem_primeFactors (hp' y hy))
    rintro rfl
    exact hxy ((mem_filter.mp hx).2.symm.trans (mem_filter.mp hy).2)
  have hc := packed_bound (links k n d) F (by omega) hd h ⟨hs,hg⟩ hcell hcop
    (by rw [hprod]; exact retained_large hk hd h hg')
  rw [hprod] at hc
  calc
    _ = (d^k)^2 := by rw [← pow_mul, mul_comm k]
    _ ≤ (12^k * retained k n)^2 := Nat.pow_le_pow_left (retained_lower hk hd h) 2
    _ = 144^k * (retained k n)^2 := by
      rw [mul_pow, ← pow_mul, mul_comm k, pow_mul]; norm_num
    _ ≤ _ := Nat.mul_le_mul_left _ hc

/-- A witness has strictly more than k distinct pairs of terms sharing
a divisor greater than the length, even after grouping coincident primes. -/
theorem links_gt_length {k n d : ℕ} (hk : 8 ≤ k) (hd : k ≤ d)
    (h : ratio k (n+d) n) (hg : 216*k^2 < d) : k < (links k n d).card := by
  have h8 := Nat.pow_le_pow_left hk 2
  have hu := links_bound hk hd h (by omega) (by omega)
  by_contra! hsmall
  have hh : (d^2)^k ≤ (144 * cap k d)^k := by
    rw [← pow_mul,mul_pow]
    exact hu.trans (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_right (cap_pos (by omega) hd) hsmall))
  have he := (Nat.pow_le_pow_iff_left (by omega : k ≠ 0)).mp hh
  unfold cap at he
  nlinarith only [he, Nat.div_mul_le_self (3*k^2*d) 2,
    Nat.mul_lt_mul_of_pos_right hg (show 0 < d by omega)]

end Contribution.Erdos686Joint

namespace Contribution.Erdos686Joint
open Finset
open Contribution.Erdos686FourInverse

/-- Beyond this cutoff at least 2k different index pairs have gcd above k. -/
theorem twice_length {k n d : ℕ} (hk : 8 ≤ k) (hd : k ≤ d)
    (h : ratio k (n+d) n) (hg : 144^k * (2*k^2)^(2*k-1) < d) :
    2*k ≤ (links k n d).card := by
  have h1 : 0 < k := by omega
  have hs : k^2 ≤ d := by
    have hl := Nat.pow_le_pow_right (show 0 < 2*k^2 by positivity)
      (by omega : 1 ≤ 2*k-1)
    rw [pow_one] at hl
    have ht := Nat.le_mul_of_pos_left ((2*k^2)^(2*k-1)) (show 0 < 144^k by positivity)
    omega
  have he : 288 ≤ d := by
    have hm := Nat.pow_le_pow_right (by decide : 0 < 144) (by omega : 2 ≤ k)
    have ht := Nat.le_mul_of_pos_right (144^k) (show 0 < (2*k^2)^(2*k-1) by positivity)
    omega
  have hu := links_bound hk hd h hs he
  by_contra! hsmall
  have hcap : cap k d ≤ 2*k^2*d := by
    unfold cap
    apply le_of_mul_le_mul_right _ (by decide : 0 < (2 : ℕ))
    nlinarith only [Nat.div_mul_le_self (3*k^2*d) 2,Nat.zero_le (k^2*d)]
  have h0 : 0 < d := by omega
  have hh : d^(2*k) < d^(2*k) := calc
    _ ≤ _ := hu
    _ ≤ 144^k * (2*k^2*d)^(2*k-1) := Nat.mul_le_mul_left _
      ((Nat.pow_le_pow_right (cap_pos (by omega) hd)
        (show (links k n d).card ≤ 2*k-1 by omega)).trans (Nat.pow_le_pow_left hcap _))
    _ = 144^k * (2*k^2)^(2*k-1) * d^(2*k-1) := by rw [mul_pow, mul_assoc]
    _ < d * d^(2*k-1) := Nat.mul_lt_mul_of_pos_right hg (pow_pos h0 _)
    _ = _ := by rw [← pow_succ',Nat.sub_add_cancel (by omega)]
  exact hh.false

/-- Each pair has a different neighbor in the same row and a different
neighbor in the same column, within this very set. -/
def closedPairs (s : Finset (ℕ × ℕ)) : Prop :=
  ∀ x ∈ s, (∃ y ∈ s, y ≠ x ∧ y.1 = x.1) ∧ (∃ z ∈ s, z ≠ x ∧ z.2 = x.2)

private theorem loss {s : Finset (ℕ × ℕ)} {x : ℕ × ℕ} (hx : x ∈ s)
    (f : ℕ × ℕ → ℕ) (hu : ¬ ∃ y ∈ s, y ≠ x ∧ f y = f x) :
    ((s.erase x).image f).card < (s.image f).card := by
  apply card_lt_card
  refine (ssubset_iff_of_subset (image_mono f (erase_subset x s))).mpr
    ⟨f x,mem_image_of_mem f hx,?_⟩
  intro h
  obtain ⟨y,hy,he⟩ := mem_image.mp h
  exact hu ⟨y,(mem_erase.mp hy).2,(mem_erase.mp hy).1,he⟩

/-- Delete leaf edges until the nonempty 2-core remains. -/
theorem prune (s : Finset (ℕ × ℕ)) (hs : s.Nonempty)
    (hc : (s.image Prod.fst).card + (s.image Prod.snd).card ≤ s.card) :
    ∃ t ⊆ s, t.Nonempty ∧ closedPairs t := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases h : closedPairs s
    · exact ⟨s,Subset.refl _,hs,h⟩
    unfold closedPairs at h
    obtain ⟨x,hx⟩ := not_forall.mp h
    have hx' : x ∈ s := by by_contra hn; exact hx fun ha => (hn ha).elim
    have hf := card_pos.mpr (show (s.image Prod.fst).Nonempty from
      ⟨_,mem_image_of_mem Prod.fst hx'⟩)
    have hg := card_pos.mpr (show (s.image Prod.snd).Nonempty from
      ⟨_,mem_image_of_mem Prod.snd hx'⟩)
    have he := card_erase_of_mem hx'
    have hne : (s.erase x).Nonempty := card_pos.mp (by omega)
    have hd : ((s.erase x).image Prod.fst).card +
        ((s.erase x).image Prod.snd).card ≤ (s.erase x).card := by
      by_cases hr : ∃ y ∈ s, y ≠ x ∧ y.1 = x.1
      · have ht := loss hx' Prod.snd (fun hcol => hx (fun _ => ⟨hr,hcol⟩))
        have hu := card_le_card (image_mono Prod.fst (erase_subset x s))
        omega
      · have ht := loss hx' Prod.fst hr
        have hu := card_le_card (image_mono Prod.snd (erase_subset x s))
        omega
    obtain ⟨t,ht,ht',ht''⟩ := ih _ (erase_ssubset hx') hne hd
    exact ⟨t,Subset.trans ht (erase_subset x s),ht',ht''⟩

/-- Every sufficiently large gap forces a nonempty subsystem of pairs
with large gcds in which each represented index occurs at least twice. -/
theorem forced_core {k n d : ℕ} (hk : 8 ≤ k) (hd : k ≤ d)
    (h : ratio k (n+d) n) (hg : 144^k * (2*k^2)^(2*k-1) < d) :
    ∃ t ⊆ links k n d, t.Nonempty ∧ closedPairs t := by
  have hsize := twice_length hk hd h hg
  have h1 : (links k n d).image Prod.fst ⊆ Icc 1 k :=
    image_subset_iff.mpr fun _ hx => (mem_product.mp (mem_filter.mp hx).1).1
  have h2 : (links k n d).image Prod.snd ⊆ Icc 1 k :=
    image_subset_iff.mpr fun _ hx => (mem_product.mp (mem_filter.mp hx).1).2
  apply prune _ (card_pos.mp (by omega))
  have hl := card_le_card h1
  have hr := card_le_card h2
  rw [Nat.card_Icc] at hl hr
  omega

end Contribution.Erdos686Joint
