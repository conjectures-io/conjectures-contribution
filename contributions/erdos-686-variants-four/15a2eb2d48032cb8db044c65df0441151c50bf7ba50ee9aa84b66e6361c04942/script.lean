import Mathlib

namespace Contribution.Erdos686FourSixteen

private def block (n : ℕ) := (n+1)*(n+2)*(n+3)*(n+4)*(n+5)*(n+6)*(n+7)*(n+8)*(n+9)*(n+10)*(n+11)*(n+12)*(n+13)*(n+14)*(n+15)*(n+16)
private def approx (n : ℕ) := 4625088 + 7689712*n + 4756124*n^2 + 1508580*n^3 + 275281*n^4 + 30056*n^5 + 1938*n^6 + 68*n^7 + n^8
private def err (n : ℕ) := 468649119744 + 396906995712*n + 134409883648*n^2 + 23329226752*n^3 + 2195427328*n^4 + 106536960*n^5 + 2088960*n^6

private theorem identity (n : ℕ) : approx n ^ 2 = block n + err n := by
  unfold approx block err
  ring

private theorem block_mono : StrictMono block := by
  intro a b hab
  unfold block
  gcongr

private theorem err_mono : Monotone err := by
  intro a b hab
  unfold err
  gcongr

private theorem small_error (n : ℕ) (hn : 2560 ≤ n) : 2 * err n < approx n := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hn
  unfold err approx
  ring_nf
  omega

private theorem big_block (b : ℕ) (hb : 640 ≤ b) : 4*block (4*b+3) < block (5*b) := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hb
  unfold block
  ring_nf
  omega

private theorem big_err (b : ℕ) (hb : 640 ≤ b) : err (5*b) < 4*err (4*b) := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hb
  unfold err
  ring_nf
  omega

private theorem large_exclusion (n m : ℕ) (hn : 2560 ≤ n) : block m ≠ 4*block n := by
  intro h
  let b := n/4
  have hnb : 4*b ≤ n := by dsimp [b]; omega
  have hnb' : n ≤ 4*b+3 := by dsimp [b]; omega
  have hb : 640 ≤ b := by dsimp [b]; omega
  have hm : m < 5*b := by
    apply block_mono.lt_iff_lt.mp
    calc block m = 4*block n := h
         _ ≤ 4*block (4*b+3) := Nat.mul_le_mul_left _ (block_mono.monotone hnb')
         _ < block (5*b) := big_block b hb
  have herr : err m < 4*err n :=
    lt_of_le_of_lt (err_mono hm.le) ((big_err b hb).trans_le (Nat.mul_le_mul_left _ (err_mono hnb)))
  have heq : approx m ^ 2 + 4*err n = (2*approx n)^2 + err m := by
    rw [mul_pow, identity, identity, h]
    ring
  have hlt : approx m < 2*approx n := by
    by_contra! hge
    have hsq := Nat.pow_le_pow_left hge 2
    omega
  have hleft := Nat.mul_le_mul_right (approx m) hlt.le
  have hright := Nat.mul_le_mul_left (2*approx n) (Nat.succ_le_of_lt hlt)
  have hstep : approx m ^ 2 + 2*approx n ≤ (2*approx n)^2 := by
    nlinarith only [hleft, hright]
  have hsmall := small_error n hn
  omega

/-- The rational slope proposes an offset. Every actual bracketing inequality is
    independently checked below by kernel reduction. -/
private def bracket (n : ℕ) :=
  let b := (10905077*(2*n+17)/10000000-17)/2
  if block b > 4*block n then b-1 else b

private def row (n : ℕ) := block (bracket n) < 4*block n ∧ 4*block n < block (bracket n+1)
private instance (n : ℕ) : Decidable (row n) := by unfold row; infer_instance
private theorem finite_certificate : ∀ i : Fin 40, ∀ j : Fin 64, row (64*i+j) := by decide +kernel

/-- No products of sixteen consecutive positive integers have quotient four, including
    overlapping blocks. This discharges the length-sixteen branch of the live ratio-four target. -/
theorem no_ratio_four (m n : ℕ) : (∏ i ∈ Finset.Icc 1 16, (m+i)) ≠
    4*(∏ i ∈ Finset.Icc 1 16, (n+i)) := by
  have hp (s : ℕ) : (∏ i ∈ Finset.Icc 1 16, (s+i)) = block s := by
    norm_num [Finset.prod_Icc_succ_top, block]
  rw [hp, hp]
  by_cases hn : 2560 ≤ n
  · exact large_exclusion n m hn
  let i : Fin 40 := ⟨n/64, by omega⟩
  let j : Fin 64 := ⟨n%64, by omega⟩
  have hc := finite_certificate i j
  change row (64*(n/64)+n%64) at hc
  rw [show 64*(n/64)+n%64=n by omega] at hc
  obtain ⟨hl,hu⟩ := hc
  rcases le_or_gt m (bracket n) with h | h
  · exact (lt_of_le_of_lt (block_mono.monotone h) hl).ne
  · exact (lt_of_lt_of_le hu (block_mono.monotone h)).ne'

/-- The rational quotient in the bounty statement cannot equal four when `k = 16`. -/
theorem no_ratio_four_sixteen (m n : ℕ) :
    (4 : ℚ) ≠ (∏ i ∈ Finset.Icc 1 16, (m+i)) / (∏ i ∈ Finset.Icc 1 16, (n+i)) := by
  intro h
  have hd : (∏ i ∈ Finset.Icc 1 16, (n+i)) ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro i hi
    have hi' := (Finset.mem_Icc.mp hi).1
    omega
  have hdq : ((∏ i ∈ Finset.Icc 1 16, (n+i) : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hd
  have hz := (eq_div_iff hdq).mp h
  apply no_ratio_four m n
  exact_mod_cast hz.symm

end Contribution.Erdos686FourSixteen
