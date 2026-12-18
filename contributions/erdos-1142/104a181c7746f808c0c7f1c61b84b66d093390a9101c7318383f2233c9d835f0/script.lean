import Init

/-!
# A periodic obstruction certificate for Erdős 1142

A bit at position i excludes the candidate M*i+c. A row starts with the
forbidden residue classes for one divisor. Repeated doubling extends that
row over the search interval. The final check is a bitwise union.
-/
namespace Contribution.PowerGapSieve

/-- The only consequence of primality used by the sieve. -/
def Survives (n : Nat) : Prop :=
  ∀ k p : Nat, 0 < k → 1 < p → 2^k + p < n → n % p ≠ 2^k % p

theorem survives_of_no_factor {n : Nat}
    (h : ∀ k : Nat, 0 < k → 2^k < n →
      ∀ d : Nat, d ∣ n - 2^k → d = 1 ∨ d = n - 2^k) : Survives n := by
  intro k p hk hp hlt heq
  have hd := Nat.dvd_of_mod_eq_zero (Nat.sub_mod_eq_zero_of_mod_eq heq)
  have := h k hk (by omega) p hd
  omega

/-- The proposed inverse a is only a hint. Each proposed position must
actually give the right congruence before we mark it. -/
def row (M c p a : Nat) : Nat → Nat
  | 0 => 0
  | k+1 =>
    let y := 2^(k+1)
    let r := (y*a + p - c*a%p) % p
    let bit := if (M*r+c) % p = y % p then 2^r else 0
    row M c p a k ||| bit

theorem row_sound {M c p a K i : Nat} (h : (row M c p a K).testBit i = true) :
    ∃ k : Nat, 0 < k ∧ k ≤ K ∧ (M*i+c) % p = 2^k % p := by
  induction K with
  | zero => simp [row] at h
  | succ K ih =>
    simp only [row, Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with old | fresh
    · obtain ⟨k,hk,hle,he⟩ := ih old
      exact ⟨k,hk,by omega,he⟩
    · split at fresh
      next he =>
        rw [Nat.testBit_two_pow, decide_eq_true_eq] at fresh
        exact ⟨K+1, by omega, by omega, by rw [← fresh]; exact he⟩
      next => simp at fresh

/-- Duplicate the low block, doubling its period length at each step. -/
def tile (p r : Nat) : Nat → Nat
  | 0 => r
  | d+1 =>
    let prev := tile p r d
    prev ||| (prev <<< (p * 2^d))

theorem tile_sound {p r d i : Nat} (h : (tile p r d).testBit i = true) :
    ∃ j, r.testBit j = true ∧ i % p = j % p := by
  induction d generalizing i with
  | zero => exact ⟨i,h,rfl⟩
  | succ d ih =>
    rw [tile, Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with left | right
    · exact ih left
    · rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at right
      obtain ⟨j,hj,hm⟩ := ih right.2
      refine ⟨j,hj,?_⟩
      rw [← hm, ← Nat.add_mul_mod_self_left (i-p*2^d) p (2^d), Nat.sub_add_cancel right.1]

theorem avoid_row {n M c x p a K d : Nat} (hn : Survives n) (hx : n = M*x+c)
    (hp : 1 < p) (hb : 2^K + p < n) :
    (tile p (row M c p a K) d).testBit x = false := by
  apply Bool.eq_false_iff.mpr
  intro ht
  obtain ⟨j,hr,he⟩ := tile_sound ht
  obtain ⟨k,hk,hle,hm⟩ := row_sound hr
  have := Nat.pow_le_pow_right (by decide : 0 < 2) hle
  apply hn k p hk hp (by omega)
  have hmod : M*x % p = M*j % p := by rw [← Nat.mul_mod_mod, he, Nat.mul_mod_mod]
  rw [hx, ← Nat.mod_add_mod, hmod, Nat.mod_add_mod, hm]

/-- If a row excludes every nonzero residue, grow the compulsory multiplier. -/
theorem extend {n M : Nat} (hn : Survives n) (hM : M ∣ n)
    (p a K : Nat) (hp : 1 < p) (hb : 2^K+p < n)
    (hc : row M 0 p a K ||| 1 = 2^p-1) : M*p ∣ n := by
  obtain ⟨x,hx⟩ := hM
  have ht := congrArg (fun z : Nat => z.testBit (x%p)) hc
  simp only [Nat.testBit_or, Nat.testBit_two_pow_sub_one, Nat.mod_lt x (by omega : 0 < p),
    decide_true, Bool.or_eq_true] at ht
  rcases ht with bad | good
  · obtain ⟨k,hk,hle,hm⟩ := row_sound bad
    have := Nat.pow_le_pow_right (by decide : 0 < 2) hle
    rw [Nat.add_zero, Nat.mul_mod_mod] at hm
    exact False.elim (hn k p hk hp (by omega) (hx ▸ hm))
  · have hz := Nat.testBit_one_eq_true_iff_self_eq_zero.mp good
    obtain ⟨q,hq⟩ := Nat.dvd_of_mod_eq_zero hz
    exact ⟨q, by rw [hx,hq,Nat.mul_assoc]⟩

/-- A certificate consists of triples (divisor, inverse hint, doublings).
The floor B enforces that every factor found is strictly proper. -/
def unionBits (M c K B : Nat) : List (Nat × Nat × Nat) → Nat
  | [] => 0
  | (p,a,d)::rest =>
    let tail := unionBits M c K B rest
    if 1 < p ∧ 2^K + p ≤ B then tile p (row M c p a K) d ||| tail else tail

theorem avoid_union {n M c x : Nat} (hn : Survives n) (hx : n = M*x+c)
    (K B : Nat) (hb : B < n) (rs : List (Nat × Nat × Nat)) :
    (unionBits M c K B rs).testBit x = false := by
  induction rs with
  | nil => exact Nat.zero_testBit x
  | cons r rs ih =>
    obtain ⟨p,a,d⟩ := r
    simp only [unionBits]
    split
    next h =>
      have hv := avoid_row (K:=K) (a:=a) (d:=d) hn hx h.1 (Nat.lt_of_le_of_lt h.2 hb)
      rw [Nat.testBit_or, hv, ih]; rfl
    next => exact ih

def ones (w : Nat) := (1 <<< w : Nat) - 1

theorem blocked_index {n M c x : Nat} (hn : Survives n) (hx : n = M*x+c)
    (K B w : Nat) (rs : List (Nat × Nat × Nat))
    (hb : B < n) (lt : x < w)
    (hc : unionBits M c K B rs &&& ones w = ones w) : False := by
  have ht := congrArg (fun z : Nat => z.testBit x) hc
  have ok := avoid_union hn hx K B hb rs
  simp only [Nat.testBit_and, ok, Bool.false_and] at ht
  simp [ones, Nat.shiftLeft_eq, lt] at ht

theorem excluded {n M : Nat} (hn : Survives n) (hm : M ∣ n)
    (K B w : Nat) (rs : List (Nat × Nat × Nat))
    (hb : B < n) (hi : n < M * w)
    (hc : unionBits M 0 K B rs &&& ones w = ones w) : False := by
  obtain ⟨x,hx⟩ := hm
  have lt : x < w := Nat.lt_of_mul_lt_mul_left (by rwa [← hx])
  exact blocked_index (c:=0) hn hx K B w rs hb lt hc

-- Check the large masks sequentially to limit peak memory on many-core hosts.
set_option Elab.async false
set_option maxHeartbeats 900000

private theorem cover1 :
    unionBits 15 0 6 105
      [(11,3,2), (2,1,4), (13,7,1), (7,1,2), (41,11,0)] &&& ones 26 = ones 26 := by
  decide +kernel

private theorem cover2 :
    unionBits 15 0 8 383
      [(11,3,3), (13,7,3), (2,1,6), (17,8,3), (23,20,2)] &&& ones 70 = ones 70 := by
  decide +kernel

private theorem cover3 :
    unionBits 165 0 9 1035
      [(13,3,1), (2,1,4), (19,3,1), (17,10,1), (23,6,1),
       (47,2,0)] &&& ones 25 = ones 25 := by
  decide +kernel

private theorem cover4 :
    unionBits 2145 0 11 4109
      [(19,9,3), (2,1,6), (23,4,3), (17,6,3), (7,5,5),
       (139,95,0)] &&& ones 123 = ones 123 := by
  decide +kernel

private theorem cover5 :
    unionBits 40755 0 17 262163
      [(29,3,8), (2,1,12), (23,22,9), (17,3,9), (37,35,8),
       (7,1,10), (41,1,8), (47,8,8), (43,19,8), (53,26,7),
       (59,21,7), (61,35,7), (67,60,7), (71,1,7), (31,3,8),
       (107,98,6)] &&& ones 6587 = ones 6587 := by
  decide +kernel

private theorem cover6 :
    unionBits 1181895 0 27 268435485
      [(37,28,11), (53,21,11), (2,1,15), (47,10,11), (41,17,11),
       (23,19,12), (17,13,12), (59,17,10), (61,58,10), (7,1,14),
       (67,9,10), (71,49,10), (79,23,10), (83,73,10), (101,72,10),
       (103,24,10), (107,103,10), (113,109,10)] &&& ones 58144 = ones 58144 := by
  decide +kernel

private theorem cover7 :
    unionBits 43730115 0 35 68719476773
      [(53,2,17), (59,18,17), (61,23,17), (67,60,17), (2,1,22),
       (71,9,17), (47,46,18), (41,6,18), (23,3,19), (17,10,19),
       (79,54,17), (7,4,20), (83,76,17), (97,83,17), (101,62,16),
       (103,9,16), (107,104,16), (43,12,18), (109,7,16), (131,67,16),
       (137,112,16), (139,7,16), (113,6,16), (149,44,16), (157,140,16),
       (163,128,16), (173,13,16), (179,22,16), (263,134,15), (311,268,15)] &&& ones 6436640 = ones 6436640 := by
  decide +kernel

private theorem cover8 :
    unionBits 43730115 0 47 281474976710656
      [(53,2,21), (59,18,21), (61,23,21), (67,60,21), (83,76,21),
       (2,1,26), (79,54,21), (71,9,21), (47,46,22), (41,6,22),
       (97,83,21), (23,3,23), (17,10,23), (101,62,20), (103,9,20),
       (107,104,20), (7,4,24), (131,67,20), (137,112,20), (139,7,20),
       (109,7,20), (149,44,20), (179,22,20)] &&& ones 102986229 = ones 102986229 := by
  decide +kernel

private theorem cover9 :
    unionBits 2317696095 0 51 4503599627370549
      [(59,56,22), (61,20,21), (67,34,21), (83,3,21), (101,45,21),
       (2,1,26), (103,6,21), (97,40,21), (79,4,21), (71,35,21),
       (47,39,22), (41,21,22), (23,7,23), (107,6,21), (17,5,23),
       (7,1,25), (131,68,20), (137,90,20), (139,8,20), (149,43,20),
       (109,68,21), (43,27,22), (163,67,20), (173,59,20), (179,122,20),
       (113,79,21)] &&& ones 124360730 = ones 124360730 := by
  decide +kernel

private theorem cover10 :
    unionBits 136744069605 0 57 288230376151711803
      [(61,51,18), (67,46,17), (83,31,17), (101,35,17), (107,40,17),
       (2,1,23), (103,42,17), (97,50,17), (79,63,17), (71,3,17),
       (47,15,18), (41,8,18), (23,20,19), (17,7,19), (131,50,16),
       (7,5,21), (139,125,16), (163,26,16)] &&& ones 8431236 = ones 8431236 := by
  decide +kernel

private theorem cover11 :
    unionBits 8341388245905 0 59 1152921504606847037
      [(67,37,18), (83,25,17), (101,37,17), (107,41,17), (2,1,23),
       (103,102,17), (97,4,17), (79,36,17), (71,21,17), (47,38,18),
       (41,25,18), (23,9,19), (17,16,19), (131,18,17), (137,95,16),
       (7,1,21), (139,18,16), (149,112,16), (167,105,16), (173,156,16),
       (157,61,16), (109,34,17), (179,176,16)] &&& ones 8845887 = ones 8845887 := by
  decide +kernel

private theorem cover12 :
    unionBits 558873012475635 0 65 73786976294838206531
      [(83,14,22), (101,91,22), (107,7,22), (2,1,28), (131,12,21),
       (103,83,22), (97,71,22), (79,76,22), (71,48,22), (47,16,23),
       (41,12,23), (23,7,24), (137,28,21), (17,1,24), (139,104,21),
       (149,144,21), (7,2,26), (163,138,21), (167,24,21), (173,165,21),
       (179,24,21), (181,84,21), (191,108,21), (193,190,21), (157,22,21),
       (109,103,22), (197,131,21), (199,80,21), (43,21,23), (227,5,21),
       (229,135,21), (263,95,20)] &&& ones 270393675 = ones 270393675 := by
  decide +kernel

/-- Every survivor above 105 exceeds the lower endpoints in sequence.
At each stage a new compulsory divisor reduces the length of the next index interval. -/
theorem gap_and_dvd {n : Nat} (hn : Survives n) (h : 105 < n) : 2^77 < n ∧ 558873012475635 ∣ n := by
  have m1 : 1 ∣ n := Nat.one_dvd n
  have m3 : 3 ∣ n := extend hn m1 3 1 2 (by decide) (by omega) (by decide +kernel)
  have m15 : 15 ∣ n := extend hn m3 5 2 4 (by decide) (by omega) (by decide +kernel)
  have h383 : 383 < n := by
    apply Nat.lt_of_not_le
    intro hu
    exact excluded hn m15 6 105 26 _ (by omega) (by omega) cover1
  have h1035 : 1035 < n := by
    apply Nat.lt_of_not_le
    intro hu
    exact excluded hn m15 8 383 70 _ (by omega) (by omega) cover2
  have m165 : 165 ∣ n := extend hn m15 11 3 10 (by decide) (by omega) (by decide +kernel)
  have h4109 : 4109 < n := by
    apply Nat.lt_of_not_le
    intro hu
    exact excluded hn m165 9 1035 25 _ (by omega) (by omega) cover3
  have m2145 : 2145 ∣ n := extend hn m165 13 3 12 (by decide) (by omega) (by decide +kernel)
  have h262163 : 262163 < n := by
    apply Nat.lt_of_not_le
    intro hu
    exact excluded hn m2145 11 4109 123 _ (by omega) (by omega) cover4
  have m40755 : 40755 ∣ n := extend hn m2145 19 9 18 (by decide) (by omega) (by decide +kernel)
  have h268435485 : 268435485 < n := by
    apply Nat.lt_of_not_le
    intro hu
    exact excluded hn m40755 17 262163 6587 _ (by omega) (by omega) cover5
  have m1181895 : 1181895 ∣ n := extend hn m40755 29 3 28 (by decide) (by omega) (by decide +kernel)
  have h68719476773 : 68719476773 < n := by
    apply Nat.lt_of_not_le
    intro hu
    exact excluded hn m1181895 27 268435485 58144 _ (by omega) (by omega) cover6
  have m43730115 : 43730115 ∣ n := extend hn m1181895 37 28 36 (by decide) (by omega) (by decide +kernel)
  have h281474976710656 : 281474976710656 < n := by
    apply Nat.lt_of_not_le
    intro hu
    exact excluded hn m43730115 35 68719476773 6436640 _ (by omega) (by omega) cover7
  have h4503599627370549 : 4503599627370549 < n := by
    apply Nat.lt_of_not_le
    intro hu
    exact excluded hn m43730115 47 281474976710656 102986229 _ (by omega) (by omega) cover8
  have m2317696095 : 2317696095 ∣ n := extend hn m43730115 53 2 52 (by decide) (by omega) (by decide +kernel)
  have h288230376151711803 : 288230376151711803 < n := by
    apply Nat.lt_of_not_le
    intro hu
    exact excluded hn m2317696095 51 4503599627370549 124360730 _ (by omega) (by omega) cover9
  have m136744069605 : 136744069605 ∣ n := extend hn m2317696095 59 56 58 (by decide) (by omega) (by decide +kernel)
  have h1152921504606847037 : 1152921504606847037 < n := by
    apply Nat.lt_of_not_le
    intro hu
    exact excluded hn m136744069605 57 288230376151711803 8431236 _ (by omega) (by omega) cover10
  have m8341388245905 : 8341388245905 ∣ n := extend hn m136744069605 61 51 60 (by decide) (by omega) (by decide +kernel)
  have h73786976294838206531 : 73786976294838206531 < n := by
    apply Nat.lt_of_not_le
    intro hu
    exact excluded hn m8341388245905 59 1152921504606847037 8845887 _ (by omega) (by omega) cover11
  have m558873012475635 : 558873012475635 ∣ n := extend hn m8341388245905 67 37 66 (by decide) (by omega) (by decide +kernel)
  have h151115727451828646838272 : 151115727451828646838272 < n := by
    apply Nat.lt_of_not_le
    intro hu
    exact excluded hn m558873012475635 65 73786976294838206531 270393675 _ (by omega) (by omega) cover12
  exact ⟨h151115727451828646838272,m558873012475635⟩

/-- The only possible index residues at the end of the first sieve. -/
private theorem last_residues : ∀ r : Fin 83,
    (row 558873012475635 0 83 14 76).testBit r.val = false →
    r.val = 0 ∨ r.val = 7 ∨ r.val = 14 ∨ r.val = 16 ∨
    r.val = 32 ∨ r.val = 45 ∨ r.val = 64 := by decide +kernel

private theorem residue_0 :
    unionBits 46386460035477705 0 76 151115727451828646838272
      [(101,23,20), (107,22,20), (131,98,20), (139,18,20), (149,52,20),
       (2,1,26), (137,35,20), (103,1,20), (97,85,21), (79,19,21),
       (71,4,21), (47,37,22), (41,12,22), (23,12,23), (17,8,23),
       (163,92,20), (167,119,20), (173,27,20), (7,5,24), (179,134,20),
       (181,25,20), (191,190,20), (193,86,20), (197,125,20), (199,164,19),
       (109,17,20)] &&& ones 104248164 = ones 104248164 := by
  decide +kernel

private theorem residue_7 :
    unionBits 46386460035477705 3912111087329445 76 151115727451828646838272
      [(101,23,20), (107,22,20), (131,98,20), (139,18,20), (149,52,20),
       (2,1,26), (137,35,20), (103,1,20), (97,85,21), (79,19,21),
       (71,4,21), (47,37,22), (41,12,22), (23,12,23), (17,8,23),
       (163,92,20), (167,119,20), (173,27,20), (7,5,24), (179,134,20),
       (181,25,20), (191,190,20), (193,86,20), (197,125,20), (199,164,19)] &&& ones 104248164 = ones 104248164 := by
  decide +kernel

private theorem residue_14 :
    unionBits 46386460035477705 7824222174658890 76 151115727451828646838272
      [(101,23,20), (107,22,20), (131,98,20), (139,18,20), (149,52,20),
       (2,1,26), (137,35,20), (103,1,20), (97,85,21), (79,19,21),
       (71,4,21), (47,37,22), (41,12,22), (23,12,23), (17,8,23),
       (163,92,20), (167,119,20), (173,27,20), (7,5,24), (179,134,20),
       (181,25,20), (191,190,20), (193,86,20), (197,125,20), (211,78,19),
       (229,192,19)] &&& ones 104248164 = ones 104248164 := by
  decide +kernel

private theorem residue_16 :
    unionBits 46386460035477705 8941968199610160 76 151115727451828646838272
      [(101,23,20), (107,22,20), (131,98,20), (139,18,20), (149,52,20),
       (2,1,26), (137,35,20), (103,1,20), (97,85,21), (79,19,21),
       (71,4,21), (47,37,22), (41,12,22), (23,12,23), (17,8,23),
       (163,92,20), (167,119,20), (173,27,20), (7,5,24), (179,134,20),
       (181,25,20), (191,190,20), (193,86,20), (197,125,20), (211,78,19)] &&& ones 104248164 = ones 104248164 := by
  decide +kernel

private theorem residue_32 :
    unionBits 46386460035477705 17883936399220320 76 151115727451828646838272
      [(101,23,20), (107,22,20), (131,98,20), (139,18,20), (149,52,20),
       (2,1,26), (137,35,20), (103,1,20), (97,85,21), (79,19,21),
       (71,4,21), (47,37,22), (41,12,22), (23,12,23), (17,8,23),
       (163,92,20), (167,119,20), (173,27,20), (7,5,24), (179,134,20),
       (181,25,20), (191,190,20), (193,86,20), (197,125,20), (199,164,19),
       (211,78,19), (157,127,20), (109,17,20)] &&& ones 104248164 = ones 104248164 := by
  decide +kernel

private theorem residue_45 :
    unionBits 46386460035477705 25149285561403575 76 151115727451828646838272
      [(101,23,20), (107,22,20), (131,98,20), (139,18,20), (149,52,20),
       (2,1,26), (137,35,20), (103,1,20), (97,85,21), (79,19,21),
       (71,4,21), (47,37,22), (41,12,22), (23,12,23), (17,8,23),
       (163,92,20), (167,119,20), (173,27,20), (7,5,24), (179,134,20),
       (181,25,20), (191,190,20), (193,86,20), (197,125,20), (211,78,19),
       (227,11,19), (239,219,19)] &&& ones 104248164 = ones 104248164 := by
  decide +kernel

private theorem residue_64 :
    unionBits 46386460035477705 35767872798440640 76 151115727451828646838272
      [(101,23,20), (107,22,20), (131,98,20), (139,18,20), (149,52,20),
       (2,1,26), (137,35,20), (103,1,20), (97,85,21), (79,19,21),
       (71,4,21), (47,37,22), (41,12,22), (23,12,23), (17,8,23),
       (163,92,20), (167,119,20), (173,27,20), (7,5,24), (179,134,20),
       (181,25,20), (191,190,20), (193,86,20), (197,125,20), (199,164,19),
       (211,78,19)] &&& ones 104248164 = ones 104248164 := by
  decide +kernel

/-- Beyond the seven known terms, the next term must be above the
threshold for 83 and divisible by the enlarged compulsory product. -/
theorem large {n : Nat} (hn : Survives n) (h : 105 < n) :
    2^82 + 83 < n ∧ 46386460035477705 ∣ n := by
  obtain ⟨h77, hm⟩ := gap_and_dvd hn h
  have hb : 2^82 + 83 < n := by
    apply Nat.lt_of_not_le
    intro hu
    obtain ⟨x,hx⟩ := hm
    have hw : x / 83 < 104248164 := by omega
    have hr : (row 558873012475635 0 83 14 76).testBit (x%83) = false := by
      apply Bool.eq_false_iff.mpr
      intro hit
      obtain ⟨k,hk,hk76,eq⟩ := row_sound hit
      have := Nat.pow_le_pow_right (by decide : 0 < 2) hk76
      rw [Nat.add_zero, Nat.mul_mod_mod] at eq
      exact hn k 83 hk (by decide) (by omega) (hx ▸ eq)
    have hres : x%83 = 0 ∨ x%83 = 7 ∨ x%83 = 14 ∨ x%83 = 16 ∨
        x%83 = 32 ∨ x%83 = 45 ∨ x%83 = 64 :=
      last_residues ⟨x%83,Nat.mod_lt _ (by decide)⟩ hr
    rcases hres with e | e | e | e | e | e | e
    · have hx' : n = 46386460035477705 * (x/83) + 0 := by omega
      exact blocked_index hn hx' 76 151115727451828646838272 104248164 _ h77 hw residue_0
    · have hx' : n = 46386460035477705 * (x/83) + 3912111087329445 := by omega
      exact blocked_index hn hx' 76 151115727451828646838272 104248164 _ h77 hw residue_7
    · have hx' : n = 46386460035477705 * (x/83) + 7824222174658890 := by omega
      exact blocked_index hn hx' 76 151115727451828646838272 104248164 _ h77 hw residue_14
    · have hx' : n = 46386460035477705 * (x/83) + 8941968199610160 := by omega
      exact blocked_index hn hx' 76 151115727451828646838272 104248164 _ h77 hw residue_16
    · have hx' : n = 46386460035477705 * (x/83) + 17883936399220320 := by omega
      exact blocked_index hn hx' 76 151115727451828646838272 104248164 _ h77 hw residue_32
    · have hx' : n = 46386460035477705 * (x/83) + 25149285561403575 := by omega
      exact blocked_index hn hx' 76 151115727451828646838272 104248164 _ h77 hw residue_45
    · have hx' : n = 46386460035477705 * (x/83) + 35767872798440640 := by omega
      exact blocked_index hn hx' 76 151115727451828646838272 104248164 _ h77 hw residue_64
  exact ⟨hb, extend hn hm 83 14 82 (by decide) hb (by decide +kernel)⟩

/-- Right side of Mathlib's Nat.prime_def, with no library dependency. -/
def PrimeByDivisors (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

def Pattern (P : Nat → Prop) (n : Nat) : Prop :=
  2 < n ∧ ∀ k : Nat, 0 < k → 2^k < n → P (n - 2^k)

abbrev Listed (n : Nat) : Prop :=
  n = 4 ∨ n = 7 ∨ n = 15 ∨ n = 21 ∨ n = 45 ∨ n = 75 ∨ n = 105

/-- Only the short initial interval needs direct trial division. -/
private abbrev short (n : Nat) : Prop :=
  2 < n ∧ ∀ k : Fin 7, 0 < k.val → 2^k.val < n →
    2 ≤ n-2^k.val ∧ ∀ d : Fin 106, d.val ∣ n-2^k.val → d.val = 1 ∨ d.val = n-2^k.val

private theorem initial : ∀ n : Fin 106, short n.val ↔ Listed n.val := by
  decide +kernel

theorem small_iff {P : Nat → Prop} (hp : ∀ p, P p ↔ PrimeByDivisors p)
    {n : Nat} (h : n ≤ 105) : Pattern P n ↔ Listed n := by
  have he : short n ↔ Listed n := initial ⟨n,by omega⟩
  rw [← he]
  constructor
  · rintro ⟨h2,hs⟩
    refine ⟨h2,?_⟩
    intro k hk hlt
    obtain ⟨hb,hd⟩ := (hp _).mp (hs k.val hk hlt)
    exact ⟨hb, fun d => hd d.val⟩
  · rintro ⟨h2,hs⟩
    refine ⟨h2,?_⟩
    intro k hk hlt
    have hk7 : k < 7 := by
      apply Nat.lt_of_not_le
      intro hge
      have := Nat.pow_le_pow_right (by decide : 0 < 2) hge
      omega
    obtain ⟨hb,hd⟩ := hs ⟨k,hk7⟩ hk hlt
    change 2 ≤ n-2^k at hb
    apply (hp _).mpr
    refine ⟨hb,?_⟩
    intro d hdvd
    have := Nat.le_of_dvd (by omega : 0 < n-2^k) hdvd
    have hdn : d ≤ n := Nat.le_trans this (Nat.sub_le _ _)
    exact hd ⟨d,by omega⟩ hdvd

/-- This takes exactly the equivalence provided by Nat.prime_def. -/
theorem restriction {P : Nat → Prop} (hp : ∀ p, P p ↔ PrimeByDivisors p)
    {n : Nat} (hn : Pattern P n) (h : 105 < n) :
    2^82 + 83 < n ∧ 46386460035477705 ∣ n := by
  apply large _ h
  apply survives_of_no_factor
  intro k hk hlt
  exact ((hp _).mp (hn.2 k hk hlt)).2

/-- Full classification through the last covered integer, including both endpoints. -/
theorem classification {P : Nat → Prop} (hp : ∀ p, P p ↔ PrimeByDivisors p)
    {n : Nat} (h : n ≤ 2^82 + 83) : Pattern P n ↔ Listed n := by
  by_cases hs : n ≤ 105
  · exact small_iff hp hs
  · constructor
    · intro hn
      exact False.elim (Nat.not_lt_of_ge h (restriction hp hn (by omega)).1)
    · unfold Listed
      omega

/-- Self-contained version without even a primality interface parameter. -/
theorem exact_list {n : Nat} (h : n ≤ 2^82 + 83) :
    Pattern PrimeByDivisors n ↔ Listed n :=
  classification (fun _ => Iff.rfl) h


set_option exponentiation.threshold 4096
set_option maxRecDepth 4096

/-- The least multiple of M strictly above the indicated power of two. -/
def first (M k : Nat) := M * (2^k / M + 1)

private def hints82 : List (Nat × Nat × Nat) :=
  [(101,23,10), (107,22,10), (131,98,10), (139,18,10), (149,52,10), (2,1,16), (163,92,10), (137,35,10), (103,1,10), (97,85,11), (79,19,11), (71,4,11), (47,37,12), (41,12,12), (167,119,10), (23,12,13), (173,27,10), (181,25,10)]

private theorem band82 : ∀ i : Fin 19,
    unionBits 46386460035477705 (first 46386460035477705 (82+i.val)) 81 4835703278458516698824704
      hints82 &&& ones 101805 = ones 101805 := by decide +kernel

private def hints101 : List (Nat × Nat × Nat) :=
  [(107,32,4), (131,119,3), (139,80,3), (149,61,3), (2,1,9), (163,151,3), (137,117,3), (103,51,4), (97,94,4), (79,26,4)]

private theorem band101 : ∀ i : Fin 6,
    unionBits 4685032463583248205 (first 4685032463583248205 (101+i.val)) 81 4835703278458516698824704
      hints101 &&& ones 1008 = ones 1008 := by decide +kernel

private def hints107 : List (Nat × Nat × Nat) :=
  [(131,66,0), (139,67,0), (149,144,0), (2,1,3), (163,105,0), (137,92,0)]

private theorem band107 : ∀ i : Fin 24,
    unionBits 501298473603407557935 (first 501298473603407557935 (107+i.val)) 81 4835703278458516698824704
      hints107 &&& ones 10 = ones 10 := by decide +kernel

private def hints131 : List (Nat × Nat × Nat) :=
  [(139,9,0), (149,141,0)]

private theorem band131 : ∀ i : Fin 8,
    unionBits 65670100042046390089485 (first 65670100042046390089485 (131+i.val)) 81 4835703278458516698824704
      hints131 &&& ones 1 = ones 1 := by decide +kernel

private theorem middle : ∀ i : Fin 618,
    2^(139+i.val) % 9128143905844448222438415 + 2^72 ≤ 9128143905844448222438415 := by decide +kernel

private theorem periodic : ∀ a : Fin 63, ∀ b : Fin 60,
    2^(60*a.val+b.val) % 6657113094387297166205295 + 2^72 ≤ 6657113094387297166205295 := by decide +kernel

/-- Convert a cover of successive multiples into a forbidden interval above a power.
The first candidate starts strictly above the power, even at a multiple. -/
theorem band_gap {n M k D : Nat} (hn : Survives n) (hM : M ∣ n)
    (hk : 2^k < n) (K B w : Nat) (rs : List (Nat × Nat × Nat))
    (hb : B < n) (size : D ≤ M*w)
    (hc : unionBits M (first M k) K B rs &&& ones w = ones w) :
    2^k + D < n := by
  obtain ⟨y, hy⟩ := hM
  have hlt : 2^k < M * y := by rw [← hy]; exact hk
  have hu := Nat.div_lt_of_lt_mul hlt
  have he : n = M*(y - (2^k / M + 1)) + first M k := by
    unfold first
    rw [← Nat.mul_add, Nat.sub_add_cancel hu, ← hy]
  have hm : 0 < M := by
    apply Nat.lt_of_not_le
    intro h
    rw [show M = 0 by omega, Nat.zero_mul] at hlt
    exact (Nat.not_lt_zero _) hlt
  have ha : 2^k < first M k := by
    have := Nat.div_add_mod (2^k) M
    have := Nat.mod_lt (2^k) hm
    unfold first
    rw [Nat.mul_add, Nat.mul_one]
    omega
  by_cases hi : y - (2^k / M + 1) < w
  · exact False.elim (blocked_index hn he K B w rs hb hi hc)
  · have := Nat.mul_le_mul_left M (Nat.le_of_not_lt hi)
    omega

/-- A residue bound on the power itself guarantees separation from any larger multiple. -/
theorem residue_gap {n M k D : Nat} (hM : M ∣ n) (hk : 2^k < n)
    (hr : 2^k % M + D ≤ M) : 2^k + D ≤ n := by
  obtain ⟨y,hy⟩ := hM
  rw [hy] at hk ⊢
  have h := Nat.mul_le_mul_left M (Nat.div_lt_of_lt_mul hk)
  rw [Nat.mul_succ] at h
  have := Nat.div_add_mod (2^k) M
  omega

/-- Lift a single finite cycle to every exponent. No primality assumption on M. -/
theorem cycle_lift {M L : Nat} (h : 2^L % M = 1) (k : Nat) :
    2^k % M = 2^(k%L) % M := by
  calc
    2^k % M = 2^(L*(k/L) + k%L) % M := by rw [Nat.div_add_mod]
    _ = ((2^L)^(k/L) * 2^(k%L)) % M := by rw [Nat.pow_add, Nat.pow_mul]
    _ = (((2^L % M)^(k/L)) * 2^(k%L)) % M := by
      rw [Nat.mul_mod, Nat.pow_mod (2^L), ← Nat.mul_mod]
    _ = _ := by rw [h, Nat.one_pow, Nat.one_mul]


theorem far_divisor {n : Nat} (hn : Survives n) (hb : 2^757 < n) :
    6657113094387297166205295 ∣ n := by
  have h3 := extend hn (Nat.one_dvd n) 3 1 2 (by decide) (Nat.lt_of_le_of_lt (by decide +kernel) hb) (by decide +kernel)
  have h5 := extend hn h3 5 2 4 (by decide) (Nat.lt_of_le_of_lt (by decide +kernel) hb) (by decide +kernel)
  have h11 := extend hn h5 11 3 10 (by decide) (Nat.lt_of_le_of_lt (by decide +kernel) hb) (by decide +kernel)
  have h13 := extend hn h11 13 3 12 (by decide) (Nat.lt_of_le_of_lt (by decide +kernel) hb) (by decide +kernel)
  have h19 := extend hn h13 19 9 18 (by decide) (Nat.lt_of_le_of_lt (by decide +kernel) hb) (by decide +kernel)
  have h29 := extend hn h19 29 3 28 (by decide) (Nat.lt_of_le_of_lt (by decide +kernel) hb) (by decide +kernel)
  have h37 := extend hn h29 37 28 36 (by decide) (Nat.lt_of_le_of_lt (by decide +kernel) hb) (by decide +kernel)
  have h61 := extend hn h37 61 23 60 (by decide) (Nat.lt_of_le_of_lt (by decide +kernel) hb) (by decide +kernel)
  have h181 := extend hn h61 181 126 180 (by decide) (Nat.lt_of_le_of_lt (by decide +kernel) hb) (by decide +kernel)
  have h211 := extend hn h181 211 25 210 (by decide) (Nat.lt_of_le_of_lt (by decide +kernel) hb) (by decide +kernel)
  have h379 := extend hn h211 379 116 378 (by decide) (Nat.lt_of_le_of_lt (by decide +kernel) hb) (by decide +kernel)
  have h421 := extend hn h379 421 37 420 (by decide) (Nat.lt_of_le_of_lt (by decide +kernel) hb) (by decide +kernel)
  have h541 := extend hn h421 541 438 540 (by decide) (Nat.lt_of_le_of_lt (by decide +kernel) hb) (by decide +kernel)
  have h757 := extend hn h541 757 282 756 (by decide) (Nat.lt_of_le_of_lt (by decide +kernel) hb) (by decide +kernel)
  exact h757


/-- There are no new solutions anywhere in the first 2^72 - 1 offsets
above any power, irrespective of the exponent. -/
theorem separation_of_sieve {n : Nat} (hn : Survives n)
    (h82 : 2^82 < n) (m82 : 46386460035477705 ∣ n)
    (k : Nat) (hk : 2^k < n) : 2^k + 2^72 ≤ n := by
  by_cases lo : k < 82
  · have ha := Nat.pow_le_pow_right (by decide : 0 < 2) (show k ≤ 81 by omega)
    exact Nat.le_trans (Nat.add_le_add_right ha _) (Nat.le_trans (by decide : 2^81+2^72 ≤ 2^82) (Nat.le_of_lt h82))
  by_cases lt101 : k < 101
  · have hc := band82 ⟨k-82,by omega⟩
    change unionBits 46386460035477705 (first 46386460035477705 (82+(k-82))) 81 4835703278458516698824704
        hints82 &&& ones 101805 = ones 101805 at hc
    rw [show 82+(k-82) = k by omega] at hc
    exact Nat.le_of_lt (band_gap hn m82 hk 81 4835703278458516698824704 101805 hints82 h82 (by decide) hc)
  have h101 := Nat.lt_of_le_of_lt (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_of_not_lt lt101)) hk
  have m101 : 4685032463583248205 ∣ n := extend hn m82 101 23 100 (by decide)
    (Nat.lt_of_le_of_lt (by decide +kernel) h101) (by decide +kernel)
  by_cases lt107 : k < 107
  · have hc := band101 ⟨k-101,by omega⟩
    change unionBits 4685032463583248205 (first 4685032463583248205 (101+(k-101))) 81 4835703278458516698824704
        hints101 &&& ones 1008 = ones 1008 at hc
    rw [show 101+(k-101) = k by omega] at hc
    exact Nat.le_of_lt (band_gap hn m101 hk 81 4835703278458516698824704 1008 hints101 h82 (by decide) hc)
  have h107 := Nat.lt_of_le_of_lt (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_of_not_lt lt107)) hk
  have m107 : 501298473603407557935 ∣ n := extend hn m101 107 32 106 (by decide)
    (Nat.lt_of_le_of_lt (by decide +kernel) h107) (by decide +kernel)
  by_cases lt131 : k < 131
  · have hc := band107 ⟨k-107,by omega⟩
    change unionBits 501298473603407557935 (first 501298473603407557935 (107+(k-107))) 81 4835703278458516698824704
        hints107 &&& ones 10 = ones 10 at hc
    rw [show 107+(k-107) = k by omega] at hc
    exact Nat.le_of_lt (band_gap hn m107 hk 81 4835703278458516698824704 10 hints107 h82 (by decide) hc)
  have h131 := Nat.lt_of_le_of_lt (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_of_not_lt lt131)) hk
  have m131 : 65670100042046390089485 ∣ n := extend hn m107 131 66 130 (by decide)
    (Nat.lt_of_le_of_lt (by decide +kernel) h131) (by decide +kernel)
  by_cases lt139 : k < 139
  · have hc := band131 ⟨k-131,by omega⟩
    change unionBits 65670100042046390089485 (first 65670100042046390089485 (131+(k-131))) 81 4835703278458516698824704
        hints131 &&& ones 1 = ones 1 at hc
    rw [show 131+(k-131) = k by omega] at hc
    exact Nat.le_of_lt (band_gap hn m131 hk 81 4835703278458516698824704 1 hints131 h82 (by decide) hc)
  have h139 := Nat.lt_of_le_of_lt (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_of_not_lt lt139)) hk
  have m139 : 9128143905844448222438415 ∣ n := extend hn m131 139 9 138 (by decide)
    (Nat.lt_of_le_of_lt (by decide +kernel) h139) (by decide +kernel)

  by_cases lt757 : k < 757
  · have hc := middle ⟨k-139,by omega⟩
    change 2^(139+(k-139)) % 9128143905844448222438415 + 2^72 ≤ 9128143905844448222438415 at hc
    rw [show 139+(k-139) = k by omega] at hc
    exact residue_gap m139 hk hc
  have hb := Nat.lt_of_le_of_lt (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_of_not_lt lt757)) hk
  apply residue_gap (far_divisor hn hb) hk
  rw [cycle_lift (L:=3780) (by decide +kernel)]
  have he := periodic ⟨k%3780/60,by omega⟩ ⟨k%3780%60,by omega⟩
  change 2^(60*(k%3780/60)+k%3780%60) % 6657113094387297166205295 + 2^72 ≤ 6657113094387297166205295 at he
  rw [Nat.div_add_mod] at he
  exact he

/-- A uniform infinite family of excluded offsets. This uses no upper bound on n or k. -/
theorem separation {P : Nat → Prop} (hp : ∀ p, P p ↔ PrimeByDivisors p)
    {n : Nat} (hn : Pattern P n) (h : 105 < n) (k : Nat) (hk : 2^k < n) :
    2^k + 2^72 ≤ n := by
  obtain ⟨hb,hm⟩ := restriction hp hn h
  have hs : Survives n := survives_of_no_factor (fun i hi hlt => ((hp _).mp (hn.2 i hi hlt)).2)
  exact separation_of_sieve hs (by omega) hm k hk

/-- The original infinitude question, expressed by unboundedness in Nat, reduces
exactly to unbounded indices in one progression with a uniform gap condition. -/
theorem unbounded_iff {P : Nat → Prop} (hp : ∀ p, P p ↔ PrimeByDivisors p) :
    (∀ B : Nat, ∃ n, B < n ∧ Pattern P n) ↔
    (∀ B : Nat, ∃ x, B < x ∧ Pattern P (46386460035477705*x) ∧
      ∀ k : Nat, 2^k < 46386460035477705*x → 2^k + 2^72 ≤ 46386460035477705*x) := by
  constructor
  · intro h B
    obtain ⟨n,hb,hn⟩ := h (46386460035477705*B+105)
    have ht : 105 < n := by omega
    obtain ⟨x,hx⟩ := (restriction hp hn ht).2
    refine ⟨x,by omega,by rw [← hx]; exact hn,?_⟩
    rw [← hx]
    exact separation hp hn ht
  · intro ht B
    obtain ⟨x,hx,hn,_⟩ := ht B
    exact ⟨46386460035477705*x,by omega,hn⟩

end Contribution.PowerGapSieve

#print axioms Contribution.PowerGapSieve.restriction
#print axioms Contribution.PowerGapSieve.classification
#print axioms Contribution.PowerGapSieve.exact_list
#print axioms Contribution.PowerGapSieve.separation
#print axioms Contribution.PowerGapSieve.unbounded_iff
