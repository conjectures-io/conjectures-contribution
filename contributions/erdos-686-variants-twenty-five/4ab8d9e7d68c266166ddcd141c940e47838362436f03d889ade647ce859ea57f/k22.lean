import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Zify
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Order.Interval.Finset.Nat

/-!
# Unconditional Exclusion of k = 22 for Erdős Problem #686 (N = 25)

Proves via exact scaled polynomial square-completion (`65536 * P_22(x) = Q_22(x)^2 + R_22(x)`,
`S = 256`), modular congruence (`66 ∣ 5 * Q_22(2*b + 1) - Q_22(2*a + 1)` from oddness, `3 ∣ Q_22`,
and `11 ∣ Q_22`), Level-1 Taylor-shift positivity above `v_0 = 84570688476672`, an exact 11th-power
sandwich (`(x^2 - 162)^11 < P_22(x) < (x^2 - 161)^11`) feeding a 23-window continued-fraction
lattice elimination across `311 ≤ v < 84570688476672` (`decide +kernel`), and finite bracket
verification over `0 ≤ n < 220` (`decide +kernel`), that no integers `m, n : ℕ` satisfy
`∏ i ∈ Finset.Icc 1 22, (m + i) = 25 * ∏ i ∈ Finset.Icc 1 22, (n + i)` (nor `Finset.range 22`,
nor rational quotient `25`).
-/

namespace Contribution.Erdos686TwentyTwoTwentyFive

def P22 (x : ℕ) : ℕ :=
  let x2 := x * x
  (x2 - 1) * (x2 - 9) * (x2 - 25) * (x2 - 49) * (x2 - 81) * (x2 - 121) *
    (x2 - 169) * (x2 - 225) * (x2 - 289) * (x2 - 361) * (x2 - 441)

def P22Z (x : ℤ) : ℤ :=
  let x2 := x * x
  (x2 - 1) * (x2 - 9) * (x2 - 25) * (x2 - 49) * (x2 - 81) * (x2 - 121) *
    (x2 - 169) * (x2 - 225) * (x2 - 289) * (x2 - 361) * (x2 - 441)

def Q22Z (x : ℤ) : ℤ :=
  256 * x ^ 11 - 226688 * x ^ 9 + 67609696 * x ^ 7 - 8111362160 * x ^ 5 + 352497378310 * x ^ 3 - 6055670906453 * x

def R22Z (x : ℤ) : ℤ :=
  -463278576995462272 * x ^ 10 + 216425162804858318080 * x ^ 8 - 31355359404386247301764 * x ^ 6 + 1470309582711394865435644 * x ^ 4 - 21668018076062298043697209 * x ^ 2 - 12389157521837708451840000

def negR22_s5 (t : ℤ) : ℤ :=
  463278576995462272 * t ^ 10 + 532770363544781612800 * t ^ 9 + 270298034064303026672000 * t ^ 8 + 79572877950045100635520000 * t ^ 7 + 15031860814741329967649202500 * t ^ 6 + 1900887244519547009929143325000 * t ^ 5 + 162656247631489247820266434000000 * t ^ 4 + 9279173333151779646185975152500000 * t ^ 3 + 336906389013672228922453061755078125 * t ^ 2 + 7010855461285977837776696462917968750 * t + 63332888644762001920594642472666015625

def D2 : ℤ := 100000000000000000000000000000000
def M2_lo : ℤ := 133994031910283850675526798376443
def M2_hi : ℤ := 133994031910283850675526798376444
def D1 : ℤ := 100000000000000000000000000000000
def A_lo : ℤ := 115755791177065456864272578047911
def A_hi : ℤ := 115755791177065456864272578047914

private lemma mul_lt_mul_nat {a b c d : ℕ} (hab : a < b) (hcd : c < d) (hd : 0 < d) :
    a * c < b * d :=
  Nat.lt_of_le_of_lt (Nat.mul_le_mul_left a (Nat.le_of_lt hcd))
    (Nat.mul_lt_mul_of_pos_right hab hd)

private lemma P22_strictMono {a b : ℕ} (ha : 21 ≤ a) (hab : a < b) : P22 a < P22 b := by
  have hb : 21 ≤ b := by omega
  have hab2 : a * a < b * b := mul_lt_mul_nat hab hab (by omega)
  have ha2 : 441 ≤ a * a := Nat.mul_le_mul ha ha
  dsimp only [P22]
  have p1 := mul_lt_mul_nat (by omega : a * a - 1 < b * b - 1) (by omega : a * a - 9 < b * b - 9) (by omega)
  have p2 := mul_lt_mul_nat p1 (by omega : a * a - 25 < b * b - 25) (by omega)
  have p3 := mul_lt_mul_nat p2 (by omega : a * a - 49 < b * b - 49) (by omega)
  have p4 := mul_lt_mul_nat p3 (by omega : a * a - 81 < b * b - 81) (by omega)
  have p5 := mul_lt_mul_nat p4 (by omega : a * a - 121 < b * b - 121) (by omega)
  have p6 := mul_lt_mul_nat p5 (by omega : a * a - 169 < b * b - 169) (by omega)
  have p7 := mul_lt_mul_nat p6 (by omega : a * a - 225 < b * b - 225) (by omega)
  have p8 := mul_lt_mul_nat p7 (by omega : a * a - 289 < b * b - 289) (by omega)
  have p9 := mul_lt_mul_nat p8 (by omega : a * a - 361 < b * b - 361) (by omega)
  exact mul_lt_mul_nat p9 (by omega : a * a - 441 < b * b - 441) (by omega)

private lemma P22_mono {a b : ℕ} (ha : 21 ≤ a) (hab : a ≤ b) : P22 a ≤ P22 b := by
  rcases Nat.eq_or_lt_of_le hab with rfl | hlt
  · exact le_rfl
  · exact le_of_lt (P22_strictMono ha hlt)

private lemma P22_cast {x : ℕ} (hx : 21 ≤ x) : (P22 x : ℤ) = P22Z (x : ℤ) := by
  have h441 : 441 ≤ x * x := Nat.mul_le_mul hx hx
  dsimp only [P22, P22Z]
  zify [show 1 ≤ x * x by omega, show 9 ≤ x * x by omega, show 25 ≤ x * x by omega,
    show 49 ≤ x * x by omega, show 81 ≤ x * x by omega, show 121 ≤ x * x by omega,
    show 169 ≤ x * x by omega, show 225 ≤ x * x by omega, show 289 ≤ x * x by omega,
    show 361 ≤ x * x by omega, h441]

private lemma prod22_midpoint (m : ℕ) :
    2 ^ 22 * (∏ i ∈ Finset.Icc 1 22, (m + i)) = P22 (2 * m + 23) := by
  have hIcc : Finset.Icc 1 22 =
      {1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22} := by
    decide
  rw [hIcc]
  simp only [Finset.prod_insert, Finset.mem_insert, Finset.mem_singleton,
    Finset.prod_singleton, OfNat.one_ne_ofNat, Nat.reduceEqDiff, or_self, not_false_eq_true]
  zify
  rw [P22_cast (by omega)]
  dsimp only [P22Z]
  push_cast
  ring

private lemma prod22_range_eq_Icc (m : ℕ) :
    (∏ i ∈ Finset.range 22, (m + i + 1)) = ∏ i ∈ Finset.Icc 1 22, (m + i) := by
  have hIcc : Finset.Icc 1 22 = (Finset.range 22).image (· + 1) := by decide
  rw [hIcc, Finset.prod_image (fun a _ b _ hab => by omega)]
  refine Finset.prod_congr rfl fun i _ => ?_
  ring

/-! ## 1. Finite Bracket Verification for 0 ≤ n < 220 -/

def findBracket22 (v : ℕ) : ℕ :=
  let rhs := 25 * P22 v
  let u0 := 2 * ((v * 11575579117) / 20000000000) + 1
  if P22 u0 < rhs then
    let u1 := u0 + 2
    if P22 u1 < rhs then u1 + 2 else u1
  else
    u0

def check22_v (v : ℕ) : Bool :=
  let rhs := 25 * P22 v
  let u := findBracket22 v
  decide (u ≥ 23 ∧ u % 2 = 1 ∧ P22 (u - 2) < rhs ∧ rhs < P22 u)

def stepBase22 (n : ℕ) : Bool := check22_v (2 * n + 23)

def checkBlock (stepFn : ℕ → Bool) (start : ℕ) : ℕ → Bool
  | 0 => true
  | k + 1 => stepFn (start + k) && checkBlock stepFn start k

theorem base22_ok : checkBlock stepBase22 0 220 = true := by
  decide +kernel

private lemma check22_v_sound {v : ℕ} (hc : check22_v v = true) :
    ∀ m : ℕ, P22 (2 * m + 23) ≠ 25 * P22 v := by
  simp only [check22_v, decide_eq_true_eq] at hc
  rcases hc with ⟨hu23, hu_odd, hlo, hhi⟩
  intro m heq
  set u := findBracket22 v
  set x := 2 * m + 23
  by_cases hxu : x < u
  · have hle : x ≤ u - 2 := by omega
    have hpm : P22 x ≤ P22 (u - 2) := P22_mono (by omega) hle
    omega
  · have hge : u ≤ x := by omega
    have hpm : P22 u ≤ P22 x := P22_mono (by omega) hge
    omega

private lemma checkBlock_sound {f : ℕ → Bool} {start k : ℕ} (h : checkBlock f start k = true) :
    ∀ j < k, f (start + j) = true := by
  induction k with
  | zero => intro j hj; omega
  | succ k ih =>
    simp only [checkBlock, Bool.and_eq_true] at h
    intro j hj
    rcases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.mp hj) with rfl | hlt
    · exact h.1
    · exact ih h.2 j hlt

private lemma base22_excl : ∀ n < 220, ∀ m : ℕ, P22 (2 * m + 23) ≠ 25 * P22 (2 * n + 23) := by
  intro n hn m
  have hcell := checkBlock_sound base22_ok n hn
  simp only [Nat.zero_add, stepBase22] at hcell
  exact check22_v_sound hcell m

/-! ## 2. Exact 11th-Power Sandwich & Continued-Fraction Lattice Exclusion (311 ≤ v < 84570688476672) -/

def checkPair22 (v u : ℤ) : Bool :=
  if v < 311 ∨ v % 2 ≠ 1 ∨ u % 2 ≠ 1 then true
  else if ¬ (M2_lo * (v * v - 162) < D2 * (u * u - 161) ∧
             D2 * (u * u - 162) < M2_hi * (v * v - 161)) then true
  else decide (P22 u.toNat ≠ 25 * P22 v.toNat)

def checkRangeA (pk qk pk1 qk1 B A_lo_w : ℤ) : ℕ → Bool
  | 0 => true
  | k + 1 =>
    let A := A_lo_w + (k : ℤ)
    checkPair22 (A * qk + B * qk1) (A * pk + B * pk1) && checkRangeA pk qk pk1 qk1 B A_lo_w k

def checkRangeB (pk qk pk1 qk1 det : ℤ) : ℕ → Bool
  | 0 => true
  | k + 1 =>
    let b : ℤ := -(k : ℤ)
    let B : ℤ := b * det
    let A_lo_w : ℤ := (qk - B * qk1) / qk
    let A_hi_w : ℤ := (qk1 - B * qk1) / qk
    let len : ℕ := (A_hi_w - A_lo_w).toNat + 1
    checkRangeA pk qk pk1 qk1 B A_lo_w len && checkRangeB pk qk pk1 qk1 det k

def checkWindow (pk qk pk1 qk1 det : ℤ) : Bool :=
  decide (0 < qk ∧ qk < qk1 ∧ (det = 1 ∨ det = -1) ∧ pk1 * qk - pk * qk1 = det ∧
    -D1 < (qk * A_lo - D1 * pk) * qk1 ∧ (qk * A_hi - D1 * pk) * qk1 < D1) &&
  checkRangeB pk qk pk1 qk1 det 26

def checkChain (lo : ℤ) : List (ℤ × ℤ × ℤ × ℤ × ℤ) → ℤ → Bool
  | [], hi => decide (hi ≤ lo)
  | (pk, qk, pk1, qk1, det) :: rest, hi =>
    decide (qk ≤ lo) && checkWindow pk qk pk1 qk1 det && checkChain qk1 rest hi

def cfWindows22 : List (ℤ × ℤ × ℤ × ℤ × ℤ) := [
  (360, 311, 1991, 1720, 1),
  (1991, 1720, 2351, 2031, -1),
  (2351, 2031, 9044, 7813, 1),
  (9044, 7813, 29483, 25470, -1),
  (29483, 25470, 68010, 58753, 1),
  (68010, 58753, 97493, 84223, -1),
  (97493, 84223, 360489, 311422, 1),
  (360489, 311422, 1899938, 1641333, -1),
  (1899938, 1641333, 4160365, 3594088, 1),
  (4160365, 3594088, 35182858, 30394037, -1),
  (35182858, 30394037, 109708939, 94776199, 1),
  (109708939, 94776199, 4752667235, 4105770594, -1),
  (4752667235, 4105770594, 14367710644, 12412087981, 1),
  (14367710644, 12412087981, 19120377879, 16517858575, -1),
  (19120377879, 16517858575, 52608466402, 45447805131, 1),
  (52608466402, 45447805131, 71728844281, 61965663706, -1),
  (71728844281, 61965663706, 124337310683, 107413468837, 1),
  (124337310683, 107413468837, 320403465647, 276792601380, -1),
  (320403465647, 276792601380, 444740776330, 384206070217, 1),
  (444740776330, 384206070217, 765144241977, 660998671597, -1),
  (765144241977, 660998671597, 1209885018307, 1045204741814, 1),
  (1209885018307, 1045204741814, 4394799296898, 3796612897039, -1),
  (4394799296898, 3796612897039, 97895469550063, 84570688476672, 1)
]

theorem cf_chain22_ok : checkChain 311 cfWindows22 84570688476672 = true := by
  decide +kernel

private lemma P22Z_lt_pow11 {x : ℤ} (hx : 23 ≤ x) : P22Z x < (x ^ 2 - 161) ^ 11 := by
  set y := x - 23
  have hy0 : 0 ≤ y := by omega
  have heq : (x ^ 2 - 161) ^ 11 - P22Z x =
      113344 * y ^ 18 + 46924416 * y ^ 17 + 9016223744 * y ^ 16 + 1067350214656 * y ^ 15 + 87153028593664 * y ^ 14 + 5207389390393344 * y ^ 13 + 235720207307669504 * y ^ 12 + 8257346236680568832 * y ^ 11 + 226702639600761815040 * y ^ 10 + 4909854359207956742144 * y ^ 9 + 84005800409477251858432 * y ^ 8 + 1131789446131264628719616 * y ^ 7 + 11907834373688732543877120 * y ^ 6 + 96432321939401017657393152 * y ^ 5 + 587388908781269887527944192 * y ^ 4 + 2594719423544004161799454720 * y ^ 3 + 7821554342373549445904072704 * y ^ 2 + 14347772598728656688192159744 * y + 12047605777636242979272261632 := by
    have hx_eq : x = 23 + y := by omega
    rw [hx_eq]
    dsimp only [P22Z]
    ring
  have hpos : 0 < (x ^ 2 - 161) ^ 11 - P22Z x := by
    rw [heq]
    positivity
  omega

private lemma pow11_lt_P22Z {x : ℤ} (hx : 146 ≤ x) : (x ^ 2 - 162) ^ 11 < P22Z x := by
  set y := x - 146
  have hy0 : 0 ≤ y := by omega
  have heq : P22Z x - (x ^ 2 - 162) ^ 11 =
      11 * y ^ 20 + 32120 * y ^ 19 + 44419331 * y ^ 18 + 38681630988 * y ^ 17 + 23788326400927 * y ^ 16 + 10981043879082464 * y ^ 15 + 3947607830076676106 * y ^ 14 + 1131579427326053239512 * y ^ 13 + 262644200535758955650218 * y ^ 12 + 49838815862601181140554736 * y ^ 11 + 7772485925737091801770176638 * y ^ 10 + 997681191738684942023575744792 * y ^ 9 + 105187672519054318769159437360430 * y ^ 8 + 9056133680072959194444281034291424 * y ^ 7 + 630170840481442281760924987195995909 * y ^ 6 + 34875808612132047817906188075172797468 * y ^ 5 + 1498043285769942237773443872909294934805 * y ^ 4 + 48087188937509109123101657301265490521000 * y ^ 3 + 1083930874187747770899227991379898337328659 * y ^ 2 + 15274117969658163087968484812441700663969388 * y + 100983777131778862239907156648910149323446171 := by
    have hx_eq : x = 146 + y := by omega
    rw [hx_eq]
    dsimp only [P22Z]
    ring
  have hpos : 0 < P22Z x - (x ^ 2 - 162) ^ 11 := by
    rw [heq]
    positivity
  omega

private lemma quad_and_lin_bounds {u v : ℤ} (hv : 146 ≤ v) (hvu : v < u)
    (hPeq : P22Z u = 25 * P22Z v) :
    M2_lo * (v * v - 162) < D2 * (u * u - 161) ∧
    D2 * (u * u - 162) < M2_hi * (v * v - 161) ∧
    A_lo * v ^ 2 - 25 * D1 < D1 * u * v ∧
    D1 * u < A_hi * v := by
  have hu146 : 146 ≤ u := by omega
  have hM2_lo_pow : M2_lo ^ 11 < 25 * D2 ^ 11 := by dsimp [M2_lo, D2]; norm_num
  have hM2_hi_pow : 25 * D2 ^ 11 < M2_hi ^ 11 := by dsimp [M2_hi, D2]; norm_num
  have hv_lo_pos : 0 < v ^ 2 - 162 := by nlinarith
  have hv_hi_pos : 0 < v ^ 2 - 161 := by nlinarith
  have hu_lo_pos : 0 < u ^ 2 - 162 := by nlinarith
  have hu_hi_pos : 0 < u ^ 2 - 161 := by nlinarith
  have hD2_pos : 0 < D2 := by dsimp [D2]; norm_num
  have hM2_lo_pos : 0 < M2_lo := by dsimp [M2_lo]; norm_num
  have hM2_hi_pos : 0 < M2_hi := by dsimp [M2_hi]; norm_num
  have hquad_lo : M2_lo * (v ^ 2 - 162) < D2 * (u ^ 2 - 161) := by
    have hpow : (M2_lo * (v ^ 2 - 162)) ^ 11 < (D2 * (u ^ 2 - 161)) ^ 11 := by
      rw [mul_pow, mul_pow]
      have h1 : (v ^ 2 - 162) ^ 11 < P22Z v := pow11_lt_P22Z hv
      have h2 : P22Z u < (u ^ 2 - 161) ^ 11 := P22Z_lt_pow11 (by omega)
      have h3 : 25 * (v ^ 2 - 162) ^ 11 < (u ^ 2 - 161) ^ 11 := by linarith only [h1, h2, hPeq]
      have hD2_11_pos : 0 < D2 ^ 11 := pow_pos hD2_pos 11
      have hv_11_pos : 0 < (v ^ 2 - 162) ^ 11 := pow_pos hv_lo_pos 11
      calc M2_lo ^ 11 * (v ^ 2 - 162) ^ 11
          < (25 * D2 ^ 11) * (v ^ 2 - 162) ^ 11 := mul_lt_mul_of_pos_right hM2_lo_pow hv_11_pos
        _ = D2 ^ 11 * (25 * (v ^ 2 - 162) ^ 11) := by ring
        _ < D2 ^ 11 * (u ^ 2 - 161) ^ 11 := mul_lt_mul_of_pos_left h3 hD2_11_pos
    exact lt_of_pow_lt_pow_left₀ 11 (by positivity) hpow
  have hquad_hi : D2 * (u ^ 2 - 162) < M2_hi * (v ^ 2 - 161) := by
    have hpow : (D2 * (u ^ 2 - 162)) ^ 11 < (M2_hi * (v ^ 2 - 161)) ^ 11 := by
      rw [mul_pow, mul_pow]
      have h1 : (u ^ 2 - 162) ^ 11 < P22Z u := pow11_lt_P22Z hu146
      have h2 : P22Z v < (v ^ 2 - 161) ^ 11 := P22Z_lt_pow11 (by omega)
      have h3 : (u ^ 2 - 162) ^ 11 < 25 * (v ^ 2 - 161) ^ 11 := by linarith only [h1, h2, hPeq]
      have hD2_11_pos : 0 < D2 ^ 11 := pow_pos hD2_pos 11
      have hv_11_pos : 0 < (v ^ 2 - 161) ^ 11 := pow_pos hv_hi_pos 11
      calc D2 ^ 11 * (u ^ 2 - 162) ^ 11
          < D2 ^ 11 * (25 * (v ^ 2 - 161) ^ 11) := mul_lt_mul_of_pos_left h3 hD2_11_pos
        _ = (25 * D2 ^ 11) * (v ^ 2 - 161) ^ 11 := by ring
        _ < M2_hi ^ 11 * (v ^ 2 - 161) ^ 11 := mul_lt_mul_of_pos_right hM2_hi_pow hv_11_pos
    exact lt_of_pow_lt_pow_left₀ 11 (by positivity) hpow
  have hlin_hi : D1 * u < A_hi * v := by
    have h162 : 162 * D2 < 161 * M2_hi := by dsimp [D2, M2_hi]; norm_num
    have hu2_lt : D2 * u ^ 2 < M2_hi * v ^ 2 := by linarith only [hquad_hi, h162]
    have hA_hi_sq : M2_hi * D1 ^ 2 < A_hi ^ 2 * D2 := by dsimp [M2_hi, D1, A_hi, D2]; norm_num
    have hD1_sq_pos : 0 < D1 ^ 2 := by dsimp [D1]; norm_num
    have hv_sq_pos : 0 < v ^ 2 := by positivity
    have hsq : D2 * (D1 * u) ^ 2 < D2 * (A_hi * v) ^ 2 := by
      calc D2 * (D1 * u) ^ 2
          = D1 ^ 2 * (D2 * u ^ 2) := by ring
        _ < D1 ^ 2 * (M2_hi * v ^ 2) := mul_lt_mul_of_pos_left hu2_lt hD1_sq_pos
        _ = (M2_hi * D1 ^ 2) * v ^ 2 := by ring
        _ < (A_hi ^ 2 * D2) * v ^ 2 := mul_lt_mul_of_pos_right hA_hi_sq hv_sq_pos
        _ = D2 * (A_hi * v) ^ 2 := by ring
    have hsq' : (D1 * u) ^ 2 < (A_hi * v) ^ 2 := lt_of_mul_lt_mul_left hsq (le_of_lt hD2_pos)
    have hA_hi_pos : 0 < A_hi := by dsimp [A_hi]; norm_num
    have hAv_pos : 0 < A_hi * v := mul_pos hA_hi_pos (by omega)
    nlinarith only [hsq', hAv_pos]
  have hlin_lo : A_lo * v ^ 2 - 25 * D1 < D1 * u * v := by
    have hD1_pos : 0 < D1 := by dsimp [D1]; norm_num
    have hA_lo_pos : 0 < A_lo := by dsimp [A_lo]; norm_num
    have hc4 : 0 < D1 ^ 2 * M2_lo - D2 * A_lo ^ 2 := by dsimp [D1, M2_lo, D2, A_lo]; norm_num
    have hc2 : 0 < (D1 ^ 2 * (161 * D2 - 162 * M2_lo) + 50 * D1 * D2 * A_lo) * 146 ^ 2 - 625 * D1 ^ 2 * D2 := by
      dsimp [D1, D2, M2_lo, A_lo]; norm_num
    have hc2_pos : 0 < D1 ^ 2 * (161 * D2 - 162 * M2_lo) + 50 * D1 * D2 * A_lo := by
      dsimp [D1, D2, M2_lo, A_lo]; norm_num
    have hv_sq_ge : 146 ^ 2 ≤ v ^ 2 := by nlinarith only [hv]
    have hv_sq_pos : 0 < v ^ 2 := by positivity
    have hpoly_pos : 0 < (D1 ^ 2 * M2_lo - D2 * A_lo ^ 2) * v ^ 4 +
        (D1 ^ 2 * (161 * D2 - 162 * M2_lo) + 50 * D1 * D2 * A_lo) * v ^ 2 - 625 * D1 ^ 2 * D2 := by
      have h1 : 0 < (D1 ^ 2 * M2_lo - D2 * A_lo ^ 2) * v ^ 4 := by positivity
      have h2 : (D1 ^ 2 * (161 * D2 - 162 * M2_lo) + 50 * D1 * D2 * A_lo) * 146 ^ 2 ≤
          (D1 ^ 2 * (161 * D2 - 162 * M2_lo) + 50 * D1 * D2 * A_lo) * v ^ 2 :=
        mul_le_mul_of_nonneg_left hv_sq_ge (le_of_lt hc2_pos)
      linarith only [h1, h2, hc2]
    have hsq_le : D2 * (A_lo * v ^ 2 - 25 * D1) ^ 2 <
        D1 ^ 2 * v ^ 2 * (M2_lo * (v ^ 2 - 162) + 161 * D2) := by
      have hid : D1 ^ 2 * v ^ 2 * (M2_lo * (v ^ 2 - 162) + 161 * D2) -
          D2 * (A_lo * v ^ 2 - 25 * D1) ^ 2 =
          (D1 ^ 2 * M2_lo - D2 * A_lo ^ 2) * v ^ 4 +
          (D1 ^ 2 * (161 * D2 - 162 * M2_lo) + 50 * D1 * D2 * A_lo) * v ^ 2 - 625 * D1 ^ 2 * D2 := by
        ring
      linarith only [hid, hpoly_pos]
    have hmul_u2 : M2_lo * (v ^ 2 - 162) + 161 * D2 < D2 * u ^ 2 := by linarith only [hquad_lo]
    have hsq_lt : D2 * (A_lo * v ^ 2 - 25 * D1) ^ 2 < D2 * (D1 * u * v) ^ 2 := by
      calc D2 * (A_lo * v ^ 2 - 25 * D1) ^ 2
          < D1 ^ 2 * v ^ 2 * (M2_lo * (v ^ 2 - 162) + 161 * D2) := hsq_le
        _ < D1 ^ 2 * v ^ 2 * (D2 * u ^ 2) := mul_lt_mul_of_pos_left hmul_u2 (by positivity)
        _ = D2 * (D1 * u * v) ^ 2 := by ring
    have hsq' : (A_lo * v ^ 2 - 25 * D1) ^ 2 < (D1 * u * v) ^ 2 :=
      lt_of_mul_lt_mul_left hsq_lt (le_of_lt hD2_pos)
    have hrhs_pos : 0 < D1 * u * v := by positivity
    nlinarith only [hsq', hrhs_pos]
  refine ⟨?_, ?_, hlin_lo, hlin_hi⟩
  · simpa [sq] using hquad_lo
  · simpa [sq] using hquad_hi

private lemma checkRangeA_sound {pk qk pk1 qk1 B A_lo_w : ℤ} {k : ℕ}
    (h : checkRangeA pk qk pk1 qk1 B A_lo_w k = true) :
    ∀ t < k, checkPair22 ((A_lo_w + (t : ℤ)) * qk + B * qk1) ((A_lo_w + (t : ℤ)) * pk + B * pk1) = true := by
  induction k with
  | zero => intro t ht; omega
  | succ k ih =>
    simp only [checkRangeA, Bool.and_eq_true] at h
    intro t ht
    rcases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.mp ht) with rfl | hlt
    · exact h.1
    · exact ih h.2 t hlt

private lemma checkRangeB_sound {pk qk pk1 qk1 det : ℤ} {k : ℕ}
    (h : checkRangeB pk qk pk1 qk1 det k = true) :
    ∀ j < k,
      let b : ℤ := -(j : ℤ)
      let B : ℤ := b * det
      let A_lo_w : ℤ := (qk - B * qk1) / qk
      let A_hi_w : ℤ := (qk1 - B * qk1) / qk
      checkRangeA pk qk pk1 qk1 B A_lo_w ((A_hi_w - A_lo_w).toNat + 1) = true := by
  induction k with
  | zero => intro j hj; omega
  | succ k ih =>
    simp only [checkRangeB, Bool.and_eq_true] at h
    intro j hj
    rcases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.mp hj) with rfl | hlt
    · exact h.1
    · exact ih h.2 j hlt

private lemma checkWindow_sound {pk qk pk1 qk1 det : ℤ} {m n : ℕ}
    (hw : checkWindow pk qk pk1 qk1 det = true)
    (hv_ge311 : (311 : ℤ) ≤ ((2 * n + 23 : ℕ) : ℤ))
    (hv_lo : qk ≤ ((2 * n + 23 : ℕ) : ℤ))
    (hv_hi : ((2 * n + 23 : ℕ) : ℤ) ≤ qk1)
    (hmn : n < m)
    (hmid : P22 (2 * m + 23) = 25 * P22 (2 * n + 23)) : False := by
  simp only [checkWindow, Bool.and_eq_true, decide_eq_true_eq] at hw
  rcases hw with ⟨⟨hqk_pos, hqk_lt, hdet_pm, hdet_eq, herr_lo, herr_hi⟩, hRB⟩
  set u : ℤ := ((2 * m + 23 : ℕ) : ℤ)
  set v : ℤ := ((2 * n + 23 : ℕ) : ℤ)
  have hPeq : P22Z u = 25 * P22Z v := by
    have hzm : (P22 (2 * m + 23) : ℤ) = P22Z u := P22_cast (by omega)
    have hzn : (P22 (2 * n + 23) : ℤ) = P22Z v := P22_cast (by omega)
    have hmidz : (P22 (2 * m + 23) : ℤ) = 25 * (P22 (2 * n + 23) : ℤ) := by exact_mod_cast hmid
    linarith only [hzm, hzn, hmidz]
  obtain ⟨hquad_lo, hquad_hi, hlin_lo, hlin_hi⟩ :=
    quad_and_lin_bounds (by omega) (by omega) hPeq
  set b : ℤ := qk * u - pk * v
  have hD1_pos : 0 < D1 := by dsimp [D1]; norm_num
  have hv_pos : 0 < v := by omega
  have hb_lo : -25 ≤ b := by
    have hmul : qk * (A_lo * v ^ 2 - 25 * D1) < qk * (D1 * u * v) :=
      mul_lt_mul_of_pos_left hlin_lo hqk_pos
    have h1 : (qk * A_lo - D1 * pk) * v ^ 2 - 25 * D1 * qk < (D1 * v) * b := by
      have hrhs : (D1 * v) * b = qk * (D1 * u * v) - D1 * pk * v ^ 2 := by dsimp [b]; ring
      have hlhs : (qk * A_lo - D1 * pk) * v ^ 2 - 25 * D1 * qk =
          qk * (A_lo * v ^ 2 - 25 * D1) - D1 * pk * v ^ 2 := by ring
      linarith only [hmul, hrhs, hlhs]
    have h2 : -(D1 * v) < (qk * A_lo - D1 * pk) * v ^ 2 := by
      by_cases hneg : qk * A_lo - D1 * pk < 0
      · have hle : (qk * A_lo - D1 * pk) * qk1 ≤ (qk * A_lo - D1 * pk) * v := by
          nlinarith only [hneg, hv_hi]
        have hlt : -D1 < (qk * A_lo - D1 * pk) * v := lt_of_lt_of_le herr_lo hle
        nlinarith only [hlt, hv_pos]
      · have hnn : 0 ≤ (qk * A_lo - D1 * pk) * v ^ 2 := by nlinarith only [hneg, hv_pos]
        nlinarith only [hnn, hD1_pos, hv_pos]
    have h3 : -25 * (D1 * v) ≤ -25 * D1 * qk := by nlinarith only [hv_lo, hD1_pos]
    have h4 : (D1 * v) * (-26) < (D1 * v) * b := by linarith only [h1, h2, h3]
    have h5 : -26 < b := lt_of_mul_lt_mul_left h4 (by positivity)
    omega
  have hb_hi : b ≤ 0 := by
    have hmul : qk * (D1 * u) < qk * (A_hi * v) := mul_lt_mul_of_pos_left hlin_hi hqk_pos
    have h1 : D1 * b < (qk * A_hi - D1 * pk) * v := by
      have hlhs : D1 * b = qk * (D1 * u) - D1 * pk * v := by dsimp [b]; ring
      have hrhs : (qk * A_hi - D1 * pk) * v = qk * (A_hi * v) - D1 * pk * v := by ring
      linarith only [hmul, hlhs, hrhs]
    have h2 : (qk * A_hi - D1 * pk) * v < D1 := by
      by_cases hpos : 0 < qk * A_hi - D1 * pk
      · have hle : (qk * A_hi - D1 * pk) * v ≤ (qk * A_hi - D1 * pk) * qk1 := by
          nlinarith only [hpos, hv_hi]
        exact lt_of_le_of_lt hle herr_hi
      · have hnp : (qk * A_hi - D1 * pk) * v ≤ 0 := by nlinarith only [hpos, hv_pos]
        linarith only [hnp, hD1_pos]
    have h3 : D1 * b < D1 * 1 := by linarith only [h1, h2]
    have h4 : b < 1 := lt_of_mul_lt_mul_left h3 (le_of_lt hD1_pos)
    omega
  have hdet2 : det * det = 1 := by rcases hdet_pm with rfl | rfl <;> norm_num
  set B : ℤ := b * det
  set A : ℤ := det * (pk1 * v - qk1 * u)
  have hv_lin : A * qk + B * qk1 = v := by
    have hlin : (A * qk + B * qk1) = det * (pk1 * qk - pk * qk1) * v := by
      dsimp [A, B, b]; ring
    rw [hlin, hdet_eq, hdet2, one_mul]
  have hu_lin : A * pk + B * pk1 = u := by
    have hlin : (A * pk + B * pk1) = det * (pk1 * qk - pk * qk1) * u := by
      dsimp [A, B, b]; ring
    rw [hlin, hdet_eq, hdet2, one_mul]
  set j : ℕ := (-b).toNat
  have hj_lt : j < 26 := by omega
  have hj_eq : -(j : ℤ) = b := by omega
  have hRA := checkRangeB_sound hRB j hj_lt
  dsimp only at hRA
  rw [hj_eq] at hRA
  set A_lo_w : ℤ := (qk - B * qk1) / qk
  set A_hi_w : ℤ := (qk1 - B * qk1) / qk
  have hcomm_A : A * qk = qk * A := mul_comm A qk
  have hA_ge : A_lo_w ≤ A := by
    have hdiv := Int.mul_ediv_add_emod (qk - B * qk1) qk
    have hrem : 0 ≤ (qk - B * qk1) % qk := Int.emod_nonneg _ (ne_of_gt hqk_pos)
    have hmul : qk * A_lo_w ≤ qk * A := by dsimp [A_lo_w]; linarith only [hdiv, hrem, hv_lo, hv_lin, hcomm_A]
    exact le_of_mul_le_mul_left hmul hqk_pos
  have hA_le : A ≤ A_hi_w := by
    have hdiv := Int.mul_ediv_add_emod (qk1 - B * qk1) qk
    have hrem : (qk1 - B * qk1) % qk < qk := Int.emod_lt_of_pos _ hqk_pos
    have hmul : qk * A < qk * (A_hi_w + 1) := by dsimp [A_hi_w]; linarith only [hdiv, hrem, hv_hi, hv_lin, hcomm_A]
    have hlt : A < A_hi_w + 1 := lt_of_mul_lt_mul_left hmul (le_of_lt hqk_pos)
    omega
  set t : ℕ := (A - A_lo_w).toNat
  have ht_lt : t < (A_hi_w - A_lo_w).toNat + 1 := by omega
  have ht_eq : A_lo_w + (t : ℤ) = A := by omega
  have hpair := checkRangeA_sound hRA t ht_lt
  rw [ht_eq, hv_lin, hu_lin] at hpair
  dsimp only [checkPair22] at hpair
  have hcond1 : ¬ (v < 311 ∨ v % 2 ≠ 1 ∨ u % 2 ≠ 1) := by omega
  have hcond2 : ¬ ¬ (M2_lo * (v * v - 162) < D2 * (u * u - 161) ∧
      D2 * (u * u - 162) < M2_hi * (v * v - 161)) := not_not.mpr ⟨hquad_lo, hquad_hi⟩
  simp only [hcond1, hcond2, ↓reduceIte, decide_eq_true_eq] at hpair
  have hu_toNat : u.toNat = 2 * m + 23 := by dsimp [u]; omega
  have hv_toNat : v.toNat = 2 * n + 23 := by dsimp [v]; omega
  rw [hu_toNat, hv_toNat] at hpair
  exact hpair hmid

private lemma checkChain_sound {lo hi : ℤ} {ws : List (ℤ × ℤ × ℤ × ℤ × ℤ)} {m n : ℕ}
    (hc : checkChain lo ws hi = true)
    (hv_ge311 : (311 : ℤ) ≤ ((2 * n + 23 : ℕ) : ℤ))
    (hv_lo : lo ≤ ((2 * n + 23 : ℕ) : ℤ))
    (hv_hi : ((2 * n + 23 : ℕ) : ℤ) < hi)
    (hmn : n < m)
    (hmid : P22 (2 * m + 23) = 25 * P22 (2 * n + 23)) : False := by
  induction ws generalizing lo with
  | nil =>
    simp only [checkChain, decide_eq_true_eq] at hc
    omega
  | cons w rest ih =>
    rcases w with ⟨pk, qk, pk1, qk1, det⟩
    simp only [checkChain, Bool.and_eq_true, decide_eq_true_eq] at hc
    by_cases hle : ((2 * n + 23 : ℕ) : ℤ) ≤ qk1
    · exact checkWindow_sound hc.1.2 hv_ge311 (le_trans hc.1.1 hv_lo) hle hmn hmid
    · exact ih hc.2 (by omega)

/-! ## 3. Exact Square Completion, Modular Divisibility, and Level-1 Asymptotic Bound -/

private lemma P22Z_eq (x : ℤ) : 65536 * P22Z x = Q22Z x ^ 2 + R22Z x := by
  dsimp only [P22Z, Q22Z, R22Z]
  ring

private lemma Q22Z_shift23 (y : ℤ) :
    Q22Z (23 + y) = 256 * y ^ 11 + 64768 * y ^ 10 + 7221632 * y ^ 9 + 467009664 * y ^ 8 + 19391531104 * y ^ 7 + 540442837088 * y ^ 6 + 10258454241904 * y ^ 5 + 131658841137296 * y ^ 4 + 1108629575790022 * y ^ 3 + 5749994870248222 * y ^ 2 + 16152139239268557 * y + 17760863021043351 := by
  dsimp only [Q22Z]
  ring

private lemma negR22Z_shift23 (y : ℤ) :
    -R22Z (23 + y) = 463278576995462272 * y ^ 10 + 106554072708956322560 * y ^ 9 + 10811921362572121066880 * y ^ 8 + 636583023600360805084160 * y ^ 7 + 24050977303586127948238724 * y ^ 6 + 608283918246255043177325864 * y ^ 5 + 10409999848415311860497051776 * y ^ 4 + 118773418664342779471180481952 * y ^ 3 + 862480355875000906041479838093 * y ^ 2 + 3589557996178420652941668589014 * y + 6485287797223628996668891389201 := by
  dsimp only [R22Z]
  ring

private lemma Q22Z_pos {v : ℤ} (hv : 23 ≤ v) : 0 < Q22Z v := by
  set y := v - 23
  have hy0 : 0 ≤ y := by omega
  have hsh := Q22Z_shift23 y
  rw [show 23 + y = v by omega] at hsh
  rw [hsh]
  positivity

private lemma R22Z_lt_of_lt {v u : ℤ} (hv : 23 ≤ v) (hvu : v < u) : R22Z u < R22Z v := by
  set xlo := v - 23
  set xhi := u - 23
  have hx0 : 0 ≤ xlo := by omega
  have hlt : xlo < xhi := by omega
  have h1 := negR22Z_shift23 xlo
  have h2 := negR22Z_shift23 xhi
  rw [show 23 + xlo = v by omega] at h1
  rw [show 23 + xhi = u by omega] at h2
  have hneg : -R22Z v < -R22Z u := by
    rw [h1, h2]
    have hpow10 : xlo ^ 10 ≤ xhi ^ 10 := pow_le_pow_left₀ hx0 (le_of_lt hlt) 10
    have hm10 : (463278576995462272 : ℤ) * xlo ^ 10 ≤ (463278576995462272 : ℤ) * xhi ^ 10 := by linarith only [hpow10]
    have hpow9 : xlo ^ 9 ≤ xhi ^ 9 := pow_le_pow_left₀ hx0 (le_of_lt hlt) 9
    have hm9 : (106554072708956322560 : ℤ) * xlo ^ 9 ≤ (106554072708956322560 : ℤ) * xhi ^ 9 := by linarith only [hpow9]
    have hpow8 : xlo ^ 8 ≤ xhi ^ 8 := pow_le_pow_left₀ hx0 (le_of_lt hlt) 8
    have hm8 : (10811921362572121066880 : ℤ) * xlo ^ 8 ≤ (10811921362572121066880 : ℤ) * xhi ^ 8 := by linarith only [hpow8]
    have hpow7 : xlo ^ 7 ≤ xhi ^ 7 := pow_le_pow_left₀ hx0 (le_of_lt hlt) 7
    have hm7 : (636583023600360805084160 : ℤ) * xlo ^ 7 ≤ (636583023600360805084160 : ℤ) * xhi ^ 7 := by linarith only [hpow7]
    have hpow6 : xlo ^ 6 ≤ xhi ^ 6 := pow_le_pow_left₀ hx0 (le_of_lt hlt) 6
    have hm6 : (24050977303586127948238724 : ℤ) * xlo ^ 6 ≤ (24050977303586127948238724 : ℤ) * xhi ^ 6 := by linarith only [hpow6]
    have hpow5 : xlo ^ 5 ≤ xhi ^ 5 := pow_le_pow_left₀ hx0 (le_of_lt hlt) 5
    have hm5 : (608283918246255043177325864 : ℤ) * xlo ^ 5 ≤ (608283918246255043177325864 : ℤ) * xhi ^ 5 := by linarith only [hpow5]
    have hpow4 : xlo ^ 4 ≤ xhi ^ 4 := pow_le_pow_left₀ hx0 (le_of_lt hlt) 4
    have hm4 : (10409999848415311860497051776 : ℤ) * xlo ^ 4 ≤ (10409999848415311860497051776 : ℤ) * xhi ^ 4 := by linarith only [hpow4]
    have hpow3 : xlo ^ 3 ≤ xhi ^ 3 := pow_le_pow_left₀ hx0 (le_of_lt hlt) 3
    have hm3 : (118773418664342779471180481952 : ℤ) * xlo ^ 3 ≤ (118773418664342779471180481952 : ℤ) * xhi ^ 3 := by linarith only [hpow3]
    have hpow2 : xlo ^ 2 ≤ xhi ^ 2 := pow_le_pow_left₀ hx0 (le_of_lt hlt) 2
    have hm2 : (862480355875000906041479838093 : ℤ) * xlo ^ 2 ≤ (862480355875000906041479838093 : ℤ) * xhi ^ 2 := by linarith only [hpow2]
    have hlt1 : (3589557996178420652941668589014 : ℤ) * xlo < (3589557996178420652941668589014 : ℤ) * xhi := by linarith only [hlt]
    linarith only [hm10, hm9, hm8, hm7, hm6, hm5, hm4, hm3, hm2, hlt1]
  omega

private lemma negR22_s5_strictMono {a b : ℤ} (ha : 0 ≤ a) (hab : a < b) :
    negR22_s5 a < negR22_s5 b := by
  dsimp only [negR22_s5]
  have hpow10 : a ^ 10 ≤ b ^ 10 := pow_le_pow_left₀ ha (le_of_lt hab) 10
  have hm10 : (463278576995462272 : ℤ) * a ^ 10 ≤ (463278576995462272 : ℤ) * b ^ 10 := by linarith only [hpow10]
  have hpow9 : a ^ 9 ≤ b ^ 9 := pow_le_pow_left₀ ha (le_of_lt hab) 9
  have hm9 : (532770363544781612800 : ℤ) * a ^ 9 ≤ (532770363544781612800 : ℤ) * b ^ 9 := by linarith only [hpow9]
  have hpow8 : a ^ 8 ≤ b ^ 8 := pow_le_pow_left₀ ha (le_of_lt hab) 8
  have hm8 : (270298034064303026672000 : ℤ) * a ^ 8 ≤ (270298034064303026672000 : ℤ) * b ^ 8 := by linarith only [hpow8]
  have hpow7 : a ^ 7 ≤ b ^ 7 := pow_le_pow_left₀ ha (le_of_lt hab) 7
  have hm7 : (79572877950045100635520000 : ℤ) * a ^ 7 ≤ (79572877950045100635520000 : ℤ) * b ^ 7 := by linarith only [hpow7]
  have hpow6 : a ^ 6 ≤ b ^ 6 := pow_le_pow_left₀ ha (le_of_lt hab) 6
  have hm6 : (15031860814741329967649202500 : ℤ) * a ^ 6 ≤ (15031860814741329967649202500 : ℤ) * b ^ 6 := by linarith only [hpow6]
  have hpow5 : a ^ 5 ≤ b ^ 5 := pow_le_pow_left₀ ha (le_of_lt hab) 5
  have hm5 : (1900887244519547009929143325000 : ℤ) * a ^ 5 ≤ (1900887244519547009929143325000 : ℤ) * b ^ 5 := by linarith only [hpow5]
  have hpow4 : a ^ 4 ≤ b ^ 4 := pow_le_pow_left₀ ha (le_of_lt hab) 4
  have hm4 : (162656247631489247820266434000000 : ℤ) * a ^ 4 ≤ (162656247631489247820266434000000 : ℤ) * b ^ 4 := by linarith only [hpow4]
  have hpow3 : a ^ 3 ≤ b ^ 3 := pow_le_pow_left₀ ha (le_of_lt hab) 3
  have hm3 : (9279173333151779646185975152500000 : ℤ) * a ^ 3 ≤ (9279173333151779646185975152500000 : ℤ) * b ^ 3 := by linarith only [hpow3]
  have hpow2 : a ^ 2 ≤ b ^ 2 := pow_le_pow_left₀ ha (le_of_lt hab) 2
  have hm2 : (336906389013672228922453061755078125 : ℤ) * a ^ 2 ≤ (336906389013672228922453061755078125 : ℤ) * b ^ 2 := by linarith only [hpow2]
  have hlt1 : (7010855461285977837776696462917968750 : ℤ) * a < (7010855461285977837776696462917968750 : ℤ) * b := by linarith only [hab]
  linarith only [hm10, hm9, hm8, hm7, hm6, hm5, hm4, hm3, hm2, hlt1]

private lemma negR22_s5_eval (u : ℤ) : -5 ^ 10 * R22Z u = negR22_s5 (5 * u - 115) := by
  dsimp only [R22Z, negR22_s5]
  ring

private lemma Q22Z_odd (a : ℤ) : ∃ k : ℤ, Q22Z (2 * a + 1) = 2 * k + 1 := by
  refine ⟨262144 * a ^ 11 + 1441792 * a ^ 10 - 54427648 * a ^ 9 - 255737856 * a ^ 8 + 3810138112 * a ^ 7 + 14539019264 * a ^ 6 - 107520047360 * a ^ 5 - 305751597184 * a ^ 4 + 1094924386072 * a ^ 3 + 1955580340516 * a ^ 2 - 5038264351827 * a - 2855608753520, ?_⟩
  dsimp only [Q22Z]
  ring

private lemma dvd_Q22Z_of_mod {p x r : ℤ} (hxr : p ∣ x - r) (hr : p ∣ Q22Z r) :
    p ∣ Q22Z x := by
  have hpow : ∀ k : ℕ, p ∣ x ^ k - r ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have heq : x ^ (k + 1) - r ^ (k + 1) = x * (x ^ k - r ^ k) + (x - r) * r ^ k := by ring
      rw [heq]
      exact dvd_add (dvd_mul_of_dvd_right ih x) (dvd_mul_of_dvd_left hxr (r ^ k))
  have hdiff : p ∣ Q22Z x - Q22Z r := by
    have heq : Q22Z x - Q22Z r =
        256 * (x ^ 11 - r ^ 11) - 226688 * (x ^ 9 - r ^ 9) + 67609696 * (x ^ 7 - r ^ 7) -
        8111362160 * (x ^ 5 - r ^ 5) + 352497378310 * (x ^ 3 - r ^ 3) -
        6055670906453 * (x ^ 1 - r ^ 1) := by
      dsimp only [Q22Z]; ring
    rw [heq]
    exact dvd_sub
      (dvd_add
        (dvd_sub
          (dvd_add
            (dvd_sub (dvd_mul_of_dvd_right (hpow 11) _) (dvd_mul_of_dvd_right (hpow 9) _))
            (dvd_mul_of_dvd_right (hpow 7) _))
          (dvd_mul_of_dvd_right (hpow 5) _))
        (dvd_mul_of_dvd_right (hpow 3) _))
      (dvd_mul_of_dvd_right (hpow 1) _)
  have hsum := dvd_add hdiff hr
  simpa using hsum

private lemma Q22Z_3_dvd (x : ℤ) : (3 : ℤ) ∣ Q22Z x := by
  have hxr : (3 : ℤ) ∣ x - x % 3 := ⟨x / 3, by omega⟩
  apply dvd_Q22Z_of_mod hxr
  have hr : x % 3 = 0 ∨ x % 3 = 1 ∨ x % 3 = 2 := by omega
  rcases hr with h | h | h <;> rw [h] <;> dsimp only [Q22Z] <;> norm_num

private lemma Q22Z_11_dvd (x : ℤ) : (11 : ℤ) ∣ Q22Z x := by
  have hxr : (11 : ℤ) ∣ x - x % 11 := ⟨x / 11, by omega⟩
  apply dvd_Q22Z_of_mod hxr
  have hr : x % 11 = 0 ∨ x % 11 = 1 ∨ x % 11 = 2 ∨ x % 11 = 3 ∨ x % 11 = 4 ∨
      x % 11 = 5 ∨ x % 11 = 6 ∨ x % 11 = 7 ∨ x % 11 = 8 ∨ x % 11 = 9 ∨ x % 11 = 10 := by omega
  rcases hr with h | h | h | h | h | h | h | h | h | h | h <;>
    rw [h] <;> dsimp only [Q22Z] <;> norm_num

private lemma Q22Z_diff_66_dvd (a b : ℤ) :
    (66 : ℤ) ∣ 5 * Q22Z (2 * b + 1) - Q22Z (2 * a + 1) := by
  obtain ⟨ka, hka⟩ := Q22Z_odd a
  obtain ⟨kb, hkb⟩ := Q22Z_odd b
  obtain ⟨q3a, hq3a⟩ := Q22Z_3_dvd (2 * a + 1)
  obtain ⟨q3b, hq3b⟩ := Q22Z_3_dvd (2 * b + 1)
  obtain ⟨q11a, hq11a⟩ := Q22Z_11_dvd (2 * a + 1)
  obtain ⟨q11b, hq11b⟩ := Q22Z_11_dvd (2 * b + 1)
  set Z := 5 * Q22Z (2 * b + 1) - Q22Z (2 * a + 1)
  have h2 : Z = 2 * (5 * kb - ka + 2) := by linarith only [hka, hkb]
  have h3 : Z = 3 * (5 * q3b - q3a) := by linarith only [hq3a, hq3b]
  have h11 : Z = 11 * (5 * q11b - q11a) := by linarith only [hq11a, hq11b]
  have h33 : (33 : ℤ) ∣ Z := by
    refine ⟨4 * (5 * q11b - q11a) - (5 * q3b - q3a), ?_⟩
    calc Z = (4 * 3 - 11) * Z := by ring
      _ = 4 * 3 * Z - 11 * Z := by ring
      _ = 4 * 3 * (11 * (5 * q11b - q11a)) - 11 * (3 * (5 * q3b - q3a)) := by rw [← h11, ← h3]
      _ = 33 * (4 * (5 * q11b - q11a) - (5 * q3b - q3a)) := by ring
  obtain ⟨K33, hK33⟩ := h33
  refine ⟨17 * K33 - (5 * kb - ka + 2), ?_⟩
  calc Z = (17 * 2 - 33) * Z := by ring
    _ = 17 * 2 * Z - 33 * Z := by ring
    _ = 17 * 2 * (33 * K33) - 33 * (2 * (5 * kb - ka + 2)) := by rw [← hK33, ← h2]
    _ = 66 * (17 * K33 - (5 * kb - ka + 2)) := by ring

private lemma P22Z_prod_scaled5 (u : ℤ) :
    5 ^ 22 * P22Z u =
      ∏ j ∈ Finset.Icc (1 : ℕ) 11, ((5 * u) ^ 2 - 25 * (2 * (j : ℤ) - 1) ^ 2) := by
  have hIcc : Finset.Icc (1 : ℕ) 11 = {1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11} := by decide
  rw [hIcc]
  simp only [Finset.prod_insert, Finset.mem_insert, Finset.mem_singleton,
    Finset.prod_singleton, OfNat.one_ne_ofNat, Nat.reduceEqDiff, or_self, not_false_eq_true]
  dsimp only [P22Z]
  ring

private lemma P22Z_hom65_gt {v : ℤ} (hv : 84570688476672 ≤ v) :
    25 * 5 ^ 22 * P22Z v <
      ∏ j ∈ Finset.Icc (1 : ℕ) 11, ((6 * v) ^ 2 - 25 * (2 * (j : ℤ) - 1) ^ 2) := by
  set y := v - 84570688476672
  have hy0 : 0 ≤ y := by omega
  have hprod : (∏ j ∈ Finset.Icc (1 : ℕ) 11, ((6 * v) ^ 2 - 25 * (2 * (j : ℤ) - 1) ^ 2)) -
      25 * 5 ^ 22 * P22Z v = 72017059066876511 * y ^ 22 + 133991709881719802768386021530624 * y ^ 21 + 118983597126067156098901449257901168209183369419 * y ^ 20 + 67083498175883142231761166869252516247702245752097304734853120 * y ^ 19 + 26948163724250536046023215873374543334133312682550700382501695133255854402665 * y ^ 18 + 8204489133631002779568964359116429102091004056109317949438083787705643973055912353640147968 * y ^ 17 + 1965934668119886247928614874695995524784051028434695965409439006450772954567750811951600377412735374884197 * y ^ 16 + 380023882018414757922523318721240150512940871526357730088402513976297350409624612995722339877207216724094294339742523392 * y ^ 15 + 60260402512265453693143213391739642760653706647651161940135434661410516037575204750067795663495711577180687113448108832283547626903670 * y ^ 14 + 7927521355201255801447783408475103085537100510328330626979404745518542144736604420521950762295632106232803380931505948468807807803881467532586711040 * y ^ 13 + 871566720599757053324600473899953301816264125312759360977104308668668763757871712564184574272200946829056161781966464820986362158287150131074979117483191439887694 * y ^ 12 + 80409815579429103790081683465069957962850201875528620143460614243604296336113780229768523186302477348189201264389810263616771443446857854986733699368187733948742239341995257856 * y ^ 11 + 6233620675181666769409224833821204328430445810034385051024759739926457504633918527857276070936084503145627320533723494466398089583271872760898056895177938582747982044579278248610372639640946 * y ^ 10 + 405524301694254244735285351581931158555257430468318911413184459653914352321456763903612891527655669131604614600903647484108312079928014036920208621256847085178107456306086031756236564948541306018193930240 * y ^ 9 + 22047087463910181682320226625383474185639336927445202200473093563450107625511497519081584809391339319739495108778993106228309356343264079005007538198281273393673268470397110836447181076525478863018751274471516181065930 * y ^ 8 + 994419928388420539027100326690339043860052685809091159667348436576759090798548082287687204170230323448839251850480869358447364301002044298654589752734925221784529366666845916234183648562458936248964813296767829532222435514373824512 * y ^ 7 + 36793215365695071641582839936683209894121505529504830846778021663335716786536642671722965692466122505855753624919460803463385206087343775006550609331503532553559691679327073480730687563561957807667735741214826253612203117419790510431000068705403 * y ^ 6 + 1098221489910811539435724005321644601736272616136010112829339120867024033050173525570538153221434322808398889099004006970197184308884738837565711004110771479732340738309861869108574024606538752264605312289556713030371634060829614926068984875216439232372927488 * y ^ 5 + 25799263194898284601995741190763951016214862914276037488112689526406967795943883419725695223499573902735129706292377013133946892944589178632766618011417861033739998883809077360091036426945653028631567720162961457360383815790981722731777083785148617445618959987193977680135 * y ^ 4 + 459339252754402611462977074691929396085155223313011632638208686504836862959340709994270197464880147771560848255675690905233574596945896548103620167768926691498694597256727544054321188114796537935244722154779990337538672234024348022955028893506239065581669058109252240570086381175531520 * y ^ 3 + 5826995527469982625405088849528649454881479746602389118618420648692343350902044029501614548144472680457004109232994764140630020290603275094653375310539044356447920198349696171463271815275519192169728676168794582814406765453200698490308798283965002646508387367460228828056435171122231154721313193441 * y ^ 2 + 46932668905583327814164399624566212138619741065451159311265656957104807487850247876250006694690840344808774752448187957227040094543909116078433878612177506546256638811470417128379217404250859390875025337547551460559903308695959931845046753051255705969069398099042963067848048953273255562369456287678663703604224 * y + 180414914608767192142528882624471190175282754028212262130453221812826809438117138917328819970608894008661113537794308680391080350708383561780615477881524908711667501162842987287379402470443057428803950176692561323370518379424768343275927392253086598218858962742741717995960722074417893649456966787173491820455420907721137624 := by
    have hIcc : Finset.Icc (1 : ℕ) 11 = {1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11} := by decide
    rw [hIcc]
    simp only [Finset.prod_insert, Finset.mem_insert, Finset.mem_singleton,
      Finset.prod_singleton, OfNat.one_ne_ofNat, Nat.reduceEqDiff, or_self, not_false_eq_true]
    have hv_eq : v = 84570688476672 + y := by omega
    rw [hv_eq]
    dsimp only [P22Z]
    ring
  have hpos : 0 < (∏ j ∈ Finset.Icc (1 : ℕ) 11, ((6 * v) ^ 2 - 25 * (2 * (j : ℤ) - 1) ^ 2)) -
      25 * 5 ^ 22 * P22Z v := by
    rw [hprod]
    positivity
  omega

private lemma negR22_s5_upper65 {v : ℤ} (hv : 84570688476672 ≤ v) :
    negR22_s5 (6 * v - 115) < 25 * 5 ^ 10 * (-R22Z v) := by
  set y := v - 84570688476672
  have hy0 : 0 ≤ y := by omega
  have hdiff : 25 * 5 ^ 10 * (-R22Z v) - negR22_s5 (6 * v - 115) =
      85092437363145608309888128 * y ^ 10 + 71963260119593122417110995922830577500160 * y ^ 9 + 27386921040029206967744967314906097371526327474069635840 * y ^ 8 + 6176348713630730664931700881834795352417599176898752391289470089953280 * y ^ 7 + 914091610221577137524578357796510455163245442784434919600875579604564074511723651780 * y ^ 6 + 92766428168626184391676590519477624700656537802954643980881065006124113924228916618437451173793792 * y ^ 5 + 6537767248118712730678609364509639190843198027820904458238750757637959302260076945381760703910004527711539126020 * y ^ 4 + 315944844156363903430338131599030160956950734599156983935437114051936380374263024656090628785245102866339349282248803417415680 * y ^ 3 + 10019877371609450866939331302169758701175395326503351185561301200220996082484774395275240531465979761314178961141459090872930594045790180485 * y ^ 2 + 188308428393075091910905745622349295531934699502637803078698542419121502028361057965237331531277386801407863079635006898909993386009664699081881508469760 * y + 1592537343516245013755242359282437939783013719117443589444024813309552546656604876698425263329283412315538298129958133915526730951852988705408597058120547443241910272 := by
    have hv_eq : v = 84570688476672 + y := by omega
    rw [hv_eq]
    dsimp only [R22Z, negR22_s5]
    ring
  have hpos : 0 < 25 * 5 ^ 10 * (-R22Z v) - negR22_s5 (6 * v - 115) := by
    rw [hdiff]
    positivity
  omega

private lemma thresh_22_pos {v : ℤ} (hv : 84570688476672 ≤ v) :
    0 < 66 * (10 * Q22Z v - 66) + 24 * R22Z v := by
  set y := v - 84570688476672
  have hy0 : 0 ≤ y := by omega
  have heq : 66 * (10 * Q22Z v - 66) + 24 * R22Z v =
      168960 * y ^ 11 + 146061012927312417792 * y ^ 10 + 57060827528754604419544033024872960 * y ^ 9 + 13284174208590573387237039924339448510849031485440 * y ^ 8 + 2045143868757714631169872065924749272511033157857175168693290880 * y ^ 7 + 218254781679466403490848761252397423267210385653967420351673429070218259235744 * y ^ 6 + 16437721266879533788697805429397748068416836533538472912131376514524972981580100997103361856 * y ^ 5 + 870926189293138543574813286587394654164088167456453854174819481434644312791546520796644417290426227187616 * y ^ 4 + 31667008788621615354106738727209255012426992164074402214099158559982047011155773063637735791993202857549089910463913848 * y ^ 3 + 747227245782681131023900887449717740807437629700712090526429645751570379960972027225902723974637580051512428060905755843750135605928 * y ^ 2 + 10178154183746115449499539375904461605340560563111375502408277258306636111249095693242459654953855518610444467564860965517755766335916465841581276 * y + 59334824578223123032931561313535712735527650116099312254222999785160738180127002759769470280831625616434663639078434437669151837729580542229609097245014742780 := by
    have hv_eq : v = 84570688476672 + y := by omega
    rw [hv_eq]
    dsimp only [Q22Z, R22Z]
    ring
  rw [heq]
  positivity

private lemma finset_prod_le_prod_int {ι : Type*} [DecidableEq ι] {s : Finset ι} {f g : ι → ℤ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hga : f a ≤ g a := hfg a (Finset.mem_insert_self a s)
    have hfs : ∀ i ∈ s, 0 ≤ f i := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hgs : ∀ i ∈ s, f i ≤ g i := fun i hi => hfg i (Finset.mem_insert_of_mem hi)
    have hps_nn : 0 ≤ ∏ i ∈ s, f i := Finset.prod_nonneg hfs
    exact mul_le_mul hga (ih hfs hgs) hps_nn (le_trans hfa hga)

private lemma finset_prod_le_prod_nat {ι : Type*} [DecidableEq ι] {s : Finset ι} {f g : ι → ℕ}
    (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact Nat.mul_le_mul (hfg a (Finset.mem_insert_self a s))
      (ih fun i hi => hfg i (Finset.mem_insert_of_mem hi))

private lemma asymp22_excl {m n : ℕ} (hmn : n < m) (hv_ge : (84570688476672 : ℤ) ≤ ((2 * n + 23 : ℕ) : ℤ))
    (hmid : P22 (2 * m + 23) = 25 * P22 (2 * n + 23)) : False := by
  set u : ℤ := ((2 * m + 23 : ℕ) : ℤ)
  set v : ℤ := ((2 * n + 23 : ℕ) : ℤ)
  have hv23 : 23 ≤ v := by omega
  have hvu : v < u := by omega
  have hPeq : P22Z u = 25 * P22Z v := by
    have hzm : (P22 (2 * m + 23) : ℤ) = P22Z u := P22_cast (by omega)
    have hzn : (P22 (2 * n + 23) : ℤ) = P22Z v := P22_cast (by omega)
    have hmidz : (P22 (2 * m + 23) : ℤ) = 25 * (P22 (2 * n + 23) : ℤ) := by exact_mod_cast hmid
    linarith only [hzm, hzn, hmidz]
  have hu65 : 5 * u < 6 * v := by
    by_contra hge
    have h65 : 6 * v ≤ 5 * u := by omega
    have hprod_le : (∏ j ∈ Finset.Icc (1 : ℕ) 11, ((6 * v) ^ 2 - 25 * (2 * (j : ℤ) - 1) ^ 2)) ≤
        ∏ j ∈ Finset.Icc (1 : ℕ) 11, ((5 * u) ^ 2 - 25 * (2 * (j : ℤ) - 1) ^ 2) := by
      refine finset_prod_le_prod_int ?_ ?_
      · intro j hj
        have hj' := Finset.mem_Icc.mp hj
        have h2j : 2 * (j : ℤ) - 1 ≤ 21 := by omega
        have h1 : 0 ≤ 2 * (j : ℤ) - 1 := by omega
        have hsq : (2 * (j : ℤ) - 1) ^ 2 ≤ 441 := by nlinarith
        nlinarith
      · intro j _
        have hsq : (6 * v) ^ 2 ≤ (5 * u) ^ 2 := by nlinarith
        omega
    have hgt := P22Z_hom65_gt hv_ge
    rw [← P22Z_prod_scaled5 u] at hprod_le
    linarith only [hPeq, hgt, hprod_le]
  have hR_bound : 25 * R22Z v < R22Z u := by
    have hs5_lt : negR22_s5 (5 * u - 115) < negR22_s5 (6 * v - 115) :=
      negR22_s5_strictMono (by omega) (by omega)
    have hup65 := negR22_s5_upper65 hv_ge
    rw [← negR22_s5_eval u] at hs5_lt
    linarith only [hs5_lt, hup65]
  have hQu_lt_5Qv : Q22Z u < 5 * Q22Z v := by
    have hsq_eq : Q22Z u ^ 2 + R22Z u = 25 * Q22Z v ^ 2 + 25 * R22Z v := by
      linarith only [P22Z_eq u, P22Z_eq v, hPeq]
    have hsq_lt : Q22Z u ^ 2 < (5 * Q22Z v) ^ 2 := by linarith only [hsq_eq, hR_bound]
    have hQv_pos := Q22Z_pos hv23
    nlinarith only [hsq_lt, hQv_pos]
  obtain ⟨d, hd⟩ := Q22Z_diff_66_dvd ((m : ℤ) + 11) ((n : ℤ) + 11)
  have hu_eq : 2 * ((m : ℤ) + 11) + 1 = u := by dsimp [u]; ring
  have hv_eq : 2 * ((n : ℤ) + 11) + 1 = v := by dsimp [v]; ring
  rw [hu_eq, hv_eq] at hd
  have hd_pos : 1 ≤ d := by nlinarith only [hd, hQu_lt_5Qv]
  have hQu_le : Q22Z u ≤ 5 * Q22Z v - 66 := by nlinarith only [hd, hd_pos]
  have hQu_nonneg : 0 ≤ Q22Z u := le_of_lt (Q22Z_pos (by omega))
  have hsq_le : Q22Z u ^ 2 ≤ (5 * Q22Z v - 66) ^ 2 := by nlinarith only [hQu_le, hQu_nonneg]
  have hRu_lt : R22Z u < R22Z v := R22Z_lt_of_lt hv23 hvu
  have hsq_eq : Q22Z u ^ 2 + R22Z u = 25 * Q22Z v ^ 2 + 25 * R22Z v := by
    linarith only [P22Z_eq u, P22Z_eq v, hPeq]
  have hneg_t : 66 * (10 * Q22Z v - 66) + 24 * R22Z v < 0 := by
    linarith only [hsq_le, hRu_lt, hsq_eq]
  exact absurd (thresh_22_pos hv_ge) (not_lt.mpr (le_of_lt hneg_t))

/-! ## 4. Main Theorems -/

/-- No integers `m ≥ n + 22` satisfy `∏_{i=1}^{22} (m + i) = 25 * ∏_{i=1}^{22} (n + i)`. -/
theorem no_sol_twenty_five_twenty_two_Icc :
    ¬ ∃ (m n : ℕ), m ≥ n + 22 ∧
      (∏ i ∈ Finset.Icc 1 22, (m + i)) = 25 * (∏ i ∈ Finset.Icc 1 22, (n + i)) := by
  rintro ⟨m, n, hmn, heq⟩
  have hmid : P22 (2 * m + 23) = 25 * P22 (2 * n + 23) := by
    have hm := prod22_midpoint m
    have hn := prod22_midpoint n
    have hmul : 2 ^ 22 * (∏ i ∈ Finset.Icc 1 22, (m + i)) =
        25 * (2 ^ 22 * (∏ i ∈ Finset.Icc 1 22, (n + i))) := by
      calc 2 ^ 22 * (∏ i ∈ Finset.Icc 1 22, (m + i))
          = 2 ^ 22 * (25 * (∏ i ∈ Finset.Icc 1 22, (n + i))) := by rw [heq]
        _ = 25 * (2 ^ 22 * (∏ i ∈ Finset.Icc 1 22, (n + i))) := by ring
    linarith only [hm, hn, hmul]
  by_cases hn_base : n < 220
  · exact base22_excl n hn_base m hmid
  · by_cases hv_cut : ((2 * n + 23 : ℕ) : ℤ) < 84570688476672
    · exact checkChain_sound cf_chain22_ok (by omega) (by omega) hv_cut (by omega) hmid
    · exact asymp22_excl (by omega) (by omega) hmid

/-- Official `Finset.range 22` formulation matching Erdős #686 (`N = 25`, `k = 22`). -/
theorem no_sol_twenty_five_twenty_two :
    ¬ ∃ (m n : ℕ), m ≥ n + 22 ∧
      (∏ i ∈ Finset.range 22, (m + i + 1)) = 25 * (∏ i ∈ Finset.range 22, (n + i + 1)) := by
  rintro ⟨m, n, hmn, heq⟩
  rw [prod22_range_eq_Icc m, prod22_range_eq_Icc n] at heq
  exact no_sol_twenty_five_twenty_two_Icc ⟨m, n, hmn, heq⟩

private lemma prod22_pos (n : ℕ) : 0 < ∏ i ∈ Finset.Icc 1 22, (n + i) := by
  apply Nat.pos_of_ne_zero
  intro h0
  obtain ⟨i, hi, hzi⟩ := Finset.prod_eq_zero_iff.mp h0
  rw [Finset.mem_Icc] at hi
  omega

/-- Full unrestricted length-22 exclusion (`m, n : ℕ`, no disjointness assumption needed). -/
theorem length_twenty_two (m n : ℕ) :
    (∏ i ∈ Finset.Icc 1 22, (m + i)) ≠ 25 * (∏ i ∈ Finset.Icc 1 22, (n + i)) := by
  intro heq
  by_cases hmn : m ≥ n + 22
  · exact no_sol_twenty_five_twenty_two_Icc ⟨m, n, hmn, heq⟩
  · by_cases hn_base : n < 220
    · have hmid : P22 (2 * m + 23) = 25 * P22 (2 * n + 23) := by
        have hm := prod22_midpoint m
        have hn := prod22_midpoint n
        have hmul : 2 ^ 22 * (∏ i ∈ Finset.Icc 1 22, (m + i)) =
            25 * (2 ^ 22 * (∏ i ∈ Finset.Icc 1 22, (n + i))) := by
          calc 2 ^ 22 * (∏ i ∈ Finset.Icc 1 22, (m + i))
              = 2 ^ 22 * (25 * (∏ i ∈ Finset.Icc 1 22, (n + i))) := by rw [heq]
            _ = 25 * (2 ^ 22 * (∏ i ∈ Finset.Icc 1 22, (n + i))) := by ring
        linarith only [hm, hn, hmul]
      exact base22_excl n hn_base m hmid
    · have h_pt : ∀ i ∈ Finset.Icc 1 22, 10 * (m + i) ≤ 11 * (n + i) := by
        intro i hi
        rw [Finset.mem_Icc] at hi
        omega
      have hprod : ∏ i ∈ Finset.Icc 1 22, (10 * (m + i)) ≤
          ∏ i ∈ Finset.Icc 1 22, (11 * (n + i)) := finset_prod_le_prod_nat h_pt
      have hcard : (Finset.Icc 1 22).card = 22 := by simp [Nat.card_Icc]
      rw [Finset.prod_mul_distrib, Finset.prod_const, hcard,
          Finset.prod_mul_distrib, Finset.prod_const, hcard, heq] at hprod
      have hP : 0 < ∏ i ∈ Finset.Icc 1 22, (n + i) := prod22_pos n
      have hpow : 11 ^ 22 < 10 ^ 22 * 25 := by norm_num
      nlinarith

/-- Direct interface to the `k = 22` case of `Erdos686.erdos_686.variants.twenty_five`. -/
theorem no_ratio_twenty_five_twenty_two (m n : ℕ) :
    (25 : ℚ) ≠ (∏ i ∈ Finset.Icc 1 22, (m + i)) / (∏ i ∈ Finset.Icc 1 22, (n + i)) := by
  intro h
  have hpos : 0 < ∏ i ∈ Finset.Icc 1 22, (n + i) := prod22_pos n
  have hd : ((∏ i ∈ Finset.Icc 1 22, (n + i) : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hpos.ne'
  have hz := (eq_div_iff hd).mp h
  have hn : 25 * (∏ i ∈ Finset.Icc 1 22, (n + i)) = ∏ i ∈ Finset.Icc 1 22, (m + i) := by
    exact_mod_cast hz
  exact length_twenty_two m n hn.symm

/-- Bridge theorem discharging the `k = 22` branch of `Erdos686.erdos_686.variants.twenty_five`. -/
theorem erdos_686_variants_twenty_five_k22_bridge :
    ¬ ∃ (n : ℕ), ∃ m ≥ n + 22,
      (25 : ℚ) = (∏ i ∈ Finset.Icc 1 22, (m + i)) / (∏ i ∈ Finset.Icc 1 22, (n + i)) := by
  rintro ⟨n, m, _, h⟩
  exact no_ratio_twenty_five_twenty_two m n h

end Contribution.Erdos686TwentyTwoTwentyFive
