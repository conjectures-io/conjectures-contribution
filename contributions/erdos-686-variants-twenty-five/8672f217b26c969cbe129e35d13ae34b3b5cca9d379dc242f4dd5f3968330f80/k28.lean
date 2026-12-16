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
# Unconditional Exclusion of k = 28 for Erdős Problem #686 (N = 25)

Proves via exact unscaled polynomial square-completion (`P_28(x) = Q_28(x)^2 + R_28(x)`,
`S = 1`), modular congruence (`100352 ∣ 5 * Q_28(2*b + 1) - Q_28(2*a + 1)` from
`Q_28(2*a + 1) ≡ 1024 [MOD 2048]` and `49 ∣ Q_28(x)`), Level-1 Taylor-shift positivity above
`v_0 = 301640653`, an exact 14th-power sandwich (`(x^2 - 262)^14 < P_28(x) < (x^2 - 261)^14`) feeding
a 9-window continued-fraction lattice elimination across `197 ≤ v < 301640653` (`decide +kernel`),
and finite bracket verification over `0 ≤ n < 280` (`decide +kernel`), that no integers `m, n : ℕ`
satisfy `∏ i ∈ Finset.Icc 1 28, (m + i) = 25 * ∏ i ∈ Finset.Icc 1 28, (n + i)` (nor `Finset.range 28`,
nor rational quotient `25`).
-/

namespace Contribution.Erdos686TwentyEightTwentyFive

def P28 (x : ℕ) : ℕ :=
  let x2 := x * x
  (x2 - 1) * (x2 - 9) * (x2 - 25) * (x2 - 49) * (x2 - 81) * (x2 - 121) *
    (x2 - 169) * (x2 - 225) * (x2 - 289) * (x2 - 361) * (x2 - 441) *
    (x2 - 529) * (x2 - 625) * (x2 - 729)

def P28Z (x : ℤ) : ℤ :=
  let x2 := x * x
  (x2 - 1) * (x2 - 9) * (x2 - 25) * (x2 - 49) * (x2 - 81) * (x2 - 121) *
    (x2 - 169) * (x2 - 225) * (x2 - 289) * (x2 - 361) * (x2 - 441) *
    (x2 - 529) * (x2 - 625) * (x2 - 729)

def Q28Z (x : ℤ) : ℤ :=
  x ^ 14 - 1827 * x ^ 12 + 1240533 * x ^ 10 - 392855199 * x ^ 8 + 59494839075 * x ^ 6 - 3998126300553 * x ^ 4 + 68922176202951 * x ^ 2 - 15390097202483829

def R28Z (x : ℤ) : ℤ :=
  -21098759979340624896 * x ^ 12 + 23842979238602673723392 * x ^ 10 - 9532983871938306010033152 * x ^ 8 + 1628940093510881216919490560 * x ^ 6 - 117251030005615363837162982400 * x ^ 4 + 2066038537427621024959391275008 * x ^ 2 - 236809527564209472536296346735616

def negR28_s5 (t : ℤ) : ℤ :=
  21098759979340624896 * t ^ 12 + 36711842364052687319040 * t ^ 11 + 28681619804366951293849600 * t ^ 10 + 13286577573844461843712000000 * t ^ 9 + 4058723564235180184310507520000 * t ^ 8 + 859927034450743928829885849600000 * t ^ 7 + 129339242527876186005750144000000000 * t ^ 6 + 13886401129782353308843789824000000000 * t ^ 5 + 1053814078746949894499786715264000000000 * t ^ 4 + 54985263568529866352278386921984000000000 * t ^ 3 + 1867101588058241854050718361679360000000000 * t ^ 2 + 36935750855817338502008263679641600000000000 * t + 321161495697989422362069372254464000000000000

def D2 : ℤ := 10000000000000000000000000
def M2_lo : ℤ := 12584989506418267349927871
def M2_hi : ℤ := 12584989506418267349927872
def D1 : ℤ := 10000000000000000000000000
def A_lo : ℤ := 11218283962540022702938738
def A_hi : ℤ := 11218283962540022702938740

private lemma mul_lt_mul_nat {a b c d : ℕ} (hab : a < b) (hcd : c < d) (hd : 0 < d) :
    a * c < b * d :=
  Nat.lt_of_le_of_lt (Nat.mul_le_mul_left a (Nat.le_of_lt hcd))
    (Nat.mul_lt_mul_of_pos_right hab hd)

private lemma P28_strictMono {a b : ℕ} (ha : 27 ≤ a) (hab : a < b) : P28 a < P28 b := by
  have hb : 27 ≤ b := by omega
  have hab2 : a * a < b * b := mul_lt_mul_nat hab hab (by omega)
  have ha2 : 729 ≤ a * a := Nat.mul_le_mul ha ha
  dsimp only [P28]
  have p1 := mul_lt_mul_nat (by omega : a * a - 1 < b * b - 1) (by omega : a * a - 9 < b * b - 9) (by omega)
  have p2 := mul_lt_mul_nat p1 (by omega : a * a - 25 < b * b - 25) (by omega)
  have p3 := mul_lt_mul_nat p2 (by omega : a * a - 49 < b * b - 49) (by omega)
  have p4 := mul_lt_mul_nat p3 (by omega : a * a - 81 < b * b - 81) (by omega)
  have p5 := mul_lt_mul_nat p4 (by omega : a * a - 121 < b * b - 121) (by omega)
  have p6 := mul_lt_mul_nat p5 (by omega : a * a - 169 < b * b - 169) (by omega)
  have p7 := mul_lt_mul_nat p6 (by omega : a * a - 225 < b * b - 225) (by omega)
  have p8 := mul_lt_mul_nat p7 (by omega : a * a - 289 < b * b - 289) (by omega)
  have p9 := mul_lt_mul_nat p8 (by omega : a * a - 361 < b * b - 361) (by omega)
  have p10 := mul_lt_mul_nat p9 (by omega : a * a - 441 < b * b - 441) (by omega)
  have p11 := mul_lt_mul_nat p10 (by omega : a * a - 529 < b * b - 529) (by omega)
  have p12 := mul_lt_mul_nat p11 (by omega : a * a - 625 < b * b - 625) (by omega)
  exact mul_lt_mul_nat p12 (by omega : a * a - 729 < b * b - 729) (by omega)

private lemma P28_mono {a b : ℕ} (ha : 27 ≤ a) (hab : a ≤ b) : P28 a ≤ P28 b := by
  rcases Nat.eq_or_lt_of_le hab with rfl | hlt
  · exact le_rfl
  · exact le_of_lt (P28_strictMono ha hlt)

private lemma P28_cast {x : ℕ} (hx : 27 ≤ x) : (P28 x : ℤ) = P28Z (x : ℤ) := by
  have h729 : 729 ≤ x * x := Nat.mul_le_mul hx hx
  dsimp only [P28, P28Z]
  zify [show 1 ≤ x * x by omega, show 9 ≤ x * x by omega, show 25 ≤ x * x by omega,
    show 49 ≤ x * x by omega, show 81 ≤ x * x by omega, show 121 ≤ x * x by omega,
    show 169 ≤ x * x by omega, show 225 ≤ x * x by omega, show 289 ≤ x * x by omega,
    show 361 ≤ x * x by omega, show 441 ≤ x * x by omega, show 529 ≤ x * x by omega,
    show 625 ≤ x * x by omega, h729]

private lemma prod28_midpoint (m : ℕ) :
    2 ^ 28 * (∏ i ∈ Finset.Icc 1 28, (m + i)) = P28 (2 * m + 29) := by
  have hIcc : Finset.Icc 1 28 =
      {1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28} := by
    decide
  rw [hIcc]
  simp only [Finset.prod_insert, Finset.mem_insert, Finset.mem_singleton,
    Finset.prod_singleton, OfNat.one_ne_ofNat, Nat.reduceEqDiff, or_self, not_false_eq_true]
  zify
  rw [P28_cast (by omega)]
  dsimp only [P28Z]
  push_cast
  ring

private lemma prod28_range_eq_Icc (m : ℕ) :
    (∏ i ∈ Finset.range 28, (m + i + 1)) = ∏ i ∈ Finset.Icc 1 28, (m + i) := by
  have hIcc : Finset.Icc 1 28 = (Finset.range 28).image (· + 1) := by decide
  rw [hIcc, Finset.prod_image (fun a _ b _ hab => by omega)]
  refine Finset.prod_congr rfl fun i _ => ?_
  ring

/-! ## 1. Finite Bracket Verification for 0 ≤ n < 280 -/

def advanceBracket28 (rhs u : ℕ) : ℕ → ℕ
  | 0 => u
  | fuel + 1 => if P28 u < rhs then advanceBracket28 rhs (u + 2) fuel else u

def findBracket28 (v : ℕ) : ℕ :=
  let rhs := 25 * P28 v
  let u0 := if v < 220 then v + 2 else 2 * ((v * 11219022673) / 20000000000) - 1
  advanceBracket28 rhs u0 30

def check28_v (v : ℕ) : Bool :=
  let rhs := 25 * P28 v
  let u := findBracket28 v
  decide (u ≥ 29 ∧ u % 2 = 1 ∧ P28 (u - 2) < rhs ∧ rhs < P28 u)

def stepBase28 (n : ℕ) : Bool := check28_v (2 * n + 29)

def checkBlock (stepFn : ℕ → Bool) (start : ℕ) : ℕ → Bool
  | 0 => true
  | k + 1 => stepFn (start + k) && checkBlock stepFn start k

theorem base28_ok : checkBlock stepBase28 0 280 = true := by
  decide +kernel

private lemma check28_v_sound {v : ℕ} (hc : check28_v v = true) :
    ∀ m : ℕ, P28 (2 * m + 29) ≠ 25 * P28 v := by
  simp only [check28_v, decide_eq_true_eq] at hc
  rcases hc with ⟨hu29, hu_odd, hlo, hhi⟩
  intro m heq
  set u := findBracket28 v
  set x := 2 * m + 29
  by_cases hxu : x < u
  · have hle : x ≤ u - 2 := by omega
    have hpm : P28 x ≤ P28 (u - 2) := P28_mono (by omega) hle
    omega
  · have hge : u ≤ x := by omega
    have hpm : P28 u ≤ P28 x := P28_mono (by omega) hge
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

private lemma base28_excl : ∀ n < 280, ∀ m : ℕ, P28 (2 * m + 29) ≠ 25 * P28 (2 * n + 29) := by
  intro n hn m
  have hcell := checkBlock_sound base28_ok n hn
  simp only [Nat.zero_add, stepBase28] at hcell
  exact check28_v_sound hcell m

/-! ## 2. Exact 14th-Power Sandwich & Continued-Fraction Lattice Exclusion (197 ≤ v < 301640653) -/

def checkPair28 (v u : ℤ) : Bool :=
  if v < 197 ∨ v % 2 ≠ 1 ∨ u % 2 ≠ 1 then true
  else if ¬ (M2_lo * (v * v - 262) < D2 * (u * u - 261) ∧
             D2 * (u * u - 262) < M2_hi * (v * v - 261)) then true
  else decide (P28 u.toNat ≠ 25 * P28 v.toNat)

def checkRangeA (pk qk pk1 qk1 B A_lo_w : ℤ) : ℕ → Bool
  | 0 => true
  | k + 1 =>
    let A := A_lo_w + (k : ℤ)
    checkPair28 (A * qk + B * qk1) (A * pk + B * pk1) && checkRangeA pk qk pk1 qk1 B A_lo_w k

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
  checkRangeB pk qk pk1 qk1 det 32

def checkChain (lo : ℤ) : List (ℤ × ℤ × ℤ × ℤ × ℤ) → ℤ → Bool
  | [], hi => decide (hi ≤ lo)
  | (pk, qk, pk1, qk1, det) :: rest, hi =>
    decide (qk ≤ lo) && checkWindow pk qk pk1 qk1 det && checkChain qk1 rest hi

def cfWindows28 : List (ℤ × ℤ × ℤ × ℤ × ℤ) := [
  (221, 197, 5571, 4966, 1),
  (5571, 4966, 5792, 5163, -1),
  (5792, 5163, 109827, 97900, 1),
  (109827, 97900, 115619, 103063, -1),
  (115619, 103063, 341065, 304026, 1),
  (341065, 304026, 2162009, 1927219, -1),
  (2162009, 1927219, 2503074, 2231245, 1),
  (2503074, 2231245, 4665083, 4158464, -1),
  (4665083, 4158464, 338389050, 301640653, 1)
]

theorem cf_chain28_ok : checkChain 197 cfWindows28 301640653 = true := by
  decide +kernel

private lemma P28Z_lt_pow14 {x : ℤ} (hx : 29 ≤ x) : P28Z x < (x ^ 2 - 261) ^ 14 := by
  set y := x - 29
  have hy0 : 0 ≤ y := by omega
  have heq : (x ^ 2 - 261) ^ 14 - P28Z x =
      380016 * y ^ 24 + 264491136 * y ^ 23 + 87054644352 * y ^ 22 + 18023148109824 * y ^ 21 + 2633564252487168 * y ^ 20 + 288888960499915776 * y ^ 19 + 24705003202494311424 * y ^ 18 + 1688431649560174891008 * y ^ 17 + 93796081885917350486016 * y ^ 16 + 4285164528468053352579072 * y ^ 15 + 162282823238992889258901504 * y ^ 14 + 5120086093160046128181411840 * y ^ 13 + 134931692822039364703344721920 * y ^ 12 + 2971560085703307795916510986240 * y ^ 11 + 54600434883210205496613606522880 * y ^ 10 + 833922803825596963198890105896960 * y ^ 9 + 10522213833731827626338844096331776 * y ^ 8 + 108695905351559641209939461104730112 * y ^ 7 + 907581332340561862379354472887353344 * y ^ 6 + 6015876290010131637127609387422056448 * y ^ 5 + 30848166737412301094646933043229491200 * y ^ 4 + 117725854821876806438318783739199488000 * y ^ 3 + 314100291439409729531285694956175360000 * y ^ 2 + 521821752721291310290438033265131520000 * y + 405676566601099287882028785074176000000 := by
    have hx_eq : x = 29 + y := by omega
    rw [hx_eq]
    dsimp only [P28Z]
    ring
  have hpos : 0 < (x ^ 2 - 261) ^ 14 - P28Z x := by
    rw [heq]
    positivity
  omega

private lemma pow14_lt_P28Z {x : ℤ} (hx : 166 ≤ x) : (x ^ 2 - 262) ^ 14 < P28Z x := by
  set y := x - 166
  have hy0 : 0 ≤ y := by omega
  have heq : P28Z x - (x ^ 2 - 262) ^ 14 =
      14 * y ^ 26 + 60424 * y ^ 25 + 124952191 * y ^ 24 + 164800780144 * y ^ 23 + 155677491753108 * y ^ 22 + 112126841376243408 * y ^ 21 + 64000824442477499577 * y ^ 20 + 29705055213041953568824 * y ^ 19 + 11413551598321302863750590 * y ^ 18 + 3676870302752849205166117864 * y ^ 17 + 1002109358599915800645171005867 * y ^ 16 + 232496903173768075785341773959200 * y ^ 15 + 46097104464592667482447070265520472 * y ^ 14 + 7825425699089877082675147897175877600 * y ^ 13 + 1137464285202711270624857231592151653627 * y ^ 12 + 141310748098122454817740297281948085869336 * y ^ 11 + 14947473017628766322852633525684623070222270 * y ^ 10 + 1338037648706076799888019895198383991362054216 * y ^ 9 + 100463156470885063796052430679070427329559184601 * y ^ 8 + 6247549531168948202965438267041428526171429411504 * y ^ 7 + 316124316756832727018238918110987774736552413301684 * y ^ 6 + 12686771564637617977277626466652727163807685580887504 * y ^ 5 + 388624743310133319052546480336630962999357124007082171 * y ^ 4 + 8539814758922962373955129156337307268985396333365168648 * y ^ 3 + 120033977155973249343333734506000932651176518957933961250 * y ^ 2 + 815653960215230809171649362696061874172317252852706974168 * y + 125404800703774359223098559008434894902060131277579851729 := by
    have hx_eq : x = 166 + y := by omega
    rw [hx_eq]
    dsimp only [P28Z]
    ring
  have hpos : 0 < P28Z x - (x ^ 2 - 262) ^ 14 := by
    rw [heq]
    positivity
  omega

private lemma quad_and_lin_bounds {u v : ℤ} (hv : 166 ≤ v) (hvu : v < u)
    (hPeq : P28Z u = 25 * P28Z v) :
    M2_lo * (v * v - 262) < D2 * (u * u - 261) ∧
    D2 * (u * u - 262) < M2_hi * (v * v - 261) ∧
    A_lo * v ^ 2 - 31 * D1 < D1 * u * v ∧
    D1 * u < A_hi * v := by
  have hu166 : 166 ≤ u := by omega
  have hM2_lo_pow : M2_lo ^ 14 < 25 * D2 ^ 14 := by dsimp [M2_lo, D2]; norm_num
  have hM2_hi_pow : 25 * D2 ^ 14 < M2_hi ^ 14 := by dsimp [M2_hi, D2]; norm_num
  have hv_lo_pos : 0 < v ^ 2 - 262 := by nlinarith
  have hv_hi_pos : 0 < v ^ 2 - 261 := by nlinarith
  have hu_lo_pos : 0 < u ^ 2 - 262 := by nlinarith
  have hu_hi_pos : 0 < u ^ 2 - 261 := by nlinarith
  have hD2_pos : 0 < D2 := by dsimp [D2]; norm_num
  have hM2_lo_pos : 0 < M2_lo := by dsimp [M2_lo]; norm_num
  have hM2_hi_pos : 0 < M2_hi := by dsimp [M2_hi]; norm_num
  have hquad_lo : M2_lo * (v ^ 2 - 262) < D2 * (u ^ 2 - 261) := by
    have hpow : (M2_lo * (v ^ 2 - 262)) ^ 14 < (D2 * (u ^ 2 - 261)) ^ 14 := by
      rw [mul_pow, mul_pow]
      have h1 : (v ^ 2 - 262) ^ 14 < P28Z v := pow14_lt_P28Z hv
      have h2 : P28Z u < (u ^ 2 - 261) ^ 14 := P28Z_lt_pow14 (by omega)
      have h3 : 25 * (v ^ 2 - 262) ^ 14 < (u ^ 2 - 261) ^ 14 := by linarith only [h1, h2, hPeq]
      have hD2_14_pos : 0 < D2 ^ 14 := pow_pos hD2_pos 14
      have hv_14_pos : 0 < (v ^ 2 - 262) ^ 14 := pow_pos hv_lo_pos 14
      calc M2_lo ^ 14 * (v ^ 2 - 262) ^ 14
          < (25 * D2 ^ 14) * (v ^ 2 - 262) ^ 14 := mul_lt_mul_of_pos_right hM2_lo_pow hv_14_pos
        _ = D2 ^ 14 * (25 * (v ^ 2 - 262) ^ 14) := by ring
        _ < D2 ^ 14 * (u ^ 2 - 261) ^ 14 := mul_lt_mul_of_pos_left h3 hD2_14_pos
    exact lt_of_pow_lt_pow_left₀ 14 (by positivity) hpow
  have hquad_hi : D2 * (u ^ 2 - 262) < M2_hi * (v ^ 2 - 261) := by
    have hpow : (D2 * (u ^ 2 - 262)) ^ 14 < (M2_hi * (v ^ 2 - 261)) ^ 14 := by
      rw [mul_pow, mul_pow]
      have h1 : (u ^ 2 - 262) ^ 14 < P28Z u := pow14_lt_P28Z hu166
      have h2 : P28Z v < (v ^ 2 - 261) ^ 14 := P28Z_lt_pow14 (by omega)
      have h3 : (u ^ 2 - 262) ^ 14 < 25 * (v ^ 2 - 261) ^ 14 := by linarith only [h1, h2, hPeq]
      have hD2_14_pos : 0 < D2 ^ 14 := pow_pos hD2_pos 14
      have hv_14_pos : 0 < (v ^ 2 - 261) ^ 14 := pow_pos hv_hi_pos 14
      calc D2 ^ 14 * (u ^ 2 - 262) ^ 14
          < D2 ^ 14 * (25 * (v ^ 2 - 261) ^ 14) := mul_lt_mul_of_pos_left h3 hD2_14_pos
        _ = (25 * D2 ^ 14) * (v ^ 2 - 261) ^ 14 := by ring
        _ < M2_hi ^ 14 * (v ^ 2 - 261) ^ 14 := mul_lt_mul_of_pos_right hM2_hi_pow hv_14_pos
    exact lt_of_pow_lt_pow_left₀ 14 (by positivity) hpow
  have hlin_hi : D1 * u < A_hi * v := by
    have h262 : 262 * D2 < 261 * M2_hi := by dsimp [D2, M2_hi]; norm_num
    have hu2_lt : D2 * u ^ 2 < M2_hi * v ^ 2 := by linarith only [hquad_hi, h262]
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
  have hlin_lo : A_lo * v ^ 2 - 31 * D1 < D1 * u * v := by
    have hD1_pos : 0 < D1 := by dsimp [D1]; norm_num
    have hA_lo_pos : 0 < A_lo := by dsimp [A_lo]; norm_num
    have hc4 : 0 < D1 ^ 2 * M2_lo - D2 * A_lo ^ 2 := by dsimp [D1, M2_lo, D2, A_lo]; norm_num
    have hc2 : 0 < (D1 ^ 2 * (261 * D2 - 262 * M2_lo) + 62 * D1 * D2 * A_lo) * 166 ^ 2 - 961 * D1 ^ 2 * D2 := by
      dsimp [D1, D2, M2_lo, A_lo]; norm_num
    have hc2_pos : 0 < D1 ^ 2 * (261 * D2 - 262 * M2_lo) + 62 * D1 * D2 * A_lo := by
      dsimp [D1, D2, M2_lo, A_lo]; norm_num
    have hv_sq_ge : 166 ^ 2 ≤ v ^ 2 := by nlinarith only [hv]
    have hv_sq_pos : 0 < v ^ 2 := by positivity
    have hpoly_pos : 0 < (D1 ^ 2 * M2_lo - D2 * A_lo ^ 2) * v ^ 4 +
        (D1 ^ 2 * (261 * D2 - 262 * M2_lo) + 62 * D1 * D2 * A_lo) * v ^ 2 - 961 * D1 ^ 2 * D2 := by
      have h1 : 0 < (D1 ^ 2 * M2_lo - D2 * A_lo ^ 2) * v ^ 4 := by positivity
      have h2 : (D1 ^ 2 * (261 * D2 - 262 * M2_lo) + 62 * D1 * D2 * A_lo) * 166 ^ 2 ≤
          (D1 ^ 2 * (261 * D2 - 262 * M2_lo) + 62 * D1 * D2 * A_lo) * v ^ 2 :=
        mul_le_mul_of_nonneg_left hv_sq_ge (le_of_lt hc2_pos)
      linarith only [h1, h2, hc2]
    have hsq_le : D2 * (A_lo * v ^ 2 - 31 * D1) ^ 2 <
        D1 ^ 2 * v ^ 2 * (M2_lo * (v ^ 2 - 262) + 261 * D2) := by
      have hid : D1 ^ 2 * v ^ 2 * (M2_lo * (v ^ 2 - 262) + 261 * D2) -
          D2 * (A_lo * v ^ 2 - 31 * D1) ^ 2 =
          (D1 ^ 2 * M2_lo - D2 * A_lo ^ 2) * v ^ 4 +
          (D1 ^ 2 * (261 * D2 - 262 * M2_lo) + 62 * D1 * D2 * A_lo) * v ^ 2 - 961 * D1 ^ 2 * D2 := by
        ring
      linarith only [hid, hpoly_pos]
    have hmul_u2 : M2_lo * (v ^ 2 - 262) + 261 * D2 < D2 * u ^ 2 := by linarith only [hquad_lo]
    have hsq_lt : D2 * (A_lo * v ^ 2 - 31 * D1) ^ 2 < D2 * (D1 * u * v) ^ 2 := by
      calc D2 * (A_lo * v ^ 2 - 31 * D1) ^ 2
          < D1 ^ 2 * v ^ 2 * (M2_lo * (v ^ 2 - 262) + 261 * D2) := hsq_le
        _ < D1 ^ 2 * v ^ 2 * (D2 * u ^ 2) := mul_lt_mul_of_pos_left hmul_u2 (by positivity)
        _ = D2 * (D1 * u * v) ^ 2 := by ring
    have hsq' : (A_lo * v ^ 2 - 31 * D1) ^ 2 < (D1 * u * v) ^ 2 :=
      lt_of_mul_lt_mul_left hsq_lt (le_of_lt hD2_pos)
    have hrhs_pos : 0 < D1 * u * v := by positivity
    nlinarith only [hsq', hrhs_pos]
  refine ⟨?_, ?_, hlin_lo, hlin_hi⟩
  · simpa [sq] using hquad_lo
  · simpa [sq] using hquad_hi

private lemma checkRangeA_sound {pk qk pk1 qk1 B A_lo_w : ℤ} {k : ℕ}
    (h : checkRangeA pk qk pk1 qk1 B A_lo_w k = true) :
    ∀ t < k, checkPair28 ((A_lo_w + (t : ℤ)) * qk + B * qk1) ((A_lo_w + (t : ℤ)) * pk + B * pk1) = true := by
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
    (hv_ge197 : (197 : ℤ) ≤ ((2 * n + 29 : ℕ) : ℤ))
    (hv_lo : qk ≤ ((2 * n + 29 : ℕ) : ℤ))
    (hv_hi : ((2 * n + 29 : ℕ) : ℤ) ≤ qk1)
    (hmn : n < m)
    (hmid : P28 (2 * m + 29) = 25 * P28 (2 * n + 29)) : False := by
  simp only [checkWindow, Bool.and_eq_true, decide_eq_true_eq] at hw
  rcases hw with ⟨⟨hqk_pos, hqk_lt, hdet_pm, hdet_eq, herr_lo, herr_hi⟩, hRB⟩
  set u : ℤ := ((2 * m + 29 : ℕ) : ℤ)
  set v : ℤ := ((2 * n + 29 : ℕ) : ℤ)
  have hPeq : P28Z u = 25 * P28Z v := by
    have hzm : (P28 (2 * m + 29) : ℤ) = P28Z u := P28_cast (by omega)
    have hzn : (P28 (2 * n + 29) : ℤ) = P28Z v := P28_cast (by omega)
    have hmidz : (P28 (2 * m + 29) : ℤ) = 25 * (P28 (2 * n + 29) : ℤ) := by exact_mod_cast hmid
    linarith only [hzm, hzn, hmidz]
  obtain ⟨hquad_lo, hquad_hi, hlin_lo, hlin_hi⟩ :=
    quad_and_lin_bounds (by omega) (by omega) hPeq
  set b : ℤ := qk * u - pk * v
  have hD1_pos : 0 < D1 := by dsimp [D1]; norm_num
  have hv_pos : 0 < v := by omega
  have hb_lo : -31 ≤ b := by
    have hmul : qk * (A_lo * v ^ 2 - 31 * D1) < qk * (D1 * u * v) :=
      mul_lt_mul_of_pos_left hlin_lo hqk_pos
    have h1 : (qk * A_lo - D1 * pk) * v ^ 2 - 31 * D1 * qk < (D1 * v) * b := by
      have hrhs : (D1 * v) * b = qk * (D1 * u * v) - D1 * pk * v ^ 2 := by dsimp [b]; ring
      have hlhs : (qk * A_lo - D1 * pk) * v ^ 2 - 31 * D1 * qk =
          qk * (A_lo * v ^ 2 - 31 * D1) - D1 * pk * v ^ 2 := by ring
      linarith only [hmul, hrhs, hlhs]
    have h2 : -(D1 * v) < (qk * A_lo - D1 * pk) * v ^ 2 := by
      by_cases hneg : qk * A_lo - D1 * pk < 0
      · have hle : (qk * A_lo - D1 * pk) * qk1 ≤ (qk * A_lo - D1 * pk) * v := by
          nlinarith only [hneg, hv_hi]
        have hlt : -D1 < (qk * A_lo - D1 * pk) * v := lt_of_lt_of_le herr_lo hle
        nlinarith only [hlt, hv_pos]
      · have hnn : 0 ≤ (qk * A_lo - D1 * pk) * v ^ 2 := by nlinarith only [hneg, hv_pos]
        nlinarith only [hnn, hD1_pos, hv_pos]
    have h3 : -31 * (D1 * v) ≤ -31 * D1 * qk := by nlinarith only [hv_lo, hD1_pos]
    have h4 : (D1 * v) * (-32) < (D1 * v) * b := by linarith only [h1, h2, h3]
    have h5 : -32 < b := lt_of_mul_lt_mul_left h4 (by positivity)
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
  have hj_lt : j < 32 := by omega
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
  dsimp only [checkPair28] at hpair
  have hcond1 : ¬ (v < 197 ∨ v % 2 ≠ 1 ∨ u % 2 ≠ 1) := by omega
  have hcond2 : ¬ ¬ (M2_lo * (v * v - 262) < D2 * (u * u - 261) ∧
      D2 * (u * u - 262) < M2_hi * (v * v - 261)) := not_not.mpr ⟨hquad_lo, hquad_hi⟩
  simp only [hcond1, hcond2, ↓reduceIte, decide_eq_true_eq] at hpair
  have hu_toNat : u.toNat = 2 * m + 29 := by dsimp [u]; omega
  have hv_toNat : v.toNat = 2 * n + 29 := by dsimp [v]; omega
  rw [hu_toNat, hv_toNat] at hpair
  exact hpair hmid

private lemma checkChain_sound {lo hi : ℤ} {ws : List (ℤ × ℤ × ℤ × ℤ × ℤ)} {m n : ℕ}
    (hc : checkChain lo ws hi = true)
    (hv_ge197 : (197 : ℤ) ≤ ((2 * n + 29 : ℕ) : ℤ))
    (hv_lo : lo ≤ ((2 * n + 29 : ℕ) : ℤ))
    (hv_hi : ((2 * n + 29 : ℕ) : ℤ) < hi)
    (hmn : n < m)
    (hmid : P28 (2 * m + 29) = 25 * P28 (2 * n + 29)) : False := by
  induction ws generalizing lo with
  | nil =>
    simp only [checkChain, decide_eq_true_eq] at hc
    omega
  | cons w rest ih =>
    rcases w with ⟨pk, qk, pk1, qk1, det⟩
    simp only [checkChain, Bool.and_eq_true, decide_eq_true_eq] at hc
    by_cases hle : ((2 * n + 29 : ℕ) : ℤ) ≤ qk1
    · exact checkWindow_sound hc.1.2 hv_ge197 (le_trans hc.1.1 hv_lo) hle hmn hmid
    · exact ih hc.2 (by omega)

/-! ## 3. Exact Square Completion, Modular Divisibility, and Level-1 Asymptotic Bound -/

private lemma P28Z_eq (x : ℤ) : P28Z x = Q28Z x ^ 2 + R28Z x := by
  dsimp only [P28Z, Q28Z, R28Z]
  ring

private lemma Q28Z_shift29 (y : ℤ) :
    Q28Z (29 + y) = y ^ 14 + 406 * y ^ 13 + 74704 * y ^ 12 + 8241800 * y ^ 11 + 607819352 * y ^ 10 + 31620160208 * y ^ 9 + 1193169367584 * y ^ 8 + 33061771782144 * y ^ 7 + 673153857397728 * y ^ 6 + 9968886794484800 * y ^ 5 + 104977562647102208 * y ^ 4 + 755181762758834432 * y ^ 3 + 3461237679375919360 * y ^ 2 + 8852931676965279232 * y + 9119118340130778112 := by
  dsimp only [Q28Z]
  ring

private lemma negR28Z_shift29 (y : ℤ) :
    -R28Z (29 + y) = 21098759979340624896 * y ^ 12 + 7342368472810537463808 * y ^ 11 + 1147264792174678051753984 * y ^ 10 + 106292620590755694749696000 * y ^ 9 + 6493957702776288294896812032 * y ^ 8 + 275176651024238057225563471872 * y ^ 7 + 8277711521784075904368009216000 * y ^ 6 + 177745934461214122353200509747200 * y ^ 5 + 2697764041592191729919453991075840 * y ^ 4 + 28152454947087291572366534104055808 * y ^ 3 + 191191202617163965854793560235966464 * y ^ 2 + 756444177527139092521129240159059968 * y + 1315477486378964673995036148754284544 := by
  dsimp only [R28Z]
  ring

private lemma Q28Z_pos {v : ℤ} (hv : 29 ≤ v) : 0 < Q28Z v := by
  set y := v - 29
  have hy0 : 0 ≤ y := by omega
  have hsh := Q28Z_shift29 y
  rw [show 29 + y = v by omega] at hsh
  rw [hsh]
  positivity

private lemma R28Z_lt_of_lt {v u : ℤ} (hv : 29 ≤ v) (hvu : v < u) : R28Z u < R28Z v := by
  set xlo := v - 29
  set xhi := u - 29
  have hx0 : 0 ≤ xlo := by omega
  have hlt : xlo < xhi := by omega
  have h1 := negR28Z_shift29 xlo
  have h2 := negR28Z_shift29 xhi
  rw [show 29 + xlo = v by omega] at h1
  rw [show 29 + xhi = u by omega] at h2
  have hneg : -R28Z v < -R28Z u := by
    rw [h1, h2]
    have hpow12 : xlo ^ 12 ≤ xhi ^ 12 := pow_le_pow_left₀ hx0 (le_of_lt hlt) 12
    have hm12 : (21098759979340624896 : ℤ) * xlo ^ 12 ≤ (21098759979340624896 : ℤ) * xhi ^ 12 := by linarith only [hpow12]
    have hpow11 : xlo ^ 11 ≤ xhi ^ 11 := pow_le_pow_left₀ hx0 (le_of_lt hlt) 11
    have hm11 : (7342368472810537463808 : ℤ) * xlo ^ 11 ≤ (7342368472810537463808 : ℤ) * xhi ^ 11 := by linarith only [hpow11]
    have hpow10 : xlo ^ 10 ≤ xhi ^ 10 := pow_le_pow_left₀ hx0 (le_of_lt hlt) 10
    have hm10 : (1147264792174678051753984 : ℤ) * xlo ^ 10 ≤ (1147264792174678051753984 : ℤ) * xhi ^ 10 := by linarith only [hpow10]
    have hpow9 : xlo ^ 9 ≤ xhi ^ 9 := pow_le_pow_left₀ hx0 (le_of_lt hlt) 9
    have hm9 : (106292620590755694749696000 : ℤ) * xlo ^ 9 ≤ (106292620590755694749696000 : ℤ) * xhi ^ 9 := by linarith only [hpow9]
    have hpow8 : xlo ^ 8 ≤ xhi ^ 8 := pow_le_pow_left₀ hx0 (le_of_lt hlt) 8
    have hm8 : (6493957702776288294896812032 : ℤ) * xlo ^ 8 ≤ (6493957702776288294896812032 : ℤ) * xhi ^ 8 := by linarith only [hpow8]
    have hpow7 : xlo ^ 7 ≤ xhi ^ 7 := pow_le_pow_left₀ hx0 (le_of_lt hlt) 7
    have hm7 : (275176651024238057225563471872 : ℤ) * xlo ^ 7 ≤ (275176651024238057225563471872 : ℤ) * xhi ^ 7 := by linarith only [hpow7]
    have hpow6 : xlo ^ 6 ≤ xhi ^ 6 := pow_le_pow_left₀ hx0 (le_of_lt hlt) 6
    have hm6 : (8277711521784075904368009216000 : ℤ) * xlo ^ 6 ≤ (8277711521784075904368009216000 : ℤ) * xhi ^ 6 := by linarith only [hpow6]
    have hpow5 : xlo ^ 5 ≤ xhi ^ 5 := pow_le_pow_left₀ hx0 (le_of_lt hlt) 5
    have hm5 : (177745934461214122353200509747200 : ℤ) * xlo ^ 5 ≤ (177745934461214122353200509747200 : ℤ) * xhi ^ 5 := by linarith only [hpow5]
    have hpow4 : xlo ^ 4 ≤ xhi ^ 4 := pow_le_pow_left₀ hx0 (le_of_lt hlt) 4
    have hm4 : (2697764041592191729919453991075840 : ℤ) * xlo ^ 4 ≤ (2697764041592191729919453991075840 : ℤ) * xhi ^ 4 := by linarith only [hpow4]
    have hpow3 : xlo ^ 3 ≤ xhi ^ 3 := pow_le_pow_left₀ hx0 (le_of_lt hlt) 3
    have hm3 : (28152454947087291572366534104055808 : ℤ) * xlo ^ 3 ≤ (28152454947087291572366534104055808 : ℤ) * xhi ^ 3 := by linarith only [hpow3]
    have hpow2 : xlo ^ 2 ≤ xhi ^ 2 := pow_le_pow_left₀ hx0 (le_of_lt hlt) 2
    have hm2 : (191191202617163965854793560235966464 : ℤ) * xlo ^ 2 ≤ (191191202617163965854793560235966464 : ℤ) * xhi ^ 2 := by linarith only [hpow2]
    have hlt1 : (756444177527139092521129240159059968 : ℤ) * xlo < (756444177527139092521129240159059968 : ℤ) * xhi := by linarith only [hlt]
    linarith only [hm12, hm11, hm10, hm9, hm8, hm7, hm6, hm5, hm4, hm3, hm2, hlt1]
  omega

private lemma negR28_s5_strictMono {a b : ℤ} (ha : 0 ≤ a) (hab : a < b) :
    negR28_s5 a < negR28_s5 b := by
  have hx0 : 0 ≤ a := ha
  dsimp only [negR28_s5]
  have hpow12 : a ^ 12 ≤ b ^ 12 := pow_le_pow_left₀ hx0 (le_of_lt hab) 12
  have hm12 : (21098759979340624896 : ℤ) * a ^ 12 ≤ (21098759979340624896 : ℤ) * b ^ 12 := by linarith only [hpow12]
  have hpow11 : a ^ 11 ≤ b ^ 11 := pow_le_pow_left₀ hx0 (le_of_lt hab) 11
  have hm11 : (36711842364052687319040 : ℤ) * a ^ 11 ≤ (36711842364052687319040 : ℤ) * b ^ 11 := by linarith only [hpow11]
  have hpow10 : a ^ 10 ≤ b ^ 10 := pow_le_pow_left₀ hx0 (le_of_lt hab) 10
  have hm10 : (28681619804366951293849600 : ℤ) * a ^ 10 ≤ (28681619804366951293849600 : ℤ) * b ^ 10 := by linarith only [hpow10]
  have hpow9 : a ^ 9 ≤ b ^ 9 := pow_le_pow_left₀ hx0 (le_of_lt hab) 9
  have hm9 : (13286577573844461843712000000 : ℤ) * a ^ 9 ≤ (13286577573844461843712000000 : ℤ) * b ^ 9 := by linarith only [hpow9]
  have hpow8 : a ^ 8 ≤ b ^ 8 := pow_le_pow_left₀ hx0 (le_of_lt hab) 8
  have hm8 : (4058723564235180184310507520000 : ℤ) * a ^ 8 ≤ (4058723564235180184310507520000 : ℤ) * b ^ 8 := by linarith only [hpow8]
  have hpow7 : a ^ 7 ≤ b ^ 7 := pow_le_pow_left₀ hx0 (le_of_lt hab) 7
  have hm7 : (859927034450743928829885849600000 : ℤ) * a ^ 7 ≤ (859927034450743928829885849600000 : ℤ) * b ^ 7 := by linarith only [hpow7]
  have hpow6 : a ^ 6 ≤ b ^ 6 := pow_le_pow_left₀ hx0 (le_of_lt hab) 6
  have hm6 : (129339242527876186005750144000000000 : ℤ) * a ^ 6 ≤ (129339242527876186005750144000000000 : ℤ) * b ^ 6 := by linarith only [hpow6]
  have hpow5 : a ^ 5 ≤ b ^ 5 := pow_le_pow_left₀ hx0 (le_of_lt hab) 5
  have hm5 : (13886401129782353308843789824000000000 : ℤ) * a ^ 5 ≤ (13886401129782353308843789824000000000 : ℤ) * b ^ 5 := by linarith only [hpow5]
  have hpow4 : a ^ 4 ≤ b ^ 4 := pow_le_pow_left₀ hx0 (le_of_lt hab) 4
  have hm4 : (1053814078746949894499786715264000000000 : ℤ) * a ^ 4 ≤ (1053814078746949894499786715264000000000 : ℤ) * b ^ 4 := by linarith only [hpow4]
  have hpow3 : a ^ 3 ≤ b ^ 3 := pow_le_pow_left₀ hx0 (le_of_lt hab) 3
  have hm3 : (54985263568529866352278386921984000000000 : ℤ) * a ^ 3 ≤ (54985263568529866352278386921984000000000 : ℤ) * b ^ 3 := by linarith only [hpow3]
  have hpow2 : a ^ 2 ≤ b ^ 2 := pow_le_pow_left₀ hx0 (le_of_lt hab) 2
  have hm2 : (1867101588058241854050718361679360000000000 : ℤ) * a ^ 2 ≤ (1867101588058241854050718361679360000000000 : ℤ) * b ^ 2 := by linarith only [hpow2]
  have hlt1 : (36935750855817338502008263679641600000000000 : ℤ) * a < (36935750855817338502008263679641600000000000 : ℤ) * b := by linarith only [hab]
  linarith only [hm12, hm11, hm10, hm9, hm8, hm7, hm6, hm5, hm4, hm3, hm2, hlt1]

private lemma negR28_s5_eval (u : ℤ) : -5 ^ 12 * R28Z u = negR28_s5 (5 * u - 145) := by
  dsimp only [R28Z, negR28_s5]
  ring

private lemma Q28Z_1024_odd (a : ℤ) : ∃ k : ℤ, Q28Z (2 * a + 1) = 1024 * (2 * k + 1) := by
  set c := a / 2
  have ha_cases : 2 * a + 1 = 4 * c + 1 ∨ 2 * a + 1 = 4 * c + 3 := by omega
  rcases ha_cases with h | h
  · rw [h]
    refine ⟨131072 * c ^ 14 + 458752 * c ^ 13 - 14221312 * c ^ 12 - 44154880 * c ^ 11 + 573927424 * c ^ 10 + 1536690176 * c ^ 9 - 10813842432 * c ^ 8 - 23963369472 * c ^ 7 + 97507440576 * c ^ 6 + 167640156320 * c ^ 5 - 391617996224 * c ^ 4 - 463264370296 * c ^ 3 + 357928880810 * c ^ 2 + 238682980039 * c - 7482965844414, ?_⟩
    dsimp only [Q28Z]; ring
  · rw [h]
    refine ⟨131072 * c ^ 14 + 1376256 * c ^ 13 - 8257536 * c ^ 12 - 114573312 * c ^ 11 + 121024512 * c ^ 10 + 3436812288 * c ^ 9 + 1231881216 * c ^ 8 - 46026473472 * c ^ 7 - 39228323904 * c ^ 6 + 274875086304 * c ^ 5 + 248778345312 * c ^ 4 - 652454921160 * c ^ 3 - 643360824942 * c ^ 2 + 120792598101 * c - 7349989915139, ?_⟩
    dsimp only [Q28Z]; ring

private lemma Q28Z_49_dvd (x : ℤ) : (49 : ℤ) ∣ Q28Z x := by
  set q := x / 7
  set r := x % 7
  have hx_eq : x = 7 * q + r := by omega
  have hr : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 := by omega
  rcases hr with h | h | h | h | h | h | h
  · refine ⟨13841287201 * q ^ 14 - 516082279923 * q ^ 12 + 7151425878933 * q ^ 10 - 46219021307151 * q ^ 8 + 142847108619075 * q ^ 6 - 195908188727097 * q ^ 4 + 68922176202951 * q ^ 2 - 314083616377221, ?_⟩
    rw [hx_eq, h]; dsimp only [Q28Z]; ring
  · refine ⟨13841287201 * q ^ 14 + 27682574402 * q ^ 13 - 490377032264 * q ^ 12 - 870023766920 * q ^ 11 + 6462065210552 * q ^ 10 + 9886956543856 * q ^ 9 - 39757429633824 * q ^ 8 - 50344043839488 * q ^ 7 + 117057682411488 * q ^ 6 + 115001147235520 * q ^ 5 - 153514254519808 * q ^ 4 - 103771218946304 * q ^ 3 + 45814896743680 * q ^ 2 + 17457955111424 * q - 312757429578752, ?_⟩
    rw [hx_eq, h]; dsimp only [Q28Z]; ring
  · refine ⟨13841287201 * q ^ 14 + 55365148804 * q ^ 13 - 413261289287 * q ^ 12 - 1651915256152 * q ^ 11 + 4463229995021 * q ^ 10 + 17837285839772 * q ^ 9 - 21628228271643 * q ^ 8 - 86398664142672 * q ^ 7 + 46953895886163 * q ^ 6 + 187881134263676 * q ^ 5 - 41747583883621 * q ^ 4 - 162056881909720 * q ^ 3 - 13443922312001 * q ^ 2 + 22682242188004 * q - 309687146058617, ?_⟩
    rw [hx_eq, h]; dsimp only [Q28Z]; ring
  · refine ⟨13841287201 * q ^ 14 + 83047723206 * q ^ 13 - 284735050992 * q ^ 12 - 2257542190008 * q ^ 11 + 1362660601176 * q ^ 10 + 22112208610128 * q ^ 9 + 4529049786912 * q ^ 8 - 96695867455488 * q ^ 7 - 47093602846752 * q ^ 6 + 188564309204544 * q ^ 5 + 97521111362304 * q ^ 4 - 146149902339840 * q ^ 3 - 82350185592576 * q ^ 2 + 8835115746816 * q - 307199578493952, ?_⟩
    rw [hx_eq, h]; dsimp only [Q28Z]; ring
  · refine ⟨13841287201 * q ^ 14 + 110730297608 * q ^ 13 - 104798317379 * q ^ 12 - 2598772290800 * q ^ 11 - 2493409022923 * q ^ 10 + 21368641517944 * q ^ 9 + 33072476157441 * q ^ 8 - 75119805103392 * q ^ 7 - 135731136518397 * q ^ 6 + 108668433575800 * q ^ 5 + 208225888892567 * q ^ 4 - 56065573454576 * q ^ 3 - 127959975648665 * q ^ 2 - 22133997464824 * q - 307992808246037, ?_⟩
    rw [hx_eq, h]; dsimp only [Q28Z]; ring
  · refine ⟨13841287201 * q ^ 14 + 138412872010 * q ^ 13 + 126548911552 * q ^ 12 - 2587473280840 * q ^ 11 - 6620251349992 * q ^ 10 + 14857045137200 * q ^ 9 + 56993666968224 * q ^ 8 - 22856057118720 * q ^ 7 - 187009351149600 * q ^ 6 - 33393434536000 * q ^ 5 + 237749475638528 * q ^ 4 + 76213501710080 * q ^ 3 - 124255899770624 * q ^ 2 - 59524558968320 * q - 313837740778496, ?_⟩
    rw [hx_eq, h]; dsimp only [Q28Z]; ring
  · refine ⟨13841287201 * q ^ 14 + 166095446412 * q ^ 13 + 409306635801 * q ^ 12 - 2135512882440 * q ^ 11 - 10394645273523 * q ^ 10 + 2619271923156 * q ^ 9 + 68808098726661 * q ^ 8 + 50531229986832 * q ^ 7 - 174308005631277 * q ^ 6 - 193507128613260 * q ^ 5 + 156077175083067 * q ^ 4 + 194217313917816 * q ^ 3 - 64637080557825 * q ^ 2 - 87724609953876 * q - 324559460024217, ?_⟩
    rw [hx_eq, h]; dsimp only [Q28Z]; ring

private lemma Q28Z_diff_100352_dvd (a b : ℤ) :
    (100352 : ℤ) ∣ 5 * Q28Z (2 * b + 1) - Q28Z (2 * a + 1) := by
  obtain ⟨ka, hka⟩ := Q28Z_1024_odd a
  obtain ⟨kb, hkb⟩ := Q28Z_1024_odd b
  obtain ⟨q49a, hq49a⟩ := Q28Z_49_dvd (2 * a + 1)
  obtain ⟨q49b, hq49b⟩ := Q28Z_49_dvd (2 * b + 1)
  set Z := 5 * Q28Z (2 * b + 1) - Q28Z (2 * a + 1)
  have h2048 : Z = 2048 * (5 * kb - ka + 2) := by linarith only [hka, hkb]
  have h49 : Z = 49 * (5 * q49b - q49a) := by linarith only [hq49a, hq49b]
  refine ⟨209 * (5 * kb - ka + 2) - 5 * (5 * q49b - q49a), ?_⟩
  calc Z = (209 * 49 - 5 * 2048) * Z := by ring
    _ = 209 * 49 * Z - 5 * 2048 * Z := by ring
    _ = 209 * 49 * (2048 * (5 * kb - ka + 2)) - 5 * 2048 * (49 * (5 * q49b - q49a)) := by
        rw [← h2048, ← h49]
    _ = 100352 * (209 * (5 * kb - ka + 2) - 5 * (5 * q49b - q49a)) := by ring

private lemma P28Z_prod_scaled5 (u : ℤ) :
    5 ^ 28 * P28Z u =
      ∏ j ∈ Finset.Icc (1 : ℕ) 14, ((5 * u) ^ 2 - 25 * (2 * (j : ℤ) - 1) ^ 2) := by
  have hIcc : Finset.Icc (1 : ℕ) 14 = {1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14} := by decide
  rw [hIcc]
  simp only [Finset.prod_insert, Finset.mem_insert, Finset.mem_singleton,
    Finset.prod_singleton, OfNat.one_ne_ofNat, Nat.reduceEqDiff, or_self, not_false_eq_true]
  dsimp only [P28Z]
  ring

private lemma P28Z_hom65_gt {v : ℤ} (hv : 301640653 ≤ v) :
    25 * 5 ^ 28 * P28Z v <
      ∏ j ∈ Finset.Icc (1 : ℕ) 14, ((6 * v) ^ 2 - 25 * (2 * (j : ℤ) - 1) ^ 2) := by
  set y := v - 301640653
  have hy0 : 0 ≤ y := by omega
  have hprod : (∏ j ∈ Finset.Icc (1 : ℕ) 14, ((6 * v) ^ 2 - 25 * (2 * (j : ℤ) - 1) ^ 2)) -
      25 * 5 ^ 28 * P28Z v = 5209619639849336981591 * y ^ 28 + 44000125961281807204836430129844 * y ^ 27 + 179175060815084497891285853264981927707932 * y ^ 26 + 468402846994998871335351599984412520660097596963632 * y ^ 25 + 883058378966440740444019041056520990914941561426547372895600 * y ^ 24 + 1278558269129081172515361599872193486049603644818500123118252438040640 * y ^ 23 + 1478383079594808344503376191576947248681348026008827263465917666857262112455360 * y ^ 22 + 1401527089326976173780741302531982624433487263502086968252220880069277781452224128807680 * y ^ 21 + 1109738559357167833835058521606092548236335523957192910946618472975292396818787866293813226676480 * y ^ 20 + 743871697119500407985148979804773277494999998151497656328294973650113249970311130482307151876991123123200 * y ^ 19 + 426325694487953951168071482027335188098731002296763262909829828606174032886520743035528530425847448426208830346240 * y ^ 18 + 210431717797131561353194105127999777944785928932869326887931610928571902433537007114603738373278223908528494510184148111360 * y ^ 17 + 89922577755004454160844992838871826387915697294808139168984280455391632893191393714569996891891379256703561284803515501140016353280 * y ^ 16 + 33383760090415748240484094284981766156239146379764425779519481207661695078632754287669471337081480666847766118247251502210263825633053818880 * y ^ 15 + 10789177707073217616541772080359108133505329483645335408674530162144287871986429514182187514593582815049069019084996851631138067418714358565768806400 * y ^ 14 + 3037490968301631317953379921278954546965333076179179578716648153318344602181667879407339145617835405834021869586110377836554691085544478891931764656232529920 * y ^ 13 + 744437491817585667959312932052676450397218111097606971609864468426808167365302717266576774034147971416991820045501483252440179865750909588880504450436364182138695680 * y ^ 12 + 158507725517321261322346921101013634292297786455974272748506471923374675850175498012824286551896121931003798604502811897900737711819511546304251212669327426609952290542141440 * y ^ 11 + 29218672896471356726102356248070471114451581349049542486115307036076505695353738810050085844036315447788216372908334079111971822123098823288085236005621691645990464986591075944560640 * y ^ 10 + 4638705038044742449845482562383011698224120173137441445034212941641778896462905819522982480752563551885660712958421857265961567507567351344404093476484982628908480990919438778178889093836800 * y ^ 9 + 629649907537591866885186591611862982978971859178180981916919564341596433922906006672115030003308634127655540949530235760934181287486923149039435627671136248879070985876510466605762019144180643047680 * y ^ 8 + 72353527341344218881578495501463651146855838321899369106802696077916567519612754812760720534365723384714665129961371591932982085155433815844797720776819417813610855324942517109050668141425682881856528721920 * y ^ 7 + 6944243483576125022064837168037372172028480027032252409772408062010977210570152424328704535889873961031852377432598302874659190349457291620827658634824178401728890967371697522667880736552372502006651489864249314560 * y ^ 6 + 546434644950494085483852552971536381862714832088485630096379437619200089894949375425535824297177296053537009658003143045280115892554125051334727421375634747418572931517536843935555981584598117502821403035524227047740392960 * y ^ 5 + 34338938150977068941672575177093199049981520165319484653050020376811459457287939935147728637301599830813481479196681307254773411616716107754838588841614444234761520407441572841596605554965111312247824356626511946671439101634535600 * y ^ 4 + 1657283156349971002446722305565050398593498261841163236471747403715374600508064862903478318775590296388452223684137972840347729408316284920917242075547004252319216042941182552872785502519749147957137786308676152046728080849822273686653888 * y ^ 3 + 57681227710073711558466936023333063953118171120070107260950666002979726740348574457049262328954649233187019741788979555194625240838716918424742364351088606546508171340902509620155595602665785641210417656472112112669810539134689307517429519366792 * y ^ 2 + 1288815051282096169043608837261124287560252084115124743978719132367377350850304043819685191979636936462654288040581222632528961967601423064556334229598361328733476431591671589974473281110962832860979619973803580200665662111199909965395001947939946052176 * y + 13884250488034259361800075710481562959172679818012066744104409084501596371063274710058819648592128078170532074730398917223931018790953767029187070407266442457958293527986139755964855314315632381102501615913469128387542311914052215739494512989605380597461551201 := by
    have hIcc : Finset.Icc (1 : ℕ) 14 = {1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14} := by decide
    rw [hIcc]
    simp only [Finset.prod_insert, Finset.mem_insert, Finset.mem_singleton,
      Finset.prod_singleton, OfNat.one_ne_ofNat, Nat.reduceEqDiff, or_self, not_false_eq_true]
    have hv_eq : v = 301640653 + y := by omega
    rw [hv_eq]
    dsimp only [P28Z]
    ring
  have hpos : 0 < (∏ j ∈ Finset.Icc (1 : ℕ) 14, ((6 * v) ^ 2 - 25 * (2 * (j : ℤ) - 1) ^ 2)) -
      25 * 5 ^ 28 * P28Z v := by
    rw [hprod]
    positivity
  omega

private lemma negR28_s5_upper65 {v : ℤ} (hv : 301640653 ≤ v) :
    negR28_s5 (6 * v - 145) < 25 * 5 ^ 12 * (-R28Z v) := by
  set y := v - 301640653
  have hy0 : 0 ≤ y := by omega
  have hdiff : 25 * 5 ^ 12 * (-R28Z v) - negR28_s5 (6 * v - 145) =
      82849203167497784049185362944 * y ^ 12 + 299888252927684399479791083957641949184 * y ^ 11 + 497521686420747252719831881557444528636199899136 * y ^ 10 + 500242554578717893363085461800866004595144104134339215360 * y ^ 9 + 339510354348403137691898295906398390302155952259978101240072519680 * y ^ 8 + 163856199977461794905509978850422836728292978057511753252635707747712958464 * y ^ 7 + 57663306352516791167784860789663838993358989359989863074100755810661086348722765824 * y ^ 6 + 14908797756267591527750215416961813691159068825997089445059044733300300260097059146597400576 * y ^ 5 + 2810687181653427639879530698858628239344686698678226684233770099815378444541991910737755478323118080 * y ^ 4 + 376807785267852462412870377705259207492502173853322549803505849307332039705169112580281962998481655376445440 * y ^ 3 + 34098163921103571468783883636363194194001934087986597074074605467156977514005125846948418430039005413898534866640896 * y ^ 2 + 1870071351138672571753123837707887948753927965226581151963949035386664165029596919835343382245328402029269988290278016598016 * y + 47007461959505010219992549327259428538843511967002873158676424568673018163563941871971611174379780155693266058001320430018787707904 := by
    have hv_eq : v = 301640653 + y := by omega
    rw [hv_eq]
    dsimp only [R28Z, negR28_s5]
    ring
  have hpos : 0 < 25 * 5 ^ 12 * (-R28Z v) - negR28_s5 (6 * v - 145) := by
    rw [hdiff]
    positivity
  omega

private lemma thresh_28_pos {v : ℤ} (hv : 301640653 ≤ v) :
    0 < 100352 * (10 * Q28Z v - 100352) + 24 * R28Z v := by
  set y := v - 301640653
  have hy0 : 0 ≤ y := by omega
  have heq : 100352 * (10 * Q28Z v - 100352) + 24 * R28Z v =
      1003520 * y ^ 14 + 4237833993379840 * y ^ 13 + 8308463214706995986702336 * y ^ 12 + 10023459143245155022150611662667776 * y ^ 11 + 8313057179547631754387011563474613671165952 * y ^ 10 + 5013889009011500105669425175920955915478055470694400 * y ^ 9 + 2267897441946894980620419456145187162544727211149414344425472 * y ^ 8 + 781531080085388494385474112095453380826446221073991010054226341003264 * y ^ 7 + 206185743349258621761888757982552232292987627667356494055377713017747193856000 * y ^ 6 + 41442418878586959054508129530182330341826760151498867815810707582289097845757189554176 * y ^ 5 + 6246923389960043618550921997707906934995889979740125921550380993357089797905939615695699968000 * y ^ 4 + 684790740108442492585178174135462375864691860622066972948750234232443422908970885421466754599271530496 * y ^ 3 + 51605447121255282425089098150146321292784052091189623005799450636654935191747271382795621000934928795298693120 * y ^ 2 + 2393057074498372135756304366741439053071185969409291179449206244845678427744850860025741668345464739319148423086604288 * y + 51519191717462104805032035765933405694574231744260824580679715752880263564564048758741734360303073720610034821684490026352640 := by
    have hv_eq : v = 301640653 + y := by omega
    rw [hv_eq]
    dsimp only [Q28Z, R28Z]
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

private lemma asymp28_excl {m n : ℕ} (hmn : n < m) (hv_ge : (301640653 : ℤ) ≤ ((2 * n + 29 : ℕ) : ℤ))
    (hmid : P28 (2 * m + 29) = 25 * P28 (2 * n + 29)) : False := by
  set u : ℤ := ((2 * m + 29 : ℕ) : ℤ)
  set v : ℤ := ((2 * n + 29 : ℕ) : ℤ)
  have hv29 : 29 ≤ v := by omega
  have hvu : v < u := by omega
  have hPeq : P28Z u = 25 * P28Z v := by
    have hzm : (P28 (2 * m + 29) : ℤ) = P28Z u := P28_cast (by omega)
    have hzn : (P28 (2 * n + 29) : ℤ) = P28Z v := P28_cast (by omega)
    have hmidz : (P28 (2 * m + 29) : ℤ) = 25 * (P28 (2 * n + 29) : ℤ) := by exact_mod_cast hmid
    linarith only [hzm, hzn, hmidz]
  have hu65 : 5 * u < 6 * v := by
    by_contra hge
    have h65 : 6 * v ≤ 5 * u := by omega
    have hprod_le : (∏ j ∈ Finset.Icc (1 : ℕ) 14, ((6 * v) ^ 2 - 25 * (2 * (j : ℤ) - 1) ^ 2)) ≤
        ∏ j ∈ Finset.Icc (1 : ℕ) 14, ((5 * u) ^ 2 - 25 * (2 * (j : ℤ) - 1) ^ 2) := by
      refine finset_prod_le_prod_int ?_ ?_
      · intro j hj
        have hj' := Finset.mem_Icc.mp hj
        have h2j : 2 * (j : ℤ) - 1 ≤ 27 := by omega
        have h1 : 0 ≤ 2 * (j : ℤ) - 1 := by omega
        have hsq : (2 * (j : ℤ) - 1) ^ 2 ≤ 729 := by nlinarith
        nlinarith
      · intro j _
        have hsq : (6 * v) ^ 2 ≤ (5 * u) ^ 2 := by nlinarith
        omega
    have hgt := P28Z_hom65_gt hv_ge
    rw [← P28Z_prod_scaled5 u] at hprod_le
    linarith only [hPeq, hgt, hprod_le]
  have hR_bound : 25 * R28Z v < R28Z u := by
    have hs5_lt : negR28_s5 (5 * u - 145) < negR28_s5 (6 * v - 145) :=
      negR28_s5_strictMono (by omega) (by omega)
    have hup65 := negR28_s5_upper65 hv_ge
    rw [← negR28_s5_eval u] at hs5_lt
    linarith only [hs5_lt, hup65]
  have hQu_lt_5Qv : Q28Z u < 5 * Q28Z v := by
    have hsq_eq : Q28Z u ^ 2 + R28Z u = 25 * Q28Z v ^ 2 + 25 * R28Z v := by
      linarith only [P28Z_eq u, P28Z_eq v, hPeq]
    have hsq_lt : Q28Z u ^ 2 < (5 * Q28Z v) ^ 2 := by linarith only [hsq_eq, hR_bound]
    have hQv_pos := Q28Z_pos hv29
    nlinarith only [hsq_lt, hQv_pos]
  obtain ⟨d, hd⟩ := Q28Z_diff_100352_dvd ((m : ℤ) + 14) ((n : ℤ) + 14)
  have hu_eq : 2 * ((m : ℤ) + 14) + 1 = u := by dsimp [u]; ring
  have hv_eq : 2 * ((n : ℤ) + 14) + 1 = v := by dsimp [v]; ring
  rw [hu_eq, hv_eq] at hd
  have hd_pos : 1 ≤ d := by nlinarith only [hd, hQu_lt_5Qv]
  have hQu_le : Q28Z u ≤ 5 * Q28Z v - 100352 := by nlinarith only [hd, hd_pos]
  have hQu_nonneg : 0 ≤ Q28Z u := le_of_lt (Q28Z_pos (by omega))
  have hsq_le : Q28Z u ^ 2 ≤ (5 * Q28Z v - 100352) ^ 2 := by nlinarith only [hQu_le, hQu_nonneg]
  have hRu_lt : R28Z u < R28Z v := R28Z_lt_of_lt hv29 hvu
  have hsq_eq : Q28Z u ^ 2 + R28Z u = 25 * Q28Z v ^ 2 + 25 * R28Z v := by
    linarith only [P28Z_eq u, P28Z_eq v, hPeq]
  have hneg_t : 100352 * (10 * Q28Z v - 100352) + 24 * R28Z v < 0 := by
    linarith only [hsq_le, hRu_lt, hsq_eq]
  exact absurd (thresh_28_pos hv_ge) (not_lt.mpr (le_of_lt hneg_t))

/-! ## 4. Main Theorems -/

/-- No integers `m ≥ n + 28` satisfy `∏_{i=1}^{28} (m + i) = 25 * ∏_{i=1}^{28} (n + i)`. -/
theorem no_sol_twenty_five_twenty_eight_Icc :
    ¬ ∃ (m n : ℕ), m ≥ n + 28 ∧
      (∏ i ∈ Finset.Icc 1 28, (m + i)) = 25 * (∏ i ∈ Finset.Icc 1 28, (n + i)) := by
  rintro ⟨m, n, hmn, heq⟩
  have hmid : P28 (2 * m + 29) = 25 * P28 (2 * n + 29) := by
    have hm := prod28_midpoint m
    have hn := prod28_midpoint n
    have hmul : 2 ^ 28 * (∏ i ∈ Finset.Icc 1 28, (m + i)) =
        25 * (2 ^ 28 * (∏ i ∈ Finset.Icc 1 28, (n + i))) := by
      calc 2 ^ 28 * (∏ i ∈ Finset.Icc 1 28, (m + i))
          = 2 ^ 28 * (25 * (∏ i ∈ Finset.Icc 1 28, (n + i))) := by rw [heq]
        _ = 25 * (2 ^ 28 * (∏ i ∈ Finset.Icc 1 28, (n + i))) := by ring
    linarith only [hm, hn, hmul]
  by_cases hn_base : n < 280
  · exact base28_excl n hn_base m hmid
  · by_cases hv_cut : ((2 * n + 29 : ℕ) : ℤ) < 301640653
    · exact checkChain_sound cf_chain28_ok (by omega) (by omega) hv_cut (by omega) hmid
    · exact asymp28_excl (by omega) (by omega) hmid

/-- Official `Finset.range 28` formulation matching Erdős #686 (`N = 25`, `k = 28`). -/
theorem no_sol_twenty_five_twenty_eight :
    ¬ ∃ (m n : ℕ), m ≥ n + 28 ∧
      (∏ i ∈ Finset.range 28, (m + i + 1)) = 25 * (∏ i ∈ Finset.range 28, (n + i + 1)) := by
  rintro ⟨m, n, hmn, heq⟩
  rw [prod28_range_eq_Icc m, prod28_range_eq_Icc n] at heq
  exact no_sol_twenty_five_twenty_eight_Icc ⟨m, n, hmn, heq⟩

private lemma prod28_pos (n : ℕ) : 0 < ∏ i ∈ Finset.Icc 1 28, (n + i) := by
  apply Nat.pos_of_ne_zero
  intro h0
  obtain ⟨i, hi, hzi⟩ := Finset.prod_eq_zero_iff.mp h0
  rw [Finset.mem_Icc] at hi
  omega

/-- Full unrestricted length-28 exclusion (`m, n : ℕ`, no disjointness assumption needed). -/
theorem length_twenty_eight (m n : ℕ) :
    (∏ i ∈ Finset.Icc 1 28, (m + i)) ≠ 25 * (∏ i ∈ Finset.Icc 1 28, (n + i)) := by
  intro heq
  by_cases hmn : m ≥ n + 28
  · exact no_sol_twenty_five_twenty_eight_Icc ⟨m, n, hmn, heq⟩
  · by_cases hn_base : n < 280
    · have hmid : P28 (2 * m + 29) = 25 * P28 (2 * n + 29) := by
        have hm := prod28_midpoint m
        have hn := prod28_midpoint n
        have hmul : 2 ^ 28 * (∏ i ∈ Finset.Icc 1 28, (m + i)) =
            25 * (2 ^ 28 * (∏ i ∈ Finset.Icc 1 28, (n + i))) := by
          calc 2 ^ 28 * (∏ i ∈ Finset.Icc 1 28, (m + i))
              = 2 ^ 28 * (25 * (∏ i ∈ Finset.Icc 1 28, (n + i))) := by rw [heq]
            _ = 25 * (2 ^ 28 * (∏ i ∈ Finset.Icc 1 28, (n + i))) := by ring
        linarith only [hm, hn, hmul]
      exact base28_excl n hn_base m hmid
    · have h_pt : ∀ i ∈ Finset.Icc 1 28, 10 * (m + i) ≤ 11 * (n + i) := by
        intro i hi
        rw [Finset.mem_Icc] at hi
        omega
      have hprod : ∏ i ∈ Finset.Icc 1 28, (10 * (m + i)) ≤
          ∏ i ∈ Finset.Icc 1 28, (11 * (n + i)) := finset_prod_le_prod_nat h_pt
      have hcard : (Finset.Icc 1 28).card = 28 := by simp [Nat.card_Icc]
      rw [Finset.prod_mul_distrib, Finset.prod_const, hcard,
          Finset.prod_mul_distrib, Finset.prod_const, hcard, heq] at hprod
      have hP : 0 < ∏ i ∈ Finset.Icc 1 28, (n + i) := prod28_pos n
      have hpow : 11 ^ 28 < 10 ^ 28 * 25 := by norm_num
      nlinarith

/-- Direct interface to the `k = 28` case of `Erdos686.erdos_686.variants.twenty_five`. -/
theorem no_ratio_twenty_five_twenty_eight (m n : ℕ) :
    (25 : ℚ) ≠ (∏ i ∈ Finset.Icc 1 28, (m + i)) / (∏ i ∈ Finset.Icc 1 28, (n + i)) := by
  intro h
  have hpos : 0 < ∏ i ∈ Finset.Icc 1 28, (n + i) := prod28_pos n
  have hd : ((∏ i ∈ Finset.Icc 1 28, (n + i) : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hpos.ne'
  have hz := (eq_div_iff hd).mp h
  have hn : 25 * (∏ i ∈ Finset.Icc 1 28, (n + i)) = ∏ i ∈ Finset.Icc 1 28, (m + i) := by
    exact_mod_cast hz
  exact length_twenty_eight m n hn.symm

/-- Bridge theorem discharging the `k = 28` branch of `Erdos686.erdos_686.variants.twenty_five`. -/
theorem erdos_686_variants_twenty_five_k28_bridge :
    ¬ ∃ (n : ℕ), ∃ m ≥ n + 28,
      (25 : ℚ) = (∏ i ∈ Finset.Icc 1 28, (m + i)) / (∏ i ∈ Finset.Icc 1 28, (n + i)) := by
  rintro ⟨n, m, _, h⟩
  exact no_ratio_twenty_five_twenty_eight m n h

end Contribution.Erdos686TwentyEightTwentyFive
