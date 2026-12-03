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
# Unconditional Exclusion of k = 26 for Erdős Problem #686 (N = 25)

Proves via exact scaled polynomial square-completion (`1048576 * P_26(x) = Q_26(x)^2 + R_26(x)`,
`S = 1024`), modular congruence (`26 ∣ 5 * Q_26(2*b + 1) - Q_26(2*a + 1)` from oddness and
`13 ∣ Q_26`), Level-1 Taylor-shift positivity above `v_0 = 3852588443120822109`, an exact 13th-power
sandwich (`(x^2 - 226)^13 < P_26(x) < (x^2 - 225)^13`) feeding a 27-window continued-fraction
lattice elimination across `736 ≤ v < 3852588443120822109` (`decide +kernel`), and finite bracket
verification over `0 ≤ n < 360` (`decide +kernel`), that no integers `m, n : ℕ` satisfy
`∏ i ∈ Finset.Icc 1 26, (m + i) = 25 * ∏ i ∈ Finset.Icc 1 26, (n + i)` (nor `Finset.range 26`,
nor rational quotient `25`).
-/

namespace Contribution.Erdos686TwentySixTwentyFive

def P26 (x : ℕ) : ℕ :=
  let x2 := x * x
  (x2 - 1) * (x2 - 9) * (x2 - 25) * (x2 - 49) * (x2 - 81) * (x2 - 121) *
    (x2 - 169) * (x2 - 225) * (x2 - 289) * (x2 - 361) * (x2 - 441) *
    (x2 - 529) * (x2 - 625)

def P26Z (x : ℤ) : ℤ :=
  let x2 := x * x
  (x2 - 1) * (x2 - 9) * (x2 - 25) * (x2 - 49) * (x2 - 81) * (x2 - 121) *
    (x2 - 169) * (x2 - 225) * (x2 - 289) * (x2 - 361) * (x2 - 441) *
    (x2 - 529) * (x2 - 625)

def Q26Z (x : ℤ) : ℤ :=
  1024 * x ^ 13 - 1497600 * x ^ 11 + 792455040 * x ^ 9 - 188124705600 * x ^ 7 + 20028771074520 * x ^ 5 - 859585724981100 * x ^ 3 - 4009810177363845 * x

def R26Z (x : ℤ) : ℤ :=
  -15964983062123304268800 * x ^ 12 + 13821296668035751044146880 * x ^ 10 - 4087252484066546468787380800 * x ^ 8 + 484777365548314371999490893024 * x ^ 6 - 21976983433881472068255902355000 * x ^ 4 + 63516744296835254702411020575975 * x ^ 2 - 65538643290521477710233600000000

def negR26_s5 (t : ℤ) : ℤ :=
  15964983062123304268800 * t ^ 12 + 25863272560639752915456000 * t ^ 11 + 18857947459574122763622408000 * t ^ 10 + 8175097181777550845136778800000 * t ^ 9 + 2344050415144062406689776674000000 * t ^ 8 + 467715318664971261767845491360000000 * t ^ 7 + 66492823531273569353897959314946500000 * t ^ 6 + 6774481272551308980789103181312265000000 * t ^ 5 + 489937311004764285565826785080180609375000 * t ^ 4 + 24472816848843900946794135693122931562500000 * t ^ 3 + 799365073749059202091503993038015190087890625 * t ^ 2 + 15286659628094294984651918707337329645605468750 * t + 129091129066965785937014407462453013908447265625

def D2 : ℤ := 1000000000000000000000000000000000000000000
def M2_lo : ℤ := 1280954922105415299712123608606784288788223
def M2_hi : ℤ := 1280954922105415299712123608606784288788224
def D1 : ℤ := 1000000000000000000000000000000000000000000
def A_lo : ℤ := 1131792791152786632605782277642979790179866
def A_hi : ℤ := 1131792791152786632605782277642979790179868

private lemma mul_lt_mul_nat {a b c d : ℕ} (hab : a < b) (hcd : c < d) (hd : 0 < d) :
    a * c < b * d :=
  Nat.lt_of_le_of_lt (Nat.mul_le_mul_left a (Nat.le_of_lt hcd))
    (Nat.mul_lt_mul_of_pos_right hab hd)

private lemma P26_strictMono {a b : ℕ} (ha : 25 ≤ a) (hab : a < b) : P26 a < P26 b := by
  have hb : 25 ≤ b := by omega
  have hab2 : a * a < b * b := mul_lt_mul_nat hab hab (by omega)
  have ha2 : 625 ≤ a * a := Nat.mul_le_mul ha ha
  dsimp only [P26]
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
  exact mul_lt_mul_nat p11 (by omega : a * a - 625 < b * b - 625) (by omega)

private lemma P26_mono {a b : ℕ} (ha : 25 ≤ a) (hab : a ≤ b) : P26 a ≤ P26 b := by
  rcases Nat.eq_or_lt_of_le hab with rfl | hlt
  · exact le_rfl
  · exact le_of_lt (P26_strictMono ha hlt)

private lemma P26_cast {x : ℕ} (hx : 25 ≤ x) : (P26 x : ℤ) = P26Z (x : ℤ) := by
  have h625 : 625 ≤ x * x := Nat.mul_le_mul hx hx
  dsimp only [P26, P26Z]
  zify [show 1 ≤ x * x by omega, show 9 ≤ x * x by omega, show 25 ≤ x * x by omega,
    show 49 ≤ x * x by omega, show 81 ≤ x * x by omega, show 121 ≤ x * x by omega,
    show 169 ≤ x * x by omega, show 225 ≤ x * x by omega, show 289 ≤ x * x by omega,
    show 361 ≤ x * x by omega, show 441 ≤ x * x by omega, show 529 ≤ x * x by omega, h625]

private lemma prod26_midpoint (m : ℕ) :
    2 ^ 26 * (∏ i ∈ Finset.Icc 1 26, (m + i)) = P26 (2 * m + 27) := by
  have hIcc : Finset.Icc 1 26 =
      {1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26} := by
    decide
  rw [hIcc]
  simp only [Finset.prod_insert, Finset.mem_insert, Finset.mem_singleton,
    Finset.prod_singleton, OfNat.one_ne_ofNat, Nat.reduceEqDiff, or_self, not_false_eq_true]
  zify
  rw [P26_cast (by omega)]
  dsimp only [P26Z]
  push_cast
  ring

private lemma prod26_range_eq_Icc (m : ℕ) :
    (∏ i ∈ Finset.range 26, (m + i + 1)) = ∏ i ∈ Finset.Icc 1 26, (m + i) := by
  have hIcc : Finset.Icc 1 26 = (Finset.range 26).image (· + 1) := by decide
  rw [hIcc, Finset.prod_image (fun a _ b _ hab => by omega)]
  refine Finset.prod_congr rfl fun i _ => ?_
  ring

/-! ## 1. Finite Bracket Verification for 0 ≤ n < 360 -/

def advanceBracket26 (rhs u : ℕ) : ℕ → ℕ
  | 0 => u
  | fuel + 1 => if P26 u < rhs then advanceBracket26 rhs (u + 2) fuel else u

def findBracket26 (v : ℕ) : ℕ :=
  let rhs := 25 * P26 v
  let u0 := if v < 200 then v + 2 else 2 * ((v * 11317927911) / 20000000000) - 1
  advanceBracket26 rhs u0 30

def check26_v (v : ℕ) : Bool :=
  let rhs := 25 * P26 v
  let u := findBracket26 v
  decide (u ≥ 27 ∧ u % 2 = 1 ∧ P26 (u - 2) < rhs ∧ rhs < P26 u)

def stepBase26 (n : ℕ) : Bool := check26_v (2 * n + 27)

def checkBlock (stepFn : ℕ → Bool) (start : ℕ) : ℕ → Bool
  | 0 => true
  | k + 1 => stepFn (start + k) && checkBlock stepFn start k

theorem base26_ok : checkBlock stepBase26 0 360 = true := by
  decide +kernel

private lemma check26_v_sound {v : ℕ} (hc : check26_v v = true) :
    ∀ m : ℕ, P26 (2 * m + 27) ≠ 25 * P26 v := by
  simp only [check26_v, decide_eq_true_eq] at hc
  rcases hc with ⟨hu27, hu_odd, hlo, hhi⟩
  intro m heq
  set u := findBracket26 v
  set x := 2 * m + 27
  by_cases hxu : x < u
  · have hle : x ≤ u - 2 := by omega
    have hpm : P26 x ≤ P26 (u - 2) := P26_mono (by omega) hle
    omega
  · have hge : u ≤ x := by omega
    have hpm : P26 u ≤ P26 x := P26_mono (by omega) hge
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

private lemma base26_excl : ∀ n < 360, ∀ m : ℕ, P26 (2 * m + 27) ≠ 25 * P26 (2 * n + 27) := by
  intro n hn m
  have hcell := checkBlock_sound base26_ok n hn
  simp only [Nat.zero_add, stepBase26] at hcell
  exact check26_v_sound hcell m

/-! ## 2. Exact 13th-Power Sandwich & Continued-Fraction Lattice Exclusion (736 ≤ v < 3852588443120822109) -/

def checkPair26 (v u : ℤ) : Bool :=
  if v < 736 ∨ v % 2 ≠ 1 ∨ u % 2 ≠ 1 then true
  else if ¬ (M2_lo * (v * v - 226) < D2 * (u * u - 225) ∧
             D2 * (u * u - 226) < M2_hi * (v * v - 225)) then true
  else decide (P26 u.toNat ≠ 25 * P26 v.toNat)

def checkRangeA (pk qk pk1 qk1 B A_lo_w : ℤ) : ℕ → Bool
  | 0 => true
  | k + 1 =>
    let A := A_lo_w + (k : ℤ)
    checkPair26 (A * qk + B * qk1) (A * pk + B * pk1) && checkRangeA pk qk pk1 qk1 B A_lo_w k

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
  checkRangeB pk qk pk1 qk1 det 30

def checkChain (lo : ℤ) : List (ℤ × ℤ × ℤ × ℤ × ℤ) → ℤ → Bool
  | [], hi => decide (hi ≤ lo)
  | (pk, qk, pk1, qk1, det) :: rest, hi =>
    decide (qk ≤ lo) && checkWindow pk qk pk1 qk1 det && checkChain qk1 rest hi

def cfWindows26 : List (ℤ × ℤ × ℤ × ℤ × ℤ) := [
  (833, 736, 1812, 1601, -1),
  (1812, 1601, 2645, 2337, 1),
  (2645, 2337, 4457, 3938, -1),
  (4457, 3938, 96242, 85035, 1),
  (96242, 85035, 196941, 174008, -1),
  (196941, 174008, 293183, 259043, 1),
  (293183, 259043, 783307, 692094, -1),
  (783307, 692094, 11259481, 9948359, 1),
  (11259481, 9948359, 12042788, 10640453, -1),
  (12042788, 10640453, 23302269, 20588812, 1),
  (23302269, 20588812, 81949595, 72406889, -1),
  (81949595, 72406889, 269151054, 237809479, 1),
  (269151054, 237809479, 620251703, 548025847, -1),
  (620251703, 548025847, 1509654460, 1333861173, 1),
  (1509654460, 1333861173, 82141592543, 72576529189, -1),
  (82141592543, 72576529189, 412217617175, 364216507118, 1),
  (412217617175, 364216507118, 1318794444068, 1165226050543, -1),
  (1318794444068, 1165226050543, 34700873162943, 30660093821236, 1),
  (34700873162943, 30660093821236, 70720540769954, 62485413693015, -1),
  (70720540769954, 62485413693015, 529744658552621, 468057989672341, 1),
  (529744658552621, 468057989672341, 600465199322575, 530543403365356, -1),
  (600465199322575, 530543403365356, 9536722648391246, 8426209040152681, 1),
  (9536722648391246, 8426209040152681, 19673910496105067, 17382961483670718, -1),
  (19673910496105067, 17382961483670718, 68558454136706447, 60575093491164835, 1),
  (68558454136706447, 60575093491164835, 156790818769517961, 138533148466000388, -1),
  (156790818769517961, 138533148466000388, 382140091675742369, 337641390423165611, 1),
  (382140091675742369, 337641390423165611, 4360331827202684020, 3852588443120822109, -1)
]

theorem cf_chain26_ok : checkChain 736 cfWindows26 3852588443120822109 = true := by
  decide +kernel

private lemma P26Z_lt_pow13 {x : ℤ} (hx : 27 ≤ x) : P26Z x < (x ^ 2 - 225) ^ 13 := by
  set y := x - 27
  have hy0 : 0 ≤ y := by omega
  have heq : (x ^ 2 - 225) ^ 13 - P26Z x =
      262080 * y ^ 22 + 155675520 * y ^ 21 + 43507326720 * y ^ 20 + 7605712857600 * y ^ 19 + 932688815984640 * y ^ 18 + 85288065870458880 * y ^ 17 + 6035129892809072640 * y ^ 16 + 338503738801855610880 * y ^ 15 + 15292381722354480168960 * y ^ 14 + 562378391555174449643520 * y ^ 13 + 16947371258502647950540800 * y ^ 12 + 419945235742908977678254080 * y ^ 11 + 8562316639182830039484334080 * y ^ 10 + 143363936855947384560172400640 * y ^ 9 + 1961894767618960109600348569600 * y ^ 8 + 21769808653982256946474490265600 * y ^ 7 + 193556055726899573262478114553856 * y ^ 6 + 1355251551862884540907927803789312 * y ^ 5 + 7286528341944229415315475057868800 * y ^ 4 + 28953491515529691304710449292902400 * y ^ 3 + 79901234521126191087639462936576000 * y ^ 2 + 136424598427664707724385283454533632 * y + 108328805886247279148088273471012864 := by
    have hx_eq : x = 27 + y := by omega
    rw [hx_eq]
    dsimp only [P26Z]
    ring
  have hpos : 0 < (x ^ 2 - 225) ^ 13 - P26Z x := by
    rw [heq]
    positivity
  omega

private lemma pow13_lt_P26Z {x : ℤ} (hx : 144 ≤ x) : (x ^ 2 - 226) ^ 13 < P26Z x := by
  set y := x - 144
  have hy0 : 0 ≤ y := by omega
  have heq : P26Z x - (x ^ 2 - 226) ^ 13 =
      13 * y ^ 24 + 44928 * y ^ 23 + 74103510 * y ^ 22 + 77625497664 * y ^ 21 + 57973611258706 * y ^ 20 + 32847578184440448 * y ^ 19 + 14668598787271117403 * y ^ 18 + 5294392439983853263200 * y ^ 17 + 1571342422324857564813561 * y ^ 16 + 388084313623874858965188864 * y ^ 15 + 80403524062272515747128567092 * y ^ 14 + 14044092252342329803778765027712 * y ^ 13 + 2073204010260616821575704925683020 * y ^ 12 + 258676041853932347508536103039648000 * y ^ 11 + 27217634152079761425226206109961464455 * y ^ 10 + 2403425665037861914902291093945072301920 * y ^ 9 + 176726265287018291779873314282951508303125 * y ^ 8 + 10695792087558753602489172149338996268457600 * y ^ 7 + 523910632672616970235259141790358228397284574 * y ^ 6 + 20266634114447063285564134963401935521641819456 * y ^ 5 + 596656175349893992275956994594744325770783980850 * y ^ 4 + 12594774121171609399308439019446533443741391696000 * y ^ 3 + 171024845048233706289738573100643948626267479138125 * y ^ 2 + 1160525356927803963910226762997685669798866275940000 * y + 937885516420025840653467012735570243757904404609375 := by
    have hx_eq : x = 144 + y := by omega
    rw [hx_eq]
    dsimp only [P26Z]
    ring
  have hpos : 0 < P26Z x - (x ^ 2 - 226) ^ 13 := by
    rw [heq]
    positivity
  omega

private lemma quad_and_lin_bounds {u v : ℤ} (hv : 144 ≤ v) (hvu : v < u)
    (hPeq : P26Z u = 25 * P26Z v) :
    M2_lo * (v * v - 226) < D2 * (u * u - 225) ∧
    D2 * (u * u - 226) < M2_hi * (v * v - 225) ∧
    A_lo * v ^ 2 - 29 * D1 < D1 * u * v ∧
    D1 * u < A_hi * v := by
  have hu144 : 144 ≤ u := by omega
  have hM2_lo_pow : M2_lo ^ 13 < 25 * D2 ^ 13 := by dsimp [M2_lo, D2]; norm_num
  have hM2_hi_pow : 25 * D2 ^ 13 < M2_hi ^ 13 := by dsimp [M2_hi, D2]; norm_num
  have hv_lo_pos : 0 < v ^ 2 - 226 := by nlinarith
  have hv_hi_pos : 0 < v ^ 2 - 225 := by nlinarith
  have hu_lo_pos : 0 < u ^ 2 - 226 := by nlinarith
  have hu_hi_pos : 0 < u ^ 2 - 225 := by nlinarith
  have hD2_pos : 0 < D2 := by dsimp [D2]; norm_num
  have hM2_lo_pos : 0 < M2_lo := by dsimp [M2_lo]; norm_num
  have hM2_hi_pos : 0 < M2_hi := by dsimp [M2_hi]; norm_num
  have hquad_lo : M2_lo * (v ^ 2 - 226) < D2 * (u ^ 2 - 225) := by
    have hpow : (M2_lo * (v ^ 2 - 226)) ^ 13 < (D2 * (u ^ 2 - 225)) ^ 13 := by
      rw [mul_pow, mul_pow]
      have h1 : (v ^ 2 - 226) ^ 13 < P26Z v := pow13_lt_P26Z hv
      have h2 : P26Z u < (u ^ 2 - 225) ^ 13 := P26Z_lt_pow13 (by omega)
      have h3 : 25 * (v ^ 2 - 226) ^ 13 < (u ^ 2 - 225) ^ 13 := by linarith only [h1, h2, hPeq]
      have hD2_13_pos : 0 < D2 ^ 13 := pow_pos hD2_pos 13
      have hv_13_pos : 0 < (v ^ 2 - 226) ^ 13 := pow_pos hv_lo_pos 13
      calc M2_lo ^ 13 * (v ^ 2 - 226) ^ 13
          < (25 * D2 ^ 13) * (v ^ 2 - 226) ^ 13 := mul_lt_mul_of_pos_right hM2_lo_pow hv_13_pos
        _ = D2 ^ 13 * (25 * (v ^ 2 - 226) ^ 13) := by ring
        _ < D2 ^ 13 * (u ^ 2 - 225) ^ 13 := mul_lt_mul_of_pos_left h3 hD2_13_pos
    exact lt_of_pow_lt_pow_left₀ 13 (by positivity) hpow
  have hquad_hi : D2 * (u ^ 2 - 226) < M2_hi * (v ^ 2 - 225) := by
    have hpow : (D2 * (u ^ 2 - 226)) ^ 13 < (M2_hi * (v ^ 2 - 225)) ^ 13 := by
      rw [mul_pow, mul_pow]
      have h1 : (u ^ 2 - 226) ^ 13 < P26Z u := pow13_lt_P26Z hu144
      have h2 : P26Z v < (v ^ 2 - 225) ^ 13 := P26Z_lt_pow13 (by omega)
      have h3 : (u ^ 2 - 226) ^ 13 < 25 * (v ^ 2 - 225) ^ 13 := by linarith only [h1, h2, hPeq]
      have hD2_13_pos : 0 < D2 ^ 13 := pow_pos hD2_pos 13
      have hv_13_pos : 0 < (v ^ 2 - 225) ^ 13 := pow_pos hv_hi_pos 13
      calc D2 ^ 13 * (u ^ 2 - 226) ^ 13
          < D2 ^ 13 * (25 * (v ^ 2 - 225) ^ 13) := mul_lt_mul_of_pos_left h3 hD2_13_pos
        _ = (25 * D2 ^ 13) * (v ^ 2 - 225) ^ 13 := by ring
        _ < M2_hi ^ 13 * (v ^ 2 - 225) ^ 13 := mul_lt_mul_of_pos_right hM2_hi_pow hv_13_pos
    exact lt_of_pow_lt_pow_left₀ 13 (by positivity) hpow
  have hlin_hi : D1 * u < A_hi * v := by
    have h226 : 226 * D2 < 225 * M2_hi := by dsimp [D2, M2_hi]; norm_num
    have hu2_lt : D2 * u ^ 2 < M2_hi * v ^ 2 := by linarith only [hquad_hi, h226]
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
  have hlin_lo : A_lo * v ^ 2 - 29 * D1 < D1 * u * v := by
    have hD1_pos : 0 < D1 := by dsimp [D1]; norm_num
    have hA_lo_pos : 0 < A_lo := by dsimp [A_lo]; norm_num
    have hc4 : 0 < D1 ^ 2 * M2_lo - D2 * A_lo ^ 2 := by dsimp [D1, M2_lo, D2, A_lo]; norm_num
    have hc2 : 0 < (D1 ^ 2 * (225 * D2 - 226 * M2_lo) + 58 * D1 * D2 * A_lo) * 144 ^ 2 - 841 * D1 ^ 2 * D2 := by
      dsimp [D1, D2, M2_lo, A_lo]; norm_num
    have hc2_pos : 0 < D1 ^ 2 * (225 * D2 - 226 * M2_lo) + 58 * D1 * D2 * A_lo := by
      dsimp [D1, D2, M2_lo, A_lo]; norm_num
    have hv_sq_ge : 144 ^ 2 ≤ v ^ 2 := by nlinarith only [hv]
    have hv_sq_pos : 0 < v ^ 2 := by positivity
    have hpoly_pos : 0 < (D1 ^ 2 * M2_lo - D2 * A_lo ^ 2) * v ^ 4 +
        (D1 ^ 2 * (225 * D2 - 226 * M2_lo) + 58 * D1 * D2 * A_lo) * v ^ 2 - 841 * D1 ^ 2 * D2 := by
      have h1 : 0 < (D1 ^ 2 * M2_lo - D2 * A_lo ^ 2) * v ^ 4 := by positivity
      have h2 : (D1 ^ 2 * (225 * D2 - 226 * M2_lo) + 58 * D1 * D2 * A_lo) * 144 ^ 2 ≤
          (D1 ^ 2 * (225 * D2 - 226 * M2_lo) + 58 * D1 * D2 * A_lo) * v ^ 2 :=
        mul_le_mul_of_nonneg_left hv_sq_ge (le_of_lt hc2_pos)
      linarith only [h1, h2, hc2]
    have hsq_le : D2 * (A_lo * v ^ 2 - 29 * D1) ^ 2 <
        D1 ^ 2 * v ^ 2 * (M2_lo * (v ^ 2 - 226) + 225 * D2) := by
      have hid : D1 ^ 2 * v ^ 2 * (M2_lo * (v ^ 2 - 226) + 225 * D2) -
          D2 * (A_lo * v ^ 2 - 29 * D1) ^ 2 =
          (D1 ^ 2 * M2_lo - D2 * A_lo ^ 2) * v ^ 4 +
          (D1 ^ 2 * (225 * D2 - 226 * M2_lo) + 58 * D1 * D2 * A_lo) * v ^ 2 - 841 * D1 ^ 2 * D2 := by
        ring
      linarith only [hid, hpoly_pos]
    have hmul_u2 : M2_lo * (v ^ 2 - 226) + 225 * D2 < D2 * u ^ 2 := by linarith only [hquad_lo]
    have hsq_lt : D2 * (A_lo * v ^ 2 - 29 * D1) ^ 2 < D2 * (D1 * u * v) ^ 2 := by
      calc D2 * (A_lo * v ^ 2 - 29 * D1) ^ 2
          < D1 ^ 2 * v ^ 2 * (M2_lo * (v ^ 2 - 226) + 225 * D2) := hsq_le
        _ < D1 ^ 2 * v ^ 2 * (D2 * u ^ 2) := mul_lt_mul_of_pos_left hmul_u2 (by positivity)
        _ = D2 * (D1 * u * v) ^ 2 := by ring
    have hsq' : (A_lo * v ^ 2 - 29 * D1) ^ 2 < (D1 * u * v) ^ 2 :=
      lt_of_mul_lt_mul_left hsq_lt (le_of_lt hD2_pos)
    have hrhs_pos : 0 < D1 * u * v := by positivity
    nlinarith only [hsq', hrhs_pos]
  refine ⟨?_, ?_, hlin_lo, hlin_hi⟩
  · simpa [sq] using hquad_lo
  · simpa [sq] using hquad_hi

private lemma checkRangeA_sound {pk qk pk1 qk1 B A_lo_w : ℤ} {k : ℕ}
    (h : checkRangeA pk qk pk1 qk1 B A_lo_w k = true) :
    ∀ t < k, checkPair26 ((A_lo_w + (t : ℤ)) * qk + B * qk1) ((A_lo_w + (t : ℤ)) * pk + B * pk1) = true := by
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
    (hv_ge736 : (736 : ℤ) ≤ ((2 * n + 27 : ℕ) : ℤ))
    (hv_lo : qk ≤ ((2 * n + 27 : ℕ) : ℤ))
    (hv_hi : ((2 * n + 27 : ℕ) : ℤ) ≤ qk1)
    (hmn : n < m)
    (hmid : P26 (2 * m + 27) = 25 * P26 (2 * n + 27)) : False := by
  simp only [checkWindow, Bool.and_eq_true, decide_eq_true_eq] at hw
  rcases hw with ⟨⟨hqk_pos, hqk_lt, hdet_pm, hdet_eq, herr_lo, herr_hi⟩, hRB⟩
  set u : ℤ := ((2 * m + 27 : ℕ) : ℤ)
  set v : ℤ := ((2 * n + 27 : ℕ) : ℤ)
  have hPeq : P26Z u = 25 * P26Z v := by
    have hzm : (P26 (2 * m + 27) : ℤ) = P26Z u := P26_cast (by omega)
    have hzn : (P26 (2 * n + 27) : ℤ) = P26Z v := P26_cast (by omega)
    have hmidz : (P26 (2 * m + 27) : ℤ) = 25 * (P26 (2 * n + 27) : ℤ) := by exact_mod_cast hmid
    linarith only [hzm, hzn, hmidz]
  obtain ⟨hquad_lo, hquad_hi, hlin_lo, hlin_hi⟩ :=
    quad_and_lin_bounds (by omega) (by omega) hPeq
  set b : ℤ := qk * u - pk * v
  have hD1_pos : 0 < D1 := by dsimp [D1]; norm_num
  have hv_pos : 0 < v := by omega
  have hb_lo : -29 ≤ b := by
    have hmul : qk * (A_lo * v ^ 2 - 29 * D1) < qk * (D1 * u * v) :=
      mul_lt_mul_of_pos_left hlin_lo hqk_pos
    have h1 : (qk * A_lo - D1 * pk) * v ^ 2 - 29 * D1 * qk < (D1 * v) * b := by
      have hrhs : (D1 * v) * b = qk * (D1 * u * v) - D1 * pk * v ^ 2 := by dsimp [b]; ring
      have hlhs : (qk * A_lo - D1 * pk) * v ^ 2 - 29 * D1 * qk =
          qk * (A_lo * v ^ 2 - 29 * D1) - D1 * pk * v ^ 2 := by ring
      linarith only [hmul, hrhs, hlhs]
    have h2 : -(D1 * v) < (qk * A_lo - D1 * pk) * v ^ 2 := by
      by_cases hneg : qk * A_lo - D1 * pk < 0
      · have hle : (qk * A_lo - D1 * pk) * qk1 ≤ (qk * A_lo - D1 * pk) * v := by
          nlinarith only [hneg, hv_hi]
        have hlt : -D1 < (qk * A_lo - D1 * pk) * v := lt_of_lt_of_le herr_lo hle
        nlinarith only [hlt, hv_pos]
      · have hnn : 0 ≤ (qk * A_lo - D1 * pk) * v ^ 2 := by nlinarith only [hneg, hv_pos]
        nlinarith only [hnn, hD1_pos, hv_pos]
    have h3 : -29 * (D1 * v) ≤ -29 * D1 * qk := by nlinarith only [hv_lo, hD1_pos]
    have h4 : (D1 * v) * (-30) < (D1 * v) * b := by linarith only [h1, h2, h3]
    have h5 : -30 < b := lt_of_mul_lt_mul_left h4 (by positivity)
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
  have hj_lt : j < 30 := by omega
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
  dsimp only [checkPair26] at hpair
  have hcond1 : ¬ (v < 736 ∨ v % 2 ≠ 1 ∨ u % 2 ≠ 1) := by omega
  have hcond2 : ¬ ¬ (M2_lo * (v * v - 226) < D2 * (u * u - 225) ∧
      D2 * (u * u - 226) < M2_hi * (v * v - 225)) := not_not.mpr ⟨hquad_lo, hquad_hi⟩
  simp only [hcond1, hcond2, ↓reduceIte, decide_eq_true_eq] at hpair
  have hu_toNat : u.toNat = 2 * m + 27 := by dsimp [u]; omega
  have hv_toNat : v.toNat = 2 * n + 27 := by dsimp [v]; omega
  rw [hu_toNat, hv_toNat] at hpair
  exact hpair hmid

private lemma checkChain_sound {lo hi : ℤ} {ws : List (ℤ × ℤ × ℤ × ℤ × ℤ)} {m n : ℕ}
    (hc : checkChain lo ws hi = true)
    (hv_ge736 : (736 : ℤ) ≤ ((2 * n + 27 : ℕ) : ℤ))
    (hv_lo : lo ≤ ((2 * n + 27 : ℕ) : ℤ))
    (hv_hi : ((2 * n + 27 : ℕ) : ℤ) < hi)
    (hmn : n < m)
    (hmid : P26 (2 * m + 27) = 25 * P26 (2 * n + 27)) : False := by
  induction ws generalizing lo with
  | nil =>
    simp only [checkChain, decide_eq_true_eq] at hc
    omega
  | cons w rest ih =>
    rcases w with ⟨pk, qk, pk1, qk1, det⟩
    simp only [checkChain, Bool.and_eq_true, decide_eq_true_eq] at hc
    by_cases hle : ((2 * n + 27 : ℕ) : ℤ) ≤ qk1
    · exact checkWindow_sound hc.1.2 hv_ge736 (le_trans hc.1.1 hv_lo) hle hmn hmid
    · exact ih hc.2 (by omega)

/-! ## 3. Exact Square Completion, Modular Divisibility, and Level-1 Asymptotic Bound -/

private lemma P26Z_eq (x : ℤ) : 1048576 * P26Z x = Q26Z x ^ 2 + R26Z x := by
  dsimp only [P26Z, Q26Z, R26Z]
  ring

private lemma Q26Z_shift27 (y : ℤ) :
    Q26Z (27 + y) = 1024 * y ^ 13 + 359424 * y ^ 12 + 56729088 * y ^ 11 + 5319654912 * y ^ 10 + 329846025600 * y ^ 9 + 14239070891136 * y ^ 8 + 438735756179136 * y ^ 7 + 9727550204778432 * y ^ 6 + 154361728051112088 * y ^ 5 + 1719399875144351400 * y ^ 4 + 12943699929182017476 * y ^ 3 + 61510592661505208676 * y ^ 2 + 161759086858960978767 * y + 170023148193746634813 := by
  dsimp only [Q26Z]
  ring

private lemma negR26Z_shift27 (y : ℤ) :
    -R26Z (27 + y) = 15964983062123304268800 * y ^ 12 + 5172654512127950583091200 * y ^ 11 + 754317898382964910544896320 * y ^ 10 + 65400777454220406761094230400 * y ^ 9 + 3750480664230499850703642678400 * y ^ 8 + 149668901972790803765710557235200 * y ^ 7 + 4255540706001508438649469396156576 * y ^ 6 + 86713360288656754954100520720796992 * y ^ 5 + 1254239516172196571048516569805262360 * y ^ 4 + 12530082226608077284758597474878940960 * y ^ 3 + 81854983551903662294170008887092755465 * y ^ 2 + 313070789183371161285671295126268511142 * y + 528757264658291859198011012966207544969 := by
  dsimp only [R26Z]
  ring

private lemma Q26Z_pos {v : ℤ} (hv : 27 ≤ v) : 0 < Q26Z v := by
  set y := v - 27
  have hy0 : 0 ≤ y := by omega
  have hsh := Q26Z_shift27 y
  rw [show 27 + y = v by omega] at hsh
  rw [hsh]
  positivity

private lemma R26Z_lt_of_lt {v u : ℤ} (hv : 27 ≤ v) (hvu : v < u) : R26Z u < R26Z v := by
  set xlo := v - 27
  set xhi := u - 27
  have hx0 : 0 ≤ xlo := by omega
  have hlt : xlo < xhi := by omega
  have h1 := negR26Z_shift27 xlo
  have h2 := negR26Z_shift27 xhi
  rw [show 27 + xlo = v by omega] at h1
  rw [show 27 + xhi = u by omega] at h2
  have hneg : -R26Z v < -R26Z u := by
    rw [h1, h2]
    have hpow12 : xlo ^ 12 ≤ xhi ^ 12 := pow_le_pow_left₀ hx0 (le_of_lt hlt) 12
    have hm12 : (15964983062123304268800 : ℤ) * xlo ^ 12 ≤ (15964983062123304268800 : ℤ) * xhi ^ 12 := by linarith only [hpow12]
    have hpow11 : xlo ^ 11 ≤ xhi ^ 11 := pow_le_pow_left₀ hx0 (le_of_lt hlt) 11
    have hm11 : (5172654512127950583091200 : ℤ) * xlo ^ 11 ≤ (5172654512127950583091200 : ℤ) * xhi ^ 11 := by linarith only [hpow11]
    have hpow10 : xlo ^ 10 ≤ xhi ^ 10 := pow_le_pow_left₀ hx0 (le_of_lt hlt) 10
    have hm10 : (754317898382964910544896320 : ℤ) * xlo ^ 10 ≤ (754317898382964910544896320 : ℤ) * xhi ^ 10 := by linarith only [hpow10]
    have hpow9 : xlo ^ 9 ≤ xhi ^ 9 := pow_le_pow_left₀ hx0 (le_of_lt hlt) 9
    have hm9 : (65400777454220406761094230400 : ℤ) * xlo ^ 9 ≤ (65400777454220406761094230400 : ℤ) * xhi ^ 9 := by linarith only [hpow9]
    have hpow8 : xlo ^ 8 ≤ xhi ^ 8 := pow_le_pow_left₀ hx0 (le_of_lt hlt) 8
    have hm8 : (3750480664230499850703642678400 : ℤ) * xlo ^ 8 ≤ (3750480664230499850703642678400 : ℤ) * xhi ^ 8 := by linarith only [hpow8]
    have hpow7 : xlo ^ 7 ≤ xhi ^ 7 := pow_le_pow_left₀ hx0 (le_of_lt hlt) 7
    have hm7 : (149668901972790803765710557235200 : ℤ) * xlo ^ 7 ≤ (149668901972790803765710557235200 : ℤ) * xhi ^ 7 := by linarith only [hpow7]
    have hpow6 : xlo ^ 6 ≤ xhi ^ 6 := pow_le_pow_left₀ hx0 (le_of_lt hlt) 6
    have hm6 : (4255540706001508438649469396156576 : ℤ) * xlo ^ 6 ≤ (4255540706001508438649469396156576 : ℤ) * xhi ^ 6 := by linarith only [hpow6]
    have hpow5 : xlo ^ 5 ≤ xhi ^ 5 := pow_le_pow_left₀ hx0 (le_of_lt hlt) 5
    have hm5 : (86713360288656754954100520720796992 : ℤ) * xlo ^ 5 ≤ (86713360288656754954100520720796992 : ℤ) * xhi ^ 5 := by linarith only [hpow5]
    have hpow4 : xlo ^ 4 ≤ xhi ^ 4 := pow_le_pow_left₀ hx0 (le_of_lt hlt) 4
    have hm4 : (1254239516172196571048516569805262360 : ℤ) * xlo ^ 4 ≤ (1254239516172196571048516569805262360 : ℤ) * xhi ^ 4 := by linarith only [hpow4]
    have hpow3 : xlo ^ 3 ≤ xhi ^ 3 := pow_le_pow_left₀ hx0 (le_of_lt hlt) 3
    have hm3 : (12530082226608077284758597474878940960 : ℤ) * xlo ^ 3 ≤ (12530082226608077284758597474878940960 : ℤ) * xhi ^ 3 := by linarith only [hpow3]
    have hpow2 : xlo ^ 2 ≤ xhi ^ 2 := pow_le_pow_left₀ hx0 (le_of_lt hlt) 2
    have hm2 : (81854983551903662294170008887092755465 : ℤ) * xlo ^ 2 ≤ (81854983551903662294170008887092755465 : ℤ) * xhi ^ 2 := by linarith only [hpow2]
    have hlt1 : (313070789183371161285671295126268511142 : ℤ) * xlo < (313070789183371161285671295126268511142 : ℤ) * xhi := by linarith only [hlt]
    linarith only [hm12, hm11, hm10, hm9, hm8, hm7, hm6, hm5, hm4, hm3, hm2, hlt1]
  omega

private lemma negR26_s5_strictMono {a b : ℤ} (ha : 0 ≤ a) (hab : a < b) :
    negR26_s5 a < negR26_s5 b := by
  have hx0 : 0 ≤ a := ha
  dsimp only [negR26_s5]
  have hpow12 : a ^ 12 ≤ b ^ 12 := pow_le_pow_left₀ hx0 (le_of_lt hab) 12
  have hm12 : (15964983062123304268800 : ℤ) * a ^ 12 ≤ (15964983062123304268800 : ℤ) * b ^ 12 := by linarith only [hpow12]
  have hpow11 : a ^ 11 ≤ b ^ 11 := pow_le_pow_left₀ hx0 (le_of_lt hab) 11
  have hm11 : (25863272560639752915456000 : ℤ) * a ^ 11 ≤ (25863272560639752915456000 : ℤ) * b ^ 11 := by linarith only [hpow11]
  have hpow10 : a ^ 10 ≤ b ^ 10 := pow_le_pow_left₀ hx0 (le_of_lt hab) 10
  have hm10 : (18857947459574122763622408000 : ℤ) * a ^ 10 ≤ (18857947459574122763622408000 : ℤ) * b ^ 10 := by linarith only [hpow10]
  have hpow9 : a ^ 9 ≤ b ^ 9 := pow_le_pow_left₀ hx0 (le_of_lt hab) 9
  have hm9 : (8175097181777550845136778800000 : ℤ) * a ^ 9 ≤ (8175097181777550845136778800000 : ℤ) * b ^ 9 := by linarith only [hpow9]
  have hpow8 : a ^ 8 ≤ b ^ 8 := pow_le_pow_left₀ hx0 (le_of_lt hab) 8
  have hm8 : (2344050415144062406689776674000000 : ℤ) * a ^ 8 ≤ (2344050415144062406689776674000000 : ℤ) * b ^ 8 := by linarith only [hpow8]
  have hpow7 : a ^ 7 ≤ b ^ 7 := pow_le_pow_left₀ hx0 (le_of_lt hab) 7
  have hm7 : (467715318664971261767845491360000000 : ℤ) * a ^ 7 ≤ (467715318664971261767845491360000000 : ℤ) * b ^ 7 := by linarith only [hpow7]
  have hpow6 : a ^ 6 ≤ b ^ 6 := pow_le_pow_left₀ hx0 (le_of_lt hab) 6
  have hm6 : (66492823531273569353897959314946500000 : ℤ) * a ^ 6 ≤ (66492823531273569353897959314946500000 : ℤ) * b ^ 6 := by linarith only [hpow6]
  have hpow5 : a ^ 5 ≤ b ^ 5 := pow_le_pow_left₀ hx0 (le_of_lt hab) 5
  have hm5 : (6774481272551308980789103181312265000000 : ℤ) * a ^ 5 ≤ (6774481272551308980789103181312265000000 : ℤ) * b ^ 5 := by linarith only [hpow5]
  have hpow4 : a ^ 4 ≤ b ^ 4 := pow_le_pow_left₀ hx0 (le_of_lt hab) 4
  have hm4 : (489937311004764285565826785080180609375000 : ℤ) * a ^ 4 ≤ (489937311004764285565826785080180609375000 : ℤ) * b ^ 4 := by linarith only [hpow4]
  have hpow3 : a ^ 3 ≤ b ^ 3 := pow_le_pow_left₀ hx0 (le_of_lt hab) 3
  have hm3 : (24472816848843900946794135693122931562500000 : ℤ) * a ^ 3 ≤ (24472816848843900946794135693122931562500000 : ℤ) * b ^ 3 := by linarith only [hpow3]
  have hpow2 : a ^ 2 ≤ b ^ 2 := pow_le_pow_left₀ hx0 (le_of_lt hab) 2
  have hm2 : (799365073749059202091503993038015190087890625 : ℤ) * a ^ 2 ≤ (799365073749059202091503993038015190087890625 : ℤ) * b ^ 2 := by linarith only [hpow2]
  have hlt1 : (15286659628094294984651918707337329645605468750 : ℤ) * a < (15286659628094294984651918707337329645605468750 : ℤ) * b := by linarith only [hab]
  linarith only [hm12, hm11, hm10, hm9, hm8, hm7, hm6, hm5, hm4, hm3, hm2, hlt1]

private lemma negR26_s5_eval (u : ℤ) : -5 ^ 12 * R26Z u = negR26_s5 (5 * u - 135) := by
  dsimp only [R26Z, negR26_s5]
  ring

private lemma Q26Z_odd (a : ℤ) : ∃ k : ℤ, Q26Z (2 * a + 1) = 2 * k + 1 := by
  refine ⟨4194304 * a ^ 13 + 27262976 * a ^ 12 - 1451753472 * a ^ 11 - 8284536832 * a ^ 10 + 181969715200 * a ^ 9 + 881447583744 * a ^ 8 - 10245681598464 * a ^ 7 - 40031899195392 * a ^ 6 + 258836976298368 * a ^ 5 + 749270772286400 * a ^ 4 - 2663264238078704 * a ^ 3 - 4764783273844776 * a ^ 2 - 6489733254238673 * a - 2424777232508781, ?_⟩
  dsimp only [Q26Z]
  ring

private lemma dvd_Q26Z_of_mod {p x r : ℤ} (hxr : p ∣ x - r) (hr : p ∣ Q26Z r) :
    p ∣ Q26Z x := by
  have hpow : ∀ k : ℕ, p ∣ x ^ k - r ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have heq : x ^ (k + 1) - r ^ (k + 1) = x * (x ^ k - r ^ k) + (x - r) * r ^ k := by ring
      rw [heq]
      exact dvd_add (dvd_mul_of_dvd_right ih x) (dvd_mul_of_dvd_left hxr (r ^ k))
  have hdiff : p ∣ Q26Z x - Q26Z r := by
    have heq : Q26Z x - Q26Z r =
        1024 * (x ^ 13 - r ^ 13) - 1497600 * (x ^ 11 - r ^ 11) + 792455040 * (x ^ 9 - r ^ 9) -
        188124705600 * (x ^ 7 - r ^ 7) + 20028771074520 * (x ^ 5 - r ^ 5) -
        859585724981100 * (x ^ 3 - r ^ 3) - 4009810177363845 * (x ^ 1 - r ^ 1) := by
      dsimp only [Q26Z]; ring
    rw [heq]
    exact dvd_sub
      (dvd_sub
        (dvd_add
          (dvd_sub
            (dvd_add
              (dvd_sub (dvd_mul_of_dvd_right (hpow 13) _) (dvd_mul_of_dvd_right (hpow 11) _))
              (dvd_mul_of_dvd_right (hpow 9) _))
            (dvd_mul_of_dvd_right (hpow 7) _))
          (dvd_mul_of_dvd_right (hpow 5) _))
        (dvd_mul_of_dvd_right (hpow 3) _))
      (dvd_mul_of_dvd_right (hpow 1) _)
  have hsum := dvd_add hdiff hr
  simpa using hsum

private lemma Q26Z_13_dvd (x : ℤ) : (13 : ℤ) ∣ Q26Z x := by
  have hxr : (13 : ℤ) ∣ x - x % 13 := ⟨x / 13, by omega⟩
  apply dvd_Q26Z_of_mod hxr
  have hr : x % 13 = 0 ∨ x % 13 = 1 ∨ x % 13 = 2 ∨ x % 13 = 3 ∨ x % 13 = 4 ∨
      x % 13 = 5 ∨ x % 13 = 6 ∨ x % 13 = 7 ∨ x % 13 = 8 ∨ x % 13 = 9 ∨
      x % 13 = 10 ∨ x % 13 = 11 ∨ x % 13 = 12 := by omega
  rcases hr with h | h | h | h | h | h | h | h | h | h | h | h | h <;>
    rw [h] <;> dsimp only [Q26Z] <;> norm_num

private lemma Q26Z_diff_26_dvd (a b : ℤ) :
    (26 : ℤ) ∣ 5 * Q26Z (2 * b + 1) - Q26Z (2 * a + 1) := by
  obtain ⟨ka, hka⟩ := Q26Z_odd a
  obtain ⟨kb, hkb⟩ := Q26Z_odd b
  obtain ⟨q13a, hq13a⟩ := Q26Z_13_dvd (2 * a + 1)
  obtain ⟨q13b, hq13b⟩ := Q26Z_13_dvd (2 * b + 1)
  set Z := 5 * Q26Z (2 * b + 1) - Q26Z (2 * a + 1)
  have h2 : Z = 2 * (5 * kb - ka + 2) := by linarith only [hka, hkb]
  have h13 : Z = 13 * (5 * q13b - q13a) := by linarith only [hq13a, hq13b]
  refine ⟨7 * (5 * q13b - q13a) - (5 * kb - ka + 2), ?_⟩
  calc Z = (7 * 2 - 13) * Z := by ring
    _ = 7 * 2 * Z - 13 * Z := by ring
    _ = 7 * 2 * (13 * (5 * q13b - q13a)) - 13 * (2 * (5 * kb - ka + 2)) := by rw [← h13, ← h2]
    _ = 26 * (7 * (5 * q13b - q13a) - (5 * kb - ka + 2)) := by ring

private lemma P26Z_prod_scaled5 (u : ℤ) :
    5 ^ 26 * P26Z u =
      ∏ j ∈ Finset.Icc (1 : ℕ) 13, ((5 * u) ^ 2 - 25 * (2 * (j : ℤ) - 1) ^ 2) := by
  have hIcc : Finset.Icc (1 : ℕ) 13 = {1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13} := by decide
  rw [hIcc]
  simp only [Finset.prod_insert, Finset.mem_insert, Finset.mem_singleton,
    Finset.prod_singleton, OfNat.one_ne_ofNat, Nat.reduceEqDiff, or_self, not_false_eq_true]
  dsimp only [P26Z]
  ring

private lemma P26Z_hom65_gt {v : ℤ} (hv : 3852588443120822109 ≤ v) :
    25 * 5 ^ 26 * P26Z v <
      ∏ j ∈ Finset.Icc (1 : ℕ) 13, ((6 * v) ^ 2 - 25 * (2 * (j : ℤ) - 1) ^ 2) := by
  set y := v - 3852588443120822109
  have hy0 : 0 ≤ y := by omega
  have hprod : (∏ j ∈ Finset.Icc (1 : ℕ) 13, ((6 * v) ^ 2 - 25 * (2 * (j : ℤ) - 1) ^ 2)) -
      25 * 5 ^ 26 * P26Z v = 133328825194959067631 * y ^ 26 + 13355188368105365487258625260574127398254 * y ^ 25 + 643150554533304536340380025291776830909298848385414390779200 * y ^ 24 + 19822355148654056973661239715896471811066797952804331486905152521731530648032400 * y ^ 23 + 439112414076561587523139875408505739440946184864410452324351728219851628091102806804001762947109200 * y ^ 22 + 7443565411489883179795249805194493020563852336107682000416374015678283382577837264114476069993623771980887933915244320 * y ^ 21 + 100369479279719337174882258583078776882355553111047797936577840776801135222941371748955629755403573050447552324706177808310956182636158080 * y ^ 20 + 1104806559757432956712511858709880647506767858515187554232118979763673087403156519881128421861849227068045215226932543529620650159621636716286817910009139200 * y ^ 19 + 10108866837013205358541566341727835320999114612169428617798473788138162315438857647896865417284224096000751518198379355256420589233762977587222418688955779423425829233927430400 * y ^ 18 + 77890607098648828427102009111055080207185240539760103047164356371170996425490477544283692761728222145546128761460235245851753700160387503868077846621211577810098906091091984556654093899838067200 * y ^ 17 + 510136769651062546048976724333264307475036380307373576175466587360356862549351151803939141193586608192197875100859407165596415231386982435668255646354598392621067637465744687813904883951523794507263358811254108160 * y ^ 16 + 2858686579154432738859827797886367897178369659130723733901828740169907342090533214536538089711545274498024894049810742132221709623578810883922533287583519404799297900309479008308907293439725902276027615258572547960507229158698864640 * y ^ 15 + 13766678596693706029269554464143564241363669996313159620852435672632611304131096412436911199187451323745971290279832876545345579775707427196506302415719253428606053260253846567098314544444663202163785214912001179303451567073267696730361932926382387200 * y ^ 14 + 57117142774225637385887229961324063981122939072160739997751130874328123814007275660349970420135180260901855568565431898240926766405381687710042282919029063249369557514184138864914817416566671940402277892060743661078691237225217775850415989183401389971917454555361894400 * y ^ 13 + 204331069573487686623127216815318812005419980444804164484501669182182622218810480750544149572059433233570642581242366358253206741753846074302853135426299630219194779173327282150939912626385645176183516229236316933939341389104730698562899103978437462370733273921212586723148317915388723200 * y ^ 12 + 629762813767468249157728099843831867946608030459593945982287537108826620621598487094220722076154445308956687436314739580140112905933853987907187083627198827954937104667645425632570842338412682943273701667770046854753880991539812167348319509773142212885141409587039326294447875051228120851511965536846807040 * y ^ 11 + 1668024145031611631965021413845823763355494990632612610878873750140227757515225810458907316437978608839815521649466095234457829069173833058285266802963537887972032722098361779391607879949597768705165445408526057587071277606353349599610135503053152024976756972360343998774848955351191340776678373117654409548977116884011842560 * y ^ 10 + 3780123849408986492963795334278168516468086471755626113791092282913315200915534848912418231678411670254293747616615784616429104379544544329359323628180825863311812756775339319222376713658274715004472397230059168927766216507768206045391012440091808585261753266942893819457084228367746093973214257739916763219989769685193552115684616426032691200 * y ^ 9 + 7281630727899228139451105436944896547624146587029426758025609293255740921153859227453305347558396433030683526836023556274223305667486558253974169402297186001959565451524291860999196040868055396472286106441752738133221719027463444429101760923416878333665271467541091377810027110020673404664235167824022464693833620677325037788826263823679632035082397763446790400 * y ^ 8 + 11811842690264431991652088864517474586100704820846615329875915935888152863336454339823515791268489343016966731370595906072037597177164406616449929160101946611752854778767119148925826576514425218571262023977875184201480201205206984546313318805719552691766423731207931135931160962493159719327745020168969866007833757829632309796188106335112768373526138897063531413196116772004915200 * y ^ 7 + 15927159024165868867504302367008621784725835820698251679792795938332326544019783154506440917548229404497283483835302673512362179864114976632791231763079243731882727486444629334423052416987270366293425365063782192453686392276529757377887061618134516344191276683242189294109869268925028327208133560478308613800650589602084581497493956178995512668026476313611244174306583622229247451049668225395242880 * y ^ 6 + 17531653939499696302193907369801220484146046995497391008962596108119586392331102683653794671322799458847977403606477456443041629888928062796231854059854768167485008175137029918338987833251960124477568261916051919868136303800364290551021210947592281739919058733127618056374896629687340796332391881988409948247604509644309394492220771307826499556490351789300758274873874874867307360342526641103030125255590787752741120 * y ^ 5 + 15350510762752309677061498815908926803646572410478184599664380241695542160109992417836968206424585329449661812145098979931779315899024868921148582429940429560275603747340886434964173150267740351619882411749713166650077402264946657244602442350620540184651446067514673492606821697112018338710849909719158673843938417059642333373335108109961051903755619054389344987162361315495656395674712271505610067095005805484960186806106189020503200 * y ^ 4 + 10285078323579364211823847867518712117111370361047181920296147390824097517512810541846506087296606799293927804934699421164913083911348015690909211265958891172147228579664324255007794579506664447305780031381413198748264135535768197145776083358612277978419990921603570174375215862811485449370128631647552405891641678492602065635708676882243135153106268918712925321795930411714771704388939403429863322986869949784312460122327361259703874377035446178102400 * y ^ 3 + 4953021735751792226255675432393058135986579035212168795793370221631393261058409530888738843381335300396316120178316075235686693025700872686388235614383568777909949068120421184409550323448799757826350046162808232981361050558819403781784316225978046552321540425114397115611871965640947733781439521674418841942643298504991494606338545781772281677713981731446167801515567068030789312514721831257690453685912872840736071021531413596045299035903852274275214393741868348247700 * y ^ 2 + 1526556343814687134355698285704203145436252955644518631246294450126538716273799383397329863076026769299486415911096925290945298358408350779138322366072468917995520380523208152368883516808922303152002317447872593720530601023095167220806699870987231363586285906858636269686820673263829417814935845881504121967386279907353784413283465305811185672999378986774396380761484119178311165351888321900385946566493397775589932176420808312801415808367365535896873536741912147799579648372824810014344 * y + 226199743382816920940252733517190266283735728279518612239234576103772563240681657087694047848532726735163385276486451573048833957556563087200256976959031224775775350734297027323289714988157520617419566564230463205664148614274276535943956812788513531223984305296886119586725128327364604281011787617683792041647880761782154804420049021585560392228652008765201928826352329416107699222000512555963699243120052850674545358440373221822821401753391579247617443973789824115372158048451148678971320472573425510971 := by
    have hIcc : Finset.Icc (1 : ℕ) 13 = {1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13} := by decide
    rw [hIcc]
    simp only [Finset.prod_insert, Finset.mem_insert, Finset.mem_singleton,
      Finset.prod_singleton, OfNat.one_ne_ofNat, Nat.reduceEqDiff, or_self, not_false_eq_true]
    have hv_eq : v = 3852588443120822109 + y := by omega
    rw [hv_eq]
    dsimp only [P26Z]
    ring
  have hpos : 0 < (∏ j ∈ Finset.Icc (1 : ℕ) 13, ((6 * v) ^ 2 - 25 * (2 * (j : ℤ) - 1) ^ 2)) -
      25 * 5 ^ 26 * P26Z v := by
    rw [hprod]
    positivity
  omega

private lemma negR26_s5_upper65 {v : ℤ} (hv : 3852588443120822109 ≤ v) :
    negR26_s5 (6 * v - 135) < 25 * 5 ^ 12 * (-R26Z v) := by
  set y := v - 3852588443120822109
  have hy0 : 0 ≤ y := by omega
  have hdiff : 25 * 5 ^ 12 * (-R26Z v) - negR26_s5 (6 * v - 135) =
      62690230448360733894972764083200 * y ^ 12 + 2898235887863227650662848874024162451740300105625600 * y ^ 11 + 61411405478609371811850705414016884909338574018470005798603421183419200 * y ^ 10 + 788642903408990683601352456029706446469418035215174808313035468377505968518076802721296000 * y ^ 9 + 6836212204701138694743744679253504617321559686427741252259846181151995736011729841137394855843334898266064000 * y ^ 8 + 42139379415284996448725419023416384150036804371184744827026427695177088860006261255834712693002889320289182731095204926124185600 * y ^ 7 + 189403300491545517489655096769761959703172367448463618530539626924613439825302037119988894141666072833563798406451980054121389711164940646670608800 * y ^ 6 + 625451114196573073805184740540424058082741277229363899665090504286424520833930573984287699915334282797797408487553159114227215460365391833613936708568899065421009600 * y ^ 5 + 1506003583931724360650294102647341474090019344059872523783097656059747038800581178340814402965797686745023615021845167709809571287144065357085842805946290165578719715406963746182759000 * y ^ 4 + 2578672001223955689811145099409177139883243861858305700018573149912065915701472013150931452968729607583698686793453985025118250281724162561074732853276352289462934290438447939604106152810294349899916000 * y ^ 3 + 2980368585154396240475291811103624274240387577005761375280408931297177719912924782479978437288791416603822275276531341984017885844958395520458300562582510522987439566713196751749794535551621607719189764711252268841189325 * y ^ 2 + 2087660648619305953591537873255683228127073287384236402947365953861316341291933882030179427455767952246431319517011908556823675116200438443449885151210033958404682629508331383438966785536013524813014975968520333643163368333175962783276850 * y + 670241440669071465494195469710902468976697496723598611032441819932322281458444627656964485419602382334798617331927046524385385564188068412151448705746812248886541333048902423614179741595406979773923711379984631755370825927627667447482801291846714231879325 := by
    have hv_eq : v = 3852588443120822109 + y := by omega
    rw [hv_eq]
    dsimp only [R26Z, negR26_s5]
    ring
  have hpos : 0 < 25 * 5 ^ 12 * (-R26Z v) - negR26_s5 (6 * v - 135) := by
    rw [hdiff]
    positivity
  omega

private lemma thresh_26_pos {v : ℤ} (hv : 3852588443120822109 ≤ v) :
    0 < 26 * (10 * Q26Z v - 26) + 24 * R26Z v := by
  set y := v - 3852588443120822109
  have hy0 : 0 ≤ y := by omega
  have heq : 26 * (10 * Q26Z v - 26) + 24 * R26Z v =
      266240 * y ^ 13 + 12951111318763380515450880 * y ^ 12 + 290514873422909564550529266367135196934174720 * y ^ 11 + 3978744401510209577078586337425757771139040127394892779314260480 * y ^ 10 + 37116125125868041920323839541086781207160115863627232180689240076456069508834572800 * y ^ 9 + 249031160185596450287437188371005229786232430425374701252202744954932700985271647700088300961858654720 * y ^ 8 + 1236293791849009226885382626426281615232336209505642834579595485936754897151607812461936395221811991380025779549630749440 * y ^ 7 + 4597556371667326119187973755977592798039290763399192128500451216857808350741546241015894008610906567291025825224877991041418547071826356736 * y ^ 6 + 12806528616621487765066099396650666509425382312360193195358660999183271806631090658478309967914083209597434024448640319408831441425797710195620688909550082144 * y ^ 5 + 26387422352299122414055045301228724279988977798249101687765041293222780395294303445957718804471391901765488212448059363746903593400253086694781119371735405919902399695847083040 * y ^ 4 + 39087879763012005922975096748161277819190591353208670886816116683283170787468345713771792925782903708353009310719842985669235555928906655086032535130347948265487047969098754355054137903673711120 * y ^ 3 + 39413879624656124720109064133235616568316399533883690921075427637599868353905480080393265555697687570383448916126081322508726981656307132675227569201071825919045001715449155984991804398317214226485200394607492120 * y ^ 2 + 24244269622017855306228507121828353404462476433635754736030500825410835614387438549284643691776384855968581749012611590271716699096332783236858328581336388358049012004524340256834493543378255232613944183633911946661629912823909964 * y + 6869746950928015318629166537580817009433127900943903586564374502709926621928163460186111800529598720080092957668393992237356113147708320184852449626746423028324682756390140460604635323582850639799443389247625837075531602188838406897605090733007920 := by
    have hv_eq : v = 3852588443120822109 + y := by omega
    rw [hv_eq]
    dsimp only [Q26Z, R26Z]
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

private lemma asymp26_excl {m n : ℕ} (hmn : n < m) (hv_ge : (3852588443120822109 : ℤ) ≤ ((2 * n + 27 : ℕ) : ℤ))
    (hmid : P26 (2 * m + 27) = 25 * P26 (2 * n + 27)) : False := by
  set u : ℤ := ((2 * m + 27 : ℕ) : ℤ)
  set v : ℤ := ((2 * n + 27 : ℕ) : ℤ)
  have hv27 : 27 ≤ v := by omega
  have hvu : v < u := by omega
  have hPeq : P26Z u = 25 * P26Z v := by
    have hzm : (P26 (2 * m + 27) : ℤ) = P26Z u := P26_cast (by omega)
    have hzn : (P26 (2 * n + 27) : ℤ) = P26Z v := P26_cast (by omega)
    have hmidz : (P26 (2 * m + 27) : ℤ) = 25 * (P26 (2 * n + 27) : ℤ) := by exact_mod_cast hmid
    linarith only [hzm, hzn, hmidz]
  have hu65 : 5 * u < 6 * v := by
    by_contra hge
    have h65 : 6 * v ≤ 5 * u := by omega
    have hprod_le : (∏ j ∈ Finset.Icc (1 : ℕ) 13, ((6 * v) ^ 2 - 25 * (2 * (j : ℤ) - 1) ^ 2)) ≤
        ∏ j ∈ Finset.Icc (1 : ℕ) 13, ((5 * u) ^ 2 - 25 * (2 * (j : ℤ) - 1) ^ 2) := by
      refine finset_prod_le_prod_int ?_ ?_
      · intro j hj
        have hj' := Finset.mem_Icc.mp hj
        have h2j : 2 * (j : ℤ) - 1 ≤ 25 := by omega
        have h1 : 0 ≤ 2 * (j : ℤ) - 1 := by omega
        have hsq : (2 * (j : ℤ) - 1) ^ 2 ≤ 625 := by nlinarith
        nlinarith
      · intro j _
        have hsq : (6 * v) ^ 2 ≤ (5 * u) ^ 2 := by nlinarith
        omega
    have hgt := P26Z_hom65_gt hv_ge
    rw [← P26Z_prod_scaled5 u] at hprod_le
    linarith only [hPeq, hgt, hprod_le]
  have hR_bound : 25 * R26Z v < R26Z u := by
    have hs5_lt : negR26_s5 (5 * u - 135) < negR26_s5 (6 * v - 135) :=
      negR26_s5_strictMono (by omega) (by omega)
    have hup65 := negR26_s5_upper65 hv_ge
    rw [← negR26_s5_eval u] at hs5_lt
    linarith only [hs5_lt, hup65]
  have hQu_lt_5Qv : Q26Z u < 5 * Q26Z v := by
    have hsq_eq : Q26Z u ^ 2 + R26Z u = 25 * Q26Z v ^ 2 + 25 * R26Z v := by
      linarith only [P26Z_eq u, P26Z_eq v, hPeq]
    have hsq_lt : Q26Z u ^ 2 < (5 * Q26Z v) ^ 2 := by linarith only [hsq_eq, hR_bound]
    have hQv_pos := Q26Z_pos hv27
    nlinarith only [hsq_lt, hQv_pos]
  obtain ⟨d, hd⟩ := Q26Z_diff_26_dvd ((m : ℤ) + 13) ((n : ℤ) + 13)
  have hu_eq : 2 * ((m : ℤ) + 13) + 1 = u := by dsimp [u]; ring
  have hv_eq : 2 * ((n : ℤ) + 13) + 1 = v := by dsimp [v]; ring
  rw [hu_eq, hv_eq] at hd
  have hd_pos : 1 ≤ d := by nlinarith only [hd, hQu_lt_5Qv]
  have hQu_le : Q26Z u ≤ 5 * Q26Z v - 26 := by nlinarith only [hd, hd_pos]
  have hQu_nonneg : 0 ≤ Q26Z u := le_of_lt (Q26Z_pos (by omega))
  have hsq_le : Q26Z u ^ 2 ≤ (5 * Q26Z v - 26) ^ 2 := by nlinarith only [hQu_le, hQu_nonneg]
  have hRu_lt : R26Z u < R26Z v := R26Z_lt_of_lt hv27 hvu
  have hsq_eq : Q26Z u ^ 2 + R26Z u = 25 * Q26Z v ^ 2 + 25 * R26Z v := by
    linarith only [P26Z_eq u, P26Z_eq v, hPeq]
  have hneg_t : 26 * (10 * Q26Z v - 26) + 24 * R26Z v < 0 := by
    linarith only [hsq_le, hRu_lt, hsq_eq]
  exact absurd (thresh_26_pos hv_ge) (not_lt.mpr (le_of_lt hneg_t))

/-! ## 4. Main Theorems -/

/-- No integers `m ≥ n + 26` satisfy `∏_{i=1}^{26} (m + i) = 25 * ∏_{i=1}^{26} (n + i)`. -/
theorem no_sol_twenty_five_twenty_six_Icc :
    ¬ ∃ (m n : ℕ), m ≥ n + 26 ∧
      (∏ i ∈ Finset.Icc 1 26, (m + i)) = 25 * (∏ i ∈ Finset.Icc 1 26, (n + i)) := by
  rintro ⟨m, n, hmn, heq⟩
  have hmid : P26 (2 * m + 27) = 25 * P26 (2 * n + 27) := by
    have hm := prod26_midpoint m
    have hn := prod26_midpoint n
    have hmul : 2 ^ 26 * (∏ i ∈ Finset.Icc 1 26, (m + i)) =
        25 * (2 ^ 26 * (∏ i ∈ Finset.Icc 1 26, (n + i))) := by
      calc 2 ^ 26 * (∏ i ∈ Finset.Icc 1 26, (m + i))
          = 2 ^ 26 * (25 * (∏ i ∈ Finset.Icc 1 26, (n + i))) := by rw [heq]
        _ = 25 * (2 ^ 26 * (∏ i ∈ Finset.Icc 1 26, (n + i))) := by ring
    linarith only [hm, hn, hmul]
  by_cases hn_base : n < 360
  · exact base26_excl n hn_base m hmid
  · by_cases hv_cut : ((2 * n + 27 : ℕ) : ℤ) < 3852588443120822109
    · exact checkChain_sound cf_chain26_ok (by omega) (by omega) hv_cut (by omega) hmid
    · exact asymp26_excl (by omega) (by omega) hmid

/-- Official `Finset.range 26` formulation matching Erdős #686 (`N = 25`, `k = 26`). -/
theorem no_sol_twenty_five_twenty_six :
    ¬ ∃ (m n : ℕ), m ≥ n + 26 ∧
      (∏ i ∈ Finset.range 26, (m + i + 1)) = 25 * (∏ i ∈ Finset.range 26, (n + i + 1)) := by
  rintro ⟨m, n, hmn, heq⟩
  rw [prod26_range_eq_Icc m, prod26_range_eq_Icc n] at heq
  exact no_sol_twenty_five_twenty_six_Icc ⟨m, n, hmn, heq⟩

private lemma prod26_pos (n : ℕ) : 0 < ∏ i ∈ Finset.Icc 1 26, (n + i) := by
  apply Nat.pos_of_ne_zero
  intro h0
  obtain ⟨i, hi, hzi⟩ := Finset.prod_eq_zero_iff.mp h0
  rw [Finset.mem_Icc] at hi
  omega

/-- Full unrestricted length-26 exclusion (`m, n : ℕ`, no disjointness assumption needed). -/
theorem length_twenty_six (m n : ℕ) :
    (∏ i ∈ Finset.Icc 1 26, (m + i)) ≠ 25 * (∏ i ∈ Finset.Icc 1 26, (n + i)) := by
  intro heq
  by_cases hmn : m ≥ n + 26
  · exact no_sol_twenty_five_twenty_six_Icc ⟨m, n, hmn, heq⟩
  · by_cases hn_base : n < 360
    · have hmid : P26 (2 * m + 27) = 25 * P26 (2 * n + 27) := by
        have hm := prod26_midpoint m
        have hn := prod26_midpoint n
        have hmul : 2 ^ 26 * (∏ i ∈ Finset.Icc 1 26, (m + i)) =
            25 * (2 ^ 26 * (∏ i ∈ Finset.Icc 1 26, (n + i))) := by
          calc 2 ^ 26 * (∏ i ∈ Finset.Icc 1 26, (m + i))
              = 2 ^ 26 * (25 * (∏ i ∈ Finset.Icc 1 26, (n + i))) := by rw [heq]
            _ = 25 * (2 ^ 26 * (∏ i ∈ Finset.Icc 1 26, (n + i))) := by ring
        linarith only [hm, hn, hmul]
      exact base26_excl n hn_base m hmid
    · have h_pt : ∀ i ∈ Finset.Icc 1 26, 10 * (m + i) ≤ 11 * (n + i) := by
        intro i hi
        rw [Finset.mem_Icc] at hi
        omega
      have hprod : ∏ i ∈ Finset.Icc 1 26, (10 * (m + i)) ≤
          ∏ i ∈ Finset.Icc 1 26, (11 * (n + i)) := finset_prod_le_prod_nat h_pt
      have hcard : (Finset.Icc 1 26).card = 26 := by simp [Nat.card_Icc]
      rw [Finset.prod_mul_distrib, Finset.prod_const, hcard,
          Finset.prod_mul_distrib, Finset.prod_const, hcard, heq] at hprod
      have hP : 0 < ∏ i ∈ Finset.Icc 1 26, (n + i) := prod26_pos n
      have hpow : 11 ^ 26 < 10 ^ 26 * 25 := by norm_num
      nlinarith

/-- Direct interface to the `k = 26` case of `Erdos686.erdos_686.variants.twenty_five`. -/
theorem no_ratio_twenty_five_twenty_six (m n : ℕ) :
    (25 : ℚ) ≠ (∏ i ∈ Finset.Icc 1 26, (m + i)) / (∏ i ∈ Finset.Icc 1 26, (n + i)) := by
  intro h
  have hpos : 0 < ∏ i ∈ Finset.Icc 1 26, (n + i) := prod26_pos n
  have hd : ((∏ i ∈ Finset.Icc 1 26, (n + i) : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hpos.ne'
  have hz := (eq_div_iff hd).mp h
  have hn : 25 * (∏ i ∈ Finset.Icc 1 26, (n + i)) = ∏ i ∈ Finset.Icc 1 26, (m + i) := by
    exact_mod_cast hz
  exact length_twenty_six m n hn.symm

/-- Bridge theorem discharging the `k = 26` branch of `Erdos686.erdos_686.variants.twenty_five`. -/
theorem erdos_686_variants_twenty_five_k26_bridge :
    ¬ ∃ (n : ℕ), ∃ m ≥ n + 26,
      (25 : ℚ) = (∏ i ∈ Finset.Icc 1 26, (m + i)) / (∏ i ∈ Finset.Icc 1 26, (n + i)) := by
  rintro ⟨n, m, _, h⟩
  exact no_ratio_twenty_five_twenty_six m n h

end Contribution.Erdos686TwentySixTwentyFive
