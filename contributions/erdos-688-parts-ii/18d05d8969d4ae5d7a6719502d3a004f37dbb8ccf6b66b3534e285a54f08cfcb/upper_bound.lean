import Mathlib.NumberTheory.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.Order.LiminfLimsup
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Unconditional Asymptotic Upper Bound `limsup ε_n ≤ e⁻¹` for Erdős Problem #688

This file formalizes the exact definitions `Erdos688Prop` and `epsilonFunction` from
`FormalConjectures/ErdosProblems/688.lean`, proves their core structural and covering
properties, establishes self-contained elementary versions of Mertens' first and second
theorems via Chebyshev's bounds and discrete summation by parts, and deduces the
unconditional asymptotic upper bound:

* `eventually_epsilonFunction_le`:
  `∀ c > Real.exp (-1), ∀ᶠ n in Filter.atTop, epsilonFunction n ≤ c`
* `limsup_epsilonFunction_le_exp_neg_one`:
  `Filter.limsup epsilonFunction Filter.atTop ≤ Real.exp (-1)`.
-/

namespace Erdos688

open Real Filter Finset
open ArithmeticFunction hiding log id

/-- `Erdos688Prop n ε` states that `{1, ..., n}` can be covered by choosing one residue class
modulo each prime `p` with `n^ε < p ≤ n`. -/
def Erdos688Prop (n : ℕ) (ε : ℝ) : Prop :=
  ∃ (a : ℕ → ℕ), ∀ (m : ℕ), 1 ≤ m → m ≤ n →
    ∃ (p : ℕ), p.Prime ∧ (n : ℝ) ^ ε < p ∧ p ≤ n ∧
      a p ≡ m [MOD p]

/-- Maximal exponent `ε` for which `Erdos688Prop n ε` holds. -/
noncomputable def epsilonFunction (n : ℕ) : ℝ := sSup {ε : ℝ | Erdos688Prop n ε}

/-! ## 1. Structural & Counting Lemmas -/

/-- Downward monotonicity of `Erdos688Prop n` in `ε` for `n ≥ 1`. -/
theorem erdos688Prop_anti {n : ℕ} (hn : 1 ≤ n) {ε₁ ε₂ : ℝ} (hε : ε₁ ≤ ε₂)
    (h : Erdos688Prop n ε₂) : Erdos688Prop n ε₁ := by
  obtain ⟨a, ha⟩ := h
  refine ⟨a, fun m hm1 hmn => ?_⟩
  obtain ⟨p, hp, hlt, hpn, hmod⟩ := ha m hm1 hmn
  have hpow : (n : ℝ) ^ ε₁ ≤ (n : ℝ) ^ ε₂ :=
    Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) hε
  exact ⟨p, hp, lt_of_le_of_lt hpow hlt, hpn, hmod⟩

/-- For `n ≥ 2`, any `ε` satisfying `Erdos688Prop n ε` must satisfy `ε < 1`. -/
theorem erdos688Prop_lt_one {n : ℕ} (hn : 2 ≤ n) {ε : ℝ} (h : Erdos688Prop n ε) : ε < 1 := by
  by_contra hge
  push Not at hge
  obtain ⟨a, ha⟩ := h
  obtain ⟨p, _, hlt, hpn, _⟩ := ha 1 le_rfl (by omega)
  have h1 : (n : ℝ) ≤ (n : ℝ) ^ ε := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ n)) hge
  have hp_le : (p : ℝ) ≤ (n : ℝ) := by exact_mod_cast hpn
  linarith

/-- For `n ≥ 2`, `{ε : ℝ | Erdos688Prop n ε}` is bounded above by `1`. -/
theorem bddAbove_erdos688Prop {n : ℕ} (hn : 2 ≤ n) : BddAbove {ε : ℝ | Erdos688Prop n ε} :=
  ⟨1, fun _ hε => le_of_lt (erdos688Prop_lt_one hn hε)⟩

/-- Any witness for `Erdos688Prop n ε` also witnesses `Erdos688Prop n 0`, since every prime
satisfies `(n : ℝ) ^ (0 : ℝ) = 1 < 2 ≤ p`. -/
theorem erdos688Prop_zero_of_exists {n : ℕ} {ε : ℝ} (h : Erdos688Prop n ε) : Erdos688Prop n 0 := by
  obtain ⟨a, ha⟩ := h
  refine ⟨a, fun m hm1 hmn => ?_⟩
  obtain ⟨p, hp, _, hpn, hmod⟩ := ha m hm1 hmn
  refine ⟨p, hp, ?_, hpn, hmod⟩
  rw [Real.rpow_zero]
  exact_mod_cast hp.one_lt

/-- For `n ≥ 2`, `0 ≤ epsilonFunction n`. -/
theorem epsilonFunction_nonneg {n : ℕ} (hn : 2 ≤ n) : 0 ≤ epsilonFunction n := by
  by_cases hne : {ε : ℝ | Erdos688Prop n ε}.Nonempty
  · obtain ⟨ε, hε⟩ := hne
    exact le_csSup (bddAbove_erdos688Prop hn) (erdos688Prop_zero_of_exists hε)
  · rw [epsilonFunction, Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]

/-- For `n ≥ 2`, `epsilonFunction n ≤ 1`. -/
theorem epsilonFunction_le_one {n : ℕ} (hn : 2 ≤ n) : epsilonFunction n ≤ 1 :=
  Real.sSup_le (fun _ hε => le_of_lt (erdos688Prop_lt_one hn hε)) zero_le_one

/-- For `n ≥ 1` and `c ≥ 0`, refuting `Erdos688Prop n c` implies `epsilonFunction n ≤ c`. -/
theorem epsilonFunction_le_of_not_prop {n : ℕ} (hn : 1 ≤ n) {c : ℝ} (hc : 0 ≤ c)
    (hnot : ¬ Erdos688Prop n c) : epsilonFunction n ≤ c := by
  refine Real.sSup_le (fun ε hε => ?_) hc
  by_contra hgt
  push Not at hgt
  exact hnot (erdos688Prop_anti hn (le_of_lt hgt) hε)

/-- At most `⌈n / p⌉ = (n - 1) / p + 1` integers in `{1, ..., n}` lie in a given residue class
modulo `p ≥ 1`. -/
theorem card_modEq_Icc_le_ceil {n p : ℕ} (hn : 1 ≤ n) (hp : 1 ≤ p) (r : ℕ) :
    ((Finset.Icc 1 n).filter (fun m => r ≡ m [MOD p])).card ≤ (n - 1) / p + 1 := by
  have _ := hn
  have _ := hp
  have hsub :
      ((Finset.Icc 1 n).filter (fun m => r ≡ m [MOD p])).image (fun m => (m - 1) / p) ⊆
        Finset.range ((n - 1) / p + 1) := by
    intro q hq
    rcases Finset.mem_image.mp hq with ⟨m, hm, rfl⟩
    have hm' := Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1
    rw [Finset.mem_range, Nat.lt_succ_iff]
    exact Nat.div_le_div_right (by omega)
  have hinj :
      Set.InjOn (fun m => (m - 1) / p)
        (((Finset.Icc 1 n).filter (fun m => r ≡ m [MOD p]) : Finset ℕ) : Set ℕ) := by
    intro m₁ hm₁ m₂ hm₂ hdiv
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hm₁ hm₂
    have hmod : m₁ ≡ m₂ [MOD p] := hm₁.2.symm.trans hm₂.2
    have hsub_mod : (m₁ - 1) % p = (m₂ - 1) % p :=
      Nat.ModEq.add_right_cancel' 1 (by rwa [Nat.sub_add_cancel hm₁.1.1, Nat.sub_add_cancel hm₂.1.1])
    have hdiv' : (m₁ - 1) / p = (m₂ - 1) / p := hdiv
    have hsub_eq : m₁ - 1 = m₂ - 1 := by
      rw [← Nat.div_add_mod (m₁ - 1) p, ← Nat.div_add_mod (m₂ - 1) p, hdiv', hsub_mod]
    omega
  calc
    ((Finset.Icc 1 n).filter (fun m => r ≡ m [MOD p])).card
        = (((Finset.Icc 1 n).filter (fun m => r ≡ m [MOD p])).image (fun m => (m - 1) / p)).card :=
          (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.range ((n - 1) / p + 1)).card := Finset.card_le_card hsub
    _ = (n - 1) / p + 1 := Finset.card_range _

/-- Exact ceiling covering inequality: if `Erdos688Prop n ε` holds for `n ≥ 1`, then
`n ≤ ∑_{p prime, n^ε < p ≤ n} ((n - 1) / p + 1)`. -/
theorem erdos688Prop_card_le_sum_ceil {n : ℕ} (hn : 1 ≤ n) {ε : ℝ} (h : Erdos688Prop n ε) :
    n ≤ ∑ p ∈ (Finset.Icc 1 n).filter (fun p : ℕ => p.Prime ∧ (n : ℝ) ^ ε < (p : ℝ)),
      ((n - 1) / p + 1) := by
  obtain ⟨a, ha⟩ := h
  set P := (Finset.Icc 1 n).filter (fun p : ℕ => p.Prime ∧ (n : ℝ) ^ ε < (p : ℝ))
  have hcov : Finset.Icc 1 n ⊆ P.biUnion (fun p => (Finset.Icc 1 n).filter (fun m => a p ≡ m [MOD p])) := by
    intro m hm
    have hm' := Finset.mem_Icc.mp hm
    obtain ⟨p, hp, hlt, hpn, hmod⟩ := ha m hm'.1 hm'.2
    refine Finset.mem_biUnion.mpr ⟨p, ?_, Finset.mem_filter.mpr ⟨hm, hmod⟩⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp.one_le, hpn⟩, hp, hlt⟩
  calc
    n = (Finset.Icc 1 n).card := by simp [Nat.card_Icc]
    _ ≤ (P.biUnion (fun p => (Finset.Icc 1 n).filter (fun m => a p ≡ m [MOD p]))).card :=
        Finset.card_le_card hcov
    _ ≤ ∑ p ∈ P, ((Finset.Icc 1 n).filter (fun m => a p ≡ m [MOD p])).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ p ∈ P, ((n - 1) / p + 1) := by
        refine Finset.sum_le_sum fun p hp => ?_
        have hpp : p.Prime := (Finset.mem_filter.mp hp).2.1
        exact card_modEq_Icc_le_ceil hn hpp.one_le (a p)

/-- Standard covering/counting inequality: if `Erdos688Prop n ε`, then
`n ≤ ∑_{p prime, n^ε < p ≤ n} (n / p + 1)`. -/
theorem erdos688Prop_card_le_sum_div_add_one {n : ℕ} {ε : ℝ} (h : Erdos688Prop n ε) :
    n ≤ ∑ p ∈ (Finset.Icc 1 n).filter (fun p : ℕ => p.Prime ∧ (n : ℝ) ^ ε < (p : ℝ)), (n / p + 1) := by
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  · have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn0
    refine (erdos688Prop_card_le_sum_ceil hn1 h).trans ?_
    refine Finset.sum_le_sum fun p _ => ?_
    exact Nat.add_le_add_right (Nat.div_le_div_right (Nat.sub_le n 1)) 1

/-- Real density form of the covering inequality: for `n ≥ 1` and `Erdos688Prop n ε`,
`1 ≤ ∑_{⌊n^ε⌋₊ < p ≤ n, p prime} (1 / p) + π(n) / n`. -/
theorem erdos688Prop_one_le_sum_inv_add_pi {n : ℕ} (hn : 1 ≤ n) {ε : ℝ} (h : Erdos688Prop n ε) :
    (1 : ℝ) ≤ (∑ p ∈ (Finset.Ioc ⌊(n : ℝ) ^ ε⌋₊ n).filter Nat.Prime, (1 : ℝ) / p) +
      (Nat.primeCounting n : ℝ) / n := by
  have hnat := erdos688Prop_card_le_sum_div_add_one h
  set P := (Finset.Icc 1 n).filter (fun p : ℕ => p.Prime ∧ (n : ℝ) ^ ε < (p : ℝ))
  set Q := (Finset.Ioc ⌊(n : ℝ) ^ ε⌋₊ n).filter Nat.Prime
  have hPQ : P ⊆ Q := by
    intro p hp
    simp only [P, Q, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc] at hp ⊢
    refine ⟨⟨?_, hp.1.2⟩, hp.2.1⟩
    exact (Nat.floor_lt (Real.rpow_nonneg (Nat.cast_nonneg n) ε)).mpr hp.2.2
  have hP_le_pi : P.card ≤ Nat.primeCounting n := by
    rw [← Nat.primesLE_card_eq_primeCounting]
    refine Finset.card_le_card fun p hp => ?_
    simp only [P, Finset.mem_filter, Finset.mem_Icc] at hp
    exact Nat.mem_primesLE.mpr ⟨hp.1.2, hp.2.1⟩
  have hreal : (n : ℝ) ≤ ∑ p ∈ P, ((n : ℝ) / p + 1) := by
    have hcast : (n : ℝ) ≤ (∑ p ∈ P, (n / p + 1) : ℕ) := by exact_mod_cast hnat
    refine hcast.trans ?_
    rw [Nat.cast_sum]
    refine Finset.sum_le_sum fun p _ => ?_
    push_cast
    gcongr
    exact Nat.cast_div_le
  have hsum_split : ∑ p ∈ P, ((n : ℝ) / p + 1) =
      (n : ℝ) * (∑ p ∈ P, (1 : ℝ) / p) + (P.card : ℝ) := by
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun p _ => ?_
    ring
  rw [hsum_split] at hreal
  have hsub_sum : ∑ p ∈ P, (1 : ℝ) / p ≤ ∑ p ∈ Q, (1 : ℝ) / p :=
    Finset.sum_le_sum_of_subset_of_nonneg hPQ (fun _ _ _ => by positivity)
  have hcard_real : (P.card : ℝ) ≤ (Nat.primeCounting n : ℝ) := by exact_mod_cast hP_le_pi
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hmul : (n : ℝ) ≤ (n : ℝ) * (∑ p ∈ Q, (1 : ℝ) / p) + (Nat.primeCounting n : ℝ) := by
    nlinarith [hreal, hsub_sum, hcard_real, hn_pos]
  calc
    (1 : ℝ) = (n : ℝ) / n := (div_self hn_pos.ne').symm
    _ ≤ ((n : ℝ) * (∑ p ∈ Q, (1 : ℝ) / p) + (Nat.primeCounting n : ℝ)) / n :=
        div_le_div_of_nonneg_right hmul (le_of_lt hn_pos)
    _ = (∑ p ∈ Q, (1 : ℝ) / p) + (Nat.primeCounting n : ℝ) / n := by
        rw [add_div, mul_div_cancel_left₀ _ hn_pos.ne']

/-! ## 2. Self-Contained Elementary Mertens' First & Second Theorems -/

/-- Prime harmonic-log sum `M(N) = ∑_{p ≤ N, p prime} (log p) / p`. -/
noncomputable def mertensFirst (N : ℕ) : ℝ :=
  ∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, Real.log p / p

/-- Number of multiples of `d ≥ 1` in `{1, ..., N}` equals `N / d`. -/
private lemma card_multiples_Icc (N d : ℕ) (hd : 1 ≤ d) :
    ((Finset.Icc 1 N).filter (fun k => d ∣ k)).card = N / d := by
  have heq : (Finset.Icc 1 N).filter (fun k => d ∣ k) =
      (Finset.Icc 1 (N / d)).image (fun j => d * j) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
    constructor
    · rintro ⟨⟨hk1, hkN⟩, ⟨j, rfl⟩⟩
      refine ⟨j, ⟨?_, ?_⟩, rfl⟩
      · by_contra hj0
        have : j = 0 := by omega
        subst this; omega
      · exact (Nat.le_div_iff_mul_le hd).mpr (by simpa [mul_comm] using hkN)
    · rintro ⟨j, ⟨hj1, hjdiv⟩, rfl⟩
      refine ⟨⟨?_, ?_⟩, ⟨j, rfl⟩⟩
      · exact Nat.mul_pos hd hj1
      · exact mul_comm j d ▸ (Nat.le_div_iff_mul_le hd).mp hjdiv
  rw [heq, Finset.card_image_of_injective _ (fun a b h => Nat.eq_of_mul_eq_mul_left hd h)]
  simp [Nat.card_Icc]

/-- Legendre–Chebyshev identity: `∑_{k=1}^N log k = ∑_{d=1}^N ⌊N / d⌋ * Λ(d)`. -/
private lemma sum_Icc_log_eq_sum_floor_mul_vonMangoldt (N : ℕ) :
    ∑ k ∈ Finset.Icc 1 N, Real.log k =
      ∑ d ∈ Finset.Icc 1 N, ((N / d : ℕ) : ℝ) * Λ d := by
  have h1 : ∑ k ∈ Finset.Icc 1 N, Real.log k =
      ∑ k ∈ Finset.Icc 1 N, ∑ d ∈ k.divisors, Λ d := by
    refine Finset.sum_congr rfl fun k _ => (vonMangoldt_sum).symm
  rw [h1]
  have h2 : ∑ k ∈ Finset.Icc 1 N, ∑ d ∈ k.divisors, Λ d =
      ∑ k ∈ Finset.Icc 1 N, ∑ d ∈ Finset.Icc 1 N, if d ∣ k then Λ d else 0 := by
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' := Finset.mem_Icc.mp hk
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext d
    simp only [Nat.mem_divisors, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨hdk, hk0⟩
      have hd1 : 1 ≤ d := Nat.pos_of_dvd_of_pos hdk hk'.1
      have hdN : d ≤ N := (Nat.le_of_dvd hk'.1 hdk).trans hk'.2
      exact ⟨⟨hd1, hdN⟩, hdk⟩
    · rintro ⟨⟨_, _⟩, hdk⟩
      exact ⟨hdk, by omega⟩
  rw [h2, Finset.sum_comm]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hd' := Finset.mem_Icc.mp hd
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, card_multiples_Icc N d hd'.1]

/-- Elementary factorial lower bound: `N * log N - N ≤ ∑_{k=1}^N log k` for `N ≥ 1`. -/
private lemma mul_log_sub_le_sum_log {N : ℕ} (hN : 1 ≤ N) :
    (N : ℝ) * Real.log N - N ≤ ∑ k ∈ Finset.Icc 1 N, Real.log k := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hfac_eq : ∑ k ∈ Finset.Icc 1 N, Real.log k = Real.log (Nat.factorial N) := by
    have hprod : (Nat.factorial N : ℝ) = ∏ k ∈ Finset.Icc 1 N, (k : ℝ) := by
      have hnat : Nat.factorial N = ∏ k ∈ Finset.Icc 1 N, k := by
        have hIco : Finset.Icc 1 N = Finset.Ico 1 (N + 1) := rfl
        rw [hIco, Finset.prod_Ico_id_eq_factorial]
      rw [hnat, Nat.cast_prod]
    rw [hprod, Real.log_prod]
    intro k hk
    have hk' := Finset.mem_Icc.mp hk
    exact_mod_cast (by omega : k ≠ 0)
  rw [hfac_eq]
  have hexp : (N : ℝ) ^ N / (Nat.factorial N : ℝ) ≤ Real.exp N :=
    Real.pow_div_factorial_le_exp (N : ℝ) (Nat.cast_nonneg N) N
  have hlog := Real.log_le_log (by positivity) hexp
  rw [Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_exp] at hlog
  linarith

/-- Trivial upper bound: `∑_{k=1}^N log k ≤ N * log N` for all `N`. -/
private lemma sum_log_le_mul_log {N : ℕ} :
    ∑ k ∈ Finset.Icc 1 N, Real.log k ≤ (N : ℝ) * Real.log N := by
  calc
    ∑ k ∈ Finset.Icc 1 N, Real.log k ≤ ∑ _k ∈ Finset.Icc 1 N, Real.log N := by
      refine Finset.sum_le_sum fun k hk => ?_
      have hk' := Finset.mem_Icc.mp hk
      exact Real.log_le_log (by exact_mod_cast hk'.1) (by exact_mod_cast hk'.2)
    _ = (N : ℝ) * Real.log N := by simp [Nat.card_Icc]

/-- Mertens' first estimate for the von Mangoldt function:
`|(∑_{d=1}^N Λ(d)/d) - log N| ≤ log 4 + 5` for all `N ≥ 1`. -/
private lemma abs_sum_vonMangoldt_div_sub_log_le {N : ℕ} (hN : 1 ≤ N) :
    |(∑ d ∈ Finset.Icc 1 N, Λ d / d) - Real.log N| ≤ Real.log 4 + 5 := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hpsi : ∑ d ∈ Finset.Icc 1 N, Λ d ≤ (Real.log 4 + 4) * N := by
    have hpsi_eq : ∑ d ∈ Finset.Icc 1 N, Λ d = Chebyshev.psi N := by
      rw [Chebyshev.psi, Nat.floor_natCast]
      congr 1
    rw [hpsi_eq]
    exact Chebyshev.psi_le_const_mul_self (Nat.cast_nonneg N)
  have hdiff_nonneg : 0 ≤ (N : ℝ) * (∑ d ∈ Finset.Icc 1 N, Λ d / d) -
      ∑ k ∈ Finset.Icc 1 N, Real.log k := by
    rw [sum_Icc_log_eq_sum_floor_mul_vonMangoldt, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_nonneg fun d hd => ?_
    have hd' := Finset.mem_Icc.mp hd
    have hle : ((N / d : ℕ) : ℝ) ≤ (N : ℝ) / d := Nat.cast_div_le
    have hΛ : 0 ≤ Λ d := vonMangoldt_nonneg
    have hrew : (N : ℝ) * (Λ d / d) - ((N / d : ℕ) : ℝ) * Λ d =
        ((N : ℝ) / d - ((N / d : ℕ) : ℝ)) * Λ d := by ring
    rw [hrew]
    exact mul_nonneg (sub_nonneg.mpr hle) hΛ
  have hdiff_le : (N : ℝ) * (∑ d ∈ Finset.Icc 1 N, Λ d / d) -
      ∑ k ∈ Finset.Icc 1 N, Real.log k ≤ (Real.log 4 + 4) * N := by
    rw [sum_Icc_log_eq_sum_floor_mul_vonMangoldt, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine le_trans ?_ hpsi
    refine Finset.sum_le_sum fun d hd => ?_
    have hd' := Finset.mem_Icc.mp hd
    have hdpos : (0 : ℝ) < d := by exact_mod_cast hd'.1
    have hlt : (N : ℝ) / d < ((N / d : ℕ) : ℝ) + 1 := by
      rw [div_lt_iff₀ hdpos]
      have := Nat.lt_mul_div_succ N hd'.1
      have hcast : (N : ℝ) < (d : ℝ) * (((N / d : ℕ) : ℝ) + 1) := by exact_mod_cast this
      linarith
    have hΛ : 0 ≤ Λ d := vonMangoldt_nonneg
    have hrew : (N : ℝ) * (Λ d / d) - ((N / d : ℕ) : ℝ) * Λ d =
        ((N : ℝ) / d - ((N / d : ℕ) : ℝ)) * Λ d := by ring
    rw [hrew]
    nlinarith
  have hlog_lo := mul_log_sub_le_sum_log hN
  have hlog_hi : ∑ k ∈ Finset.Icc 1 N, Real.log k ≤ (N : ℝ) * Real.log N := sum_log_le_mul_log
  have hupper : (N : ℝ) * ((∑ d ∈ Finset.Icc 1 N, Λ d / d) - Real.log N) ≤
      (Real.log 4 + 5) * N := by linarith
  have hlower : -((Real.log 4 + 5) * N) ≤
      (N : ℝ) * ((∑ d ∈ Finset.Icc 1 N, Λ d / d) - Real.log N) := by
    have hlog4_nn : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
    nlinarith
  rw [abs_le]
  constructor
  · nlinarith
  · nlinarith

/-- Elementary telescoping inequality `√d / (d * (d + 1)) ≤ 4 * (1 / √d - 1 / √(d + 1))`
for `d ≥ 1`. -/
private lemma sqrt_div_mul_succ_le_telescope {d : ℕ} (hd : 1 ≤ d) :
    Real.sqrt d / ((d : ℝ) * ((d : ℝ) + 1)) ≤
      4 * (1 / Real.sqrt d - 1 / Real.sqrt ((d : ℝ) + 1)) := by
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd
  have hd1_pos : (0 : ℝ) < (d : ℝ) + 1 := by linarith
  have hs_pos : 0 < Real.sqrt d := Real.sqrt_pos.mpr hd_pos
  have hs1_pos : 0 < Real.sqrt ((d : ℝ) + 1) := Real.sqrt_pos.mpr hd1_pos
  have hs_le : Real.sqrt d ≤ Real.sqrt ((d : ℝ) + 1) := Real.sqrt_le_sqrt (by linarith)
  have hsq : Real.sqrt ((d : ℝ) + 1) ^ 2 - Real.sqrt d ^ 2 = 1 := by
    rw [Real.sq_sqrt (le_of_lt hd1_pos), Real.sq_sqrt (le_of_lt hd_pos)]; ring
  have hdiff : Real.sqrt ((d : ℝ) + 1) - Real.sqrt d =
      1 / (Real.sqrt ((d : ℝ) + 1) + Real.sqrt d) := by
    have hsum_pos : 0 < Real.sqrt ((d : ℝ) + 1) + Real.sqrt d := by linarith
    rw [eq_div_iff hsum_pos.ne']
    nlinarith [hsq]
  have hsum_le : Real.sqrt ((d : ℝ) + 1) + Real.sqrt d ≤ 2 * Real.sqrt ((d : ℝ) + 1) := by linarith
  have h1 : 1 / (2 * Real.sqrt ((d : ℝ) + 1)) ≤ Real.sqrt ((d : ℝ) + 1) - Real.sqrt d := by
    rw [hdiff]
    exact one_div_le_one_div_of_le (by linarith) hsum_le
  have htele : 1 / Real.sqrt d - 1 / Real.sqrt ((d : ℝ) + 1) =
      (Real.sqrt ((d : ℝ) + 1) - Real.sqrt d) / (Real.sqrt d * Real.sqrt ((d : ℝ) + 1)) := by
    field_simp
  rw [htele]
  have h2 : 1 / (2 * Real.sqrt d * ((d : ℝ) + 1)) ≤
      (Real.sqrt ((d : ℝ) + 1) - Real.sqrt d) / (Real.sqrt d * Real.sqrt ((d : ℝ) + 1)) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hmul := mul_le_mul_of_nonneg_right h1 (le_of_lt (mul_pos hs_pos hs1_pos))
    have hsq1 : Real.sqrt ((d : ℝ) + 1) * Real.sqrt ((d : ℝ) + 1) = (d : ℝ) + 1 :=
      Real.mul_self_sqrt (le_of_lt hd1_pos)
    have hrew1 : 1 / (2 * Real.sqrt ((d : ℝ) + 1)) * (Real.sqrt d * Real.sqrt ((d : ℝ) + 1)) =
        Real.sqrt d / 2 := by field_simp
    rw [hrew1] at hmul
    nlinarith [hmul, hsq1, hs_pos, hs1_pos]
  have h3 : Real.sqrt d / ((d : ℝ) * ((d : ℝ) + 1)) = 1 / (Real.sqrt d * ((d : ℝ) + 1)) := by
    have hsqd : Real.sqrt d * Real.sqrt d = d := Real.mul_self_sqrt (le_of_lt hd_pos)
    field_simp [hs_pos.ne', hd_pos.ne', hd1_pos.ne']
    nlinarith [hsqd]
  rw [h3]
  have h4 : 1 / (Real.sqrt d * ((d : ℝ) + 1)) ≤ 4 * (1 / (2 * Real.sqrt d * ((d : ℝ) + 1))) := by
    have hpos : 0 < 1 / (Real.sqrt d * ((d : ℝ) + 1)) := by positivity
    have heq : 4 * (1 / (2 * Real.sqrt d * ((d : ℝ) + 1))) =
        2 * (1 / (Real.sqrt d * ((d : ℝ) + 1))) := by field_simp; ring
    rw [heq]; linarith
  linarith

/-- Prime powers `p^k` (`k ≥ 2`) contribute a uniformly bounded amount to `∑ Λ(d)/d`. -/
private lemma sum_not_prime_vonMangoldt_div_le :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ N : ℕ,
      ∑ d ∈ (Finset.Icc 1 N).filter (fun d => ¬ d.Prime), Λ d / d ≤ C₀ := by
  obtain ⟨C, hC⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
  have hC_nn : 0 ≤ C := by
    have h0 := hC 1
    have hdiff : Chebyshev.psi 1 - Chebyshev.theta 1 = 0 := by simp
    rw [hdiff, Real.sqrt_one, mul_one] at h0
    exact h0
  refine ⟨5 * C, by linarith, fun N => ?_⟩
  let g : ℕ → ℝ := fun d => if ¬ d.Prime then Λ d else 0
  let G : ℕ → ℝ := fun k => ∑ d ∈ Finset.Icc 1 k, g d
  have hG_eq (k : ℕ) : G k = Chebyshev.psi k - Chebyshev.theta k := by
    dsimp [G, g]
    rw [← Finset.sum_filter, Chebyshev.psi_sub_theta_eq_sum_not_prime, Nat.floor_natCast]
    congr 1
  have hG_bound (k : ℕ) : G k ≤ C * Real.sqrt k := by
    rw [hG_eq]; exact hC k
  have hG_nn (k : ℕ) : 0 ≤ G k := by
    refine Finset.sum_nonneg fun d _ => ?_
    by_cases hp : d.Prime <;> simp [g, hp, vonMangoldt_nonneg]
  have hstep (d : ℕ) (hd : 1 ≤ d) : g d = G d - G (d - 1) := by
    dsimp [G]
    have hIcc : Finset.Icc 1 d = insert d (Finset.Icc 1 (d - 1)) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
    ring
  have hsbp_gen : ∀ n : ℕ, 1 ≤ n →
      ∑ d ∈ Finset.Icc 1 n, g d / d =
        G n / n + ∑ d ∈ Finset.Icc 1 (n - 1), G d * (1 / (d : ℝ) - 1 / ((d : ℝ) + 1)) := by
    intro n hn1
    induction n, hn1 using Nat.le_induction with
    | base => simp [G]
    | succ m hm ih =>
      have hIcc_m : Finset.Icc 1 m = insert m (Finset.Icc 1 (m - 1)) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1), ih, Nat.add_sub_cancel,
        hIcc_m, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
      have hg : g (m + 1) = G (m + 1) - G m := by simpa using hstep (m + 1) (by omega)
      rw [hg]
      push_cast
      ring
  have hrew : ∑ d ∈ (Finset.Icc 1 N).filter (fun d => ¬ d.Prime), Λ d / d =
      ∑ d ∈ Finset.Icc 1 N, g d / d := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun d _ => ?_
    dsimp [g]; split_ifs <;> simp
  rw [hrew]
  rcases eq_or_ne N 0 with rfl | hN0
  · simp; linarith
  have hN1 : 1 ≤ N := Nat.one_le_iff_ne_zero.mpr hN0
  rw [hsbp_gen N hN1]
  have hterm1 : G N / N ≤ C := by
    have hNpos : (0 : ℝ) < N := by exact_mod_cast hN1
    have hsq : Real.sqrt N ≤ N := by
      have : (1 : ℝ) ≤ N := by exact_mod_cast hN1
      nlinarith [Real.sq_sqrt (le_of_lt hNpos), Real.sqrt_nonneg N]
    rw [div_le_iff₀ hNpos]
    calc G N ≤ C * Real.sqrt N := hG_bound N
      _ ≤ C * N := mul_le_mul_of_nonneg_left hsq hC_nn
  have hterm2 : ∑ d ∈ Finset.Icc 1 (N - 1), G d * (1 / (d : ℝ) - 1 / ((d : ℝ) + 1)) ≤ 4 * C := by
    have hle1 : ∑ d ∈ Finset.Icc 1 (N - 1), G d * (1 / (d : ℝ) - 1 / ((d : ℝ) + 1)) ≤
        ∑ d ∈ Finset.Icc 1 (N - 1), (4 * C) * (1 / Real.sqrt d - 1 / Real.sqrt ((d : ℝ) + 1)) := by
      refine Finset.sum_le_sum fun d hd => ?_
      have hd' := Finset.mem_Icc.mp hd
      have hdpos : (0 : ℝ) < d := by exact_mod_cast hd'.1
      have hsub_eq : 1 / (d : ℝ) - 1 / ((d : ℝ) + 1) = 1 / ((d : ℝ) * ((d : ℝ) + 1)) := by
        field_simp; ring
      have hsub_nn : 0 ≤ 1 / (d : ℝ) - 1 / ((d : ℝ) + 1) := by rw [hsub_eq]; positivity
      calc G d * (1 / (d : ℝ) - 1 / ((d : ℝ) + 1))
          ≤ (C * Real.sqrt d) * (1 / ((d : ℝ) * ((d : ℝ) + 1))) := by
            rw [← hsub_eq]
            exact mul_le_mul_of_nonneg_right (hG_bound d) hsub_nn
        _ = C * (Real.sqrt d / ((d : ℝ) * ((d : ℝ) + 1))) := by ring
        _ ≤ C * (4 * (1 / Real.sqrt d - 1 / Real.sqrt ((d : ℝ) + 1))) :=
            mul_le_mul_of_nonneg_left (sqrt_div_mul_succ_le_telescope hd'.1) hC_nn
        _ = (4 * C) * (1 / Real.sqrt d - 1 / Real.sqrt ((d : ℝ) + 1)) := by ring
    refine hle1.trans ?_
    rw [← Finset.mul_sum]
    have htele_sum : ∑ d ∈ Finset.Icc 1 (N - 1),
        (1 / Real.sqrt d - 1 / Real.sqrt ((d : ℝ) + 1)) = 1 - 1 / Real.sqrt N := by
      have hgen (k : ℕ) : ∑ d ∈ Finset.Icc 1 k,
          (1 / Real.sqrt d - 1 / Real.sqrt ((d : ℝ) + 1)) = 1 - 1 / Real.sqrt ((k : ℝ) + 1) := by
        induction k with
        | zero => simp
        | succ k ih =>
          rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ k + 1), ih]
          push_cast; ring
      rw [hgen (N - 1)]
      have hcast : ((N - 1 : ℕ) : ℝ) + 1 = N := by exact_mod_cast Nat.sub_add_cancel hN1
      rw [hcast]
    rw [htele_sum]
    have hinv_nn : 0 ≤ 1 / Real.sqrt N := by positivity
    nlinarith
  linarith

/-- **Mertens' First Theorem (elementary, self-contained):**
there exists `K ≥ 0` such that `|∑_{p ≤ N, p prime} (log p) / p - log N| ≤ K` for all `N ≥ 1`. -/
theorem mertens_first :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ N : ℕ, 1 ≤ N → |mertensFirst N - Real.log N| ≤ K := by
  obtain ⟨C₀, hC₀_nn, hC₀⟩ := sum_not_prime_vonMangoldt_div_le
  refine ⟨Real.log 4 + 5 + C₀, by positivity, fun N hN => ?_⟩
  have hsplit : ∑ d ∈ Finset.Icc 1 N, Λ d / d =
      mertensFirst N + ∑ d ∈ (Finset.Icc 1 N).filter (fun d => ¬ d.Prime), Λ d / d := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 N) Nat.Prime]
    congr 1
    dsimp [mertensFirst]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [vonMangoldt_apply_prime (Finset.mem_filter.mp hp).2]
  have hdiff_nn : 0 ≤ ∑ d ∈ (Finset.Icc 1 N).filter (fun d => ¬ d.Prime), Λ d / d :=
    Finset.sum_nonneg fun d _ => div_nonneg vonMangoldt_nonneg (Nat.cast_nonneg d)
  have hdiff_le := hC₀ N
  have hvm := abs_sum_vonMangoldt_div_sub_log_le hN
  rw [abs_le] at hvm ⊢
  constructor <;> linarith

/-- **Mertens' Second Theorem (interval upper bound, purely discrete summation by parts):**
if `|mertensFirst N - log N| ≤ K` for all `N ≥ 1`, then for all `2 ≤ a ≤ b`,
`∑_{a < p ≤ b, p prime} (1 / p) ≤ log (log b) - log (log a) + (3 * K + 1) / log a`. -/
theorem mertens_second_interval_upper {K : ℝ} (hK : 0 ≤ K)
    (hM : ∀ N : ℕ, 1 ≤ N → |mertensFirst N - Real.log N| ≤ K)
    {a b : ℕ} (ha : 2 ≤ a) (hab : a ≤ b) :
    ∑ p ∈ (Finset.Ioc a b).filter Nat.Prime, (1 : ℝ) / p ≤
      Real.log (Real.log b) - Real.log (Real.log a) + (3 * K + 1) / Real.log a := by
  have ha_pos : (0 : ℝ) < a := by exact_mod_cast (by omega : 0 < a)
  have hloga_pos : 0 < Real.log a := Real.log_pos (by exact_mod_cast (by omega : 1 < a))
  rcases eq_or_lt_of_le hab with rfl | hab_lt
  · simp only [Finset.Ioc_eq_empty_of_le le_rfl, Finset.filter_empty, Finset.sum_empty, sub_self,
      zero_add]
    positivity
  let w : ℕ → ℝ := fun k => if k.Prime then Real.log k / k else 0
  have hw_step (k : ℕ) (hk : 1 ≤ k) : w k = mertensFirst k - mertensFirst (k - 1) := by
    dsimp [mertensFirst, w]
    have hIcc : Finset.Icc 1 k = insert k (Finset.Icc 1 (k - 1)) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [Finset.sum_filter, Finset.sum_filter, hIcc,
      Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
    ring
  have hsum_eq : ∑ p ∈ (Finset.Ioc a b).filter Nat.Prime, (1 : ℝ) / p =
      ∑ k ∈ Finset.Ioc a b, w k / Real.log k := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' := Finset.mem_Ioc.mp hk
    dsimp [w]
    split_ifs with hp
    · have hlk : Real.log k ≠ 0 := (Real.log_pos (by exact_mod_cast hp.one_lt)).ne'
      field_simp [hlk]
    · simp
  rw [hsum_eq]
  -- Discrete summation by parts on `Ioc a b` (`a < b`)
  have hsbp_gen : ∀ m : ℕ, a < m →
      ∑ k ∈ Finset.Ioc a m, w k / Real.log k =
        mertensFirst m / Real.log m - mertensFirst a / Real.log ((a : ℝ) + 1) +
          ∑ k ∈ Finset.Ioc a (m - 1),
            mertensFirst k * (1 / Real.log k - 1 / Real.log ((k : ℝ) + 1)) := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base =>
      have h1 : Finset.Ioc a (a + 1) = {a + 1} := by
        ext x; simp only [Finset.mem_Ioc, Finset.mem_singleton]; omega
      have h2 : Finset.Ioc a (a + 1 - 1) = ∅ := by
        ext x; simp only [Finset.mem_Ioc, Finset.notMem_empty, iff_false]; omega
      rw [h1, h2, Finset.sum_singleton, Finset.sum_empty, add_zero]
      have hw := hw_step (a + 1) (by omega)
      simp only [Nat.add_sub_cancel] at hw
      rw [hw]
      push_cast
      ring
    | succ m hm ih =>
      have hIoc1 : Finset.Ioc a (m + 1) = insert (m + 1) (Finset.Ioc a m) := by
        ext x; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
      have hIoc2 : Finset.Ioc a (m + 1 - 1) = insert m (Finset.Ioc a (m - 1)) := by
        ext x; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
      rw [hIoc1, Finset.sum_insert (by simp only [Finset.mem_Ioc]; omega), ih,
        hIoc2, Finset.sum_insert (by simp only [Finset.mem_Ioc]; omega)]
      have hw := hw_step (m + 1) (by omega)
      simp only [Nat.add_sub_cancel] at hw
      rw [hw]
      push_cast
      ring
  rw [hsbp_gen b hab_lt]
  have hMa := (abs_le.mp (hM a (by omega))).1
  have hMb := (abs_le.mp (hM b (by omega))).2
  have hlogb_pos : 0 < Real.log b := Real.log_pos (by exact_mod_cast (by omega : 1 < b))
  have hloga1_pos : 0 < Real.log ((a : ℝ) + 1) := Real.log_pos (by linarith)
  have hloga_le_a1 : Real.log a ≤ Real.log ((a : ℝ) + 1) :=
    Real.log_le_log ha_pos (by linarith)
  have hloga1_le_b : Real.log ((a : ℝ) + 1) ≤ Real.log b :=
    Real.log_le_log (by linarith) (by exact_mod_cast hab_lt)
  -- Bound the boundary term
  have hbdry : mertensFirst b / Real.log b - mertensFirst a / Real.log ((a : ℝ) + 1) ≤
      (2 * K + 1) / Real.log a := by
    have hb1 : mertensFirst b / Real.log b ≤ (Real.log b + K) / Real.log b :=
      div_le_div_of_nonneg_right (by linarith) (le_of_lt hlogb_pos)
    have hb2 : (Real.log a - K) / Real.log ((a : ℝ) + 1) ≤ mertensFirst a / Real.log ((a : ℝ) + 1) :=
      div_le_div_of_nonneg_right (by linarith) (le_of_lt hloga1_pos)
    have hlog_step : Real.log ((a : ℝ) + 1) - Real.log a ≤ 1 := by
      have hdiv_eq : Real.log ((a : ℝ) + 1) - Real.log a = Real.log (((a : ℝ) + 1) / a) :=
        (Real.log_div (by linarith) ha_pos.ne').symm
      rw [hdiv_eq]
      have hle_sub : Real.log (((a : ℝ) + 1) / a) ≤ ((a : ℝ) + 1) / a - 1 :=
        Real.log_le_sub_one_of_pos (by positivity)
      have h1a : ((a : ℝ) + 1) / a - 1 = 1 / a := by field_simp; ring
      have hinv : 1 / (a : ℝ) ≤ 1 := by rw [div_le_one ha_pos]; exact_mod_cast (by omega : 1 ≤ a)
      linarith
    have hdiff_frac : 1 - Real.log a / Real.log ((a : ℝ) + 1) ≤ 1 / Real.log a := by
      have heq : 1 - Real.log a / Real.log ((a : ℝ) + 1) =
          (Real.log ((a : ℝ) + 1) - Real.log a) / Real.log ((a : ℝ) + 1) := by
        field_simp
      rw [heq]
      calc (Real.log ((a : ℝ) + 1) - Real.log a) / Real.log ((a : ℝ) + 1)
          ≤ 1 / Real.log ((a : ℝ) + 1) := div_le_div_of_nonneg_right hlog_step (le_of_lt hloga1_pos)
        _ ≤ 1 / Real.log a := one_div_le_one_div_of_le hloga_pos hloga_le_a1
    have hKb : K / Real.log b ≤ K / Real.log a :=
      div_le_div_of_nonneg_left hK hloga_pos (hloga_le_a1.trans hloga1_le_b)
    have hKa1 : K / Real.log ((a : ℝ) + 1) ≤ K / Real.log a :=
      div_le_div_of_nonneg_left hK hloga_pos hloga_le_a1
    have hrew1 : (Real.log b + K) / Real.log b = 1 + K / Real.log b := by
      rw [add_div, div_self hlogb_pos.ne']
    have hrew2 : (Real.log a - K) / Real.log ((a : ℝ) + 1) =
        Real.log a / Real.log ((a : ℝ) + 1) - K / Real.log ((a : ℝ) + 1) := by
      rw [sub_div]
    have hrew3 : (2 * K + 1) / Real.log a = K / Real.log a + K / Real.log a + 1 / Real.log a := by
      ring
    linarith
  -- Bound the main sum by telescoping `log (log (k + 1)) - log (log k)` and `K / log a`
  have hmain_sum : ∑ k ∈ Finset.Ioc a (b - 1),
      mertensFirst k * (1 / Real.log k - 1 / Real.log ((k : ℝ) + 1)) ≤
      (Real.log (Real.log b) - Real.log (Real.log ((a : ℝ) + 1))) + K / Real.log a := by
    have hle1 : ∑ k ∈ Finset.Ioc a (b - 1),
        mertensFirst k * (1 / Real.log k - 1 / Real.log ((k : ℝ) + 1)) ≤
        ∑ k ∈ Finset.Ioc a (b - 1),
          ((Real.log (Real.log ((k : ℝ) + 1)) - Real.log (Real.log k)) +
            K * (1 / Real.log k - 1 / Real.log ((k : ℝ) + 1))) := by
      refine Finset.sum_le_sum fun k hk => ?_
      have hk' := Finset.mem_Ioc.mp hk
      have hk_pos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
      have hlk_pos : 0 < Real.log k := Real.log_pos (by exact_mod_cast (by omega : 1 < k))
      have hlk1_pos : 0 < Real.log ((k : ℝ) + 1) := Real.log_pos (by linarith)
      have hlk_le : Real.log k ≤ Real.log ((k : ℝ) + 1) := Real.log_le_log hk_pos (by linarith)
      have hdiff_nn : 0 ≤ 1 / Real.log k - 1 / Real.log ((k : ℝ) + 1) :=
        sub_nonneg.mpr (one_div_le_one_div_of_le hlk_pos hlk_le)
      have hMk := (abs_le.mp (hM k (by omega))).2
      have hstep1 : mertensFirst k * (1 / Real.log k - 1 / Real.log ((k : ℝ) + 1)) ≤
          Real.log k * (1 / Real.log k - 1 / Real.log ((k : ℝ) + 1)) +
            K * (1 / Real.log k - 1 / Real.log ((k : ℝ) + 1)) := by
        have := mul_le_mul_of_nonneg_right (show mertensFirst k ≤ Real.log k + K by linarith) hdiff_nn
        linarith
      have hlog_bound : Real.log k * (1 / Real.log k - 1 / Real.log ((k : ℝ) + 1)) ≤
          Real.log (Real.log ((k : ℝ) + 1)) - Real.log (Real.log k) := by
        have hrew : Real.log k * (1 / Real.log k - 1 / Real.log ((k : ℝ) + 1)) =
            1 - (Real.log ((k : ℝ) + 1) / Real.log k)⁻¹ := by
          field_simp [hlk_pos.ne', hlk1_pos.ne']
        rw [hrew, ← Real.log_div hlk1_pos.ne' hlk_pos.ne']
        exact Real.one_sub_inv_le_log_of_pos (div_pos hlk1_pos hlk_pos)
      linarith
    refine hle1.trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    have htele (f : ℕ → ℝ) :
        ∀ m : ℕ, a < m →
          ∑ k ∈ Finset.Ioc a (m - 1), (f (k + 1) - f k) = f m - f (a + 1) := by
      intro m hm
      induction m, hm using Nat.le_induction with
      | base =>
        have hmt : Finset.Ioc a (a + 1 - 1) = ∅ := by
          ext x; simp only [Finset.mem_Ioc, Finset.notMem_empty, iff_false]; omega
        rw [hmt, Finset.sum_empty, sub_self]
      | succ m hm ih =>
        have hIoc : Finset.Ioc a (m + 1 - 1) = insert m (Finset.Ioc a (m - 1)) := by
          ext x; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
        rw [hIoc, Finset.sum_insert (by simp only [Finset.mem_Ioc]; omega), ih]
        ring
    have htele1 : ∑ k ∈ Finset.Ioc a (b - 1),
        (Real.log (Real.log ((k : ℝ) + 1)) - Real.log (Real.log k)) =
        Real.log (Real.log b) - Real.log (Real.log ((a : ℝ) + 1)) := by
      have := htele (fun k => Real.log (Real.log k)) b hab_lt
      simpa only [Nat.cast_add, Nat.cast_one] using this
    have htele2 : ∑ k ∈ Finset.Ioc a (b - 1),
        (1 / Real.log k - 1 / Real.log ((k : ℝ) + 1)) =
        1 / Real.log ((a : ℝ) + 1) - 1 / Real.log b := by
      have := htele (fun k => -(1 / Real.log k)) b hab_lt
      have heq : ∑ k ∈ Finset.Ioc a (b - 1), (1 / Real.log k - 1 / Real.log ((k : ℝ) + 1)) =
          ∑ k ∈ Finset.Ioc a (b - 1), (-(1 / Real.log ((k + 1 : ℕ) : ℝ)) - -(1 / Real.log k)) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        push_cast; ring
      rw [heq, this]
      push_cast; ring
    rw [htele1, htele2]
    have hK_le : K * (1 / Real.log ((a : ℝ) + 1) - 1 / Real.log b) ≤ K / Real.log a := by
      have h1 : 1 / Real.log ((a : ℝ) + 1) - 1 / Real.log b ≤ 1 / Real.log a := by
        have ha1 := one_div_le_one_div_of_le hloga_pos hloga_le_a1
        have hbpos : 0 ≤ 1 / Real.log b := by positivity
        linarith
      calc K * (1 / Real.log ((a : ℝ) + 1) - 1 / Real.log b)
          ≤ K * (1 / Real.log a) := mul_le_mul_of_nonneg_left h1 hK
        _ = K / Real.log a := by ring
    linarith
  have hloglog_mono : Real.log (Real.log a) ≤ Real.log (Real.log ((a : ℝ) + 1)) :=
    Real.log_le_log hloga_pos hloga_le_a1
  have hadd : (2 * K + 1) / Real.log a + K / Real.log a = (3 * K + 1) / Real.log a := by ring
  linarith

/-! ## 3. Main Asymptotic Upper Bound (`limsup ε_n ≤ e⁻¹`) -/

/-- For every `c > e⁻¹`, `Erdos688Prop n c` fails for all sufficiently large `n`. -/
theorem not_erdos688Prop_eventually {c : ℝ} (hc : Real.exp (-1) < c) :
    ∀ᶠ n : ℕ in atTop, ¬ Erdos688Prop n c := by
  by_cases hc1 : 1 ≤ c
  · filter_upwards [eventually_ge_atTop 2] with n hn hprop
    exact not_lt_of_ge hc1 (erdos688Prop_lt_one hn hprop)
  push Not at hc1
  have hc_pos : 0 < c := lt_trans (Real.exp_pos (-1)) hc
  have hlog_lt : Real.log (1 / c) < 1 := by
    have h1 := Real.log_lt_log (Real.exp_pos (-1)) hc
    rw [Real.log_exp] at h1
    rw [one_div, Real.log_inv]
    linarith
  set δ : ℝ := (1 - Real.log (1 / c)) / 3
  have hδ_pos : 0 < δ := by dsimp [δ]; linarith
  obtain ⟨K, hK_nn, hM⟩ := mertens_first
  -- Eventual bounds on `log n`, `⌊n^c⌋₊`, `(3K + 1) / log ⌊n^c⌋₊`, `log(log n / log ⌊n^c⌋₊)`, and `π(n)/n`
  have htend_nc : Tendsto (fun n : ℕ => (n : ℝ) ^ c) atTop atTop :=
    (tendsto_rpow_atTop hc_pos).comp tendsto_natCast_atTop_atTop
  have htend_log : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hev_nc4 : ∀ᶠ n : ℕ in atTop, (4 : ℝ) ≤ (n : ℝ) ^ c :=
    htend_nc.eventually (eventually_ge_atTop 4)
  have hev_log_big : ∀ᶠ n : ℕ in atTop,
      (2 * Real.log 2) / c ≤ Real.log (n : ℝ) ∧
      (3 * K + 1) / δ ≤ (c / 2) * Real.log (n : ℝ) := by
    have h1 := htend_log.eventually (eventually_ge_atTop ((2 * Real.log 2) / c))
    have h2 : Tendsto (fun n : ℕ => (c / 2) * Real.log (n : ℝ)) atTop atTop :=
      Tendsto.const_mul_atTop (by positivity) htend_log
    exact h1.and (h2.eventually (eventually_ge_atTop ((3 * K + 1) / δ)))
  have hev_ratio : ∀ᶠ n : ℕ in atTop,
      Real.log (Real.log (n : ℝ) / (c * Real.log (n : ℝ) - Real.log 2)) < Real.log (1 / c) + δ := by
    have hlim_ratio :
        Tendsto (fun n : ℕ => Real.log (n : ℝ) / (c * Real.log (n : ℝ) - Real.log 2))
          atTop (nhds (1 / c)) := by
      have hinv : Tendsto (fun n : ℕ => Real.log 2 / Real.log (n : ℝ)) atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop htend_log
      have hden : Tendsto (fun n : ℕ => c - Real.log 2 / Real.log (n : ℝ)) atTop (nhds c) := by
        simpa using tendsto_const_nhds.sub hinv
      have hq : Tendsto (fun n : ℕ => (1 : ℝ) / (c - Real.log 2 / Real.log (n : ℝ)))
          atTop (nhds (1 / c)) :=
        tendsto_const_nhds.div hden hc_pos.ne'
      refine hq.congr' ?_
      filter_upwards [htend_log.eventually (eventually_gt_atTop 0)] with n hln
      have hln_ne : Real.log (n : ℝ) ≠ 0 := hln.ne'
      field_simp [hln_ne]
    have hlim_log :
        Tendsto (fun n : ℕ => Real.log (Real.log (n : ℝ) / (c * Real.log (n : ℝ) - Real.log 2)))
          atTop (nhds (Real.log (1 / c))) :=
      (Real.continuousAt_log (by positivity)).tendsto.comp hlim_ratio
    exact hlim_log.eventually (gt_mem_nhds (by linarith))
  have hev_pi : ∀ᶠ n : ℕ in atTop, (Nat.primeCounting n : ℝ) / n < δ := by
    have hcheb := Chebyshev.eventually_primeCounting_le zero_lt_one
    have hcheb_nat : ∀ᶠ n : ℕ in atTop,
        (Nat.primeCounting n : ℝ) ≤ (Real.log 4 + 1) * (n : ℝ) / Real.log (n : ℝ) := by
      filter_upwards [tendsto_natCast_atTop_atTop.eventually hcheb] with n hn
      simpa only [Nat.floor_natCast] using hn
    filter_upwards [eventually_ge_atTop 2, hcheb_nat,
      htend_log.eventually (eventually_gt_atTop ((Real.log 4 + 1) / δ))] with n hn hpi hln
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hln_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    calc (Nat.primeCounting n : ℝ) / n
        ≤ ((Real.log 4 + 1) * (n : ℝ) / Real.log (n : ℝ)) / n :=
          div_le_div_of_nonneg_right hpi (le_of_lt hn_pos)
      _ = (Real.log 4 + 1) / Real.log (n : ℝ) := by field_simp [hn_pos.ne', hln_pos.ne']
      _ < δ := by
          rw [div_lt_iff₀ hln_pos]
          have := (div_lt_iff₀ hδ_pos).mp hln
          linarith
  filter_upwards [eventually_ge_atTop 4, hev_nc4, hev_log_big, hev_ratio, hev_pi] with
    n hn hnc4 ⟨hlog1, hlog2⟩ hrat hpi hprop
  have hn1 : 1 ≤ n := by omega
  have hdens := erdos688Prop_one_le_sum_inv_add_pi hn1 hprop
  set a : ℕ := ⌊(n : ℝ) ^ c⌋₊
  have ha2 : 2 ≤ a := by
    dsimp [a]
    exact Nat.le_floor (by norm_num; linarith)
  have hab : a ≤ n := by
    dsimp [a]
    refine Nat.floor_le_of_le ?_
    calc (n : ℝ) ^ c ≤ (n : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn1) (le_of_lt hc1)
      _ = n := Real.rpow_one _
  have hmert := mertens_second_interval_upper hK_nn hM ha2 hab
  -- Lower bound `log a ≥ c * log n - log 2 ≥ (c / 2) * log n`
  have ha_ge_half : (n : ℝ) ^ c / 2 ≤ (a : ℝ) := by
    have hlt := Nat.sub_one_lt_floor ((n : ℝ) ^ c)
    dsimp [a]
    linarith
  have hlog_a_ge : c * Real.log (n : ℝ) - Real.log 2 ≤ Real.log (a : ℝ) := by
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn1
    have h1 : Real.log ((n : ℝ) ^ c / 2) ≤ Real.log (a : ℝ) :=
      Real.log_le_log (by positivity) ha_ge_half
    rw [Real.log_div (by positivity) (by norm_num), Real.log_rpow hn_pos] at h1
    exact h1
  have hlog_a_half : (c / 2) * Real.log (n : ℝ) ≤ Real.log (a : ℝ) := by
    have h2l : Real.log 2 ≤ (c / 2) * Real.log (n : ℝ) := by
      have := (div_le_iff₀ hc_pos).mp hlog1
      linarith
    linarith
  have hloga_pos : 0 < Real.log (a : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < a))
  have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hden_pos : 0 < c * Real.log (n : ℝ) - Real.log 2 := by
    have h2l : Real.log 2 ≤ (c / 2) * Real.log (n : ℝ) := by
      have := (div_le_iff₀ hc_pos).mp hlog1
      linarith
    nlinarith
  have hloglog_lt : Real.log (Real.log (n : ℝ)) - Real.log (Real.log (a : ℝ)) < Real.log (1 / c) + δ := by
    rw [← Real.log_div hlogn_pos.ne' hloga_pos.ne']
    have hmono : Real.log (Real.log (n : ℝ) / Real.log (a : ℝ)) ≤
        Real.log (Real.log (n : ℝ) / (c * Real.log (n : ℝ) - Real.log 2)) :=
      Real.log_le_log (div_pos hlogn_pos hloga_pos)
        (div_le_div_of_nonneg_left (le_of_lt hlogn_pos) hden_pos hlog_a_ge)
    exact lt_of_le_of_lt hmono hrat
  have herr_le : (3 * K + 1) / Real.log (a : ℝ) ≤ δ := by
    rw [div_le_iff₀ hloga_pos]
    have hle := (div_le_iff₀ hδ_pos).mp hlog2
    have hmul := mul_le_mul_of_nonneg_left hlog_a_half (le_of_lt hδ_pos)
    linarith
  have hsum_lt : (∑ p ∈ (Finset.Ioc a n).filter Nat.Prime, (1 : ℝ) / p) +
      (Nat.primeCounting n : ℝ) / n < 1 := by
    dsimp [δ] at hloglog_lt herr_le hpi ⊢
    linarith
  linarith

/-- **Main Unconditional Asymptotic Upper Bound:**
for every `c > Real.exp (-1)`, `epsilonFunction n ≤ c` eventually as `n → ∞`. -/
theorem eventually_epsilonFunction_le {c : ℝ} (hc : Real.exp (-1) < c) :
    ∀ᶠ n : ℕ in atTop, epsilonFunction n ≤ c := by
  have hc_nn : 0 ≤ c := le_of_lt (lt_trans (Real.exp_pos (-1)) hc)
  filter_upwards [eventually_ge_atTop 1, not_erdos688Prop_eventually hc] with n hn hnot
  exact epsilonFunction_le_of_not_prop hn hc_nn hnot

/-- Equivalent `Filter.limsup` formulation: `limsup_{n → ∞} ε_n ≤ e⁻¹`. -/
theorem limsup_epsilonFunction_le_exp_neg_one :
    Filter.limsup epsilonFunction atTop ≤ Real.exp (-1) := by
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  refine Filter.limsup_le_of_le ?_ (eventually_epsilonFunction_le (by linarith))
  refine ⟨0, fun a ha => ?_⟩
  have hnn : ∀ᶠ n : ℕ in atTop, (0 : ℝ) ≤ epsilonFunction n :=
    (eventually_ge_atTop 2).mono fun _ hn => epsilonFunction_nonneg hn
  obtain ⟨n, hn0, hna⟩ := (hnn.and ha).exists
  exact hn0.trans hna

end Erdos688
