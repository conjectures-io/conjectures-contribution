import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Unconditional Small-`n` Exclusion (`0 ≤ n ≤ 200`, Corollary `0 ≤ n ≤ 100`) for All `k ≥ 2` (Erdős #686, `N = 25`)

Proves unconditionally that for **every** block length `k ≥ 2` (both even and odd) and **every**
`0 ≤ n ≤ 200` (and in particular `0 ≤ n ≤ 100`), there is no `m ≥ n + k` satisfying
  `∏ i ∈ Finset.Icc 1 k, (m + i) = 25 * ∏ i ∈ Finset.Icc 1 k, (n + i)`.

## Proof Architecture
1. **Elementary Pure-Integer Upper Bound on `k` (`k_le_27_of_n_le_200`):**
   From `n + k ≤ m` and `(n + 2 * k) * (n + i) ≤ (n + k) * (n + k + i)` for `1 ≤ i ≤ k`,
   taking products over `i ∈ Icc 1 k` and cancelling `∏ (n + i) > 0` yields the exact identity
     `(n + 2 * k) ^ k ≤ 25 * (n + k) ^ k`.
   For `n ≤ 200` and `k ≥ 28`, we have `64 * (n + k) ≤ 57 * (n + 2 * k)` (since `50 * k ≥ 1400 ≥ 7 * n`),
   which forces `64 ^ k ≤ 25 * 57 ^ k`, contradicting `25 * 57 ^ k < 64 ^ k` (valid for all `k ≥ 28`
   since `25 * 57 ^ 28 < 64 ^ 28`). Hence **`2 ≤ k ≤ 27`** unconditionally.
   (Likewise, for `n ≤ 100`, `7 * (n + k) ≤ 6 * (n + 2 * k)` for `k ≥ 21` directly gives `2 ≤ k ≤ 20`.)
2. **Strict Monotonicity & Kernel-Verified Reflective Bracket Check (`checkPair`, `checkRange`):**
   `blockProd x k := ∏ i ∈ Finset.Icc 1 k, (x + i)` is strictly monotone in `x` for `k ≥ 1` and
   equals the tail-recursive executable `blockProdFast x k`. For each `(n, k)`, `checkPair n k`
   either confirms `25 * blockProdFast n k < blockProdFast (n + k) k` directly, or exhibits a
   bracket `m0` (found via a 12-step integer binary search) satisfying
     `blockProdFast m0 k < 25 * blockProdFast n k < blockProdFast (m0 + 1) k`,
   which excludes every `m ≥ n + k` by monotonicity.
3. **Chunked `decide +kernel` Verification & Main Theorems:**
   Verifies all `0 ≤ n ≤ 200` and `2 ≤ k ≤ 27` in small, CI-safe chunks (20 `n`-values per chunk),
   deducing `erdos686_small_n_200_excluded_all_k` and `erdos686_small_n_excluded_all_k` (`n ≤ 100`).
-/

namespace Contribution.Erdos686SmallNAllKTwentyFive

open Finset

/-! ## 1. Block Product Definition, Monotonicity & Tail-Recursive Evaluator -/

/-- Consecutive product `∏_{i=1}^k (x + i)`. -/
def blockProd (x k : ℕ) : ℕ :=
  ∏ i ∈ Finset.Icc 1 k, (x + i)

private lemma blockProd_pos (x k : ℕ) : 0 < blockProd x k := by
  unfold blockProd
  refine Finset.prod_pos fun i hi => ?_
  rw [Finset.mem_Icc] at hi
  omega

private lemma nat_prod_le_prod {ι : Type*} [DecidableEq ι] {s : Finset ι} {f g : ι → ℕ}
    (h : ∀ i ∈ s, f i ≤ g i) : ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact Nat.mul_le_mul (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

private lemma blockProd_mono {x y : ℕ} (hxy : x ≤ y) (k : ℕ) :
    blockProd x k ≤ blockProd y k := by
  unfold blockProd
  exact nat_prod_le_prod fun _ _ => by omega

theorem blockProd_strictMono {x y k : ℕ} (hk : 1 ≤ k) (hxy : x < y) :
    blockProd x k < blockProd y k := by
  unfold blockProd
  have hsplit : Finset.Icc 1 k = insert 1 (Finset.Icc 2 k) := by
    ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hnot : 1 ∉ Finset.Icc 2 k := by simp
  rw [hsplit, Finset.prod_insert hnot, Finset.prod_insert hnot]
  have hfirst : x + 1 < y + 1 := by omega
  have hrest_le : ∏ i ∈ Finset.Icc 2 k, (x + i) ≤ ∏ i ∈ Finset.Icc 2 k, (y + i) :=
    nat_prod_le_prod fun _ _ => by omega
  have hrest_pos : 0 < ∏ i ∈ Finset.Icc 2 k, (x + i) :=
    Finset.prod_pos fun i hi => by rw [Finset.mem_Icc] at hi; omega
  calc (x + 1) * ∏ i ∈ Finset.Icc 2 k, (x + i)
      < (y + 1) * ∏ i ∈ Finset.Icc 2 k, (x + i) := Nat.mul_lt_mul_of_pos_right hfirst hrest_pos
    _ ≤ (y + 1) * ∏ i ∈ Finset.Icc 2 k, (y + i) := Nat.mul_le_mul_left (y + 1) hrest_le

/-- Tail-recursive executable evaluator for `∏_{i=1}^k (x + i)`. -/
def blockProdFastAux (x : ℕ) : ℕ → ℕ → ℕ
  | 0, acc => acc
  | k + 1, acc => blockProdFastAux x k (acc * (x + k + 1))

/-- Executable consecutive product matching `blockProd x k`. -/
def blockProdFast (x k : ℕ) : ℕ :=
  blockProdFastAux x k 1

private lemma blockProdFastAux_eq (x k acc : ℕ) :
    blockProdFastAux x k acc = acc * blockProd x k := by
  induction k generalizing acc with
  | zero =>
    simp [blockProdFastAux, blockProd]
  | succ k ih =>
    rw [blockProdFastAux, ih]
    unfold blockProd
    have hsplit : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : k + 1 ∉ Finset.Icc 1 k := by simp
    rw [hsplit, Finset.prod_insert hnot]
    ring

private lemma blockProdFast_eq (x k : ℕ) : blockProdFast x k = blockProd x k := by
  rw [blockProdFast, blockProdFastAux_eq, one_mul]

/-! ## 2. Elementary Pure-Integer Upper Bound on `k` -/

/-- For any solution `blockProd m k = 25 * blockProd n k` with `n + k ≤ m`,
the elementary factor inequality `(n + 2*k)*(n + i) ≤ (n + k)*(n + k + i)` implies
`(n + 2 * k) ^ k ≤ 25 * (n + k) ^ k`. -/
theorem ratio_pow_le_25 {k m n : ℕ} (hmn : n + k ≤ m)
    (heq : blockProd m k = 25 * blockProd n k) :
    (n + 2 * k) ^ k ≤ 25 * (n + k) ^ k := by
  have hbase : blockProd (n + k) k ≤ 25 * blockProd n k := by
    rw [← heq]
    exact blockProd_mono hmn k
  have hprod :
      ∏ i ∈ Finset.Icc 1 k, ((n + 2 * k) * (n + i)) ≤
        ∏ i ∈ Finset.Icc 1 k, ((n + k) * (n + k + i)) := by
    refine nat_prod_le_prod fun i hi => ?_
    rw [Finset.mem_Icc] at hi
    have hki : i ≤ k := hi.2
    nlinarith
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.prod_const, Nat.card_Icc] at hprod
  have hcard : k + 1 - 1 = k := by omega
  rw [hcard] at hprod
  change (n + 2 * k) ^ k * blockProd n k ≤ (n + k) ^ k * blockProd (n + k) k at hprod
  have hchain : (n + 2 * k) ^ k * blockProd n k ≤ (25 * (n + k) ^ k) * blockProd n k := by
    calc (n + 2 * k) ^ k * blockProd n k
        ≤ (n + k) ^ k * blockProd (n + k) k := hprod
      _ ≤ (n + k) ^ k * (25 * blockProd n k) := Nat.mul_le_mul_left _ hbase
      _ = (25 * (n + k) ^ k) * blockProd n k := by ring
  exact Nat.le_of_mul_le_mul_right hchain (blockProd_pos n k)

private lemma pow_64_gt_25_mul_57 {k : ℕ} (hk : 28 ≤ k) : 25 * 57 ^ k < 64 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ k _ ih =>
    have h1 : 25 * 57 ^ (k + 1) = 57 * (25 * 57 ^ k) := by rw [pow_succ]; ring
    have h2 : 64 ^ (k + 1) = 64 * 64 ^ k := by rw [pow_succ]; ring
    omega

/-- Unconditional upper bound `k ≤ 27` for every solution with `n ≤ 200`. -/
theorem k_le_27_of_n_le_200 {k m n : ℕ} (hmn : n + k ≤ m) (hn : n ≤ 200)
    (heq : blockProd m k = 25 * blockProd n k) : k ≤ 27 := by
  by_contra hgt
  have hk28 : 28 ≤ k := by omega
  have hrat : (n + 2 * k) ^ k ≤ 25 * (n + k) ^ k := ratio_pow_le_25 hmn heq
  have hlin : 64 * (n + k) ≤ 57 * (n + 2 * k) := by omega
  have hpow : (64 * (n + k)) ^ k ≤ (57 * (n + 2 * k)) ^ k := Nat.pow_le_pow_left hlin k
  rw [mul_pow, mul_pow] at hpow
  have hchain : 64 ^ k * (n + k) ^ k ≤ (25 * 57 ^ k) * (n + k) ^ k := by
    calc 64 ^ k * (n + k) ^ k
        ≤ 57 ^ k * (n + 2 * k) ^ k := hpow
      _ ≤ 57 ^ k * (25 * (n + k) ^ k) := Nat.mul_le_mul_left _ hrat
      _ = (25 * 57 ^ k) * (n + k) ^ k := by ring
  have hnk_pos : 0 < (n + k) ^ k := Nat.pow_pos (by omega)
  have hle : 64 ^ k ≤ 25 * 57 ^ k := Nat.le_of_mul_le_mul_right hchain hnk_pos
  have hlt : 25 * 57 ^ k < 64 ^ k := pow_64_gt_25_mul_57 hk28
  omega

/-! ## 3. Reflective Bracket Checker & Soundness -/

/-- Fixed-fuel integer binary search returning a candidate lower bracket `m0` for
`blockProdFast m0 k < rhs < blockProdFast (m0 + 1) k`. -/
def findBracket (rhs k : ℕ) : ℕ → ℕ → ℕ → ℕ
  | lo, _, 0 => lo
  | lo, hi, fuel + 1 =>
    if lo + 1 < hi then
      let mid := (lo + hi) / 2
      if blockProdFast mid k ≤ rhs then
        findBracket rhs k mid hi fuel
      else
        findBracket rhs k lo mid fuel
    else
      lo

/-- Heuristic upper search limit for `findBracket` (untrusted; soundness verifies the bracket). -/
def bracketHi (n k : ℕ) : ℕ :=
  if k == 2 then 5 * n + 10 else if k ≤ 4 then 3 * n + 10 else 2 * n + 10

/-- Executable boolean exclusion check for a single pair `(n, k)`. -/
def checkPair (n k : ℕ) : Bool :=
  let rhs := 25 * blockProdFast n k
  if rhs < blockProdFast (n + k) k then
    true
  else
    let m0 := findBracket rhs k (n + k) (bracketHi n k) 10
    decide (blockProdFast m0 k < rhs ∧ rhs < blockProdFast (m0 + 1) k)

/-- Soundness of `checkPair`: if `checkPair n k = true`, then no `m ≥ n + k` satisfies
`blockProd m k = 25 * blockProd n k`. -/
theorem checkPair_sound {n k : ℕ} (hchk : checkPair n k = true) :
    ∀ m : ℕ, n + k ≤ m → blockProd m k ≠ 25 * blockProd n k := by
  intro m hmn heq
  unfold checkPair at hchk
  dsimp only at hchk
  split_ifs at hchk with htriv
  · rw [blockProdFast_eq, blockProdFast_eq] at htriv
    have hle : blockProd (n + k) k ≤ blockProd m k := blockProd_mono hmn k
    omega
  · rw [decide_eq_true_eq] at hchk
    set m0 := findBracket (25 * blockProdFast n k) k (n + k) (bracketHi n k) 10
    rcases hchk with ⟨hlo, hhi⟩
    rw [blockProdFast_eq m0 k, blockProdFast_eq n k] at hlo
    rw [blockProdFast_eq (m0 + 1) k, blockProdFast_eq n k] at hhi
    rcases le_or_gt m m0 with hle | hgt
    · have hm : blockProd m k ≤ blockProd m0 k := blockProd_mono hle k
      omega
    · have hm : blockProd (m0 + 1) k ≤ blockProd m k := blockProd_mono hgt k
      omega

/-- Checks all `k ∈ [kLo, kLo + kLen - 1]` for a single `n`. -/
def checkKRange (n kLo : ℕ) : ℕ → Bool
  | 0 => true
  | len + 1 => checkPair n kLo && checkKRange n (kLo + 1) len

private lemma checkKRange_sound {n kLo len : ℕ} (hchk : checkKRange n kLo len = true) :
    ∀ k : ℕ, kLo ≤ k → k < kLo + len → checkPair n k = true := by
  induction len generalizing kLo with
  | zero =>
    intro k h1 h2; omega
  | succ len ih =>
    intro k h1 h2
    simp only [checkKRange, Bool.and_eq_true] at hchk
    rcases eq_or_lt_of_le h1 with rfl | hgt
    · exact hchk.1
    · exact ih hchk.2 k (by omega) (by omega)

/-- Checks all `n ∈ [nLo, nLo + nLen - 1]` and all `k ∈ [2, 27]`. -/
def checkNRange (nLo : ℕ) : ℕ → Bool
  | 0 => true
  | len + 1 => checkKRange nLo 2 26 && checkNRange (nLo + 1) len

private lemma checkNRange_sound {nLo len : ℕ} (hchk : checkNRange nLo len = true) :
    ∀ n k : ℕ, nLo ≤ n → n < nLo + len → 2 ≤ k → k ≤ 27 → checkPair n k = true := by
  induction len generalizing nLo with
  | zero =>
    intro n _ h1 h2; omega
  | succ len ih =>
    intro n k h1 h2 hk1 hk2
    simp only [checkNRange, Bool.and_eq_true] at hchk
    rcases eq_or_lt_of_le h1 with rfl | hgt
    · exact checkKRange_sound hchk.1 k hk1 (by omega)
    · exact ih hchk.2 n k (by omega) (by omega) hk1 hk2

/-! ## 4. Chunked Kernel-Verified Exclusion for `0 ≤ n ≤ 200`, `2 ≤ k ≤ 27` -/

private lemma check_chunk_0 : checkNRange 0 20 = true := by decide +kernel
private lemma check_chunk_1 : checkNRange 20 20 = true := by decide +kernel
private lemma check_chunk_2 : checkNRange 40 20 = true := by decide +kernel
private lemma check_chunk_3 : checkNRange 60 20 = true := by decide +kernel
private lemma check_chunk_4 : checkNRange 80 21 = true := by decide +kernel
private lemma check_chunk_5 : checkNRange 101 20 = true := by decide +kernel
private lemma check_chunk_6 : checkNRange 121 20 = true := by decide +kernel
private lemma check_chunk_7 : checkNRange 141 20 = true := by decide +kernel
private lemma check_chunk_8 : checkNRange 161 20 = true := by decide +kernel
private lemma check_chunk_9 : checkNRange 181 20 = true := by decide +kernel

private lemma checkPair_all_le_200 {n k : ℕ} (hn : n ≤ 200) (hk1 : 2 ≤ k) (hk2 : k ≤ 27) :
    checkPair n k = true := by
  by_cases h0 : n < 20
  · exact checkNRange_sound check_chunk_0 n k (by omega) h0 hk1 hk2
  by_cases h1 : n < 40
  · exact checkNRange_sound check_chunk_1 n k (by omega) h1 hk1 hk2
  by_cases h2 : n < 60
  · exact checkNRange_sound check_chunk_2 n k (by omega) h2 hk1 hk2
  by_cases h3 : n < 80
  · exact checkNRange_sound check_chunk_3 n k (by omega) h3 hk1 hk2
  by_cases h4 : n < 101
  · exact checkNRange_sound check_chunk_4 n k (by omega) h4 hk1 hk2
  by_cases h5 : n < 121
  · exact checkNRange_sound check_chunk_5 n k (by omega) h5 hk1 hk2
  by_cases h6 : n < 141
  · exact checkNRange_sound check_chunk_6 n k (by omega) h6 hk1 hk2
  by_cases h7 : n < 161
  · exact checkNRange_sound check_chunk_7 n k (by omega) h7 hk1 hk2
  by_cases h8 : n < 181
  · exact checkNRange_sound check_chunk_8 n k (by omega) h8 hk1 hk2
  exact checkNRange_sound check_chunk_9 n k (by omega) (by omega) hk1 hk2

/-! ## 5. Main Theorems -/

/-- **Unconditional Small-`n` Exclusion (`0 ≤ n ≤ 200`) for All `k ≥ 2` (Even and Odd)**:
There are no `k ≥ 2`, `n ≤ 200`, and `m ≥ n + k` such that
`∏_{i=1}^k (m + i) = 25 * ∏_{i=1}^k (n + i)`. -/
theorem erdos686_small_n_200_excluded_all_k {k m n : ℕ}
    (hk : 2 ≤ k) (hmn : n + k ≤ m) (hn : n ≤ 200) :
    (∏ i ∈ Finset.Icc 1 k, (m + i)) ≠ 25 * (∏ i ∈ Finset.Icc 1 k, (n + i)) := by
  intro heq
  change blockProd m k = 25 * blockProd n k at heq
  have hk27 : k ≤ 27 := k_le_27_of_n_le_200 hmn hn heq
  have hchk : checkPair n k = true := checkPair_all_le_200 hn hk hk27
  exact checkPair_sound hchk m hmn heq

/-- **Unconditional Small-`n` Exclusion (`0 ≤ n ≤ 100`) for All `k ≥ 2` (Even and Odd)**:
Immediate corollary of `erdos686_small_n_200_excluded_all_k`. -/
theorem erdos686_small_n_excluded_all_k {k m n : ℕ}
    (hk : 2 ≤ k) (hmn : n + k ≤ m) (hn : n ≤ 100) :
    (∏ i ∈ Finset.Icc 1 k, (m + i)) ≠ 25 * (∏ i ∈ Finset.Icc 1 k, (n + i)) :=
  erdos686_small_n_200_excluded_all_k hk hmn (by omega)

end Contribution.Erdos686SmallNAllKTwentyFive
