# A uniform gap above every power of two for Erdős 1142

## Result

For the [Erdős 1142 target](https://conjectures.io/problems/erdos1142-erdos-1142), let a solution be an integer n > 2 for which every positive k with 2^k < n gives a prime n − 2^k.

**Uniform exclusion.** For every solution n > 105 and every natural k with 2^k < n, the theorem `separation` gives 2^k + 2^72 ≤ n. Thus every offset from 1 through 4,722,366,482,869,645,213,695 is excluded above every power, with no limit on the exponent, for any new solution. In particular, taking k = 82 gives n ≥ 2^82 + 2^72 for such a solution.

**Finite classification.** The file proves both directions of the classification through 2^82 + 83, inclusive. The list is 4, 7, 15, 21, 45, 75 and 105.

Any further solution must exceed 4,835,703,278,458,516,698,824,787 and be divisible by 46,386,460,035,477,705, the product of 3, 5, 11, 13, 19, 29, 37, 53, 59, 61, 67 and 83. The main question of infinitude remains open.

## How to use the proof

The file imports only Init. To check the whole result, run `lean -j2 script.lean` with leanprover/lean4:v4.33.1. No external certificate, generator or primality oracle is needed. The public theorems are in Contribution.PowerGapSieve.

- `separation` rules out every new solution of the form 2^k + d with 0 < d < 2^72.
- `unbounded_iff` recasts infinitude as unbounded indices in the forced progression satisfying the gap condition and the original prime test. The gap condition allows rejection before any expensive prime tests.
- `cycle_lift`, `residue_gap` and `band_gap` turn finite period and interval certificates into restrictions on later searches.
- `exact_list` uses the elementary definition of primality by divisors.
- `classification` accepts any predicate equivalent to that definition. In Mathlib, `Nat.prime_def` has precisely this type.
- `restriction` gives the lower bound and compulsory divisor together. This reduces any subsequent search for new solutions to indices above the bound on this progression.
- `extend` and `blocked_index` are reusable for the next stage. For a candidate M*x+c, supply a list of triples (p,a,d). Choose a as an inverse of M modulo p and d so that p times 2^d covers the index range. Bad hints can leave gaps but cannot certify an invalid exclusion.

The following use sites show how to specialize the interface in a downstream file that also imports the [problem module](https://github.com/google-deepmind/formal-conjectures/blob/7d1a8c9912747679d0093f6d1216420c33ee5ffa/FormalConjectures/ErdosProblems/1142.lean). The standalone file checks the general interface. The snippets use [Mathlib's prime_def](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Data/Nat/Prime/Defs.lean).

```lean
open Contribution.PowerGapSieve

example {n k : ℕ} (hn : Erdos1142.Erdos1142Prop n) (h : 105 < n) (hk : 2^k < n) :
    2^k + 2^72 ≤ n :=
  separation (P := Nat.Prime) (fun _ => Nat.prime_def) hn h k hk

example {n : ℕ} (h : n ≤ 2^82 + 83) :
    Erdos1142.Erdos1142Prop n ↔ Listed n :=
  classification (P := Nat.Prime) (fun _ => Nat.prime_def) h

example {n : ℕ} (hn : Erdos1142.Erdos1142Prop n) (h : 105 < n) :
    2^82 + 83 < n ∧ 46386460035477705 ∣ n :=
  restriction (P := Nat.Prime) (fun _ => Nat.prime_def) hn h
```

## Why the certificate works

If n and 2^k agree modulo p, and 1 < p and 2^k + p < n, then p is a proper divisor of the required prime. The strict inequality protects the case n − 2^k = p. The argument works even for a composite p.

For each divisor, `row` checks the congruence for every bit it sets. `tile` copies the resulting bit pattern by shifts that are multiples of p. `avoid_union` proves that a solution cannot occupy any marked position. Each coverage lemma uses Lean kernel reduction to check that the union contains every index below its stated width. The finite proof for n ≤ 105 separately checks both the positive examples and all exclusions by trial division.

The first twelve masks cover successive intervals through 2^77. At that point write n = 558873012475635*x. Powers 2^1 through 2^76 modulo 83 leave only 0, 7, 14, 16, 32, 45 and 64 as possible residues for x. Seven affine covers use x = 83*q+r and width 104248164 each. This completes the interval through 2^82 + 83. Above it, the full 82-exponent row forces 83 as a further factor.

## Why a finite computation gives a result for every exponent

For k ≤ 81, the finite classification already gives the gap. For 82 ≤ k ≤ 138, start at the first multiple of the compulsory divisor strictly above 2^k. The four bands start at exponents 82, 101, 107 and 131. As each new factor becomes compulsory, the number of consecutive multiples to eliminate drops from 101805 to 1008 to 10 to 1. The proof of `band_gap` checks the rounding even when the power is itself a multiple. For 139 ≤ k ≤ 756 the compulsory divisor grows to 9128143905844448222438415. The distance from the power to the next multiple suffices throughout this interval.

For k ≥ 757 choose a different divisor Q = 3 × 5 × 11 × 13 × 19 × 29 × 37 × 61 × 181 × 211 × 379 × 421 × 541 × 757 = 6657113094387297166205295. These factors were selected so their periods fit a common cycle. The `far_divisor` theorem forces Q to divide any solution above 2^757. Lean verifies 2^3780 ≡ 1 modulo Q. The theorem `cycle_lift` then reduces every exponent to a residue in 0 through 3779. The 63 by 60 table in `periodic` verifies (2^r mod Q) + 2^72 ≤ Q throughout the cycle. The next strictly larger multiple is therefore at least 2^72 away.

This proof excludes infinitely many intervals while leaving space between them. It does not establish finiteness of the solution set.

## Lineage and scope

This is an AI-assisted original Lean implementation, developed with OpenAI Codex. The tables of triples were generated by a local Python search that ranked divisors by residue coverage and retained rows removing surviving positions. The generator has no role in the proof. The common period was found by comparing products of compulsory primes with compatible orders of 2. All computational proofs use ordinary kernel reduction.

The [prior contribution](https://github.com/conjectures-io/conjectures-contribution/tree/5776e5243a4805741ecf07cd24d1a9d158c3aa6d/contributions/erdos-1142/8b08710200d75e84c26054cc34ad7f155d26ca3c649f5e06290878af8770409b) supplies the covering idea and identifies the residual obligation. Its published classification reaches 4109 and its compulsory divisor reaches 40755. It is listed as the parent. The present proof implements bit-parallel exclusion, checks the entire residual through 2^44 and extends it through 2^82 + 83. The additional uniform separation theorem applies even outside every finite search interval. It does not depend on that file or import any open target.

For historical context see [Erdős Problems 1142](https://www.erdosproblems.com/1142), [OEIS A039669](https://oeis.org/A039669) and the [survey of larger reported computations](https://www.erdosproblemaday.com/report/1142). The claim here concerns a reusable Lean proof relative to the pinned pool and its contributions. There is no claim of a record numerical search.
