# Erdős 936 and powerful Mersenne numbers

## Target and scope

The [pinned statement](https://github.com/google-deepmind/formal-conjectures/blob/7d1a8c9912747679d0093f6d1216420c33ee5ffa/FormalConjectures/ErdosProblems/936.lean) for [the sub-one target](https://conjectures.io/problems/erdos936-erdos-936-variants-two-pow-sub-one) asks whether eventually 2^n − 1 is never powerful. Write M(n) = 2^n − 1 and call n exceptional if M(n) is powerful. The finiteness question remains open.

The script uses only Lean Init. In `Contribution.MersenneDescent`, `IsPrime` uses the divisor characterization of primality and `Full` requires q² to divide the argument for every prime divisor q. For positive n, M(n) is nonzero, so this is precisely the test in Nat.Powerful by Nat.prime_def and Nat.mem_primeFactors. A strict upper cutoff gives the same eventual statement on the naturals by shifting the threshold one step. The script proves results in this elementary formulation. It does not import Formal Conjectures or assume its conjecture.

## Results for a subsequent proof

1. `largest_prime` sends any exceptional n > 1 to an exceptional **largest prime factor** r of n. In particular, proving that no prime index is exceptional would exclude every n > 1.
2. `finiteness_iff` gives an exact reduction to two conditions. The exceptional prime indices are bounded, and for every prime p and positive m with all nonunit divisors greater than p, **one** exponent m p^j fails to be exceptional for some j ≥ 0. This includes m = 1. There is no uniformity requirement in j.
3. `prime_power_test` gives a sufficient test after obtaining a bound B on exceptional prime indices. For each prime p ≤ B it suffices to exhibit one j and one prime q > B dividing M(p^j) exactly once. These witnesses suffice regardless of the other prime factors of n. The bound and this general witness construction are open obligations.
4. `large_prime_required` excludes all n > 1 supported on primes ≤ 59, with arbitrary multiplicities. The 17 witnesses in `small_prime` are checked by the kernel. This bound is unconditional.

## Why the reduction works

If m ≥ p and m has no nonunit divisor below p, every nonunit divisor q of M(m) exceeds p. Indeed, the first p powers of two modulo q are distinct and nonzero. A repetition would give a positive period d < p and hence period gcd(d,m) = 1, impossible. This proves `divisor_growth` without a primality assumption on q.

For q dividing M(m), the binomial expansion gives q² ∣ M(mk) exactly when q² ∣ k M(m). This lets `peel` remove the least prime of a composite exceptional exponent while preserving exceptionality. Iteration gives the largest prime theorem. In `strip` every intermediate index m p^j down to m remains exceptional. Starting above the prime bound, descend through the allowed least divisors. At a prime p, the exceptional cores m left after stripping p are already bounded by the preceding step. Taking a maximum over those finitely many cores makes the individual breaks uniform there. This proves the difficult direction of the equivalence.

A simple prime divisor q of M(d) must divide k whenever dk is exceptional, by `forced_factor`. Thus a witness with q > B excludes every positive multiple of d by `factor_bound`. Applying this to d = p^j yields the sufficient test above.

## Checked use case

Every even exceptional exponent is a multiple of 127 by the chain 2 → 3 → 7 → 127. The following example can be appended to the script.

```lean
open Contribution.MersenneDescent
example {n : Nat} (hf : Full (M n)) (he : 2 ∣ n) : 127 ∣ n := by
  have step : ∀ d q, d ∣ n → IsPrime q → q ∣ M d → ¬ q^2 ∣ M d → q ∣ n := by
    intro d q h hq hd hs
    obtain ⟨k,hk⟩ := h
    rw [hk] at hf ⊢
    exact Nat.dvd_trans (forced_factor hf hq hd hs) (Nat.dvd_mul_left k d)
  have h3 := step 2 3 he (prime_test 3 1 (by decide) (by decide) (by decide))
    (by decide) (by decide)
  have h7 := step 3 7 h3 (prime_test 7 2 (by decide) (by decide) (by decide))
    (by decide) (by decide)
  exact step 7 127 h7 (prime_test 127 11 (by decide) (by decide) (by decide))
    (by decide) (by decide)
```

## Lineage and sources

- [Prior sub-one sieve](https://github.com/conjectures-io/conjectures-contribution/tree/main/contributions/erdos-936-variants-two-pow-sub-one/2e5943bf0de1c0403b9022c314666257479aedd35ff75e8e177edd0a6cca849f) excludes six residue families using 3 and 5. It credits the [Erdős 364 obstruction](https://github.com/conjectures-io/conjectures-contribution/tree/main/contributions/erdos-364/c03f9833c590b6a8994f9b396b3846dddeeb002096199112c54dab8c667852df). Both are declared as semantic predecessors. No credit is sought for the elementary square obstruction or those residue families.
- [Erdős 936 discussion](https://www.erdosproblemaday.com/report/936) and [MathOverflow on Mersenne factors of multiplicity one](https://mathoverflow.net/questions/394507/must-mersenne-numbers-be-divisible-by-arbitrary-large-primes-with-exponent-one/478129) give context for the valuation approach. No priority claim is made for the informal number theory.
- The contribution is the standalone formal descent, exact reduction, prime-power criterion and checked application as one unit. OpenAI Codex developed the proof and documentation. Python generated the small prime cases and a separate arithmetic replay checked the witnesses. Lean requires no generated data outside the file and no external computation at verification time.
