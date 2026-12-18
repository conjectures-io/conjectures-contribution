# Erdős 647 • A periodic divisor sieve

## Result and interface

The [pinned problem](https://github.com/google-deepmind/formal-conjectures/blob/7d1a8c9912747679d0093f6d1216420c33ee5ffa/FormalConjectures/ErdosProblems/647.lean) asks whether there exists n > 24 such that each m < n has m + τ(m) ≤ n + 2. Here τ counts positive divisors and τ(0) = 0. In `Contribution.DivisorWindows`, the self-contained theorem `no_small_solution` proves that such an n must **exceed 10^12 and be divisible by 360360**. The existential question above that range remains open.

The result can be used immediately to restrict any further search to n = 360360 x with x ≥ 2775003. The same modular certificates continue excluding residue classes beyond the computed interval. For example, if M = 360360, a checked cell (r,q,d,xs) of period p in the final table precludes every larger x congruent to r modulo p.

## Proof

Write m = n − d. A solution allows at most d + 2 distinct divisors of m. If q divides m and q² < m, put t = m/q. Any list of distinct divisors of q gives twice as many divisors of m by adjoining the list multiplied by t. All old divisors are at most q and all new ones are at least t > q. This is `double_evidence`. The strict bound avoids a duplicate at the square endpoint.

Suppose n = M x exceeds B. A cell checks q ∣ M p, M r ≡ d (mod q), d > 0, q² + d ≤ B and enough distinct divisors of q. If x ≡ r (mod p), the doubling argument contradicts the bound at m = n − d. A row recording every nonzero residue forces a further factor p in x by `force`. Nine applications give M = 2³ × 3² × 5 × 7 × 11 × 13. Small direct witnesses handle the intervals below the successive thresholds.

For the finite exclusion, `spread_safe` repeats rows and `combine_safe` joins them. A bit at index x excludes M x. The last interval uses 104 rows and 15 remaining explicit point witnesses. Across all intervals there are 62 individual point checks. Each point checks its divisor list directly. `advance` verifies the precise endpoints. Every mask equality is decided by the kernel, with no imported data.

## Reuse

The following example is self-contained after the script.

```lean
open Contribution.DivisorWindows
example {n : Nat} (hn : 24 < n)
    (h : ∀ m : Nat, m < n → m + divisorCount m ≤ n + 2) :
    ∃ x : Nat, 2775003 ≤ x ∧ n = 360360*x := by
  obtain ⟨hb, x, hx⟩ := no_small_solution hn h
  exact ⟨x, by omega, hx⟩
```

For the literal target, take the bound for each index in Fin n from the supremum. Apply `count_restriction` with Mathlib's σ 0. Its sole counting premise follows by converting the nodup list to a finset, using [Nat.mem_divisors](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/NumberTheory/Divisors.lean) for inclusion and [sigma_zero_apply](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/NumberTheory/ArithmeticFunction/Misc.lean) for the cardinality. The standalone proof uses the definition by filtering 0 through m, with zero handled separately.

## Sources and limits of the claim

- [Erdős 647](https://www.erdosproblems.com/647) and the [platform target](https://conjectures.io/problems/erdos647-erdos-647).
- Mian and Siddique, [A Kernel-Checked Exclusion Certificate for Erdős Problem 647](https://arxiv.org/abs/2608.17880), report a Lean exclusion through 10^9 by a chain of intervals. The present proof instead combines periodic obstructions with individual point certificates. Larger informal computations are reported in [the search survey](https://isitsolved.com/journal/2611.00195/erdos-647-literature-bound-1022-oeis-independent-search). No numerical search record is claimed.
- Original Lean implementation developed with OpenAI Codex. A local Python generator chose the residue and divisor lists. A separate arithmetic replay checked coverage with strided byte arrays. Neither is trusted by Lean. The general idea of repeating a bit pattern also occurs in our [earlier Erdős 1142 work](https://github.com/conjectures-io/conjectures-contribution/pull/198). The proof here uses a new invariant for all indices of a given residue and a different divisor-list obstruction. No previous theorem or table is imported. At the checked base the Erdős 647 contribution index was empty.
