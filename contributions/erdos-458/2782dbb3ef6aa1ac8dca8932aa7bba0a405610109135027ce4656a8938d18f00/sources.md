# Erdős 458 · Prime powers inside a gap

## How to use the result

The [pinned target](https://github.com/conjectures-io/conjectures-tasks/blob/2a58149e6edb0f1dc15b32391f8c29fdd85e9db3/pool/tier-1/erdos-458-formalized/source-metadata.json) compares L(q−1) with p L(p) at consecutive primes p < q. See the [platform entry](https://conjectures.io/problems/erdos458-erdos-458) and [Formal Conjectures](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/458.lean).

In `Contribution.GapProduct`, L is the successive LCM starting with 1. The theorem `universal` characterizes its multiples by divisibility by every integer from 1 through n. This gives the interface to the target's LCM by mutual divisibility. Primality uses the divisor definition. `Clear p q` only requires that no prime lies strictly inside the interval. The standalone file does not import Mathlib or implement the bridge from the indexed prime sequence.

* `bounded_short` proves L(q−1) < p L(p) whenever 2 ≤ p < q ≤ 10²⁰, the interval is clear and (q−p)² ≤ 4p. A solver can discharge this branch using just a gap bound. **That bound is a hypothesis**. No prime-gap table or conjecture is built into the proof.
* With no height cutoff, for clear intervals with 256 ≤ p < q and the same gap bound, `dichotomy` shows that failure forces either a square, cube and fifth power of primes in the gap, or at least four distinct crossing prime bases. Under exclusion of four bases, `short_gap_iff` gives an exact equivalence.
* In the counterexample direction, `triple_forces` only requires q ≤ 2p and the three indicated events, even if other powers occur. This provides a sufficient search pattern. It does not assert that such a pattern occurs between consecutive primes.

## Argument and certificate

For q ≤ 2p a given prime can cross at most one exponent in the interval. In a clear gap, `quotient_test` says R = L(q−1)/L(p) divides M exactly when every crossing prime base divides M. The proof uses divisibility of prime powers and reassembles each integer up to q−1. Thus failure forces a fresh crossing base for every positive covering attempt smaller than p.

Spacing excludes a common divisor greater than one between two exponents in a short gap. Above the small cutoff we have 8q ≤ 9p and q⁴¹ < p⁴². Integer power comparisons show that two bases cannot suffice, and among three bases only degrees 2, 3, 5 can reach p. Conversely these three bases have product greater than p by raising to the thirtieth power. The reciprocal sum is 31/30.

For the finite branch we exclude two distinct bases at degrees at least five and exclude the cube with the fifth power. Exponents above 66 exceed the cutoff even at base two. Each block encodes consecutive bases x, with seven low bits for a possible proper factor of x and 24 bits for each candidate center r at the other degree a. For u = x^b, the two neighboring values (r−1)^a and (r+1)^a certify that every base except possibly r is too far away. The center itself is either too far, an equal power excluded by coprimality, or provably composite. All inequalities, ranges and witness data are checked by Lean's kernel. A generator need only choose the nearest power at each degree. No external root approximation is trusted.

The remaining degrees split into even low degrees, degree three, and high degrees. At most one base belongs to each class. This rules out four bases. The cube and fifth exclusion then finishes the large cases. Below 256 a chain of prime cutoffs and direct LCM comparisons handles the gaps.

## Sources, lineage and scope

* The [parent](https://github.com/conjectures-io/conjectures-contribution/tree/main/contributions/erdos-458/befb9f9cb325e97a76dc076f1b9eb51f955e381c375e3ddeefd7a538bc2a9013) proves a spacing result for two prime squares. Its introductory inference from multiple prime-power events to two squares needs a separate argument for mixed powers. This file addresses that missing case. It does not challenge the parent's formal spacing theorem.
* [Erdős Problem a Day](https://www.erdosproblemaday.com/day/458-lcm-consecutive-prime-gap) reports an informal analysis and a conditional numerical check at this scale. See also [Mingxuan Wang on exceptional prime gaps](https://aixiv.online/pdf/2612.05113). No claim of a new numerical record or priority for the heuristic or exponent analysis is made. The contribution here is the standalone formal reduction and kernel certificate with explicit assumptions.
* Elementary prime-divisor and factor assembly code is adapted from our [pending Erdős 479 submission](https://github.com/conjectures-io/conjectures-contribution/pull/203), outside this target. No credit is sought again for that infrastructure. The file is self-contained.
* Developed with OpenAI Codex using Lean 4.33.1 and Init. A separate Python sieve checked 3,197 search windows using sorted prime powers and 957 small intervals using direct LCM arithmetic. Only the Lean file is required for verification.
