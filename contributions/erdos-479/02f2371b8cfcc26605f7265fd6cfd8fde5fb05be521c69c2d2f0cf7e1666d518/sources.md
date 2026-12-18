# Erdős 479 · Prime-power tests and two large prime factors

## Target and interface

For an integer k, write Sol(k,n) for n ∣ 2ⁿ − k. The [pinned problem](https://github.com/conjectures-io/conjectures-tasks/blob/2a58149e6edb0f1dc15b32391f8c29fdd85e9db3/pool/tier-1/erdos-479-formalized/source-metadata.json) asks for infinitely many natural solutions for every k ≠ 1. See [the platform entry](https://conjectures.io/problems/erdos479-erdos-479) and [Formal Conjectures](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/479.lean).

The standalone namespace `Contribution.BinaryFixedPoints` uses integer divisibility for the modular equality, natural exponents and the elementary divisor definition of primality. `Many k` is unboundedness of the natural solutions, equivalent to infinitude of that subset of the naturals. All factor tests assume n positive. Removing the single possible index zero does not affect infinitude.

## Result for the open cases

Suppose |k| > 1 and k is not 2^m for a positive integer m. Then `two_large_iff` says that infinitude for this k is equivalent to the following single requirement.

> For every bound B there is a positive solution divisible by two distinct primes both greater than B.

In fact `one_large_dvd` gives a single explicit positive integer divisible by **every** positive solution with at most one distinct prime above B. This permits discarding the entire family at once when trying to prove finiteness for a proposed counterexample k. For the positive direction, the reduction specifies what any successful construction must eventually accomplish. Neither existence nor nonexistence of the required sequence for general k is claimed.

For example, `three_iff` specializes the equivalence to k = 3, and `three_example` checks the known witness n = 4700063497 by certified repeated squaring. No claim of minimality is made.

## Local test

Given n > 0, `maximal_iff` requires only one test for each prime p dividing n. Write n = m·p^e with e ≥ 1 and p not dividing m. Both conditions must hold.

1. p divides 2^m − k.
2. p^e divides k^p − k.

The equivalence includes p = 2, negative k and zero residues. `local_iff` proves the corresponding local equivalence even for a nonmaximal power, and `solution_iff` gives the version checking every prime-power divisor.

Fermat for base two is proved by permuting the nonzero residues by doubling. If p^j divides x − y for j ≥ 1, then p^(j+1) divides x^p − y^p by the Taylor identity in `gain`. Iteration shows that 2ⁿ is a fixed point of the pth-power map modulo p^e, reducing to 2^m modulo p. Two fixed points agreeing modulo p agree modulo p^e by the same gain. This proves sufficiency as well as necessity. The global proof assembles the local results by peeling off whole prime powers.

## Explicit cutoff

Write C(B) = ∏ from i = 2 through B+1 of |k^i − k|. Including composite i keeps the definition elementary. This is positive for |k| > 1. Every divisor of a solution supported on primes at most B divides C(B), by `smooth_dvd` and the second local condition.

Now put T = B + 2^C(B) + |k|. For a solution containing a prime p > T, remove the entire p-part. If there is no other prime above B then the remainder m divides C(B). Consequently |2^m − k| < p. The first local condition forces exact equality k = 2^m. The lemma `second_prime` exposes this alternative even when k is a power of two. When the equality is impossible, every solution with at most one large prime divides C(T). This bound is theoretical and is generally much too large for direct enumeration.

## Lineage and provenance

- The [existing contribution](https://github.com/conjectures-io/conjectures-contribution/tree/main/contributions/erdos-479/58565ef80c487d7a1eb0dfa4a0bc3ba2dfc19c48cff8840fd012af3ed2721b8b) constructs solutions for k = 2^(2^t). The present reduction works outside the positive power-of-two family. It neither imports nor extends that construction.
- [The working report on 479](https://erdosproblemaday.com/report/479) records the odd-prime necessary condition, the single-odd-prime analysis, the known k = 3 example and related sources. These are credited background. The submitted delta is the formal two-way test, the uniform smooth-divisor statement and the reduction for arbitrary thresholds B. There is no informal priority claim.
- [McDaniel's negative-power cases and their formalization](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/479.lean) are outside the novelty claim. Elementary least-divisor and residue-list techniques also appear in our [936 submission](https://github.com/conjectures-io/conjectures-contribution/pull/200). No result from it is needed.
- OpenAI Codex developed the standalone Lean file and documentation. A separate Python replay compared the factor test with direct modular exponentiation for 1 ≤ n ≤ 5000 and −32 ≤ k ≤ 32. All proof obligations in this file are checked in Lean using Init alone.
