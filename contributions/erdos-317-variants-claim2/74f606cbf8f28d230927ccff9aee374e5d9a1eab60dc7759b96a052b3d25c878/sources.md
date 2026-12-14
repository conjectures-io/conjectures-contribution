# Isolating failures of the strict harmonic bound

This is a partial result for [Erdős 317, second question](https://conjectures.io/problems/erdos317-erdos-317-variants-claim2). Let L(n) be the least common multiple of 1 through n. A failure at n is a nonzero signed sum of the reciprocals of those integers, with coefficients in {−1,0,1}, whose absolute value is at most 1/L(n). Multiplying by L(n) shows it must attain equality. The assertion that all sufficiently large n avoid equality remains open here.

## How to use the results

All names below are in `Contribution.HarmonicSpacing`. The definition `StrictAt n` is the proposition under the eventual quantifier in the pinned question.

* `residue` is a single-index certificate. One prime p in (n/2,n] for which (L(n)/p)² differs from 1 modulo p proves strictness for **every** sign pattern. For example, at n = 5 take p = 5. The residue of 12² is 4. At n = 4 the sum 1/2 − 1/3 − 1/4 attains the bound.
* `separated` says that for m ≥ 16384, any two failures at n ≤ m with 256(m−n) ≤ m have identical LCMs. This restricts any proposed infinite family of failures.
* `distinct_levels` counts at most 256 different LCMs of failing indices in [x,2x) for x ≥ 16384. It counts LCMs, so one must still account for several indices with the same LCM.
* `runs` gives an unconditional block of at least floor(x/1536) consecutive successes between x/4 and x for every integer x ≥ 49152.
* `failure_count` accepts a prime p ≤ m with d(m−p) < m at each m ≥ r, where r ≥ max(d,16384). It bounds d times the number of failures up to x by 512x + dr. Applying `density_zero` with such a hypothesis for every fixed natural d gives density zero. This input is an explicit hypothesis in Lean. The prime number theorem supplies it mathematically. For example [Baker, Harman and Pintz, Theorem 1](https://www.cs.umd.edu/~gasarch/BLOGPAPERS/BakerHarmanPintz.pdf#page=1) gives m−p ≤ m^0.525 for all sufficiently large m. This implies d(m−p) < m for m > d^(1/0.475).

## Argument

If equality holds at n, only the term with denominator p can survive modulo p after clearing denominators for a prime n/2 < p ≤ n. This gives the squared residue. For two failures n ≤ m ≤ 2n at different LCM levels put R = L(m)/L(n). Every prime m/2 < p ≤ m divides R if p > n and divides R²−1 otherwise. Their product divides the positive integer R(R²−1). Also R divides the binomial coefficient C(m,n), since every prime power between n and m contributes a carry. Thus that product is at most C(m,n)³.

The central binomial estimate `high_product_lower` proves that the eighth power of the prime product exceeds 2^m. A single term in (256 + 1)^m shows C(m,n)^24 ≤ 2^m if 256(m−n) ≤ m. This contradiction gives the spacing result. Prime crossings now allow at most one side of a prime to contain a failure in the indicated windows. Bertrand's postulate gives the unconditional blocks. Shorter prime gaps control the number of indices at each exceptional level.

## Sources and lineage

The statement follows [Formal Conjectures, 317.lean](https://github.com/google-deepmind/formal-conjectures/blob/7d1a8c9912747679d0093f6d1216420c33ee5ffa/FormalConjectures/ErdosProblems/317.lean), Apache 2.0. The [problem page](https://www.erdosproblems.com/317) notes the weak inequality and the equality at 4. The upper estimate for the central binomial coefficient adapts the factor splitting in [Mathlib.NumberTheory.Bertrand](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/NumberTheory/Bertrand.lean) by Patrick Stevens and Bolton Bailey, Apache 2.0. Here the upper-half prime product is retained. Mathlib also supplies the prime factorization of L(n) and the binomial carry count.

The two-index obstruction, spacing and counting deductions are original work in this project. No parent contribution was used. Jacob Branch directed the work and used AI tools to assist with the mathematical argument, Lean formalization and checks. No historical priority is claimed.
