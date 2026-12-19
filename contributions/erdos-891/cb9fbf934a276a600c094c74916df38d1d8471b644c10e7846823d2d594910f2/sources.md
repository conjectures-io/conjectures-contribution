# Erdős 891 · Sparse enumeration and two certified cutoffs

## Result and scope

The [pinned task](https://github.com/conjectures-io/conjectures-tasks/blob/2a58149e6edb0f1dc15b32391f8c29fdd85e9db3/pool/tier-1/erdos-891-formalized/source-metadata.json) asks whether, for each fixed k ≥ 2, every sufficiently late interval of length P equal to the product of the first k primes contains a number with more than k distinct prime divisors. See [Conjectures.io](https://conjectures.io/problems/erdos891-erdos-891) and [Formal Conjectures](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/891.lean).

In the standalone namespace `Contribution.SmoothWindows`, `Has t m` exhibits a list of t distinct prime divisors of m. For positive m this means that its count of distinct prime factors is at least t. The definition of primality is the elementary divisor test. `Good k w n` uses precisely the half-open interval [n,n+w). The file uses Init and does not include the Mathlib bridge to the indexed primes, Finset or ArithmeticFunction.

| k | Length | Last bad start in the certified range | All starts proved good |
|---|---|---|---|
| 2 | 6 | 4372 by `last2` | 4373 ≤ n ≤ 10^42 by `six` |
| 3 | 30 | 8615 by `last3` | 8616 ≤ n ≤ 10^30 by `thirty` |

The endpoints refer to starting positions. These theorems do not claim that the two exhibited failures are the last ones over all natural numbers.

## Reusable results for arbitrary k

Take any duplicate-free list ps of k primes, with product P. A bad positive start has a multiple r of P in its interval. By `support_of_failure` every prime divisor of r belongs to ps. Otherwise those k primes and the additional divisor already certify a good window.

For n + P ≤ 2^e, `enumerate` and `candidate_complete` put every bad start in the explicit list `candidates ps e`. It is built by enumerating the exponents 0 through e−1 for each base, then subtracting every possible offset. `candidate_count` gives its exact length P e^k, including repetitions. `bad_count` bounds the number of distinct bad starts in this entire range by the same expression. This gives any fixed-k solver a sparse list with provable coverage and a quantitative upper bound, even without knowing the eventual cutoff.

## All-height reduction at k = 2 and 3

`bracket_iff` characterizes simultaneous success for every window containing r ≥ P. It suffices and is necessary to have witnesses at r−i and r+j with i+j ≤ P, allowing zero distances. For necessity, start at the window beginning at r. If a right witness at distance j is positive, move to the window ending immediately before that witness. Success there gives either an adequate left witness or a smaller j. Strong induction finishes the argument.

By `eventual_iff` the remaining task at each of k = 2 and 3 is exactly eventual existence of these brackets at smooth multiples with every base exponent positive. An analytic proof can now focus on these exponent vectors. To refute a fixed case, it is enough to find unbounded smooth multiples without brackets.

## How the finite certificate is checked

* `center` indexes r by the exponents of 2, 3 and optionally 5, each shifted up by one. Columns increase the exponent of 2. Layers increase that of 3. Exact terminal comparisons prove that nothing above a stored row or layer can contribute below the cutoff, including the final P−1 positions.
* A pair covers all possible offsets around r. For k = 2 each side uses 3 distance bits followed by two 8-bit dictionary indices. For k = 3 it uses 5 distance bits and three 7-bit indices. The dictionaries hold 48-bit and 18-bit integers respectively, least significant entry first. For each exponent of 2 the left side precedes the right in the packed integer, starting at the low bits.
* `split_sound` requires each selected integer to be a nonunit divisor coprime to the quotient. The final residual must exceed one. `add_factor` extracts a fresh prime each time. The kernel does not trust the dictionary, a factorization library, primality labels on the selected integers, or the generator's search limits.
* At the boundary centers 4374 and 8640 the first good windows use 4378 and 8645 respectively. The last bad windows have separate prime-support certificates for every entry.

## Lineage and checks

The [Erdős Problem a Day working report](https://www.erdosproblemaday.com/report/891) supplies the smooth-center observation, the bracketing idea, coprime certificates, and the candidate last bad starts. Its displayed ranges end at 10^30 and 10^12 respectively. The present work formalizes these reductions, proves an explicit list-size theorem and certifies upper endpoints larger by factors of 10^12 and 10^18. No priority claim for the underlying ideas or the two last bad examples is intended.

No prior entry was listed in the published target index at preparation. Elementary prime-divisor and factor-stripping code was adapted from our [Erdős 458 submission](https://github.com/conjectures-io/conjectures-contribution/pull/204). No credit is sought again for those helpers.

Developed with OpenAI Codex, Lean 4.33.1, Python and SymPy. A separate standard-library replay enumerated smooth multiples by a multiplicative search, decoded the submitted certificates, checked 5,990 and 41,530 pairs respectively, tested 1,281,840 window positions around those pairs, and verified both boundary cases and the two failures. Only the Lean script is needed to check the theorems.
