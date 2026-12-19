# Erdős 936 · Forced odd extensions for the plus sign

## Target and interface

The [pinned task](https://github.com/conjectures-io/conjectures-tasks/blob/2a58149e6edb0f1dc15b32391f8c29fdd85e9db3/pool/tier-1/erdos-936-variants-two-pow-add-one-formalized/source-metadata.json) asks whether 2^n + 1 is powerful for only finitely many n. See [the problem](https://conjectures.io/problems/erdos936-erdos-936-variants-two-pow-add-one) and [Formal Conjectures](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/936.lean).

The standalone namespace `Contribution.PlusClosure` writes A(n) = 2^n + 1. `Full` means that every prime divisor divides to at least the second power. We use the elementary divisor definition of primality. Since A(n) is positive, the prime factors in the pinned definition are precisely those divisors. `EventuallyFails` is an explicit upper bound on all exceptional indices. The script uses Init alone and does not import or bridge the task's Mathlib definitions.

## How a solver can use this

Start at any positive d. When a prime p divides A(d) exactly once, replace d by dp. Repeat with any available prime. A completed path ends at a powerful term. This process need not be efficient.

* `lifting` shows that p divides A(dk) for every odd k, with p² dividing it exactly when p divides k. Therefore `path_forces` makes **every** visited index a divisor of **every** powerful odd multiple of the starting index.
* `completion` proves that, given any powerful odd extension, every partial path can be completed. Every step strictly increases the index within a bounded set of divisors. `unique_stop` identifies one terminal exponent independent of choices. It is the least powerful odd extension and divides all others. Separately, `gcd_closed` shows that within any layer of equal 2-adic valuation, the gcd of two exceptional indices is exceptional.
* `seed_criterion` gives a two-way reduction. Eventual failure is equivalent to unbounded reachable indices from every sufficiently large seed of the form p^j · 2^a, where p is prime, j ≥ 1 and a ≥ 0. Pure powers of two are allowed. For the reverse direction, every prime power dividing an exceptional n extends to one of these seeds by taking the residual powers of two in n. Each such seed is bounded by the hypothesis, so n divides the factorial of the bound.
* For a negative answer it suffices to find arbitrarily large seeds with terminating paths. For the positive direction the missing global step is to prove escape uniformly on all sufficiently large seeds. No such escape theorem is assumed or claimed.

## Certified applications

**Even n.** `even_layers` gives the alternative 2^20 ∣ n or n ≥ 1,048,592. In particular `even_exclusion` rules out every positive even n below 1,048,576. For valuation one the forced indices begin 2, 10, 410, 4,169,290. For valuations two and three use 4 → 68 → 68·354689 and 8 → 2056 → 2056·346637541139803649. At valuations four through nineteen a single suitable Fermat-number divisor already suffices.

**Odd n.** The first forced factor is 3. `odd_chain` proves that each prime r ≤ 500 dividing n/3 forces a strictly larger prime divisor of n/3. The table gives one simple divisor of A(3r) for every odd prime in that interval. Thus `odd_large_prime` forces 3p ∣ n with p ≥ 503 prime unless n = 3. This applies at arbitrary heights and with arbitrary multiplicities. `initial_segment` shows that 3 is the only positive exceptional index below 1509.

The finite part checks 118 simple divisors. The primality certificates use trial division for small primes and Lucas' criterion with recursively certified factorizations of p−1 for larger primes. Repeated squaring checks the residues. All verifiers and data are in the Lean file.

## Sources and prior work

* The [published parent](https://github.com/conjectures-io/conjectures-contribution/tree/main/contributions/erdos-936-variants-two-pow-add-one/45d3bef7758b641dc62d31ebcbe26d4c14ed0736363d407bed1efc1d90f7bd46) handles fixed residue classes using 3 and 5. We credit that starting point. The submitted delta is the iterable rule for arbitrary simple divisors, its termination and gcd theory, the seed equivalence and the certified applications beyond the parent.
* [Erdős Problem a Day](https://www.erdosproblemaday.com/report/936) discusses the valuation obstruction and finite checks. There is no claim of priority for lifting or a numerical record. The related [minus-sign submission #200](https://github.com/conjectures-io/conjectures-contribution/pull/200) uses a different descent for a distinct reward target. Period and elementary divisor arguments were adapted from that work and [#203](https://github.com/conjectures-io/conjectures-contribution/pull/203) and [#204](https://github.com/conjectures-io/conjectures-contribution/pull/204). No separate credit for those helpers is requested.
* Candidate factors were taken or selected from the [Cunningham Project](https://homes.cerias.purdue.edu/~ssw/cun/index.html), [OEIS A093179](https://oeis.org/A093179) and [FactorDB's entry for 2^2056+1](https://factordb.com/index.php?id=1000000000012152080), and by direct computation. SymPy assisted in certificate generation. No external primality or divisibility result is trusted by the proof.
* Developed using OpenAI Codex and Lean 4.33.1. A separate Python verifier read the certificate data, checked 254 primes and all 118 simple divisors, then checked all 524,287 positive even exponents below 2^20 and 754 positive odd exponents below 1509 using modular powers.
