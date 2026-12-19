# Erdős 936 · Simple prime factors of n! + 1

[Prize](https://conjectures.io/problems/erdos936-erdos-936-variants-factorial-add-one) · [Pinned statement](https://github.com/conjectures-io/conjectures-tasks/blob/2a58149e6edb0f1dc15b32391f8c29fdd85e9db3/pool/tier-1/erdos-936-variants-factorial-add-one-formalized/source-metadata.json)

## Unconditional results

Write X = n! + 1, P for the product of primes up to n, R for rad(n! X), and S for the product of primes appearing exactly once in X. In the namespace `Contribution.FactorialShift`, `radical_square_dvd` proves rad(X)² divides X S, and `radical_factorial` identifies rad(n!) with P.

* `sharp_primorial` gives P⁴ ≤ n! for **every n ≥ 114**. The adjacent case `before_threshold` fails even with n! + 1 on the right. Eleven interval comparisons, a sieve initialized with the primes through 23, and the estimate P ≤ 4ⁿ from 692 on are checked in Lean.
* `powerful_exception` shows that a powerful X with n ≥ 114 forces R⁴ < X³. Indeed S = 1, so R⁴ ≤ P⁴ X² < X³. This is a threshold for the implication, not a claim that all solutions lie below 114.
* More generally `exceptional_of_small` proves that S^(k+1) ≤ X^k forces R^(4k+4) < X^(4k+3) whenever n ≥ 2·(4^(4k+4))². The result is converted to an explicit exceptional triple in `exceptional_triple`.

## Remaining input and use

`Exceptions ε` is the set of positive coprime abc triples with c > rad(abc)^(1+ε). All finiteness assumptions below are explicit arguments. This file does **not** establish abc.

1. `cutoff` takes any upper bound M on the third coordinates of Exceptions(1/3). It excludes powerful X as soon as n ≥ 114 and n! ≥ M.
2. `factorial_add_one_of_third` needs only finiteness of that one set. It proves the eventual statement requested in the task. `large_simple_prime` uses the same hypothesis to show that, for every fixed natural D, all sufficiently large n have a prime p > Dn dividing X exactly once. Otherwise S ≤ 4^(Dn) and R⁴ ≤ 4^((4+2D)n) X², which eventually places the triple in the same finite set.
3. `large_simple_part k` needs finiteness at ε = 1/(4k+3) and gives X^k < S^(k+1) eventually.
4. `factorial_add_one_of_abc` accepts the classical finiteness formulation directly. Its conclusion spells out the target's definition of powerful. The intended application in an environment containing both libraries is `Contribution.FactorialShift.factorial_add_one_of_abc OAI.NumberTheory.ABC.abc`. The affirmative target wraps the conclusion in `True ↔`.

The public OAI module is outside this repository's allowed import roots. No private dependency or assumed axiom is used. A separate local Lean test supplied the **statement** of the external theorem as a bound variable, with the exact source definitions of radical, Full, Powerful and EventuallyNotPowerful. The application typechecked against the affirmative target. The external proof itself was neither imported nor replayed. This is a partial contribution.

## Lineage

The [source problem](https://github.com/google-deepmind/formal-conjectures/blob/7d1a8c9912747679d0093f6d1216420c33ee5ffa/FormalConjectures/ErdosProblems/936.lean) uses [Nat.Powerful](https://github.com/google-deepmind/formal-conjectures/blob/7d1a8c9912747679d0093f6d1216420c33ee5ffa/FormalConjecturesForMathlib/Data/Nat/Full.lean). The external input matches [the public abc theorem](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/OAI/NumberTheory/ABC/Main.lean) and its [radical definition](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/OAI/NumberTheory/ABC/Basic.lean).

The recent [Brocard paper](https://hexagonmath.org/pdf/2612.02373v1) and [work on simple prime divisors](https://hexagonmath.org/pdf/2612.03045v1) motivated this approach. Their spectral arguments are not used or claimed here. The contribution is the factorial-specific Lean reduction, finite threshold and large-factor consequences. No claim of priority for the general abc argument is intended.

No existing contribution was listed for this target at preparation. Developed with OpenAI Codex. Checked with Lean 4.33.1 and Mathlib 0df444a360eaa60ab8c11dca51a86af692955474. Separate Python checks covered the eleven blocks, the primorial comparison through 2,000 and radical-square divisibility for the first 100,000 positive integers.
