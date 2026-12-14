# A constructive lower bound for Erdős 400(i)

Fix an integer k ≥ 2. Write g(k,n) for the largest excess over n of the sum of k nonnegative integers whose factorial product divides n!. This is a partial result for [the summatory question](https://conjectures.io/problems/erdos400-erdos-400-parts-i). Convergence of the normalized sum remains open here.

## How to use the proof

All declarations are in `Contribution.Erdos400Sharp`. Logs of real numbers are natural. Put L = floor(log₂ x) and m = k−1. For L ≥ max(2⁴⁰,m), `linear_remainder` gives

    (0.489 m / log 2) x log x ≤ ∑_{1 ≤ n ≤ x} g(k,n) + 3 m x.

Thus `eventual_below hk hc` proves a lower bound of c x log x for every sufficiently large x when hk proves k ≥ 2 and hc proves c < 0.489 m / log 2. The threshold in the explicit estimate is very large. A person trying to prove convergence can use this to rule out zero as a limit.

The same counting argument gives local control. For **every** subset S of the integers from 1 to x, `lower_on_subset` gives

    |S| m floor(489 L / 1000) ≤ ∑_{n ∈ S} g(k,n) + m x.

In particular S may depend on the values of g. For a smaller exceptional set use `density_lower` directly. For each nonnegative integer z with 17600000 z² ≤ L, at most 5x/(8192 L 2^z) inputs fall below m floor(489 L / 1000). At z = 0 the total possible deficit on any S is at most m x. The two floor operations cost at most 2m per input. These estimates give the linear remainder above.

## Construction

For gain r, split n into u+r and n−u. The split works exactly when the product (u+1)⋯(u+r) divides the binomial coefficient n choose u. The proof counts bad pairs (n,u) before choosing u.

* At small primes, `split_dvd` compares the cost of (n+1)⋯(n+r) with the number of carries in adding u+r and n−u. A weighted two-state count controls the lower tail of that number. The two states track the incoming carry.
* A large prime can obstruct divisibility only if it divides both products of r consecutive integers. Counting pairs of multiples and summing an elementary telescoping bound handles them together with the small primes in `bad_le`.
* Mark each n with too many bad choices. At an unmarked input, `next_split` finds a good u for which n−u is unmarked too. The same bound on the bad pairs therefore suffices at all m steps of `iterate`. All prime tests apply to the same tuple.

For example, split 10 into 6 and 6, then split the second 6 into 3 and 5. This gives 6!3!5! dividing 10!, with gain four. Replacing 5 by 6 breaks divisibility. Both checks are in the file.

## Sources and scope

The definition of g and its elementary boundedness proof follow the [Formal Conjectures authors](https://github.com/google-deepmind/formal-conjectures/blob/7d1a8c9912747679d0093f6d1216420c33ee5ffa/FormalConjectures/ErdosProblems/400.lean), Apache 2.0, as pinned by this pool. The source retains that notice. Mathlib supplies factorial valuations and results on binomial coefficients.

[Eric Li, Theorem 1.1](https://arxiv.org/pdf/2606.23661v2#page=1) gives a stronger numerical lower coefficient analytically. See also [Cinna Davis and OpenAI Codex on the two-factor case and further bounds](https://itsdavis.com/solved-conjectures/results/erdos-400-factorial-excess/). This contribution supplies an elementary formal construction and quantitative estimates. It uses neither of those results as an assumption. There is no claim of numerical priority.

The separate [upper-bound submission](https://github.com/conjectures-io/conjectures-contribution/pull/187) limits the excess of arbitrary admissible tuples. This file constructs tuples from scratch. It uses no upper-bound declaration or argument from that submission. Both take their definition of g from the same pinned problem. Jacob Branch directed this project and used AI tools for the mathematical argument, Lean formalization and checks.
