# Erdős 11 · Counting the admissible cofactors

## What a solver can use

The [pinned target](https://github.com/conjectures-io/conjectures-tasks/blob/2a58149e6edb0f1dc15b32391f8c29fdd85e9db3/pool/tier-1/erdos-11-formalized/source-metadata.json) asks whether each odd n > 1 is a squarefree natural plus a power of two. See the [problem](https://conjectures.io/problems/erdos11-erdos-11) and [Formal Conjectures](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/11.lean).

In `Contribution.CofactorSieve` let L ≥ 4 with 2^(L−1) < n. Let M count indices 3 ≤ i < L having a prime p ≥ 11 with p² dividing n−2^i and Lp² < n. Each exponent counts once, even with several prime witnesses.

**`middle_necessary` proves that failure implies 253 L ≤ 420 M + 3420.** This works for any such prefix of an odd n. In particular, the leading necessary fraction is 253/420, about 60.24%, with an explicit finite loss of 3420/420 positions.

* `third_suffices` proves representation if 3 M ≤ L from L = 31 on.
* `half_suffices` proves representation if 2 M ≤ L from L = 80 on.
* `global_of_sparse_middle` accepts a base proof below 2^(B−1) and the strict reverse budget for binary lengths L ≥ B. For instance, B = 31 and the one-third bound would suffice. Both obligations remain open here.
* `obstruction_budget` allows independent choices of the start, length and threshold C. This lets a solver match the argument to a different estimate of middle obstructions.

The target interface uses n % 2 = 1 for oddness, the divisor definition of a natural prime, and d² ∣ k → d = 1 for squarefreeness. This is the natural-number unit condition. `Represented` includes exponent zero. The standalone file does not import Mathlib or prove a bridge to the pinned declarations.

## Where the improvement comes from

Start with w successive positions from s ≥ 3, with 2^(s+w−1) < n. Set aside every position where 9, 25 or 49 divides the remainder. These have spacings at least 6, 20 and 21 respectively. Set aside the middle positions defined with Cp² < n. Other positions of a counterexample have n−2^i = cp² with 0 < c < C and p ≥ 11 prime.

The usual pool c ≡ n mod 8 can be thinned before applying the at-most-two bound.

1. Since p² ≡ 1 mod 3 and 2^i is nonzero mod 3, necessarily c ≢ n mod 3.
2. Since the small squares were set aside, neither 9 nor 25 divides c.
3. When 3 divides n, the first condition deletes fewer additional classes, but then 9 cannot block any position. This saving is retained in the separate branch.

For 3 not dividing n, exactly 120 of 1800 residues survive. In the other case 144 survive. `lane_bound` uses a kernel-checked finite recurrence with 24 units of slack at the period boundary, and induction to cover every prefix. It bounds 15 times the number of admissible cofactors below C by C + 24 or 2C + 24 respectively. The second estimate intentionally sacrifices sharpness.

For the multiplicity bound, if i < j < k give the same odd cofactor and decreasing odd roots p > q > r, the first pair gives 2(q+r) < 2^j. But 2^j divides (q−r)(q+r) and one factor is exactly 2 modulo 4. Hence 2^j ≤ 2(q+r), a contradiction.

Combining these inequalities gives 309w ≤ 420M + 56C + 2493 or, in the second branch, 379w ≤ 420M + 112C + 2143. Taking s = 3, w = L−3 and C = L yields the stated uniform bound.

## Provenance and novelty

* The [published parent](https://github.com/conjectures-io/conjectures-contribution/tree/main/contributions/erdos-11/9912bf43713402fa030c83358b48a3fe22041358846f121c30389f4e1775d74a) removes the squarefree summand as an independent unknown. We use that viewpoint to pass from failure to square divisors.
* The essential comparison is Dom1W1ns' [pending PR #140](https://github.com/conjectures-io/conjectures-contribution/pull/140) at [b278b53](https://github.com/Dom1W1ns/conjectures-contribution/commit/b278b53de4cee0c51e21b3b562857bfebe66b1bc). It is absent from the published parent registry at preparation time. Its notes give the cofactor method, the modulo-eight constraint, the middle set, the inequality 17 L ≤ 35 M + 253 and the one-third test from L = 48. All of that is credited prior work. The present proof was independently implemented using Init. The new contribution is the joint residue sieve with explicit prefix control, the split budgets and their stronger consequences. No credit is claimed for the underlying two-root bound or small-prime spacings.
* [Hercher](https://arxiv.org/abs/2411.01964) reports numerical verification through 2^50. [Work on the 7 modulo 36 case](https://arxiv.org/abs/2610.07214) discusses local separation. Neither is used as a proof input. No numerical record is claimed.
* Developed with OpenAI Codex using Lean 4.33.1. Auxiliary elementary divisibility arguments also occur in our other contributions. A separate Python replay checked all 12 odd classes modulo 24 over a period, 524,272 finite window and threshold combinations and 200,000 rounding cases. The entire proof, including the finite recurrence, is in the Lean script.
