# Erdős 376 · Large recurring gaps in the no-carry set

[Problem](https://www.erdosproblems.com/376) · [Pinned task](https://github.com/conjectures-io/conjectures-tasks/blob/2a58149e6edb0f1dc15b32391f8c29fdd85e9db3/pool/tier-1/erdos-376-formalized/source-metadata.json) · [Parent](https://github.com/conjectures-io/conjectures-contribution/tree/main/contributions/erdos-376/a05a639d5d692c2ddf81020ab928c84e6d7a04a9a71b765f8fc1dbba0e68f542)

## Results

Set A = 64·10^224 and B = 111·10^251. Their ratio B/A = 1.734375·10^27 exceeds 3^57. In `Contribution.CarryGaps`, `Gap d` excludes every no-carry index in [A·3^d, B·3^d). All endpoints and all exponent bounds are exact.

* `seed_gap` proves the exclusion at d = 0. The 1,181 rows are checked by Lean kernel reduction.
* `gap_count w N` gives a duplicate-free list of at least N/(35·10^70) exponents d below N such that `Gap (w*d)`. This holds for every fixed natural step w. Take w = 1 for ordinary exponents.
* `explicit_return w t` guarantees such a d between t and (35·10^70)t inclusive.
* `recurring_blocks w k` proves that for some finite M and every t, there is a d in [t,t+M] for which **all** the exponents w·d·r, 0 ≤ r ≤ k+1, give gaps. For w positive and d ≥ 58 these intervals are disjoint. The bound M is existential.
* `consecutive_jump` shows that if the solution set is unbounded, consecutive solutions a,b with b > 10^27 a occur past every threshold.
* `window_reduction` gives a bounded-width search on a logarithmic scale. For some fixed L, unboundedness is equivalent to finding a witness in [B·3^d,A·3^(d+L)) for arbitrarily large synchronized d. No existence of such witnesses is inferred from the excluded intervals.

## How to connect the parent

The parent contribution by Daryxx supplies the Kummer reduction. Its `centralBinom_coprime_105_iff_no_carries` uses three finite cutoffs. This standalone Init script has no sibling imports. Its `Good n` requires twice the remainder to be strictly less than the modulus at every positive power of each of 3,5,7.

To specialize `consecutive_jump` or `window_reduction`, take P(n) to mean that the central binomial coefficient is coprime to 105. The one input `∀ n, P n → Good n` follows by applying `good_of_prefix`. For a requested index i use the parent's forward implication with each cutoff b_p = max(i, Nat.log p (2*n)) + 1. Each j with 1 ≤ j < b_p belongs to the parent's Ico. Select the component for the requested base. This is the entire interface to Mathlib. The integration step is described here and the abstract implication is machine checked.

This extends the parent by giving a reusable obstruction and a restricted family of windows for the remaining infinitude problem. In particular, a strategy requiring a solution in every sufficiently late multiplicative interval of ratio 10^27 cannot work. The infinitude question remains open.

## Construction

Let H = 10^35. A synchronized d means that for each base p there is a power p^f with p^f/3^d in [H/(H+1),(H+1)/H]. A row (p,e,k) excludes the upper half of the k-th block of length p^e. To allow all synchronized dilations, increase the left endpoint by a factor (H+1)/H and decrease the right endpoint by its reciprocal. The checker uses integer cross-products. The lemma `step` forces a carry at p^(e+f) if a candidate falls inside the rescaled interval.

For each p in {5,7}, normalize 3^i by the largest power p^a ≤ 3^i. Color i by the two integer parts of H·3^i/p^a. There are at most 35H² colors. The difference of equally colored exponents is synchronized. Subtract the earliest representative of each color to cover every exponent by one of finitely many translates of the returns. Counting these translates proves the frequency bound. Tightening the tolerance and multiplying the ratios gives simultaneous returns along arbitrary finite progressions.

## Provenance and checks

The starting scale came from the [research.muzz.in draft](https://research.muzz.in/erdos-376/) reporting a gap from 10^226 to 10^253. The present interval extends beyond both endpoints. The [Erdős Problem a Day report](https://www.erdosproblemaday.com/report/376) discusses finite prefix searches. The present certificate was generated independently by a greedy search for overlapping, shrunken half-blocks, using exact arithmetic. The proof, the recurrence arguments and the generator were developed with OpenAI Codex. No priority claim for the general methods is intended.

Lean 4.33.1 checked the complete script with standard settings. A separate Python replay extracted the rows and verified the strict overlap of the rational intervals after sorting, tested the carry predicate against 3,001 exact central binomial coefficients and checked 16,000 color comparisons. Only the Lean file is needed to verify the theorems.
