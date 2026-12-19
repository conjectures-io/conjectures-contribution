# Pollock's tetrahedral problem · A sharp local theorem and regular lifts

The [pinned task](https://github.com/conjectures-io/conjectures-tasks/blob/2a58149e6edb0f1dc15b32391f8c29fdd85e9db3/pool/tier-1/wikipedia-pollocksconjecture-pollock-tetrahedral-formalized/source-metadata.json) asks for exact equality with five natural tetrahedral numbers, allowing zero. The [source definition](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/Wikipedia/PollocksConjecture.lean) is T(i) = i(i+1)(i+2)/6. This standalone Init file uses that same formula in `Contribution.PollockLocal`. The five terms are written out in order.

## What this settles

* `two_terms` proves that for every m > 0 and every n, there are i,j < 6m with T(i)+T(j) congruent to n modulo m. This is optimal as a uniform number of terms for congruences. By `one_term_fails`, residue 2 modulo 5 is missed by every single T(i).
* `complete_three` allows any first three indices a,b,c. Write I(x) = max(0,6x−1). The completing indices I(x),I(y) have x,y < m, with 108x²−1 nonzero modulo every prime dividing m. This last condition is `Regular m x`.
* `lift_completion` takes **any** such regular solution modulo s and any positive multiple m of s. It returns a regular solution modulo m reducing to the original parameter pair modulo s.
* `many_completions` gives an entire family when every prime of m already divides s. For any fixed a,b,c, there are x,y < s such that each parameter y+s·t with 0 ≤ t < m/s admits a regular partner u < m congruent to x modulo s.
* `power_family` specializes this to m = s^(k+1) for any positive base s. For instance, with s = 5 and k = 3, each triple has at least 125 choices of the fifth parameter modulo 625. They are distinct even as natural indices because I is strictly increasing. Taking the first three indices below m gives at least m³·s^k ordered five-index tuples in the box [0,6m)^5 satisfying the congruence. The formal conclusion gives the indexed witnesses directly. This count is an immediate consequence.

A solver can discard a search for a congruence obstruction, even with three fixed terms, or use the family as a lower bound for local counts. The indices depend on the modulus. There is no bound here forcing the sum to equal n, and the passage from congruences to natural equality remains open.

## Proof outline

The identity `cubic_identity` replaces T(I(x)) by F(x) = 36x³−x. At primes 2 and 3 this is just −x. For p > 3, distinct inputs with F(x) = F(y) give a point on 3S²+D² = 1 with S = 3(x+y), D = 3(x−y). The map to the slope S/(1−D), with one exceptional point at D = 1, bounds the ordered collisions by p+1.

If n were missing from the sumset, the image and its reflection about n/2 would be disjoint. Choose one input per image value, with 0 representing 0. At least (p+1)/2 inputs are then unchosen. Each gives two ordered collisions with its representative. The pair (1/6,−1/6) supplies one more, since both are unchosen inputs above zero. This contradicts the bound.

At a critical first input x, the parameter −2x has the same value and derivative 3. For each new prime factor, choose a regular pair and combine the two parameters with their previous residues. For a repeated prime p dividing the old modulus q, an increment qz has square zero modulo pq. This lets the first parameter correct the entire error linearly, leaving the fifth parameter free within its old class. Induction on the larger modulus retains regularity and the prescribed reductions.

## Provenance and verification

The problem and definition come from the target above and [Conjectures.io](https://conjectures.io/problems/pollocksconjecture-pollock-tetrahedral). The [discussion of sums of two generalized tetrahedral numbers](https://vadim.sdsu.edu/maa-tetrahedral-v3.pdf) concerns exact representations, a different question. The conic count, elementary lifting argument and Lean formalization were developed for this submission with OpenAI Codex. No priority claim for the general methods is intended. The elementary prime-divisor helper is adapted from our [Erdős 891 submission](https://github.com/conjectures-io/conjectures-contribution/pull/207) and receives no separate credit here. The target index listed zero contributions at preparation.

Lean 4.33.1 checks the script with standard settings and reports only permitted axioms. A separate Python check tested all 12,502,500 residue targets for m from 1 through 5,000, then 11,520 compatible lifts and 418 small power families. The proof itself uses no external computation.
