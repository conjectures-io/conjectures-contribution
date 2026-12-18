# Erdős 406 · Forced transitions and exact counts for the one-two sieve

## Target and use

The [pinned one-two variant](https://github.com/google-deepmind/formal-conjectures/blob/6a786f997e18e8f095762a2830d191b7e25e505e/FormalConjectures/ErdosProblems/406.lean) asks whether 2^15 is the greatest power of two with no zero in its ternary expansion. The [platform target](https://conjectures.io/problems/erdos406-erdos-406-variants-one-two) remains open. This proof restricts the shape, spacing and number of possible counterexamples.

The script uses only Init. In `Contribution.TernaryTransitions`, `Clean x` means that at each i with 3^i ≤ x the digit x / 3^i % 3 is nonzero. This is the right side of the parent's `Contribution.Erdos406OneTwo.digits_subset_one_two_iff`. The parent also reduces the target to excluding such exponents n ≥ 16. A solver with the parent available can therefore pass its forward implication directly to `candidate`. No sibling file is needed to compile this script.

For n ≥ 16, given `hc : Clean (2^n)` and `hn : 16 ≤ n`, the expression `candidate hn hc` supplies all five conditions below.

- There is a two-digit window 12, written in ordinary most-significant-digit-first ternary.
- There is a window 21.
- The preceding power has a zero digit.
- The following power has a zero digit.
- The exponent passes every low-digit sieve of depth m+1 with 2m ≤ n.

The first two hold already from exponent four. A search by runs can discard both families having at most one change of digit. For a direct example of the counting interface, `sample_bound` proves at most 1,048,576 actual zero-free powers in any interval of 2,324,522,934 consecutive exponents starting at a ≥ 38.

## Transition argument

Put x = 2^n. A missing 12 forces the high digits to be twos and the low digits to be ones. A missing 21 reverses these roles. In the two cases, `shape12` and `shape21` respectively give k ≤ m and

- 2x + 3^k + 1 = 2·3^m,
- 2x + 2 = 3^m + 3^k.

For n ≥ 4, reduction modulo 8 forces both m and k even. If k ≥ 3, the equations imply that 2^(n+1) or 2^n respectively is −1 modulo 27. In either case the same power is −1 modulo 19 by the order-18 check in `transfer`. This would make 3^k congruent to 2·3^m or to −3^m modulo 19. Both are impossible since the two powers of three are squares and neither 2 nor −1 is a square modulo 19.

For k = 0, the remaining equation 2^b + 1 = 3^m with b ≥ 4 is impossible modulo 16 and 5 together. For k = 2, the first shape fails modulo 16. The second yields 2^(n+1) − 3^m = 7 with n+1 even by reduction modulo 3. The gap between those squares is too small. Finally, doubling a window 12 gives a zero at its high position for either incoming carry. The lemma `double_zero` identifies that position explicitly.

## Exact count at every depth

Define P = 2·3^m. The elementary identity `lift` gives 2^P = 1 + c·3^(m+1) with c ≡ 1 modulo 3. Thus shifting by P fixes the lowest m+1 digits and advances the next digit by the same nonzero amount modulo 3 at each step. In `two_of_three`, a surviving exponent has exactly two surviving lifts among n, n+P and n+2P. A failed prefix has none.

`lifted_hits` sums this identity across an arbitrary interval, and `exact_hits` proves exactly 2^(m+1) low-digit survivors in [a,a+P) for every a and m. This includes truncated tests on short powers in which implicit leading zeros cause rejection. For the true count, `actual_bound` adds at most max(2m−a,0) to account for all such short powers. The actual count is defined using the indicator of Clean. No independence assumption on digits is used.

## Lineage and limits

- [Parent 55f755c7637d](https://github.com/conjectures-io/conjectures-contribution/tree/main/contributions/erdos-406-variants-one-two/55f755c7637d39f7508b20f872dd0c3ff56ff412161e42b7e4a95ac4287b5fcd) gives the positional bridge and a periodic sieve. It verifies the count at depths 1 through 5 and explicitly anticipates the general count. Credit here is for the formal proof at every depth and starting point, the lift identity for subintervals, the actual-count bound and the independent transition and isolation theorems.
- [Robert I. Saye, On two conjectures concerning the ternary digits of powers of two](https://arxiv.org/abs/2202.13256) gives the computational background. [Related interval-counting work](https://www.erdosproblemaday.com/day/406-powers-of-two-ternary-counting-bound-lean-rebuilt) concerns the sibling missing-2 question. No claim of a search record, optimal asymptotic estimate or priority for informal mathematics is made.
- Original standalone Lean implementation and notes developed with OpenAI Codex. A separate Python check enumerated all 131,070 nonempty words on the two digits through length 16, checked the two shapes and carries, and counted translated sieve periods to depth 13. The Lean proofs rely on no Python data.
