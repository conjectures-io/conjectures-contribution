# Sources and scope

For every positive integer k, the theorem `Contribution.Erdos885ThreeDifferences.three_intersection_ncard` produces k distinct positive integers whose factor-difference sets have at least three common members. The companion theorem `arbitrarily_many_rows_three_differences` supplies three strictly increasing positive differences as witnesses. The differences may depend on k. The full problem asks for k common differences.

The construction starts with (A,B,C,H) = (23,31,41,12), satisfying B² − A² = 3H² and C² − A² = 8H². A polynomial recurrence preserves both identities. At each step the first numerator remains odd and the denominator gains exactly one factor of two. This distinguishes all squared first coordinates. Clear the denominators of k+1 rows and subtract the least squared first coordinate to obtain k positive rows. All three common differences follow from the same square-gap identities.

The statement uses the official definition `Erdos885.factorDifferenceSet`. The recurrence and its Lean proof were developed in the contributor's Erdős 885 project with OpenAI Codex. Mathlib supplies the finite-set, integer parity, polynomial identity, and set cardinality results.

- [Erdős problem 885, with references to Erdős and Rosenfeld, Jiménez-Urroz, and Bremner](https://www.erdosproblems.com/885).
- [Formal Conjectures source defining the factor-difference set](https://github.com/google-deepmind/formal-conjectures/blob/7d1a8c9912747679d0093f6d1216420c33ee5ffa/FormalConjectures/ErdosProblems/885.lean).
- [The published numerical cases for two, three, and four rows](https://github.com/conjectures-io/conjectures-contribution/tree/main/contributions/erdos-885/16df9638486a95a377f425d33c8386ad4946a9414e78a15171448ba622a210f7). The recurrence above gives an independent proof for unbounded row count.
