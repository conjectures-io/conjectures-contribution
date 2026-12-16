# Distinct prime powers and pairs of terms at ratio four

This is a partial proof toward a negative answer to [Erdős #686, ratio four](https://conjectures.io/problems/erdos686-erdos-686-variants-four). It leaves the existence question open. The standalone file imports only Mathlib.

## Main results

For $k\ge2$, $n\ge0$, $d\ge k$, suppose $F_k(n+d)=4F_k(n)$ where $F_k(x)=\prod_{i=1}^k(x+i)$. Put
$$
 W=k\binom{n+k}{k},\quad B=\lfloor3k^2d/2\rfloor,\quad
 Q_p=p^{v_p(W)}\quad(p\mid W).
$$
Write $\omega(W)$ for the number of distinct prime divisors. The main namespace is `Contribution.Erdos686Joint`.

1. **Every length and gap.** `joint_bound` proves $W^2\le B^{\omega(W)}$. There is no upper bound hypothesis on any of the parameters. The inequality includes the exceptional aligned configurations where a pair of matched divisors could have product greater than $B$.
2. **Individual pairs.** A match is a divisor of both $n+i$ and $n+d+j$ with $1\le i,j\le k$. `pair_bound` proves $qr\le B$ for any two coprime matches when $3\le k\le1000$ and $n>3\cdot10^{13}$. `power_pair` applies the result to distinct full prime powers in $W$. This part uses a separate family of 998 rational certificates.
3. **Large powers and distinct positions.** Let $A$ count the primes $p\mid W$ with $Q_p>k$. Let $E$ count all ordered position pairs $(i,j)\in[1,k]^2$ with $\gcd(n+i,n+d+j)>k$. Then `active_bound` and `links_bound` prove, for $k\ge8$, $d\ge\max(k^2,288)$,
$$
 d^{2k}\le144^k B^A,\qquad d^{2k}\le144^k B^E.
$$
In particular, if $d>216k^2$ then $A>k$ and $E>k$ by `active_gt_length` and `links_gt_length`. The latter counts each pair only once regardless of how many prime factors it carries. The condition $Q_p>k$ concerns the whole power. It can hold for small primes.
4. **Quantifying a shortfall.** For the same size assumptions, if $A+r\le2k$, `deficit` gives $d^r\le144^k(2k^2)^{2k-r}$. This is an upper bound on the gap conditional on a sparse factorization.
5. **A forced subgraph.** For $k\ge8$ and $d>144^k(2k^2)^{2k-1}$, `twice_length` gives $E\ge2k$. Regard the two blocks as two disjoint sets of vertices. Join positions with gcd above $k$. The graph has at least as many edges as vertices. Deleting any edge at a vertex of degree one reduces the number of used vertices by at least one, so this procedure cannot delete all edges. The theorem `forced_core` returns a nonempty subset of pairs in which every used row and column occurs at least twice. This is the form useful in a later cycle argument.

A use site with `hk : 8 ≤ k`, `hd : k ≤ d`, `h` the rational ratio at offsets `n+d,n`, and `hg : 216*k^2 < d` is

```lean
have htotal := Contribution.Erdos686Joint.joint_bound (by omega : 2 ≤ k) hd h
have hpositions := Contribution.Erdos686Joint.links_gt_length hk hd h hg
```

## Proof mechanism

The carry count for binomial coefficients supplies a lower term divisible by $Q_p$. Including the factor $k$ accounts for the first $v_p(k)$ levels. The ratio equation transfers the divisibility to an upper term. Each matching divisor divides $d+j-i$.

If a product $qr$ exceeds $B$, it divides the determinant of the corresponding pairs of terms. Under $k^2\le n,d$ the absolute determinant is smaller than $qr$, hence it is zero. Comparing the spacings gives a rigid alternative. Relative to a fixed match at $(i,j)$, any such partner divides one of two neighboring differences, selected by the half of the block containing $i$. The proof uses the elementary centered estimates and the second-order binomial inequality. The cases where $d<k^2$ for $k\ge8$ are settled directly by $(d+k)^2\le B$.

For a family of pairwise coprime matched factors with product $P$, choose a maximum $Q$. Put a factor $f$ in the first group when $Qf>B$. Every factor in that group divides the same product of two neighboring differences, including $Q$ itself if selected. Coprimality puts the entire group product $U$ below or equal to $(d+k)^2$. When $P\ge(d+k)^4$, we have $U^2\le P$.

The crucial step is `prod_sq_le_pow_card_split`. If the second group has at least as many factors, match the first group with distinct members of the second. Each pair costs at most $B$, and every unused factor has square at most $B$. Otherwise $U^2\le P$ places the first group product below or equal to the second group product, which suffices by counting. Thus $P^2\le B^s$ for $s$ factors. This argument works with composite factors as well, as stated by `packed_bound`.

The full product satisfies $kd^k\le3^kW$. For $k\ge8$ and $d\ge k^2$ it is large enough for the split. For $k\le7$ the file checks the relevant smaller cases directly and then uses the individual pair result. For the refined inequalities, the product of the discarded prime powers divides $\operatorname{lcm}(1,\ldots,k)\le4^k$. The retained product is at least $(d/12)^k$, sufficient when $k\ge8$ and $d\ge\max(k^2,288)$. To count distinct positions, group the retained powers by their matched pair of indices before applying the same split.

## Removing the exceptional pair in a specified range

The file checks neighboring Farey fractions $a/b,c/e$ around $4^{1/k}$, with determinant one, denominator sum exceeding 1000 and a margin greater than $10^{-10}$ on both sides. At $n>3\cdot10^{13}$ the margin absorbs any displacement of the two indices within the blocks. Hence every reduced cross-block denominator exceeds 1000. An aligned pair of coprime matches with product above $B$ would instead give a reduced denominator at most $k$ by the integer spacing relation. This contradiction proves `pair_bound`. Each bracket and the entire length coverage are checked with `decide +kernel`. No external search result is a hypothesis.

## Lineage and provenance

The published parent is [PR #195](https://github.com/conjectures-io/conjectures-contribution/pull/195), ID `b1fbabb3e03946e1ab338cbdd79e8b2c324c1c2da696e272f464aae3568c19ed`. The centered product comparison, short continued-fraction certificates, Kummer-style carry arguments, factorial estimates and lcm method build on that contribution. Only its lengths 2 through 7 are needed here. Its own lineage includes [PR #184](https://github.com/conjectures-io/conjectures-contribution/pull/184).

This file also integrates the author's unpublished matched-divisor analysis and earlier rational-interval work for ratio four. Those drafts did not establish the all-length product bound or the grouped position inequalities. The earlier intervals used a much larger offset threshold to obtain a much larger denominator. The new intervals are chosen to exclude the exceptional alignment at smaller offsets. The proofs are included here so no unpublished dependency is needed. If those local drafts are published separately, the lineage must be updated before submission.

[Yi Yu's gap preprint](https://aixiv.online/abs/2612.01971) gives relevant asymptotic context. Its conclusion and any proposed analytic extensions are outside the Lean argument. OpenAI Codex assisted with the mathematical analysis, implementation, interval generation and tests. Python proposed rational data and assembled the file. The Lean kernel verifies the arithmetic used by the theorems.
