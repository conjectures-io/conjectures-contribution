# Uniform constraints on any ratio-four witness

The [ratio-four target](https://conjectures.io/problems/erdos686-erdos-686-variants-four) asks for $k\ge 2$, $n\ge0$, $m\ge n+k$ with $F_k(m)=4F_k(n)$, where $F_k(x)=\prod_{i=1}^{k}(x+i)$. This standalone proof combines two arguments to give the unrestricted conclusion

$$n\ge 1132,\qquad k^3\le 27n.$$

The restrictions hold for every disjoint witness with no assumed upper bound on $k$, $m$ or $n$. For a fixed $n$, lengths need to be considered only up to $\lfloor\sqrt[3]{27n}\rfloor$. The remaining possibilities are further constrained below. Existence of a witness remains open.

## Direct use

Use the original target's length hypothesis `hk`, disjointness hypothesis `hm` and rational equality `h`.

```lean
obtain ⟨hn, hk3⟩ := Contribution.Erdos686FourGap.all_lengths hk hm h
obtain ⟨hgap, hcubic, hdiv⟩ :=
  Contribution.Erdos686FourGap.witness_obstructions hk hm h
rcases Contribution.Erdos686FourLattice.remaining_witness hk hm h with
  hlarge | ⟨hodd, hstart⟩
```

The first theorem combines the exact finite checks with a bound valid for arbitrarily large lengths. For $k\le30$ only odd $k$ with $n>10^{30}$ survive the finite checks. For $k\ge31$ the quadratic gap inequality gives $d=m-n\ge54$. If $d=54$, the inequalities $5kd\le 7(n+k+d)$ and $7k(n+1)\le80d(d+1)$ contradict each other. Thus $d\ge55$, forcing $7n\ge7923$ and $n\ge1132$. At $k=31$ this already gives $k^3\le27n$. For $k\ge32$, substitute $k=32+j$ into the sharper cubic inequality below and compare coefficients to get the same conclusion.

## The unrestricted gap argument

Put $d=m-n$. The theorem `Contribution.Erdos686FourGap.witness_obstructions` applies to **every** $k\ge 2$ and $m\ge n+k$ satisfying the rational equality in that target. It gives

$$
5k^2 \le 80(d+1)+14k,\qquad
25k^3+560\le 560n+862k+105k^2,
$$

$$
\binom{n+k}{k}\ \bigm|\ \operatorname{lcm}(d-k+1,\ldots,d+k-1).
$$

These checks can discard short gaps, small starting offsets and candidates that fail even one prime-power test. For instance, for $k=1000$ they force $d\ge 62{,}324$ and $n\ge 44{,}453{,}819$. No threshold or upper bound on the length or either offset is assumed. The restrictions leave infinitely many possible parameter values and the original question remains open here.

### Proof of the gap bounds

Write $B(x,k)=\binom{x+k}{k}$. Dividing the block product by $k!$ gives $B(x,k)$, so an integer ratio implies $B(n,k)\mid B(m,k)$.

1. **Transfer a prime power to one actual term.** Suppose $p^r\mid B(n,k)$ with $p$ prime and $r>0$. By Kummer's carry formula there are at least $r$ distinct positive levels $i$ with $p^i\le k\bmod p^i+n\bmod p^i$. Some level is at least $r$. Then $p^i-(n\bmod p^i)$ is between 1 and $k$, and adding it to $n$ gives a multiple of $p^r$. The lemma `hit` also handles $r=0$.
2. **Subtract the hits.** The same power divides $B(m,k)$, so it divides a difference strictly between $d-k$ and $d+k$. Taking maximal powers gives the exact lcm condition. The lemmas `difference_hit` and `stencil` apply to any integer multiplier.
3. **Bound a window lcm.** Write $L(w)=\operatorname{lcm}(1,\ldots,w)$. The lemma `cover` proves that every $z$ with $g<z\le g+w$ divides $L(w)B(g,w)$. For every level $i$ with $w<p^i$ and $p^i\mid z$, adding $w$ to $g$ causes a carry modulo $p^i$. The lower levels are covered by $L(w)$. Splitting $[1,w]$ at $\lceil w/2\rceil$ and using $\binom{w}{\lfloor w/2\rfloor}\le 2^{w-1}$ gives $L(w)\le 4^w$ by induction.
4. **Compare products.** Apply `cover` at $g=d-k$ and $w=2k$. Pair the $2k$ consecutive factors in $(2k)!B(d-k,2k)$ from opposite ends. Every pair is at most $d(d+1)$. Likewise the geometric mean of the $k$ factors of $(2k)!/k!$ is at least $\sqrt2\,k\ge 7k/5$ by pairing each term with its reflection. These comparisons and $k!B(n,k)\ge (n+1)^k$ give $7k(n+1)\le80d(d+1)$ in `sharp_offset_bound`.
5. **Use the multiplier.** Each termwise quotient is at least $(n+k+d)/(n+k)$, so $((n+k+d)/(n+k))^k\le 4$. Apply $\log x\le x-1$ to the reciprocal and $\log 4<7/5$ to obtain $5kd\le 7(n+k+d)$. Combining with step 4 and $d\ge k$ gives the quadratic gap bound. Eliminating $d$ using $(5k-7)d\le 7(n+k)$ gives the cubic offset bound. The file also provides the elementary estimate $kd\le2(n+k)$ by retaining the first three binomial terms.

## The finite-length argument

`no_ratio_four_even_le_thirty` excludes every even length from 2 through 30 for every disjoint pair, with no bound on either offset. Disjointness matters. At length 18 the overlapping pair $n=5,m=6$ has ratio four.

### How the finite proof works

1. **Center the blocks.** Let $X=2m+k+1$ and $Y=2n+k+1$. Four times the product of a factor and its reflected partner is the squared center minus the squared separation $t$. In particular $0\le t\le(k+1)^2$. Multiplying all these comparisons compares the squares of the two block products. This is `compare_blocks`. It also works in odd lengths because the middle factor pairs with itself.
2. **Use integer slopes.** Put $M=2N+k+1$, choose $Q\ge M^2$, and certify $p^k<4Q^k<(p+1)^k$ and $(p-Q)(k+1)^2\le QC$ with $p\ge Q>0$. For $n\le N$, `narrow_strip` gives $0<(p+1)Y-QX$ and $((p+1)Y-QX)Y<Q(C+1)$. The upper slope follows directly from pairwise comparison. For the other side, $QXY+QC\le pY^2$ would give $Q^2X^2+(p+Q)QC\le p^2Y^2$ by multiplying by $pY+QX$ and using $Y\le X$. That would reverse the product comparison. Passing to $p+1$ costs at most $Y^2\le Q$.
3. **Reduce to a small determinant.** For a denominator interval $b\le Y\le H$ choose $a/b$ with $|(p+1)b-Qa|H<Q$. The determinant $d=aY-bX$ then satisfies $0\le d$ and $(d-1)Y<b(C+1)$. For $u=\lfloor Y/b\rfloor\ge 1$ this gives $d\le\lfloor C/u\rfloor+1$. The Lean lemma is `small_determinant`.
4. **Recover and test the candidates.** Given a checked inverse $v$ of $a$ modulo $b$, the pair $(d,u)$ recovers $Y=(vd\bmod b)+bu$ and $X=(aY-d)/b$. The checker compares the actual integer products when the centers and disjointness are valid. The theorem `recover_centers` ensures that this enumeration includes the centers of every genuine solution. The list checker verifies coverage and every residual bound, inverse and row using `decide +kernel`. The output is the reusable theorem `finite_ratio`.

There are 1,056 denominator intervals and 72,958 pairs $(u,d)$ in the certificates across all lengths. The method is independent of the continued fraction algorithm used to suggest them. A reproducible recipe is to set $Q$ to the first power of ten strictly above $M^2$, set $p$ to the integer part of $Q\sqrt[k]{4}$ by integer binary search, and take $C=\lfloor(p-Q)(k+1)^2/Q\rfloor+1$. Use successive convergents of $(p+1)/Q$, each from its denominator to one less than the next denominator, truncated at $M$. Set $v=0$ when $b=1$. The certificates in the file give all the actual data.

### Removing the bound in every even length through 30

For each even $k$ from 4 through 30, take the polynomial part of the expansion of $\sqrt{F_k(n)}$ at infinity. Its coefficients are obtained by matching the top $k/2+1$ coefficients of the square to $F_k$, starting with leading coefficient 1. Clear the denominators with a positive integer $B$, call the resulting integer polynomial $A$, and set $E=A^2-B^2F_k$.

Lean verifies the exact polynomial identity for each length and proves $2E(n)<A(n)$ above its stated cutoff $N$ by shifting $n=N+s$ and comparing coefficients. A checked finite residue calculation establishes $A(n)\equiv q/2\pmod q$ for a suitable even $q$ at each length. Thus $A(m)\ne2A(n)$. Under the ratio-four hypothesis,

$$A(m)^2+4E(n)=(2A(n))^2+E(m).$$

If $A(m)<2A(n)$, the square gap is at least $2A(n)$, exceeding $4E(n)$. In the opposite direction it is at least $A(m)$, exceeding $E(m)$. This is `square_exclusion`. Length two uses the direct identity $(2n+3)^2=4F_2(n)+1$.

## Lineage and attribution

The direct parent is [PR #184, length sixteen](https://github.com/conjectures-io/conjectures-contribution/tree/main/contributions/erdos-686-variants-four/15a2eb2d48032cb8db044c65df0441151c50bf7ba50ee9aa84b66e6361c04942). It supplies the starting square-approximation strategy and the idea of checking a finite certificate in the kernel. Its [length-ten ancestor](https://github.com/conjectures-io/conjectures-contribution/tree/main/contributions/erdos-686-variants-four/1781fb0179596ab1bc3ac691fd30d55ce83f5ea6123ccfe7dc4659d3790ee100) credits the [Erdős Problems discussion](https://www.erdosproblems.com/forum/thread/686#post-9291) for the even-length method. This file replaces the scan over offsets with centered rational inequalities and a determinant enumeration. It also replaces comparisons of errors at two nearby arguments by a residue obstruction and a two-sided square-gap lemma.

The [ratio-four index at the base revision](https://github.com/conjectures-io/conjectures-contribution/blob/81dfa0d5320be10114912253d7c2f1c1abd812b4/contributions/erdos-686-variants-four/index.md) already includes exclusions at 2, 4, 6, 8, 10, 12 and 16. These are independently rechecked to state one theorem. The added unbounded cases relative to that index are 14, 18, 20, 22, 24, 26, 28 and 30. The same checker treats all odd lengths from 3 to 29 through $10^{30}$. The length-three case is already known by other means, as noted in the [Formal Conjectures source](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/686.lean). Earlier cases are included for convenience and carry no separate priority claim.

Related work includes the [ratio-25 index](https://github.com/conjectures-io/conjectures-contribution/tree/main/contributions/erdos-686-variants-twenty-five), with midpoint, congruence and continued-fraction arguments for a different multiplier, and [the literature catalog for #686](https://aixiv.online/problems/erdos-686). The present comparison and determinant checker were developed independently for ratio four. The claim of added coverage is relative to the referenced project index. No worldwide priority claim is made.

Yi Yu's [December 1 quadratic-gap preprint](https://aixiv.online/abs/2612.01012) reports an asymptotically stronger leading constant. The same author's [December 3 superpolynomial-gap preprint](https://aixiv.online/abs/2612.01971) reports a stronger result for every fixed multiplier and sufficiently large length. I checked the public abstracts. These results motivated the comparison of asymptotic and explicit estimates. The present Lean argument was derived independently and supplies concrete all-length constants and exact divisibility. No claim is made to an improved asymptotic estimate or historical priority. [PR #141](https://github.com/conjectures-io/conjectures-contribution/pull/141) treats factor configurations for multiplier 25. Its code is not used.

OpenAI Codex assisted with the mathematical derivation, implementation, certificate generation and checks. Python used exact integer and rational arithmetic to propose the data. Lean checks the data directly. The main library ingredients are [Mathlib's binomial factorization lemmas](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Data/Nat/Choose/Factorization.lean), [lcm factorization](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/NumberTheory/Chebyshev.lean) and [explicit logarithm bounds](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Analysis/Complex/ExponentialBounds.lean). The file is standalone.
