# A local density theorem for Erdős #1192

For every positive order $r$ and positive integer $K$, the theorem `Contribution.Erdos1192Blocks.logarithmic_progressions` constructs **one set** $A$ of natural numbers with
$$
\sum_{n\le x} f_r(A,n)^2 = O_{r,K}(x).
$$
For every sufficiently large starting point $n$, put $t=\lfloor\log_2 n\rfloor$. Simultaneously for all positive integers $d$ with $d^{8r}\le n$, the same set satisfies
$$
K\,\#\{0\le i<t : f_r(A,n+id)=0\}< t.
$$
Here $f_r$ counts all ordered tuples with repetitions, using the official definition. For example $K=100$ permits fewer than one percent missed terms in **every** such progression, including every consecutive window. The threshold and the set depend on $r,K$. The result controls the worst progression at each start. A density estimate on all integers below $x$ alone allows arbitrarily long local gaps.

## How far this is from full coverage

The companion `bounded_window_iff` proves that at fixed $r$ the main positive conclusion is equivalent to the following requirement. Keep the same linear moment estimate and bound the **number** of misses by a constant $D$ in each sufficiently late logarithmic window at just the one spacing $d=r$.

For the forward implication take $D=0$. Conversely, the first $D+1$ entries contain a hit once the window is long enough. Near scale $L=2^j$, for $2rL\le n<4rL$ start at $n-r(L+D)$. Some $i\le D$ gives a represented sum $n-r(L+D-i)$. Translate every summand by $L+D-i$. There are at most $D+1$ possible shifts. Truncation controls each stage and the Fourier gluing lemma controls their infinite union. This is a use site for a proof of `BoundedWindowLoss r`. The construction here still gives a growing bound $t/K$, so the [main problem](https://conjectures.io/problems/erdos1192-erdos-1192) remains open.

## Why the local construction works

The finite theorem `local_tables` works in any finite abelian group $G$ of order $L$. Write $s=r-1$. Let $W$ be an ambient set, $t$ a positive window length and $\mathcal P$ a pool of subsets of $W$. Assume
$$
 t\le |W|,\qquad |W|^{2r}\le L,\qquad 2L |\mathcal P|\le 2^{3t}.
$$
We need to hit every translate of each $E\in\mathcal P$ with $K|E|\ge t$. The two tables $F,H$ produced by the proof have individually linear order-$r$ collision counts, and each required translate contains a sum of $s$ entries of $F$ and one of $H$. Index repetitions are allowed.

1. Choose $M$ minimal with $M^r\ge L$. Then $M^r\le2^r L$ and $|W|^2\le M$. For a table of $M$ independently uniform entries, let $N_q(D)$ count pairs of length-$q$ index words whose sums differ by an element of $D$. Splitting signed words according to whether they use more than $q$ labels yields
   $$
   \mathbb E N_q(D)\le |D|M^{2q}/L + q^{2q}M^q.
   $$
   In the large support case, one label occurs exactly once. Replacing it by a free value counts assignments for any prescribed difference. No division in the group is needed.
2. Use the estimate at $q=r,D=\{0\}$ and at $q=s,D=W-W$. By averaging their normalized costs together one table $F$ has $N_r(\{0\})=O_r(L)$ and $N_s(W-W)\le C M^s$, where $C=2(2^r+s^{2s})$. For every subset $E\subseteq W$, consider the map $(e,v)\mapsto e-\sum F(v_i)$ on $E$ times the set of length-$s$ words. A collision determines a close pair of words, and specifying the first $e$ determines the other one. Its collision count is at most $|E| C M^s$. Cauchy–Schwarz gives image size at least $|E| M^s/C$. This holds for all subsets at once.
3. For each desired translate, a last entry in its translated image gives a hit. Let $b=KC(\lfloor M/t\rfloor+1)$. The image size times $b$ is at least $L$. A group of $b$ independent choices misses it with probability at most half, by the elementary power inequality in `half_power`. Take $3t$ such groups for $H$. The union bound over the whole pool and all translates leaves at least half the tables admissible. There are at most $6KCM$ entries, so the order-$r$ energy average stays linear. Averaging over the admissible half gives the required $H$.
4. For $L=2^j$ use $t=2j$ and let $S$ be the largest integer with $S^{4r}\le L$. Use the ambient interval $[0,tS)$ and all subsets of the progressions $0,d,\dots,(t-1)d$ for $1\le d\le S$. For large $j$, $t^{4r}\le L$, so $(tS)^{2r}\le L$. There are at most $S2^t$ pool members. The hypotheses hold. Apply the finite result with parameter $2K$.
5. The lift to integers uses a bounded number of shifts of each table. At $2rL\le n<4rL$, for large $j$ we have $j\le\lfloor\log_2 n\rfloor\le 2j$ and $n<L^2$. Therefore $d^{8r}\le n$ implies $d\le S$. Each integer progression lies inside the enlarged stage interval, including those crossing a modulus boundary. Restricting to the shorter logarithmic window loses at most the factor two already allowed. The estimates on unions and translates below preserve the linear square moment across all scales.

## Additional results and provenance

The sections below give the auxiliary global density theorem, the checked Erdős–Rényi variant and the cyclic criterion used to evaluate possible constructions. The last section gives a separate obstruction for attempts to pass from one order-three block to the next by lifting residues. The uniform obstruction allows deletion, overlaps and irregular fiber sizes. It is a restriction on such families, and leaves constructions choosing their sets independently at different scales available.

The parent is [PR #183](https://github.com/conjectures-io/conjectures-contribution/pull/183). The prior work, reused arguments and external written reductions are credited in the sections below. The local argument was developed with OpenAI Codex. The proof uses elementary finite counting and the author's earlier Fourier estimates. No claim of historical priority is made.

---

# A linear square moment with arbitrarily high coverage density

For every positive order $r$ and positive integer $K$ the Lean theorem `Contribution.Erdos1192Blocks.density_endpoint` constructs a set $A$ for which
$$
\sum_{n\le x}f_r(A,n)^2=O_{r,K}(x),\qquad
K\,\#\{0\le n\le x:f_r(A,n)=0\}\le x
$$
for all sufficiently large $x$. The definition of $f_r$ is the official one. The order and density parameter are fixed before choosing $A$. Taking $K=1000$ gives at least 99.9 percent coverage eventually. This does not produce a single set with density one or with finitely many omissions.

The theorem `renyi` proves the mathematical statement of [the Erdős–Rényi variant in the reference file](https://github.com/google-deepmind/formal-conjectures/blob/6a786f997e18e8f095762a2830d191b7e25e505e/FormalConjectures/ErdosProblems/1192.lean) independently. This is a known result. Its statement in the reference file is never invoked. The new use site for the open main question is the pair of interfaces `critical_tables` and `endpoint_iff_paired`. One supplies a finite existence theorem at every modulus with a fixed loss. The other quantifies exactly how much control of the remaining holes would suffice.

## Finite averaging

Let $G$ be any finite abelian group of order $L$. Choose an indexed table $F$ of $M>0$ group elements with repetition. The number $E$ counts ordered pairs of index words of length $r$ with equal sums. Write $D$ for the number of unrepresented group elements. Theorem `finite_density` supplies one table with both
$$
L E\le M^{2r}+L M^r r^{2r},\qquad D M^r\le r^{2r}L^2 .
$$
No primality or coprimality hypotheses are used.

* View a pair of words as one signed word of length $2r$. If more than $r$ distinct indices occur, some index occurs once. For this word, take a collision table and replace the singleton entry by any group element. This map on the pair of inputs is injective, since the original collision equation determines the overwritten entry. These words each have collision probability at most $1/L$.
* There are at most $M^r r^{2r}$ remaining words. Encode each by a list of $r$ labels and a pattern over the list. Charge each such word at full probability. Averaging proves the first inequality for one table.
* Its $M^r$ ordered index words have only $L-D$ possible sums. Cauchy–Schwarz gives $M^{2r}\le (L-D)E$. Substitution gives the second inequality for that same table.
* Specialize to the cyclic group. Choose the smallest $M$ with $M^r\ge K r^{2r} L$. Then $M^r\le 2^r K r^{2r}L$. Passing to the set of canonical integer representatives and discarding duplicate entries can only decrease the collision count. The bound is linear in $L$ at fixed $r,K$.

## Infinite construction

At each $L=2^j$ use the finite estimate with parameter $4K$. Form one stage from $8rK$ translates by consecutive positive multiples of $L$. Each cyclic hit supplies the corresponding integers from $2rL$ up to $8rKL-1$ by adjusting the shift of one summand. For $4rKL\le x<8rKL$, this stage alone misses at most
$$
2rL+8rK D\le 4rL\le x/K
$$
integers up to $x$. Combine all stages by the Fourier estimates below. Their lower support cutoff and bounded number of translates give the asserted linear square moment. Finally, at $K=2$, counting tuples below $x$ gives $x\le 2|A\cap[0,x)|^r$ for all large $x$, yielding the reference variant.

## What remains

A constant exceptional fraction does not imply the power saving in the paired test below. A useful next target is a construction with $E\le C L$ and $H\cap(H-a)$ empty or of size $O(L^{1-\epsilon})$ at all large dyadic moduli. Neither the finite averaging argument nor letting $K$ vary with scale establishes this, because the energy constant depends on $K$.

OpenAI Codex assisted with the arguments, formal proof and checks. The averaging, density construction and variant proof are supplied here together with the cyclic equivalence so that the gluing estimates need only one implementation. The contribution concerns the checked estimates and their use on this target. It makes no priority claim for the random-set method.

---

# A finite test for the square-mean basis problem

The standalone file proves a reduction of [Erdős #1192](https://conjectures.io/problems/erdos1192-erdos-1192). The missing step is a construction meeting the two finite estimates at every sufficiently large dyadic scale, for each order. Neither a fixed finite computation nor the parent construction supplies this.

## The criterion

Fix $r\ge 2$. At each sufficiently large $L=2^j$ choose any $B\subseteq\{0,\ldots,L-1\}$, independently of other scales. Count ordered representations modulo $L$, allowing repeated entries. Write $R(x)$ for these counts, $H=\{x:R(x)=0\}$ and
$$D_a=\{x\in H:(x+a)\bmod L\in H\}.$$
For this order the following are equivalent.

* There exists an asymptotic basis of the natural numbers whose ordered representation counts have bounded mean square.
* There exist constants $C\ge0$ and $d\in\mathbb N$, independent of $j$, such that the sets can be chosen with
  $$\sum_x R(x)^2\le CL,\qquad L|D_a|^d<L^d$$
  for some shift $a$ at each scale. Only the overlap of the holes with one translate needs to be small. For example $|D_a|=O(L^{1-\epsilon})$ suffices for fixed $d>1/\epsilon$.

In Lean, `Contribution.Erdos1192Blocks.endpoint_iff_paired` is this equivalence. The definition `cyclicEnergy` counts ordered pairs of tuples with the same residue, exactly the square sum above by counting fibers. The special case $a=0$ gives the familiar condition on all the holes. Theorem `endpoint_iff_cyclic` proves that version separately. The integer near-cover criterion `endpoint_iff_near_blocks` avoids a modular encoding altogether.

## A use site

For a construction `blocks : ∀ r : ℕ, r ≥ 2 → Contribution.Erdos1192Blocks.PairedBlocks r`, the expression

```lean
Contribution.Erdos1192Blocks.all_orders_iff.mpr blocks
```

has the positive mathematical body of the pinned [formalized target](https://github.com/conjectures-io/conjectures-tasks/tree/2a58149e6edb0f1dc15b32391f8c29fdd85e9db3/pool/tier-1/erdos-1192-formalized), using its actual function `Erdos1192.f_r`. The theorem requires no uniformity across orders. The reverse implication also allows a refutation at one fixed order by ruling out the finite condition.

An illustrative single scale has $r=3$, $L=32$, $B=\{0,1,4,13\}$. Enumerating the 64 ordered triples gives energy 256 and 12 missing residues. The holes are $10,11,16,19,20,22,23,24,25,28,29,31$. None is still a hole upon adding 16 modulo 32. The paired test succeeds even for $d=1$, while the test on the 12 holes fails for that exponent. This example illustrates the distinction between the two search objectives. It is an auxiliary computation and no theorem assumes it.

## Proof outline

1. **Counting shifts.** For any $H$ with $L|H|^d<L^d$, if every vector of $d$ shifts fails, encode each vector by a missed residue and the $d$ holes hit there. This is injective by cancellation, contradicting the strict cardinality inequality. Apply this to $D_a$. Pair each chosen shift $t$ with $t+a$ modulo $L$. At every residue at least one of the resulting $2d$ shifts avoids $H$. These are `cyclic_shifts` and `paired_shifts`.
2. **Repairing carries.** For $2rL\le n<4rL$, a cyclic hit provides a sum $S<rL$ with $S\equiv n+t\pmod L$. The proof of `cyclic_carry` writes $n=S+rL+(L-t+kL)$ with $0\le k<4r$. Shift all entries by $L$ and the first by the extra correction. The stage is contained in at most $1+8rd$ translates of the original set and every element is at least $L$.
3. **Controlling all mixed sums.** At a modulus above the largest possible sum, `spectral` evaluates the full integer collision count by character orthogonality. For $p=2r$, continuity gives $\delta>0$ with $(1+\delta)^p<3/2$. Split according to whether $|w|\le\delta |z|$. This yields $|z+w|^p\le (3/2)|z|^p+(1+1/\delta)^p|w|^p$. Removing overlap from the second input and summing over characters gives
   $$E_r(A\cup B)\le(3/2)E_r(A)+K_r E_r(B).$$
   The coefficient $3/2$ is smaller than the growth factor two between stages. Thus if each stage has energy at most $C'2^j$, then `across_scales` bounds the cumulative union by $4K_r C'2^j$. The same inequality handles any fixed number of translates. No mixed-energy estimates are left to the solver.
4. **Passing to the limit.** The lower support restriction ensures only stages with $2^j\le x$ can affect a count through $x$. The proof of `glue` uses that cutoff and the stage chosen by the dyadic logarithm of $\lfloor n/(2r)\rfloor$ to prove the required asymptotic estimate and coverage.
5. **Converse.** Truncating an infinite solution yields a linear energy bound and at most a fixed initial interval of missing integers. Truncating further to $[0,L)$ preserves all representations below $L$. Forgetting the carry costs at most $r$ in energy by finite Cauchy–Schwarz. This gives the cyclic test and hence its paired version with $a=0$.

## Lineage and related work

The parent [PR #183](https://github.com/conjectures-io/conjectures-contribution/pull/183), [da0f753c24cd](https://github.com/conjectures-io/conjectures-contribution/tree/main/contributions/erdos-1192/da0f753c24cd3050928a0f61f595be5afc0a841ddcdcc5b2c66a3f57c95da24e), gave a formal gluing interface with an energy hypothesis on the cumulative union, along with written Fourier bounds. Its finite-fiber equivalence, truncation lemmas and character expansion are reused or adapted here in a separate namespace for standalone compilation. This file discharges the cumulative hypothesis and proves both implications of the finite near-cover criteria.

Related prior written work in [the finite transfer note](https://github.com/1337isnot1337/solved-conjectures/blob/934fb38cef0a3cab0c2a052336ddeb40d317d3ed/research/erdos-1192-square-mean-bases/README.md) and its [almost-covering extension](https://github.com/1337isnot1337/solved-conjectures/blob/934fb38cef0a3cab0c2a052336ddeb40d317d3ed/research/erdos-1192-square-mean-bases/VECTOR-TRANSFERS.md) treats cyclic gluing and removal of a power-saving exceptional set by translates. See also [the research review](https://itsdavis.com/solved-conjectures/results/erdos-1192-quadratic-energy/review/) and [Mathlib character duality](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Analysis/Fourier/FiniteAbelian/PontryaginDuality.lean).

The claimed contribution is the checked reduction, including a one-lag overlap criterion and an explicit finite Fourier recurrence. No priority claim is made for the general transfer idea. OpenAI Codex assisted with the mathematical derivations, numerical example, Lean implementation and verification.


---

# Erdős 1192, order three — a necessary condition on cyclic lifts

A low-energy construction with persistent positive coverage must introduce a positive proportion of fresh residues in every sufficiently long window. The conclusion allows arbitrary splitting, deletion, uneven multiplicities and mixed colors. This is an obstruction to a construction strategy. The integer basis problem remains open for order three.

The source is [script.lean](script.lean), namespace `Contribution.Erdos1192Lifts`. Each level has group $G_j=\mathbb Z/8^j\mathbb Z$. Let $B_j\subseteq G_j$ and write $E_j$ for the number of ordered pairs of triples from $B_j$ with equal sums modulo $8^j$, allowing repetition. At level $j>0$ define
$$
 D_j=\{b\in B_j:b\bmod 8^{j-1}\notin B_{j-1}\}.
$$
The elements of $D_j$ are the fresh residues. All bounds below concern the sets themselves and permit overlaps among colors.

## Checked results

**Uniform obstruction.** Let $\alpha,C>0$ be fixed. Suppose $|3B_j|\ge\alpha^3 8^j$ and $E_j\le C^6 8^j$ at every level. Here $3B_j$ is the three-fold sumset. The theorem `coverage_forces_refresh` gives a positive integer $W$ and $\delta>0$ depending only on those constants. For every $a\ge0$ some $a<j\le a+W$ satisfies
$$
 |D_j|>\delta 2^j.
$$
This rules out sequences made solely of lifts and sequences with $|D_j|=o(2^j)$. The assertion is quantitative and local, so the same reasoning works if the hypotheses begin at a later level. Choosing disjoint windows gives at least one such step per $W$ levels. Since one parent has at most eight possible children, this step introduces more than $\delta 2^j/8$ distinct parents outside the previous block.

**Finite-window form.** The sharper theorem `forced_refresh` needs only $|B_j|\le C2^j$ for $a\le j<m$, $|B_m|\ge\alpha 2^m$, and $E_m\le K8^m$. Set $W=m-a$. For any $\delta\ge 0$ satisfying
$$
 \frac{2048}{27}\big(C^3+W^6\delta^3\big)K<W\alpha^6
$$
the same conclusion holds on $a<j\le m$. In particular choose any positive integer $W>(4096/27)C^3 K/\alpha^6$ and $\delta=C/W^2$. No energy or coverage bounds on the intermediate levels are needed for this implication. The constants are sufficient bounds and no claim of optimality is intended.

The link between these versions follows from $|3B_j|\le |B_j|^3$ and $|B_j|^6\le 8^j E_j$ via the zero Fourier coefficient. Thus one may take $K=C^6$ in the first assertion.

## Proof of the finite-window form

For any indexed list of integers $x_i$, write $e_m$ for its triple energy modulo $8^m$. Put
$$
 A_j(\chi)=\left|\sum_i\chi(x_i)\right|^2,\quad
 L_j=4^{-j}\sum_\chi A_j(\chi),\quad
 M_j=\sum_\chi A_j(\chi)^3=8^j e_j .
$$
Characters of $G_j$ pull back injectively to characters of $G_{j+1}$. On the remaining characters, the power-mean inequality gives
$$
 (L_{j+1}-L_j/4)^3\le M_{j+1}-M_j
$$
because the number of remaining characters is at most $8^{j+1}$. For nonnegative $u,v$,
$$
 16u^3+\frac{16}{9}v^3-(u+v)^3=(3u-v)^2(5u/3+7v/9).
$$
Use $u=L_j/4$ and $v=L_{j+1}-L_j/4$ and telescope. The result is
$$
 \sum_{j=0}^m L_j^3\le\frac{64}{27}M_m.
$$

Given any marker sets $H_j\subseteq G_j$, write $P_j(H_j)$ for the number of terminal labels whose projection at level $j$ lies in $H_j$. If $|H_j|\le C2^j$, Cauchy–Schwarz and Parseval give $P_j(H_j)^2\le C L_j$. More explicitly, $L_j$ equals $2^j$ times the sum of squares of the residue occupancy counts. For any collection $S\subseteq\{0,\ldots,m\}$ of levels meeting the size bound, `retention_budget` proves
$$
 \sum_{j\in S}P_j(H_j)^6\le\frac{64}{27}C^3 8^m e_m.
$$
This estimate allows repeated labels, arbitrary marker sets and skipped levels.

Now take the list of least representatives of $B_m$. If all $|D_j|\le\delta 2^j$ for $a<j\le m$, the preceding inequality with $H_j=D_j$ and a second power-mean bound imply
$$
 F^6\le W^5\frac{64}{27}\delta^3 8^m E_m,\qquad
 F=\sum_{a<j\le m}P_j(D_j).
$$
At any $a\le j<m$, the labels counted at the final level are either already over $B_j$ or must pass through a fresh residue later. Thus $|B_m|\le P_j(B_j)+F$. Raise to the sixth power using $(u+v)^6\le32(u^6+v^6)$, sum over $j$, and apply the marker-set inequality again. The resulting `window_bound` is
$$
 W|B_m|^6\le\frac{2048}{27}(C^3+W^6\delta^3)8^m E_m.
$$
Substituting the hypotheses on $|B_m|$ and $E_m$ proves the finite-window assertion.

## One-step test for a lift from N to 8N

Suppose a base element $b$ receives a two-point fiber $b+N\{a_b,a_b+d_b\}$, with digits taken modulo eight. A fixed ordered base triple contributes a translated copy of the eight subset sums of its three differences. The kernel-checked theorem `complete_iff_rainbow` verifies that the triple hits all eight possibilities exactly when its differences include an odd digit, a digit equal to two modulo four, and the digit four. This finite identity includes zero differences and repeated labels. If a target has a unique unordered base triple, the test is necessary for that target. If every target has such a triple, the choice is sufficient for full coverage in a single step. Other triples can fill each other's gaps, so the latter statement is only a sufficient condition.

This suggests a precise search rule. Allow a bounded-depth lift with binary differences of sizes 1, 2 and 4, then rebuild the base before the window obstruction dominates. Any such plan would still need a mechanism that restores the energy bound on rebuilding and maintains coverage.

## Random lifts, written argument

Consider independent uniform choices from the 28 two-element subsets of the eight digits, one per element of $B\subseteq\mathbb Z/N\mathbb Z$. Assume $N\ge1$ and $|B|\le C N^{1/3}$ with fixed positive $C$. At least $N/2$ base residues have at most $2C^3$ ordered triple representations, since their total number is $|B|^3$. For each of these residues at most $6C^3$ distinct base elements participate. With probability at least $c=28^{-6C^3}$ all these elements receive the pair $\{0,1\}$. On this event the carry of the three base representatives lies between zero and two, and the high-digit contributions sum to at most three. High digits six and seven are therefore missing. The expected number $X$ of missed residues modulo $8N$ is at least $cN$.

There is also an elementary concentration estimate. Write $Y_g$ for the number of missed outputs over each base residue, so $0\le Y_g\le8$. The variables for two residues are independent when the two sets of participating base elements are disjoint. A fixed base element occurs in triples for at most $|B|^2$ residues, by choosing the other two summands. Thus at most $|B|^5$ ordered pairs of residues share any participant. Variables with no participants are constant. Consequently $\operatorname{Var}X\le64|B|^5$, and Chebyshev gives
$$
 \Pr(X<cN/2)\le 256C^5 c^{-2}N^{-1/3}.
$$
The probability of missing only a vanishing fraction tends to zero under this independent model. This does not exclude correlated choices or exceptional deterministic lifts. This section is written mathematics only.

## Provenance and reproducibility

OpenAI Codex assisted with the mathematical work and Lean implementation. The finite Parseval and energy identities adapt the author's [PR 183](https://github.com/conjectures-io/conjectures-contribution/pull/183), contribution `da0f753c24cd3050928a0f61f595be5afc0a841ddcdcc5b2c66a3f57c95da24e`. Its [source notes](https://github.com/conjectures-io/conjectures-contribution/blob/main/contributions/erdos-1192/da0f753c24cd3050928a0f61f595be5afc0a841ddcdcc5b2c66a3f57c95da24e/sources.md) give a Fourier projection estimate and an obstruction for sparse supports. The step here controls arbitrary sparse subsets of a projection and quantifies the new residues forced even when the sets vary and the fibers are irregular. This work does not claim historical priority.

Run `lake env lean -DwarningAsError=true /absolute/path/to/script.lean` inside the configured project. The file imports Mathlib. The geometric shell bound, sparse capture estimate, defect and window inequalities, uniform refresh result, and binary digit criterion are checked in Lean. No claim is made for solving the full SN66 target.
