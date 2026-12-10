# Weak quadratic tails for thin additive bases of every order

For each fixed integer r ≥ 2 the written construction gives one asymptotic basis of positive integers for which the proportion of n ≤ x with at least t ordered representations is at most C_r/t². For every fixed positive q < 2 the q-th moment is O_(r,q)(x). The same basis satisfies the near-quadratic weighted estimate in Part III. The uniform bound for the undamped second moment at orders r ≥ 3 remains open here. Ruzsa proved that stronger conclusion at order two. [Official target](https://conjectures.io/problems/erdos1192-erdos-1192) · [Ruzsa, *A just basis*](https://doi.org/10.1007/BF01302934)

**Formal scope.** The accompanying standalone Lean script proves finite Vandermonde coverage, the exact lifted collision counts, lower-order energy contraction, and the finite-field identity obtained by averaging mixed collisions over nonzero dilations. The theorem `Contribution.Erdos1192.WeakTail.martingale_count_tail` converts centered count increments, per-step energy increases, an early maximum and a late first-moment bound into a weak quadratic tail. Its companion `count_tower_clipped` controls the clipped second moment on a full band. It also checks the projection inequality and two finite criteria using the official representation function. The verification of the full hypotheses for the infinite family, carry estimates, cyclic block selection, passage to one integer basis, and weighted endpoint estimates are written mathematics. These distinctions apply throughout the note.

Codex assisted in developing these deductions, implementing the Lean lemmas and numerical checks and preparing the draft. Earlier work used finite-witness compactness and considered mixed correlations at order three. General historical priority of these upper bounds at higher orders has not been established. [Nathanson](https://arxiv.org/abs/math/0302155) · [Earlier order-three working report](https://www.erdosproblemaday.com/report/1192)

# Part I. The finite blocks and their integer encodings

## 1. A finite lifting lemma

For $N\ge2$ put $G_N=(\mathbb Z/N\mathbb Z)^r$. Write $R_B(g)$ for the number of ordered $r$-tuples from $B\subseteq G_N$ summing to $g$, and $E(B)=\sum_g R_B(g)^2$. Require in addition that each $g$ has at least one representation by **pairwise distinct** elements of $B$.

Let $p>|B|$ be a prime coprime to $N$. Choose distinct labels $t_b\in\mathbb F_p$ for $b\in B$, and put $w_b=(1,t_b,\ldots,t_b^{r-1})$. Define a new set
$$
B'=\{(b,vw_b): b\in B,\ v\in\mathbb F_p\}\subseteq G_N\times\mathbb F_p^r\simeq G_{Np}.
$$
It has $p|B|$ elements. For a target $(g,h)$, use a representation of $g$ by distinct $b_1,\ldots,b_r$. The Vandermonde determinant is nonzero, so there is exactly one choice of $v_1,\ldots,v_r$ giving $h$ with these base entries. These lifted points are still distinct.

Let $T_d(B)$ count pairs of ordered $r$-tuples with equal sum for which the $2r$ base entries together use exactly $d$ distinct elements. Each such pair has exactly $p^{2r-\min(d,r)}$ lifts with equal sum. Indeed the lift equality is a homogeneous linear system on $2r$ independent scalar variables, with columns $w_{b_i}$ and $-w_{b'_j}$; its rank is $\min(d,r)$. Consequently
$$
\frac{E(B')}{(Np)^r}=\frac{E(B)}{N^r}
 +\sum_{d=1}^{r-1}\frac{T_d(B)}{N^r}\bigl(p^{r-d}-1\bigr).                 \tag{1}
$$
For $1\le d<r$, choosing $d$ possible entries and assigning the $2r$ slots gives $T_d(B)\le |B|^d d^{2r}$. Thus if $|B|/N$ is fixed and $p/N$ is bounded by a constant depending on $r$, the increase in (1) is $O_r(1)$.

## 2. Finite groups at the required sizes

Fix an odd prime $N_0>2r$ and take $B_0=G_{N_0}$. To express $g$, first choose any $r-2$ distinct elements, then select $x$ and $g'-x$, where $g'$ is the remaining sum. At most $2(r-2)$ choices collide with earlier elements, and at most one solves $2x=g'$. This proves distinct coverage. Set $M=|B_0|/N_0=N_0^{r-1}$, which is preserved by each lift.

For every real $T\ge N_0$ the following recursion gives $T/K\le N\le T$, with $K=4MN_0$, $|B|=MN$, and $E(B)\ll_r N^r(1+\log\log(3+T))$.

* If $T\le4MN_0^2$, use $N_0,B_0$.
* Otherwise run the recursion at $u=\sqrt{T/(4M)}$, yielding $u/K\le n\le u$. By Bertrand's postulate choose a prime $T/(2n)<p\le T/n$ (apply the integer form to $\lfloor T/(2n)\rfloor$). Then $p>2Mn>|B|$, $p/n\le4MK^2$, and $np\in(T/2,T]$. Apply the finite lifting lemma to $G_n$.

The depth is $O_r(1+\log\log(3+T))$, since a recursive target is at most the square root of the preceding target. The energy estimate follows from (1).

## 3. Integer blocks and carries

Use representatives $0\le a_j<N$ and let $\phi(a)=\sum_{j=0}^{r-1}a_j N^j$, $Q=N^r$. Then $D=\phi(B)\subset[0,Q)$ has integer $r$-fold energy $E_{\mathbb Z}(D)\ll_r E(B)$. To see this, compare two ordered tuples with equal integer sum. The differences $\Delta_j$ of their coordinate totals satisfy $\Delta_j+c_j=Nc_{j+1}$ with $c_0=c_r=0$ and $|c_j|\le r$. This bounds the number of possible differences of the two group sums by $(2r+1)^{r-1}$. At a fixed difference $e$, Cauchy–Schwarz bounds the count by $\sum_g R_B(g)R_B(g+e)\le E(B)$.

Given a sufficiently large integer $X$, use section 2 at $T=(X/(8r+8))^{1/r}$. Then $Q\asymp_r X$ and $Q\le X/(8r+8)$. Set $b=\lfloor X/(2r)\rfloor$. For any $n\in[X,2X)$, write $n-rb=kQ+m$ with $0\le m<Q$. Represent the base-$N$ digit vector of $m$ in $G_N$ using $r$ points of $B$. The sum of their integer encodings is
$$
m+h,\qquad h=\sum_{j=0}^{r-1} h_jN^{j+1},\qquad 0\le h_j\le r-1.
$$
Here $h\le 2(r-1)Q$, whereas $kQ\ge X/2-Q$. Add the nonnegative correction $kQ-h$ to one summand. Adding $b$ to every summand now gives $n$. The choices for $h$ number at most $r^r$, and $k\le2X/Q=O_r(1)$. Take $V_X$ to be the union of $b+D$ and the translates $b+D+kQ-h$ over these allowable nonnegative corrections with $0\le kQ\le2X$. It lies in $[c_rX,3X]$ for all sufficiently large $X$, and $rV_X$ covers $[X,2X)\cap\mathbb Z$.

For a finite set $S$ of integers let $F_S(t)=\sum_{s\in S}\exp(2\pi i s t)$. Orthogonality gives $E_{\mathbb Z}(S)=\|F_S\|_{2r}^{2r}$, integrating on $[0,1]$. For a union of overlapping sets, first disjointify them; the energy of each subset is at most that of its containing set by the nonnegative tuple count. The triangle inequality and translation invariance now give
$$
E_{\mathbb Z}(V_X)\ll_r X(1+\log\log(3+X)).
$$

## 4. A single infinite basis

Take the union of $V_{2^j}$ over all sufficiently large integers $j$. It represents every sufficiently large integer. For $A\cap[1,x]$ only scales $2^j\le x/c_r$ occur. Disjointify again and sum the $2r$-norms. Geometric summation gives
$$
\bigl(E_{\mathbb Z}(A\cap[1,x])\bigr)^{1/(2r)}
\ll_r \sum_{2^j\le x/c_r}2^{j/(2r)}(1+\log\log(3+2^j))^{1/(2r)}
\ll_r \bigl(x(1+\log\log(3+x))\bigr)^{1/(2r)}.
$$
Every representation of an integer at most $x$ uses only terms at most $x$, proving the claim. The basis also has $|A\cap[1,x]|\asymp_r x^{1/r}$: the block sizes and geometric summation give the upper bound; covering $[x/2,x]$ gives the lower bound.

# Part II. Weak quadratic tails and the quantitative bound below exponent two

For every fixed integer $r\ge2$ there is an asymptotic basis $A$ of the positive integers with the following estimate for its **ordered** representation counts, repetitions permitted. For all $x\ge1$ and $t\ge1$,

$$\#\{n\le x:f_{r,A}(n)\ge t\}\ \le\ C_r\,x/t^2.$$

The same set satisfies, uniformly for $3/2\le q<2$,

$$\sum_{n\le x} f_{r,A}(n)^q
\ \le\ C_r x\bigl(1+\log(1/(2-q))\bigr).$$

In particular every fixed moment of order $0<q<2$ has mean bounded independently of $x$. The constants here do not require changing $A$ when the exponent changes. The SN66 problem asks for the second moment itself. Ruzsa already obtained that stronger conclusion at $r=2$. This note gives a written proof for all orders. Historical priority for the higher-order conclusions has not been established. [Official target](https://conjectures.io/problems/erdos1192-erdos-1192) · [Ruzsa, *A just basis*](https://doi.org/10.1007/BF01302934)

## 1. The finite distribution

Use the Vandermonde construction. Write $G_n=(\mathbb Z/n\mathbb Z)^r$ and let $B$ be the set at a stage of scale $n$, with $|B|=M_r n$. A prime $p$ satisfies $2M_r n<p\le C_r n$. Replace each $b\in B$ by $(b,vw_b)$ for $v\in\mathbb F_p$, where $w_b$ are the distinct labeled Vandermonde vectors in $\mathbb F_p^r$. The new group has scale $np$. This preserves coverage by distinct points. For any large target scale the original recursion gives a comparable final scale. From the fixed seed, successive $n_i$ in any of these finite chains satisfy

$$n_{i+1}\asymp_r n_i^2,\qquad c_r2^i\le \log n_i\le C_r2^i.$$

The constants are uniform in the target chosen. Give the final product group uniform measure and lift functions from all ancestor groups by projection. Write $R_i$ for the number of ordered $r$-tuples giving that stage's target point. Then $R_i$ is a martingale. In fact for each fixed old tuple each choice of its $r$ new scalar entries produces one target in the new factor of size $p^r$, so its mean contribution over that factor is one. If its old entries are pairwise distinct, its contribution is identically one by the Vandermonde determinant.

Put $D_i=R_{i+1}-R_i$. The variance identity and the exact energy increment give $\mathbb E D_i^2=\mathbb E R_{i+1}^2-\mathbb E R_i^2\le C_r$. The probability space is normalized separately at each level, equivalently by pullback to the final uniform group. Only tuples with a repeated old entry can contribute to $D_i$. Each such tuple contributes at most two to the conditional expected absolute difference, since its new contribution is nonnegative with mean one. The total number of old tuples with a repeat is at most $\binom r2 |B|^{r-1}$. Averaging over the $n_i^r$ old group elements proves

$$\mathbb E|D_i|\le C_r/n_i,\qquad
\mathbb E D_i^2\le C_r,\qquad
\|D_i\|_\infty\le C_r n_i^{2r}.$$

The last coarse bound counts all tuples in the new set. It uses $p\le C_r n_i$.

**Tail bound.** For large $t$ split the stages according to $n_i<t^{1/(4r)}$, $t^{1/(4r)}\le n_i\le t$, and $n_i>t$. The first group and the fixed seed have total supremum $O_r(1+\sqrt t\log\log(3+t))<t/3$ for all sufficiently large $t$. The middle group has $O_r(1)$ indices because each step at least squares $n_i$. Its summed differences have bounded $L^2$ norm. For the last group $\sum_{n_i>t}1/n_i=O(1/t)$ by the same growth, so its summed differences have $L^1$ norm $O_r(1/t)$. Chebyshev on the middle group and Markov on the last group give $\mathbb P(R_{\rm final}\ge t)\le C_r/t^2$. Increase $C_r$ for the bounded remaining range.

**Moment close to two.** For $3/2\le q<2$ and $u,v\ge0$,

$$v^q\le u^q+q u^{q-1}(v-u)+2|v-u|^q.$$

This follows by integrating the Hölder continuous derivative, using $|a^{q-1}-b^{q-1}|\le|a-b|^{q-1}$. Conditional expectation cancels the linear term in the increment. Hölder gives $\mathbb E|D_i|^q\le(\mathbb E|D_i|)^{2-q}(\mathbb E|D_i|^2)^{q-1}\le C_r n_i^{-(2-q)}$. Set $\epsilon=2-q$. The sum of $\exp(-c_r\epsilon2^i)$ is at most $O_r(1+\log(1/\epsilon))$, by splitting at $2^i\asymp1/\epsilon$ and summing the doubly exponentially decreasing tail. Telescoping the moments proves the asserted uniform finite estimate.

## 2. Passing through integer and cyclic blocks

For finite nonnegative counts $f$, use the norm

$$K(f)=\sup_{\varnothing\ne E,\ |E|<\infty}|E|^{-1/2}\sum_{x\in E}f(x).$$

On counting measure, a bound $\#\{f\ge t\}\le H/t^2$ implies $K(f)\le2\sqrt H$ by sorting the values. Conversely $K(f)\le L$ implies $\#\{f\ge t\}\le L^2/t^2$. This norm obeys the triangle inequality and satisfies $K(f)\le\|f\|_2$.

Pass from the finite group to positive-integer blocks $V$ covering $[X,2X)$ as in the original construction. Encoding the $r$ coordinates in base $n$ gives an integer set $D$. A tuple with group sum $g$ has integer total equal to the encoding of $g$ plus one of at most $r^r$ possible carry corrections, independently of $g$. For each fixed carry correction the corrected encoding is injective in $g$. The integer counts are therefore dominated by a sum of at most $r^r$ translated copies of the group counts arranged in encoding order. The extra bounded number of translates of $D$ forming $V$ preserve the estimates, by marking the translate used for each summand. Consequently $K(R_{r,V})\ll_r\sqrt X$ and $\sum R_{r,V}^q\ll_r X(1+\log(1/(2-q)))$. Both implicit constants are uniform over $3/2\le q<2$.

At each smaller integer order $1\le s<r$ the same finite lift gives $E_s(B)\ll_r n^s$, where $E_s=\sum R_s^2$. In the exact pair count, a pair with $d$ distinct underlying entries gains $p^{2s-\min(d,r)}$ lifts. After dividing by $(np)^s$, all $d>s$ together contribute at most $p^{-1}E_s(B)/n^s$. At $d\le s$, counting at most $|B|^d d^{2s}$ possible pairs gives $O_r((p/n)^{s-d})=O_r(1)$ per $d$. The normalized recurrence is contracting. The same carry argument yields $E_s(V)\ll_r X^{s/r}$. Lower-order Lean source

Pick a prime $P\asymp_r X$ with $P\le X/(4r)$ and reduce $V$ to $S\subset\mathbb Z/P\mathbb Z$. Then $rS$ covers the cyclic group. All relevant integer totals lie in $[0,O_r(X)]$. Folding these totals modulo $P$ costs a bounded number of translates in $K$ or in any of the norms used above. Merging coincident elements on reduction can only reduce the counts relative to the pushforward with multiplicities. For a nonzero residue $a$ let $L_a$ be the least representatives of $aS$. Lifting the counts from residues back to the integers splits each bin into at most $r$ bins. This preserves $K$ up to a constant and never increases the sum of $q$-th powers for $q\ge1$.

Set $b=\lfloor X/(2r)\rfloor$ and let $U_a$ consist of all $b+L_a+hP$ for $0\le h\le\lceil2X/P\rceil$. Each $U_a$ covers $[X,2X)$ in order $r$. Indeed, given $X\le n<2X$, choose a cyclic representation of $n-rb$, whose lifted integer sum is below $rP\le X/4$. The nonnegative difference is an allowed multiple $hP$, which can be added to one summand. Each block is supported in $[c_rX,C_rX]$. The number of shifts is bounded independently of $X$. All pure moment bounds hold uniformly in $a$.

## 3. Mixed representations from different scales

Choose the multipliers in increasing order of the dyadic scales $X=2^j$. Denote the union of earlier chosen blocks by $W$. For $1\le s<r$ we have $|W|\ll X^{1/r}$ and $E_s(W)\ll_r X^{s/r}$ for **any** choices of the earlier multipliers. Indeed each block at scale $Y$ has $E_s(U)\ll_r Y^{s/r}$. Dominate the indicator of the union by the sum of the block indicators, using positivity for their convolution powers. On the unit circle the $L^{2s}$ triangle inequality and orthogonality bound $E_s(W)^{1/(2s)}$ by the sum of $E_s(U)^{1/(2s)}$, a geometric series $O_r(X^{1/(2r)})$.

Fix $1\le k<r$ and $\ell=r-k$. Average over $a\ne0$. For fixed new tuples with distinct modular $k$-term sums, equality of a pair of mixed integer sums permits at most one $a$ once the old tuples are chosen. For equal modular new sums the old integer sums differ by one of $O_r(1)$ multiples of $P$. At each such difference Cauchy–Schwarz bounds the count of old tuple pairs by $E_\ell(W)$. Marking the boundedly many shifts of the new entries gives

$$\mathbb E_a\|R_{k,U_a}*R_{\ell,W}\|_2^2
\ll_r E_k(S) E_\ell(W)
+\frac{|S|^{2k}|W|^{2\ell}}{P-1}\ll_r X.$$

Choose a single $a$ for which the sum of these $r-1$ nonnegative quantities is no larger than their summed average. This deterministic choice is independent of every tail threshold and moment exponent. Each mixed contribution then has $K\ll_r\sqrt X$. Its counts are nonnegative integers, so for $1\le q\le2$ their $q$-th powers are bounded by their squares. Independent derivation and finite checks

In passing from $W$ to $W\cup U_a$, the new representation counts are dominated by the pure new term and the mixed terms, with the appropriate binomial factors. Their total $K$ is $O_r(\sqrt X)$. Their total $L^q$ norm is $O_r((X(1+\log(1/(2-q))))^{1/q})$ for $3/2\le q<2$. The triangle inequalities and geometric summation over earlier scales preserve those bounds. The ratio in the $L^q$ summation is at most $2^{-1/2}$ throughout this exponent interval. The union of the chosen blocks is a single asymptotic basis. In its representations up to $x$ only scales $X=O_r(x)$ occur. This proves both estimates. For $0<q<3/2$, integer counts give $f^q\le f^{3/2}$, including the zero bin.

## 4. Why the exponent dependence matters

The finite example actually accumulates an amount comparable to $1+\log(1/(2-q))$ as $q$ approaches two when the depth is sufficiently large. To see the lower bound, take the base target $g=rb$ and any $h$ on the line through $w_b$. The all-$b$ tuple alone has $p^{r-1}$ lifts at $(g,h)$. Since $n$ is coprime to $r$, the $|B|p$ events are distinct. The old count is at most $|B|^{r-1}\le p^{r-1}/2$ because $p>2|B|$. Whenever $v\ge2u\ge0$ the lower tangent remainder $v^q-u^q-q u^{q-1}(v-u)$ is at least $c v^q$ with an absolute $c>0$ uniformly for $3/2\le q\le2$. This follows by scaling to $v=1$ and minimizing on the compact set $0\le u\le1/2$. Convexity makes the remainder nonnegative on all other targets. The conditional mean again removes the linear term. Writing $\epsilon=2-q$ yields an increment at least

$$c\,\frac{|B|p}{n^r p^r}\,p^{(r-1)q}\gg_r p^{-(r-1)\epsilon}.$$

The seed prime exceeds $2r$, as does each new prime. With $\log p_i=O_r(2^i)$ there are $\gg_r\log(1/\epsilon)$ increments of constant size in a sufficiently long chain as $\epsilon\downarrow0$. At $q=2$ every step costs a positive constant. The large rare counts explain why this construction can give a weak square-moment inequality and still fall short of the closing estimate.

# Part III. A near-quadratic weighted estimate and its threshold for this construction

Fix an order r ≥ 2. There is one asymptotic basis A of positive integers for which, for every β > 1,

    ∑_{n≤x} f_{r,A}(n)² / [loglog(T+n_f) · (logloglog(T+n_f))^β] ≪_{r,β} x,
    where n_f = f_{r,A}(n) and T = exp(exp(e)).

Here f counts ordered representations with repetitions allowed. The denominator is evaluated at the representation count. For this particular construction the same estimate fails at β = 1. This sharpness concerns the constructed basis. The original Erdős problem asks for some basis with an unweighted linear second moment.

## 1. A convex function for each logarithmic weight

Put L(t) = loglog(T+t) · (logloglog(T+t))^β for t ≥ 0, with β ≥ 0 for the proof, and define

    Φ(t) = ∫₀ᵗ (t−s)/L(s) ds.

The function L is positive and increasing. Hence Φ(0) = Φ′(0) = 0, Φ is increasing and convex, and Φ′ is concave. For all λ ≥ 1,

    Φ(λt) ≤ λ² Φ(t),        Φ(t) ≍_β t²/L(t).

The scaling bound follows by substituting s = λu and using the monotonicity of L. The lower comparison follows from L(s) ≤ L(t). For the upper comparison at large t, the integral up to √t is at most t^(3/2)/L(0), and the rest at most t²/(2L(√t)). Now L(t) ≪_β √t and L(√t) ≍_β L(t). The comparison on a bounded interval follows from positive upper and lower bounds for L.

Two elementary consequences will be used. For nonnegative u₁,…,u_H,

    ∑ᵢ Φ(uᵢ) ≤ Φ(∑ᵢ uᵢ) ≤ H ∑ᵢ Φ(uᵢ).

The first inequality follows from Φ(0) = 0 and convexity. The second follows from Jensen applied with equal weights and the scaling bound. Also, for x,x+y in [0,M],

    y²/[2L(M)] ≤ Φ(x+y)−Φ(x)−yΦ′(x) ≤ Φ(|y|).

The lower bound follows from Φ″ ≥ 1/L(M) throughout the segment. Since Φ′ is nondecreasing and concave with Φ′(0) = 0, its increment between any two nonnegative arguments has magnitude at most Φ′ of their distance. Integrate along the segment for the upper bound.

## 2. Pure finite-group blocks

Use the Vandermonde construction. Write n for the modulus before a lift, B for its basis, p for the next prime and B′ for the lift. The constants in |B| = M_r n and p ≍_r n are independent of the depth and terminal target size. In this section expectation on a finite group means uniform probability. On the lifted group, write R′ for its ordered r-fold representation count and R for the preceding count pulled back from the quotient. Write Δ = R′−R.

Conditioned on the base sum, the expectation of Δ is zero. Indeed each base tuple admits pʳ lifted tuples spread among pʳ possible target fibers. Tuples with r distinct base entries are constant in the added coordinates by Vandermonde invertibility. There are O_r(|B|^(r−1)) base tuples with repetitions. Each such tuple contributes an expected absolute deviation at most 2 when averaged over its high coordinates, by nonnegativity and mean one. Averaging over the nʳ base targets gives

    E|Δ| ≪_r 1/n.

By conditional expectation, E[Δ²] = E[(R′)²]−E[R²]. The exact finite energy formula gives

    0 < c_r ≤ EΔ² ≤ C_r.

For the lower bound the repeated single-base-element collision term alone equals |B|(p^(r−1)−1)/nʳ. For the upper bound sum the terms with d < r using T_d ≤ |B|ᵈ d^(2r) and p ≍_r n. For both R and R′ a polynomial pointwise upper bound H_r(n) = C_r(1+n)^(2r) suffices, since the total number of tuples bounds any one count.

Apply the Taylor bounds to R and Δ and integrate. The linear Taylor term vanishes by conditioning. On |Δ| ≤ √n we have Φ(|Δ|) ≪ √n |Δ|. On |Δ| > √n we have Φ(|Δ|) ≪_β Δ²/L(√n). Thus

    c_r / [2L(H_r(n))] ≤ E Φ(R′) − E Φ(R)
                        ≪_{r,β} n^(−1/2) + 1/L(√n).

The modulus sequence n₀,…,n_m in each finite construction starts from the same n₀ and satisfies c_r nᵢ² ≤ nᵢ₊₁ ≤ C_r nᵢ² with c_r ≥ 1 in the stated recursion. Consequently log nᵢ ≍_r 2ⁱ uniformly on every branch, and m = log₂ log n_m + O_r(1). Uniformly in i one has

    L(√nᵢ) ≍_{r,β} L(H_r(nᵢ)) ≍_{r,β} (i+1) [log(i+2)]^β.

Summing the increments proves

    E Φ(R_terminal) ≍_{r,β} 1 + ∑_{1≤i≤m} 1/[i (log(i+1))^β].

In particular this normalized moment is bounded for β > 1, and grows without bound for β = 1. The conclusion compares different finite branches of the construction using uniform constants. No common infinite branch is needed.

## 3. Digital encoding, folds and changes of representatives

The following counting observations apply to the unnormalized sums of Φ over outputs.

* **Splitting into finitely many outputs.** Suppose U(g,n) counts a common collection of tuples by two output labels g,n. If each row and each column has at most H occupied cells, the Φ-sums of the two marginal counts are comparable within a factor H. Indeed each marginal Φ-sum lies between the double sum of Φ(U(g,n)) and H times this sum.
* **Finitely many translates.** A union of h translates of a set D contributes at most hʳ marked choices of translates to any r-tuple. Its representation counts are bounded pointwise by a sum of hʳ translates of R_D. Thus the Φ-sum is at most h^(2r) times that for D. A union containing a copy of D also gives the reverse inequality with factor 1.
* **Reduction to a comparable prime modulus.** Let V ⊆ [0,CX], P ≍ X, and S its image in ℤ/P. Fix one lift in V for each element of S. At most O_{C,r}(X/P+1) possible integer tuple sums share a modular output, so the Φ-sum for S is bounded by a constant times that for V. For the reverse inequality each entry in S has at most H = 1+floor(CX/P) lifts. At each integer n one therefore has R_V(n) ≤ Hʳ R_S(n mod P). There are at most 1+floor(rCX/P) possible n per residue. The scaling bound gives the reverse comparison. Constants depend on C,r and the fixed comparison between P and X.

For the digit map from G_N = (ℤ/N)ʳ to D ⊆ [0,Nʳ), each group sum leads to at most rʳ possible integer totals by choosing the carry in each coordinate. Conversely, for a given integer total, the usual base-N carries of the coordinate totals are in {0,…,r−1}; once fixed they determine the group sum. Thus the first observation applies. The initial cover of [X,2X) uses O_r(1) translates of D and contains a translate of D. Its Φ-sum is comparable to the group's unnormalized Φ-sum, with Nʳ ≍_r X.

Fold this cover modulo P and rotate by a nonzero multiplier as in the mixed-moment construction. Rotation permutes the modular outputs. The least nonnegative representatives split each residue into only O_r(1) possible r-fold integer totals, giving both inequalities in the first observation. Adding the bounded number of whole-P translates to cover [X,2X) again preserves comparability by the second observation. In particular every rotated pure block at scale X has Φ-sum O_{r,β}(X) for β > 1. At β = 1 its Φ-sum divided by X tends to infinity with X, uniformly over the allowed rotations.

## 4. Mixed terms and the infinite set

Fix the rotations chosen to bound the integer mixed second moments. At scale X the mixed representation counts, in which at least one summand comes from the current block and at least one from the preceding union, each have squared ℓ² norm O_r(X). There are O_r(1) such terms, with bounded multiplicities accounting for the ordered positions. These facts are exactly the mixed dilation and lower-order estimates, independent of β. Since Φ(u) ≤ u²/(2L(0)), the mixed Φ-sums are O_r(X). With the pure-block bound this gives nonnegative functions F_j, each consisting of the pure and mixed terms introduced at X_j = 2ʲ, with

    ∑_n Φ(F_j(n)) ≪_{r,β} X_j   (β > 1).

The representation function of the union through stage J is bounded by ∑_{j≤J} F_j. This uses the nonnegative convolution expansion even when blocks overlap. Set w_j = √X_j / ∑_{i≤J}√X_i, so ∑w_j = 1. Jensen and the scaling inequality give

    ∑_n Φ(∑_{j≤J} F_j(n))
       ≤ ∑_{j≤J} w_j ∑_n Φ(F_j(n)/w_j)
       ≤ ∑_{j≤J} w_j^(−1) ∑_n Φ(F_j(n))
       ≪_{r,β} (∑_{j≤J} √X_j)² ≪_{r,β} X_J.

For the infinite union and n ≤ x, only stages with X_j ≪_r x can contribute because every entry of its block is at least c_r X_j. This proves the claimed upper bound. The rotations depend only on the mixed second moments, so all β > 1 work for the same set. The implied constants may depend on β.

For the lower threshold, all r-fold sums from a pure block at scale X_j lie in [0,C′_r X_j]. The full basis counts dominate this one block pointwise. At each sufficiently large x pick a dyadic X_j comparable to x but at most x/C′_r. The pure-block lower bound gives ∑_{n≤x} Φ(f_{r,A}(n))/x → ∞ for β = 1. This supplies a sharp threshold within the displayed one-parameter family of weights for this basis.

# Appendix. Finite criteria, the earlier unrotated construction and projection obstructions

## Finite witnesses for the fixed-order target

Write $M_A(x)=\sum_{n=0}^x f_{r,A}(n)^2$. Fix the order $r$. The Lean theorem `Gluing.linear_target_iff_finite` gives the following exact criterion for one infinite set with eventual coverage and $M_A(x)=O(x)$. There must be constants $C>0$ and $N\in\mathbb N$ such that at **every** horizon $H$ one can find a finite $B_H\subseteq[0,H]$ satisfying both

* $f_{r,B_H}(n)>0$ for every $N\le n\le H$,
* $M_{B_H}(x)\le Cx$ at every $N\le x\le H$.

The same $C,N$ work at all horizons, and the same $B_H$ meets every constraint up to $H$. Witnesses at different horizons may be chosen independently. The forward implication truncates the infinite set. Conversely, take a convergent subsequence of the binary membership sequences of the witnesses. Each representation of $n$ only uses terms in $[0,n]$. Membership agreement on $[0,x]$ fixes all the counts used in $M_A(x)$, so every required inequality passes to the limit. The checked theorem `Gluing.finite_horizons_iff` also allows a prescribed envelope $G(x)$.

## Checked use with dyadic stages

The declaration `Gluing.linear_basis_of_dyadic` gives a worked use against the fixed-order body of the target. For finite stages $B_j$, provide an integer $c\ge0$ such that $2^j\le2^c m$ whenever $m\in B_j$, an index $j_0$ after which $rB_j$ covers $[2^j,2^{j+1})$, and a constant $C\ge0$ such that for every $k\ge j_0$,
$$
 M_{\bigcup_{j\le k+c} B_j}(2^k)\le C2^k.
$$
Applying `Gluing.weighted_gluing` with $W=1$ gives the infinite set $A=\bigcup_jB_j$ and exactly the target's eventual coverage and big-$O$ conclusion for this order, expressed using `Erdos1192.f_r`. The finite bound concerns the cumulative union, including tuples drawn from different stages. A bound on each individual stage leaves mixed representations to be estimated.

The written construction in sections 1–4 instead produces a cumulative bound with $W(x)=1+\log\log(3+x)$. Its stage-support and interval-coverage estimates furnish the first two hypotheses, taking early stages empty and $2^c\ge1/c_r$. The norm and geometric sums in section 4 supply the finite moment estimate for the union. The formal theorem with general $W$ transfers that estimate to $M_A(x)\le2CxW(2x)$. Producing uniform finite witnesses with *linear* prefix energy, or establishing the displayed linear cumulative estimate at every order $r\ge2$, remains the open construction problem.

## Why repeated lifts leave a loss

In (1) the pairs consisting of one repeated base element on both sides already contribute $|B|(p^{r-1}-1)/N^r$ to the increase. In this construction $p>MN$ and $|B|=MN$, so for fixed $r$ this contribution is bounded below by a positive constant per lift. The recursive instruction for $T$ halves $\log T$ up to an additive constant; explicitly $\log(4Mu)=\tfrac12\log(4MT)$. Its depth is thus $\log_2\log T+O_r(1)$.

This loss survives the passage to integers. Fix a group sum $g$ with digit encoding $m$. Its tuples have integer totals among $m+h$ for at most $r^r$ values of $h$ as in section 3. By Cauchy–Schwarz, $R_B(g)^2$ is at most $r^r$ times the sum of the squares of the counts split by $h$. Summing over $g$ and grouping at each integer total gives $E(B)\le r^rE_{\mathbb Z}(D)$. Every block contains the translate $b+D$, whose $r$-fold sums are at most $rb+rQ<X$. At every large dyadic $X$ this gives a lower bound $\gg_r X\log\log X$ for the actual square sum. Monotonicity extends it to all sufficiently large $x$. Thus the basis constructed here has square sum of order $x\log\log x$. Removing the factor requires a change to the construction.

# Fourier bounds for finite projections

## Conventions and a one-step bound

Write $E_r(B)=\sum_g R_B(g)^2$, where $R_B$ counts ordered $r$-term sums with repetition. All groups here are finite abelian. Use the unnormalized Fourier transform $\widehat f(\chi)=\sum_x f(x)\overline{\chi(x)}$. Orthogonality gives $E_r(B)=|G|^{-1}\sum_\chi|\widehat {1_B}(\chi)|^{2r}$ for $B\subseteq G$.

For $S\subseteq G\times H$, write $F_g=\{h:(g,h)\in S\}$, $m_g=|F_g|$, $h=|H|>1$, and $g_0=|G|$. On the characters trivial on $H$, the transform of $1_S$ is the transform of the weighted function $m_\bullet$ on $G$. On the other $g_0(h-1)$ characters, its total squared magnitude is
$$
g_0\left(h|S|-\sum_g m_g^2\right).
$$
This is Parseval on the whole group minus Parseval on the quotient. Jensen's inequality for the $r$-th power of the squared magnitude gives
$$
\frac{E_r(S)}{g_0 h}
\ \ge\ \frac{E_r(m_\bullet)}{g_0 h^2}
   + \frac{h-1}{g_0 h^2}
     \left(\frac{h|S|-\sum_g m_g^2}{h-1}\right)^r ,                 \tag{1}
$$
where $E_r(m_\bullet)=g_0^{-1}\sum_{\xi}|\widehat{m_\bullet}(\xi)|^{2r}$.
The same subtraction applies to any surjection onto $G$ with kernel of order $h$, because the characters of $G$ identify with the characters trivial on the kernel.

If $m_g=m$ on $B$ and vanishes elsewhere, set $h=m^r$ with $m,r\ge2$. The first term becomes $E_r(B)/g_0$. The second is
$$
\frac{|B|^r}{g_0}\,(1-1/h)
 \left(\frac{h-m}{h-1}\right)^r\ \ge\
\frac{1}{2^{r+1}}\frac{|B|^r}{g_0}.                               \tag{2}
$$
Thus any such chain starting from $|B|^r/g_0>0$ adds at least the same positive constant at each lift: that size ratio is preserved exactly. This argument uses no line structure, independent labels or coverage hypothesis.

## A bound for an arbitrary chain of projections

Let $\mu$ be a probability distribution on $G_m=\mathbb Z/p^m\mathbb Z$, with $p$ prime. Write $q_j=p^j$, let $\mu_j$ be its projection modulo $q_j$, and set $D_j=q_j\sum_a\mu_j(a)^2$. Take $D_{-1}=0$. The characters of order dividing $q_j$ account for exactly $D_j$ of the squared Fourier mass. In particular $D_j-D_{j-1}\ge0$. Applying Jensen separately to the characters in each successive difference gives
$$
\sum_{j=0}^m \frac{(D_j-D_{j-1})^r}{q_j^{\,r-1}}
\ \le\ \sum_{\chi}|\widehat\mu(\chi)|^{2r}.                         \tag{3}
$$
Using $q_j$ as the denominator only weakens the bound. The exact character count for $j>0$ is $q_j-q_{j-1}$.

For $r\ge2$, write $\alpha=1-1/r$. The quantities $q_j^{-\alpha}D_j$ are the convolution of $q_j^{-\alpha}(D_j-D_{j-1})$ with the sequence $p^{-\alpha k}$, $k\ge0$. The triangle inequality in $\ell^r$, followed by (3), yields
$$
\sum_{j=0}^m q_j\left(\sum_a\mu_j(a)^2\right)^r
\ \le\ K_{r,p}\sum_\chi |\widehat\mu(\chi)|^{2r},
\qquad K_{r,p}=(1-p^{-(1-1/r)})^{-r}.                              \tag{4}
$$
This proof permits zero probabilities and unequal weights. For nonempty $B\subseteq G_m$ let $s_j(B)$ count its occupied residues modulo $q_j$. With $\mu$ uniform on $B$, Cauchy–Schwarz gives
$$
\sum_{j=0}^m\frac{q_j}{s_j(B)^r}
\ \le\ K_{r,p}\,\frac{p^m E_r(B)}{|B|^{2r}} .                      \tag{5}
$$

## A necessary condition on any integer solution

Suppose $A$ is an order-$r$ asymptotic basis satisfying the requested $O_r(x)$ square-sum bound. For $B=A\cap[0,X]$, the basis property and a tuple count give $|B|\gg_r X^{1/r}$. Positivity gives $E_{r,\mathbb Z}(B)\le\sum_{n\le rX}f_{r,A}(n)^2\ll_r X$. Take $p=2$ and $M=2^m$ the first power of two greater than $rX$. Reducing modulo $M$ preserves the energy since all sums lie in $[0,rX]$. Formula (5) now implies
$$
\sum_{j=0}^m\frac{2^j}{s_j(B)^r}\ll_r 1
$$
with a constant which may depend on the bound for this basis. In particular, at most $O_r(L^r)$ levels can have $s_j(B)\le L\,2^{j/r}$, uniformly in $X$. A basis may be sparse among the integers while spreading much more widely over most of these residue spaces.

## Exact cyclic factorizations

Suppose that every element of $\mathbb Z/p^m\mathbb Z$ has exactly one representation as $a_1+\cdots+a_r$ with $a_i\in A_i$. Then $\prod_i|A_i|=p^m$. At each level $j=1,\ldots,m$, take a primitive $p^j$-th root $\zeta$. The product of the mask sums $\sum_{a\in A_i}\zeta^a$ is zero by the factorization. Assign that level to a factor with zero mask sum.

At a level assigned to $i$, reduce the exponents of its mask modulo $p^j$; its coefficients are the numbers of elements in the corresponding residues. The resulting integer polynomial of degree $<p^j$ is divisible by $\Phi_{p^j}(z)=\sum_{\ell=0}^{p-1}z^{\ell p^{j-1}}$. Its quotient has degree $<p^{j-1}$. Thus the $p$ residues over any residue modulo $p^{j-1}$ have equal counts in $A_i$. Every occupied parent has all $p$ children, so $s_j(A_i)=p\,s_{j-1}(A_i)$. Each other factor retains at least as many occupied residues as before. Hence $\prod_i s_j(A_i)$ grows by at least $p$ at each level. It starts at 1 and ends at $p^m$; consequently $\prod_i s_j(A_i)=p^j$ at **every** level.

Put $A=\bigcup_i A_i$. At each level, by arithmetic-geometric mean,
$$
\sum_{i=1}^r\frac{|A_i|^{2r}\,q_j}{s_j(A_i)^r}
\ \ge\ r\,\frac{(\prod_i|A_i|)^2 q_j}{\prod_i s_j(A_i)}
\ =\ r\,p^{2m}.
$$
Summing (5) over factors and using $E_r(A_i)\le E_r(A)$ proves
$$
 E_r(A)\ \ge\ K_{r,p}^{-1}(m+1)p^m.                                \tag{6}
$$
The factor sets can overlap, their sizes can differ, and their digits can depend on preceding digits. A collection of finite bases for which all elements have an ordered representation is not required to be an exact factorization. Those collections remain possible candidates.

## Provenance and reproducibility

Codex assisted in developing the constructions, writing the mathematical arguments, implementing the exact replays and preparing the Lean file. The proofs use the classical Vandermonde determinant, finite Fourier orthogonality, Jensen's inequality, Bertrand's postulate, the Chinese remainder theorem, the triangle inequality and irreducibility of prime-power cyclotomic polynomials. The finite Fourier proof uses mathlib's orthogonality of complex additive characters and its finite power-mean inequality. In the formalization the Fourier transform uses the positive sign, which has the same summed absolute moments as the conjugated-sign convention in the text. [mathlib finite duality](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Analysis/Fourier/FiniteAbelian/PontryaginDuality.lean) · [mathlib power means](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Algebra/Order/Chebyshev.lean)

The checked entry points include `Contribution.Erdos1192.equalSums_lift_one_step` and `Contribution.Erdos1192.Projection.irregular_projection_energy_bound`. The latter permits distinct fiber sizes and identifies the energy of the projected list counted with multiplicity. `regular_projection_energy_bound` gives the corresponding statement for equally many points over each occupied base point. `projection_chain` is the arithmetic telescoping step. For natural numbers, `Contribution.Erdos1192.Gluing.linear_target_iff_finite` gives the uniform finite-witness criterion and `Contribution.Erdos1192.Gluing.linear_basis_of_dyadic` gives the conditional linear use described above. The estimates for cyclic prime-power quotients and the concrete stage-energy bounds are recorded in the written proof.

The pinned contribution registry lists no accepted parent for this target. The lift constructs the finite stages, the projection bound identifies its energy cost, and the gluing proof gives a direct interface from finite witnesses to the target. These results are presented as one partial contribution. [Pinned target registry](https://github.com/conjectures-io/conjectures-contribution/tree/d45062da1406ee38ae65525cdeea5d3714025613/contributions/erdos-1192)
