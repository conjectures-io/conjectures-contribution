# Forced Pell indices and prime growth for Erdős #366

The [problem](https://www.erdosproblems.com/366) asks for $n>0$ with $n$ squarefull and $n+1$ cubefull. This file gives a complete reduction of the search to a family of deterministic sequences. In particular, one can follow a single sequence for the entire pair of squarefree cores $(14,7505)$. Its first forced step produces the 817-digit candidate in [PR #185](https://github.com/conjectures-io/conjectures-contribution/pull/185).

New primes in the mandatory indices obey a predecessor congruence, so a bounded exponent search needs only a controlled number of jumps. The existence question remains open. The set of starting points is infinite, a sequence may grow indefinitely, and determining its next term can require factoring very large integers. Neither of the two remaining cofactors in #185 is resolved here.

## How to apply the result

All names below belong to `Contribution.Erdos366.Simultaneous`.

* `witness_normal_form n` parametrizes every witness, including square successors, and gives necessary and sufficient tests for the specified integer.
* `erdos366_iff_chain` reduces the original existence question to whether a canonical sequence reaches a positive seed with modulus one.
* `mandatory_prime` lets a solver impose one prime restriction at a time. Full factorization of both seed endpoints is unnecessary when a single prime already rules out the index under consideration.
* `Index79.branch_from_candidate` handles the entire pair $(14,7505)$. Its right-hand side asks whether some iterate starting at the published candidate is a witness. `Index79.first_iff` gives the parent cofactor check at the first allowable index.

## The exact filter

For $s>0$ and $t=2k+1$, write
$$
 (\sqrt{s+1}+\sqrt{s})^t = R\sqrt{s+1}+L\sqrt{s}.
$$
The pair $(R,L)$ is computed by `coeff (s+1) s k`. The two endpoints are $n=sL^2$ and $n+1=(s+1)R^2$. Expanding the coefficients yields
$$
 \gcd(s,L)=\gcd(s,t),\qquad \gcd(s+1,R)=\gcd(s+1,t).
$$
Define $M(s)$ as the product of the distinct primes having valuation exactly one in $s$, or valuation one or two in $s+1$. Comparing prime exponents gives the exact equivalence
$$
 n\text{ is a witness}\quad\Longleftrightarrow\quad
 M(s)\mid t\quad\text{and}\quad R\gcd(s+1,t)\text{ is squarefull}.
$$
The Lean declarations are `gcd_coeff`, `witness_iff` and `seedTest_iff`. For example, a prime dividing both $s+1$ and $R$ already has exponent at least three in $(s+1)R^2$. The extra gcd in the residual prevents such a prime from causing a false rejection.

## Why one sequence suffices

If $M(s)=1$, the seed itself works. An even $M(s)$ excludes every odd exponent. Otherwise $M(s)>1$ is odd. Any successful exponent must equal $M(s)$ times another odd integer. The identity `endpoint_comp` shows that taking the mandatory power first and then the remaining odd power gives the same endpoint. Induction on the remaining exponent gives `chain_iff`. The even case maps to the absorbing failure value zero.

For completeness, write $n=aY^2$ and $n+1=bX^2$ with squarefree $a,b$. Fix the least solution $(x,y)$ of $bx^2-ay^2=1$ with $y>0$. When $b>1$, descent by the inverse square of $x\sqrt b+y\sqrt a$ recovers every solution as an odd power. The signed second coefficient falls strictly below $Y$ and stays above $-y$. Minimality excludes a negative value, and $b>1$ excludes zero. When $b=1$, all positive exponents occur. Strip off the power of two by repeatedly replacing $s$ with $4s(s+1)$ before treating the remaining odd exponent. These steps are proved in `descent`, `square_descent` and `normal_form`.

## Prime growth and a stopping rule

The new results in `Growth` control what can happen after a forced jump. Suppose $t=M(s)$ is odd and $n=sL^2$ is the resulting endpoint. The theorem `Growth.defect_after_jump` identifies the next defects exactly. A prime $p$ must divide $R$ exactly once and must be absent from $s+1$. The left endpoint is automatically squarefull. Since $s\mid n$ and $s+1\mid n+1$, repaired primes cannot reappear as new defects. The theorem `Growth.coprime_steps` proves that moduli at distinct stages are pairwise coprime.

The stronger restriction in `Growth.predecessor` is that some prime $q\mid M(s)$ satisfies
$$2q\mid p-1\qquad\text{or}\qquad 2q\mid p+1.$$
Here is the field argument. The coefficient $R$ is odd, so $p$ is odd. Over an algebraic closure of the field with $p$ elements, choose $r^2=s+1$ and $l^2=s$. The product $(r+l)(r-l)$ is one. Since $R$ vanishes modulo $p$, the two odd powers $(r+l)^t$ and $(r-l)^t$ are negatives of each other. Consequently $w=-(r+l)^2$ has $w^t=1$. It differs from one because $2r(r+l)$ is nonzero. Frobenius sends each of the two square roots to itself or its negative, hence sends $w$ to itself or its inverse. Any prime divisor $q$ of the order of $w$ therefore divides both $t$ and one of $p-1,p+1$. The latter is even and $q$ is odd.

Write $r_0$ for the least prime divisor of the initial nontrivial modulus. The prime bound in `Growth.progress_bound` is
$$
p_j\ge 2^j(r_0-1)+1
$$
for every prime of the modulus at step $j$. Every successful odd exponent is divisible by the product of the moduli in any finite prefix, by `Growth.prefix_factorization`. Thus `Growth.bounded_stopping` guarantees the following. If there is a successful exponent strictly below
$$
\prod_{i=0}^{d-1}(2^i(r_0-1)+1),
$$
then one of the first $d$ seeds is already a witness. This lets a bounded search stop after a known number of jumps on each chain. Computing each jump can still be expensive.

## The index-79 application

The two sizes below concern only the squarefree core pair $(14,7505)$. They bound the decimal length of $n$.

* **Unconditional gap.** The theorem `Growth.initial_gap` proves that a witness on these cores is either the 817-digit candidate or has at least 18,769 digits. The intermediate theorem `Growth.mandatory_multipliers` gives seven restrictions on every successful odd multiplier $m$ after index 79. For each pair $(q,p)$ below, $q\mid m$ implies $qp\mid m$. The prime $p$ occurs at the endpoint of multiplier $q$ with insufficient multiplicity, so the remaining multiplier must absorb $p$. These cases exclude $1<m<23$.
* **Bounded equivalence.** The theorem `Growth.bounded_branch_iff` says that existence of any witness on these cores with at most **2,112,356,352 digits** is equivalent to squarefullness of the original 402-digit cofactor. This leaves the cofactor test open. It does not claim uniqueness at this larger bound.

| q | 3 | 5 | 7 | 11 | 13 | 17 | 19 |
| --- | --- | --- | --- | --- | --- | --- | --- |
| p | 1423 | 33961 | 631 | 23 | 2341 | 13463 | 24889 |

For the larger bound, a failure of the first candidate would force a defect prime $p$ at the next step. Its predecessor must equal 79. The file verifies that the first coefficient $R$ is coprime to the product of $158j-1$ and $158j+1$ over $1\le j\le 16384$. Thus $p\ge2588672$ and every remaining successful multiplier is at least that large. Since the candidate is at least $10^{816}$ and an odd multiplier $m$ gives an endpoint at least its $m$-th power, the resulting decimal logarithm is at least $816\cdot2588672=2112356352$. The progression certificate uses a balanced product and kernel computation.

## Concrete use and provenance

The [parent contribution](https://github.com/conjectures-io/conjectures-contribution/tree/main/contributions/erdos-366/15bdabd005eb19067ec010a83f53e8bb4be166b15cd9fa5020d63d31796dde96) supplied the specific pair $x=855,y=19796$, the coefficient recurrence, and two candidates. The four definitions used to identify its first candidate are reproduced under `Index79` for standalone checking. Its source notes credit the original computational search.

Here `least_of_small` proves that this is the least solution on its branch. The seed $14\cdot19796^2=5486342624$ has $M(s)=79$. Consequently the entire branch reduces to the odd exponents $79(2j+1)$. The theorem `Index79.first_is_lower_bound` puts every possible witness on this branch at or above the published candidate. This concerns one core pair, while the general reduction covers all core pairs.

The proof also develops the authors' working notes on odd-power composition for the separate $(431,3)$ example. The new steps are the paired gcd identities, exact modulus, descent for arbitrary cores with the square-successor case, deterministic iteration theorem, prime progression rule, bounded stopping criterion and the complete $(14,7505)$ application. It imports the [pinned Formal Conjectures target](https://github.com/conjectures-io/conjectures-tasks/tree/2a58149e6edb0f1dc15b32391f8c29fdd85e9db3/pool/tier-1/erdos-366-formalized) and uses Mathlib's [squarefree decomposition](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Data/Nat/Squarefree.lean) and [factorization tools](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Data/Nat/Factorization/Basic.lean). OpenAI Codex assisted with the mathematical arguments, Lean implementation and verification.

---

# An index sieve for the Pell branch with squarefree cores 431 and 3

For [Erdős #366](https://www.erdosproblems.com/366), consider a witness of the form
$n=431y^2$, $n+1=3z^2$ with $n$ squarefull and $n+1$ cubefull. This contribution
proves that every such $n$ has at least **94099895179334669463401345013321 decimal
digits**. This lower bound applies only to this pair of squarefree cores. The
unrestricted existence question remains open. A witness could have a different pair of
squarefree cores, outside this argument.

## How to use the result

All declarations below are in `Contribution.Erdos366.PellSieve`. Given
`hleft : Nat.Full 2 n`, `hright : Nat.Full 3 (n+1)`, `hl : n = 431*y^2` and
`hr : n+1 = 3*z^2`, the expression
`core_pair_lower_bound hleft hright hl hr` gives the lower bound on
`Nat.log 10 n`. The theorem `core_pair_digits` expresses the result in decimal digits.
In a search bounded by `hsmall : Nat.log 10 n < 94099895179334669463401345013320`,
`(Nat.not_lt_of_ge (core_pair_lower_bound hleft hright hl hr)) hsmall` closes this branch.

For an unbounded search, `core_pair_sieve` returns the Pell index restriction.
A solver handling a different pair of cores can apply `defect_forces_multiplier`
to a prime that divides the first coefficient of an odd power exactly once.
It suffices to check that the prime divides neither the first radicand nor
the second radicand times the square of its coefficient.

## Argument

1. Reduction modulo 8 forces $4\mid z$. Cubefullness of $3z^2$ forces $3\mid z$.
   Writing $z=12x$ gives $432x^2-431y^2=1$.
2. The theorem `orbit_complete` uses descent to prove that all nonnegative
   solutions arise as coefficients of $(\sqrt{432}+\sqrt{431})^{2k+1}$.
   The inverse step takes $(x,y)$ to $(863x-862y,863y-864x)$.
3. At index $t=2k+1$, the coefficient $y$ satisfies $y\equiv t\pmod{431}$.
   Squarefullness on the left therefore requires $431\mid t$.
4. At index 431 the coefficient of $\sqrt{432}$ has the certified prime
   $p=72776407717969581951586500397$ to exact multiplicity one. The general
   `oddPow_expansion` computes the first coefficient after a further odd power
   $m=2j+1$ as $x(m(By^2)^j + Ax^2r)$ for a natural $r$, with
   $A=432$ and $B=431$ here. Cubefullness of the right endpoint forces
   $p\mid m$. Thus $431p\mid t$.
5. The left coefficient grows by at least a factor of 1000 per step. Hence
   $n\ge 10^{6k+2}=10^{3t-1}$. The logarithmic theorem and its digit-count
   corollary avoid expanding the large power in the kernel.

## Lineage and sources

The parent is [contribution 15bdabd005eb](https://github.com/conjectures-io/conjectures-contribution/tree/main/contributions/erdos-366/15bdabd005eb19067ec010a83f53e8bb4be166b15cd9fa5020d63d31796dde96)
from [PR #185](https://github.com/conjectures-io/conjectures-contribution/pull/185).
Its index-431 prime, Lucas primality certificate, and factorization argument
are reused here. The certificate is included under `Certificate` to allow a
standalone Lean check. The new results propagate the defect to infinitely
many indices, classify the entire indicated branch by descent, and bound
the size of any remaining witness in it. The parent's two other candidate
cofactors remain undecided by this argument.

The proof uses the pinned [problem statement and definitions](https://github.com/conjectures-io/conjectures-tasks/tree/2a58149e6edb0f1dc15b32391f8c29fdd85e9db3/pool/tier-1/erdos-366-formalized)
and Mathlib's [Lucas primality criterion](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/NumberTheory/LucasPrimality.lean).
OpenAI Codex assisted with the mathematical argument, Lean proof and verification.
