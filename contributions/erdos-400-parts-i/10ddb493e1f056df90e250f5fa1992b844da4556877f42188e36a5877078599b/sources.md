# Bounding the sum in Erdős 400 for every number of factors

[Part (i)](https://conjectures.io/problems/erdos400-erdos-400-parts-i) asks for an asymptotic equivalent for each k ≥ 2. This contribution proves an upper bound on that sum. It does not establish convergence or identify the constant.

For k factorials with product dividing n! and arguments summing to n+r, let v be the exponent of a prime p in the product of the integers n+1 through n+r+1. Then

    v_p((r+1)!) ≤ v ≤ (k−1) floor(log_p(n+r+1)).

The extra endpoint comes from the shifted binomial row. Split the total into a and b. If p does not divide a+b+1, use the usual bound on the exponent of p in the binomial coefficient. Otherwise at least one of a+1 and b+1 is prime to p. Shift to row a+b+1 on that side. Repeat for the remaining factors, dropping the extra endpoint on each smaller row by divisibility. The lower bound follows by comparing with the binomial coefficient for n+(r+1). Use `window` to discard possible values of r without searching all k-tuples.

For the sum, all logarithms in the following display are integer logarithms to base 2. Put

    L = log(kx+1)
    T = (k−1)L + log(kL+1)
    cap(k,x) = (k−1)log(x+T+1) + log(T+1).

Legendre's formula and the number of binary digits imply r ≤ (k−1)log(n+r+1) + log(r+1). For n between 1 and x each argument is at most x, so the first estimate is r ≤ kL. Substitution gives r ≤ T. A second substitution gives r ≤ cap(k,x). The declaration `sum_le` bounds the exact numerator in the question by x times this cap. The power of this estimate is its uniformity in n. For example, with k = 2 and x = 81, L = 7, T = 10 and cap = 9. The bound is 729 and exact enumeration gives 210.

The Lean definition `g` matches the [Formal Conjectures source](https://github.com/google-deepmind/formal-conjectures/blob/7d1a8c9912747679d0093f6d1216420c33ee5ffa/FormalConjectures/ErdosProblems/400.lean), licensed under Apache 2.0 by the Formal Conjectures Authors. The row argument is adapted from Jacob Branch’s [two-factor file](https://github.com/oakplank/mathematics/blob/605bbad7753c7999f6d1eb9e3e0432f471767599/erdos/400-factorial-excess/BinaryBound.lean). See [Farhi’s row identity](https://arxiv.org/abs/0906.2295), [Li’s bounds](https://arxiv.org/abs/2606.23661) and the [earlier discussion](https://www.erdosproblems.com/forum/thread/400). The formal contribution is the general prime-window argument and its application to the actual maximum and sum. No priority claim is made for the order of growth. Jacob Branch directed the project and used AI tools for the mathematical argument and Lean formalization.
