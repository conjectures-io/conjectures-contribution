# Erdős 324 · A uniform restriction on quintic collisions

## Target and use

The [pinned task](https://github.com/conjectures-io/conjectures-tasks/blob/2a58149e6edb0f1dc15b32391f8c29fdd85e9db3/pool/tier-1/erdos-324-variants-quintic-formalized/source-metadata.json) asks for injectivity of the sum of two fifth powers on natural pairs with strictly increasing entries. See also [Formal Conjectures](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/324.lean) and [the platform problem](https://conjectures.io/problems/erdos324-erdos-324-variants-quintic).

Suppose a < b, c < d and a⁵ + b⁵ = c⁵ + d⁵. Set s = a+b, t = c+d and g = gcd(s,t). The theorem `Contribution.QuinticRatio.obstruction` proves that distinct pairs require

- max(s,t) ≥ 71g,
- min(s,t) ≥ 41g.

These inequalities hold at every integer scale, including when a or c is zero. There is no coprimality hypothesis on either input pair. The full conjecture remains open for the remaining ratios.

Given the equality `he` and strict inequalities `hab` and `hcd`, use `injective_on_small_ratios hab hcd he` with either strict reverse inequality to conclude a = c and b = d. For a search by reduced ratios, the theorem `ratio` works with an explicitly supplied coprime numerator u and denominator v and the equality v·s = u·t, orienting s > t. Equal sums are settled separately by `same_sum`.

## Argument

Use x for the smaller entry and r for the gap. Write S = 2x+r and V = x⁵+(x+r)⁵. Factoring gives V = S Q, where

    Q = x⁴ + 2x³r + 4x²r² + 3xr³ + r⁴,
    16Q = S⁴ + 10S²r² + 5r⁴.

The centered identity proves uniqueness at equal S and yields S⁵ ≤ 16V. Together with V ≤ S⁵ on the other side, this gives 4u < 7v. The constants here deliberately use the elementary inequality 16·4⁵ < 7⁵.

For a reduced ratio u/v, canceling the sum equations gives u·Q(x,r) = v·Q(y,t). The lemma `descend` removes any common divisor of the four input variables by strong induction on the positive gap. Both equations and the reduced ratio are preserved.

If a prime p dividing u has no nontrivial quartic zero modulo p, then p divides both y and t. Consequently p⁴ divides Q(y,t). Primitivity prevents p from dividing Q(x,r), so p⁴ divides u. The general lemma `force_four` applies here to 2, 3, 7 and 47. For p = 5, the linear equation forces 5 ∣ S(x,r). The quartic on this side is then a multiple of 5, so 25 divides the opposite quartic. This forces both opposite variables to be multiples of 5. On the first side the quartic is now 5 modulo 25, and `force_five` gives 125 ∣ u. The same tests apply to v.

Suppose u < 71. Both components are coprime to 15. Fifth powers reduce to their bases modulo 3 and 5, so s and t agree modulo both primes. When a common sum residue vanishes, directly canceling that sum is invalid. The proof instead uses the quartic equation. At 3 the primitive-side quartic is 2 modulo 3. At 5 it is 5 modulo 25. The other side has to match these cases since both components are units and the quadruple is primitive. This proves u ≡ v modulo 15 even when 3 or 5 divides g.

The size bound forces u − v = 15. Exactly one component is even, hence divisible by 16. Excluding multiples of 3 leaves only 47/32 and 64/49. The former contradicts the fourth-power rule at 47 and the latter at 7. The bound v ≥ 41 follows from 4u < 7v and u ≥ 71.

## Provenance and scope

[ProofAtlas on equal sums of two fifth powers](https://www.proofatlas.ai/collaboration/equal-sums-of-two-fifth-powers/) reports a reduced-ratio bound and individual exclusions in earlier work. It motivated the choice of parameter. No informal priority claim is made for the approach or numerical bound. The contribution is a standalone kernel-checked elementary proof and a directly usable injectivity theorem. The pinned contribution index showed no previous entry for this target.

OpenAI Codex developed the Lean implementation and notes. Local Python exploration guided the choice of moduli. A separate replay used the symmetric quartic in the two original entries, checked all residue pairs at the specified moduli, and independently reproduced the small-ratio exclusions. The ratio 71/41 passes these particular filters. This gives no evidence of an actual collision. The proof imports only Init and trusts no external computation.
