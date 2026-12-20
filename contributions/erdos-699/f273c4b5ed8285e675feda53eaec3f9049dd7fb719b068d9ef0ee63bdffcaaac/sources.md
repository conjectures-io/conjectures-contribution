# Sources and provenance: partial contribution to `erdos-699`

## Target

`Erdos699.erdos_699`, from
[`FormalConjectures/ErdosProblems/699.lean`](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/699.lean):
for every `1 ≤ i < j ≤ n / 2` some prime `p ≥ i` divides
`Nat.gcd (Nat.choose n i) (Nat.choose n j)`. The problem is open.

## The obstacle this contribution attacks

A counterexample is a triple `1 ≤ i < j ≤ n / 2` with no prime `p ≥ i` dividing the gcd. The
problem is listed as falsifiable, but nothing bounds `n` in terms of `j`, so no search can be
complete, and the binomial coefficients are too large to evaluate for the `n` that matter. This
file confines every counterexample to an explicit region and supplies a test that rules out
candidates without evaluating `C(n, j)`.

## The delta (what the file adds)

Namespace `Contribution.Erdos699Reductions`, 59 declarations, all proved.

* `le_sq_of_counterexample`, `of_sq_lt`: every counterexample has `n ≤ j²`. Erdős and Szekeres'
  identity gives `C(n, i) ∣ g · C(j, i)` (`choose_dvd_gcd_mul`), so `g ≥ (n / j)^i`
  (`choose_mul_pow_le`); if every prime factor of `g` is below `i`, then `g ≤ n^{i/2}`, because
  `p^{v_p C(n, i)} ≤ n` (`le_pow_card_of_dvd_choose`) and at most `i / 2` primes lie below `i`
  (`two_mul_card_le`).
* `factorization_choose_le_maxVal`, `gcd_le_capProd`, `prime_le_of_counterexample`, `exclusion`:
  `v_p(C(n, i)) ≤ max_{k < i} v_p(n - k)`; in a counterexample the gcd is at most
  `G(n, i) = ∏_{p < i} p^{a_p}` and every prime factor of `n(n - 1)⋯(n - i + 1)` is at most `j`;
  together they give a test that rules out a given `n`, `i` for every `j ≤ J`.
* `I3.digit_lemma`, `I3.i3_bound`: every `i = 3` counterexample has
  `(n - 2)(n - 1)² < 18 j² (j - 1)²`.
* `pow_lt_capProd_pow`, `reduction`, `false_of_seven_mul_card_le`,
  `seven_mul_card_primesBelow_le` (`7 π(i - 1) ≤ 2i` for `i ≥ 63`, by a mod-210 sieve and a
  `decide +kernel` check on `63 ≤ i < 273`), `of_le_J`: for `i ≥ 63` a counterexample has
  `n ≤ j^{7/5}` up to rounding; for `4 ≤ i < 63` the candidates with `j ≤ J` reduce to a finite
  enumeration. `of_le_J` takes the two computations (the direct search and the candidate check)
  as explicit hypotheses; nothing is assumed beyond them.
* Use sites, with the reward theorem's binders: `erdos_699_iff_sq_le` (the target's right-hand
  side is equivalent to its restriction to `n ≤ j²`), `erdos_699_three` (the `i = 3` case when
  `18 j² (j - 1)² ≤ (n - 2)(n - 1)²`) and `erdos_699_of_large_i` (every `i ≥ 63` once
  `j^7 ≤ (n - 1)^5`).

Not claimed: the remaining region (`2j ≤ n ≤ j^{7/5}` for `i ≥ 63`, and unbounded `j` for
`4 ≤ i < 63`) is open. The author's computer search (no counterexample for `n` below
2,199,024,000,000) is not part of this file.

## Relation to prior contributions

No parent. One earlier contribution on this target,
[`e32064b618cb`](https://github.com/conjectures-io/conjectures-contribution/tree/main/contributions/erdos-699/e32064b618cbd1792496b4a0c44b9ce84ad80533fc5d15a3258cb278f7883870),
packages Kummer's theorem as a divisibility test and proves the case `i = 1`. This file does not
build on it and proves none of its statements. Both use Kummer through Mathlib's
`padicValNat_choose` / `Nat.factorization_choose_le_log`, in different forms.

## Novelty relative to the pinned environment

The pinned formal-conjectures base (`7d1a8c9`) contains the statement `erdos_699` with no proof.
Later versions of formal-conjectures add the variant `erdos_699.variants.of_sq_lt` (the statement
of `of_sq_lt` here), with the author's proof registered on Palomar (see below); it is not in the
pinned base. No declaration in formal-conjectures shares a name with this file's declarations.

## Verification

Compiled on 20 December 2026 against the workspace that this repository's CI uses:
formal-conjectures at base `7d1a8c9` with the pinned audit patch (sha256 `82b0f491…`, from
conjectures-tasks `2a58149`), Lean 4.33.1, Mathlib `0df444a` (`v4.33.1`). After
`lake build FormalConjectures.ErdosProblems.«699»`, the file was checked with `lake env lean`.
Result: **zero errors and zero warnings**. `#print axioms` on `le_sq_of_counterexample`,
`of_sq_lt`, `factorization_choose_le_maxVal`, `gcd_le_capProd`, `prime_le_of_counterexample`,
`exclusion`, `I3.digit_lemma`, `I3.i3_bound`, `reduction`, `false_of_seven_mul_card_le`,
`seven_mul_card_primesBelow_le`, `of_le_J` and the three use sites reports
`[propext, Classical.choice, Quot.sound]` for each; the `#print` lines were appended to a
temporary copy only. The repository's own Lean-source rules (C019–C021, C024) report no findings.

The author's published files were written for Lean 4.36.0-rc1 and Mathlib `v4.36.0-rc1`. The only
changes for this environment: two calls to `Finset.prod_le_prod` became `Finset.prod_le_prod'`
and one call to `Finset.prod_le_prod_of_subset_of_one_le` became
`Finset.prod_le_prod_of_subset_of_one_le'` (the monoid versions of the same lemmas); the module
headers were removed and the four files joined into one namespace. New in this submission: the
three use sites.

## Prior publication and authorship

Author: Paul J. Lee ([ORCID 0009-0009-4808-6177](https://orcid.org/0009-0009-4808-6177)).
Published in [Paulee314/erdos699-lean](https://github.com/Paulee314/erdos699-lean): the `n ≤ j²`
bound on 26 October 2026, registered as
[PALOMAR-2026-10-27-000020](https://palomar-registry.org/entry.html?id=PALOMAR-2026-10-27-000020&version=1);
the exclusion test, the `i = 3` bound and the `i ≥ 4` reduction on 10 December 2026; release
v1.0.0 archived on Zenodo, DOI
[10.5281/zenodo.25396614](https://doi.org/10.5281/zenodo.25396614). The statement of `of_sq_lt`
follows the formal-conjectures statement of `erdos_699` (Apache 2.0). The author has the right to
submit this work.

## AI assistance disclosure

As the project's README states, the Lean code was written by an AI agent (Claude, Anthropic) at
the author's direction, compiling against Lean and iterating on the errors; the author chose what
to formalize and published the result. The `i = 3` argument was found with an AI model
(Anthropic) and checked by the formalization. No human expert has reviewed this work. For this
submission Claude (Anthropic) ported the files to the pinned environment, wrote the three use
sites, assembled the self-contained file and drafted this note. The author is responsible for the
content.

## References

* Erdős Problem 699: <https://www.erdosproblems.com/699>
* P. Erdős and G. Szekeres, Some number theoretic problems on binomial coefficients,
  Austral. Math. Soc. Gaz. 5 (1978), 97–99.
* Formal statement: <https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/699.lean>
* Author's project: <https://github.com/Paulee314/erdos699-lean>
