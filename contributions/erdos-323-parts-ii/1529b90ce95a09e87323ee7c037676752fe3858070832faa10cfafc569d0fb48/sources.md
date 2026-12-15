# An inverse theorem for Erdős 323(ii)

**Use**. Apply `Contribution.Erdos323ii.inverse_323` at the desired pair of exponents. Either the exact lower bound holds, or **one** signed sum of `m + 1` powers has finite level subsets growing faster than every constant times the box side, with all the structure below. A solver may restrict attention to those subsets, even if other parts of the same levels are exceptional. This is a partial proof of the [formalized target](https://github.com/conjectures-io/conjectures-tasks/tree/2a58149e6edb0f1dc15b32391f8c29fdd85e9db3/pool/tier-1/erdos-323-parts-ii-formalized). No exclusion of the second alternative is claimed. The alternatives need not be mutually exclusive.

## What the second alternative gives

In the namespace `Contribution.Erdos323ii.Uniform`, `Obstruction` supplies an ultrafilter of scales P tending to infinity. At each index the selected rational points lie in a single fibre. For the application these are integer points of [0,P) in each coordinate. Fibre values can change with the index.

* `Large` means the cardinality eventually exceeds C(P + 1) for each fixed C. For any fixed finite polynomial list, `SectionBound` gives a constant M such that eventually **every** rational linear combination either vanishes everywhere on the selected set or has at most M(P + 1) zeros there. One may choose coefficients after seeing the sample. This is much more restrictive than just having many points. It does not assert one simultaneous cutoff for infinitely many polynomial lists.
* The set of internal points in an ultrapower of the rationals is infinite and lies in one fibre. Every point avoids each nonzero rational polynomial. The ideal over the ultrapower is prime. One finite marking records the fibre coordinates and the coefficients of ideal generators. All its marked powers have prime rational vanishing ideal. A polynomial over a number field vanishing on all rational points of the rational closure cannot separate a marked point after passage to a common extension. See `Model`, `SparseOver` and `descend`.
* `obstruction_iff` works for arbitrary finite rational polynomial maps, scale-dependent domains and budgets. Its converse concerns failure of `OpenBound`, not failure of the Erdős bound. `uniform_sections` obtains the constant by maximizing the proper intersection at each index and applying `Robust` to that moving family.

## Reuse

Place this example after the file. The only additional input here is the expressly stated exclusion.

```lean
open Filter
open scoped Asymptotics
open Contribution.Erdos323ii
open Contribution.Erdos323ii.Uniform

example {k m : ℕ} (hm : 1 ≤ m) (hk : m < k)
    (exclude : ∀ (I : Type) [Fintype I] (a : I → ℤ), Fintype.card I = m + 1 →
      (∀ i, a i = 1 ∨ a i = -1) → ¬Obstruction (diagonal k a) (box I) id) :
    (fun x : ℕ => (x : ℝ) ^ ((m : ℝ) / (k : ℝ))) =O[atTop]
      (fun x : ℕ => (f k m x : ℝ)) := by
  rcases inverse_323 hm hk with h | ⟨I,fi,a,hc,ha,ho⟩
  · exact h
  · exact (exclude I a hc ha ho).elim
```

For a direct counting argument, `lower_bound_of_slices` accepts a linear bound on each signed level outside a fixed polynomial zero set for each sign pattern. A maximal block of coordinates extendible to a good tuple either has size m+1 and pays the slice bound, or has size at most m and leaves only boundedly many choices per remaining coordinate. This counts exceptional and diagonal collisions too. The second moment gives the power-sum image bound without an exponent loss. `part_ii_one` settles the elementary one-summand case.

## Provenance

* The [Formal Conjectures authors](https://github.com/google-deepmind/formal-conjectures/blob/7d1a8c9912747679d0093f6d1216420c33ee5ffa/FormalConjectures/ErdosProblems/323.lean) supply the problem and the definition of `f` (Apache-2.0). Its body is unchanged in a new namespace. The only imports are from [Mathlib](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474).
* [Davidson and Wooley, Bombieri–Lang, Hypothesis K* and Waring’s problem](https://hexagonmath.org/pdf/2612.01182v1), §§2 and 4, are a direct antecedent for the uniformity question, signed coordinate blocks and exceptional loci. The present Lean argument uses an elementary extension test instead of a dimension estimate for the common exceptional locus. It does not assume their conditional bounds.
* [Caporaso, Harris and Mazur](https://doi.org/10.1090/S0894-0347-97-00195-1) are an antecedent for fibre-power methods. For related ultraproduct and general-position methods see [Bays and Breuillard](https://arxiv.org/abs/1806.03422). No priority is claimed for those methods, polynomial root bounds, Noetherianity, descent by a basis or the second moment.
* The contribution is the Lean construction combining the maximal-block count, extraction at a prescribed cardinality scale, uniform control of moving sections and marked-power transfer in one inverse theorem. It uses no prior contribution as code or mathematical input. There are no contribution parents. The original development for Vasily Psykovsky used substantial AI assistance in derivation, Lean programming, testing and writing. No independent human expert review is claimed. The Lean source carries the Apache-2.0 notice and the licence is included.
