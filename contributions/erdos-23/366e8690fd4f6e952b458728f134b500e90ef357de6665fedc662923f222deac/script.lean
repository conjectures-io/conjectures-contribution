import Mathlib

/-!
# Erdős Problem 23: the vertex step of the recursion `a(n) ≤ a(n-1) + ⌊deg/2⌋`

Write `a(G)` for the fewest edges whose removal makes `G` bipartite. OEIS A389646 records the
recursion `a(n) ≤ a(n-1) + n/5` (proof by Martin Fuller). It has two ingredients:

1. a non-bipartite triangle-free graph on `n` vertices has a vertex `x` of degree at most `2n/5`
   (Andrásfai–Erdős–Sós), and
2. once `G - x` has been 2-coloured, `x` can be given the colour used by at most half of its
   neighbours, so at most `⌊deg x / 2⌋` new monochromatic edges appear.

This file proves ingredient 2 for any finite simple graph, in the colouring form, together with the
bridge from colourings to the form used in `Erdos23.erdos_23` (a bipartite subgraph `H ≤ G` and a
count of `G.edgeFinset \ H.edgeFinset`). Ingredient 1 is not included.
-/

open SimpleGraph Finset

namespace Contribution.ErdosTwentyThreeVertexStep

open scoped Classical

variable {V : Type*} [Fintype V] (G : SimpleGraph V)

/-- An unordered pair whose two endpoints get the same colour under `c`. -/
def SameColor (c : V → Bool) (e : Sym2 V) : Prop :=
  Sym2.lift ⟨fun a b => c a = c b, fun _ _ => propext eq_comm⟩ e

omit [Fintype V] in
@[simp] lemma sameColor_mk (c : V → Bool) (a b : V) : SameColor c s(a, b) ↔ c a = c b := Iff.rfl

/-- The edges of `G` that the colouring `c` leaves monochromatic. -/
noncomputable def mono (c : V → Bool) : Finset (Sym2 V) :=
  G.edgeFinset.filter (SameColor c)

/-- The subgraph of `G` keeping exactly the edges that `c` colours properly. -/
def properPart (G : SimpleGraph V) (c : V → Bool) : SimpleGraph V where
  Adj a b := G.Adj a b ∧ c a ≠ c b
  symm := ⟨fun _ _ h => ⟨h.1.symm, fun e => h.2 e.symm⟩⟩
  loopless := ⟨fun _ h => h.2 rfl⟩

omit [Fintype V] in
@[simp] lemma properPart_adj (G : SimpleGraph V) (c : V → Bool) (a b : V) :
    (properPart G c).Adj a b ↔ G.Adj a b ∧ c a ≠ c b := Iff.rfl

/-- Bridge to the statement of Erdős 23: every 2-colouring `c` gives a bipartite `H ≤ G` whose
missing edges are exactly the monochromatic edges of `c`. -/
theorem exists_bipartite_of_coloring (c : V → Bool) :
    ∃ H ≤ G, H.IsBipartite ∧ (G.edgeFinset \ H.edgeFinset).card = (mono G c).card := by
  refine ⟨properPart G c, fun a b h => ((properPart_adj G c a b).1 h).1, ?_, ?_⟩
  · have C : (properPart G c).Coloring Bool :=
      Coloring.mk c (fun {v w} h => ((properPart_adj G c v w).1 h).2)
    simpa using C.colorable
  · congr 1
    ext e
    induction e using Sym2.ind with
    | h a b =>
      simp only [mem_sdiff, mem_edgeFinset, mem_edgeSet, mono, mem_filter, sameColor_mk,
        properPart_adj]
      tauto

/-- The vertex step: recolouring a single vertex `v` with the colour used by at most half of its
neighbours costs at most `⌊deg v / 2⌋` monochromatic edges beyond those not touching `v`. -/
theorem exists_recolor (c : V → Bool) (v : V) :
    ∃ t : Bool, 2 * (mono G (Function.update c v t)).card ≤
      2 * ((mono G c).filter (fun e => v ∉ e)).card + G.degree v := by
  -- edges away from `v` do not see the recolouring
  have away : ∀ t : Bool, (mono G (Function.update c v t)).filter (fun e => v ∉ e) =
      (mono G c).filter (fun e => v ∉ e) := by
    intro t
    ext e
    induction e using Sym2.ind with
    | h a b =>
      simp only [mono, mem_filter, mem_edgeFinset, mem_edgeSet, sameColor_mk, Sym2.mem_iff,
        not_or]
      constructor
      · rintro ⟨⟨hab, hc⟩, ha, hb⟩
        refine ⟨⟨hab, ?_⟩, ha, hb⟩
        rwa [Function.update_of_ne (Ne.symm ha), Function.update_of_ne (Ne.symm hb)] at hc
      · rintro ⟨⟨hab, hc⟩, ha, hb⟩
        refine ⟨⟨hab, ?_⟩, ha, hb⟩
        rwa [Function.update_of_ne (Ne.symm ha), Function.update_of_ne (Ne.symm hb)]
  -- edges at `v` correspond to neighbours of colour `t`
  have at_v : ∀ t : Bool, (mono G (Function.update c v t)).filter (fun e => v ∈ e) =
      ((G.neighborFinset v).filter (fun u => c u = t)).image (fun u => s(v, u)) := by
    intro t
    ext e
    induction e using Sym2.ind with
    | h a b =>
      simp only [mono, mem_filter, mem_edgeFinset, mem_edgeSet, sameColor_mk, Sym2.mem_iff,
        mem_image, mem_neighborFinset]
      constructor
      · rintro ⟨⟨hab, hc⟩, rfl | rfl⟩
        · have hb := (G.ne_of_adj hab).symm
          rw [Function.update_self, Function.update_of_ne hb] at hc
          exact ⟨b, ⟨hab, hc.symm⟩, rfl⟩
        · have ha := G.ne_of_adj hab
          rw [Function.update_self, Function.update_of_ne ha] at hc
          exact ⟨a, ⟨hab.symm, hc⟩, Sym2.eq_swap⟩
      · rintro ⟨u, ⟨hvu, hcu⟩, he⟩
        have hu : u ≠ v := (G.ne_of_adj hvu).symm
        rcases Sym2.eq_iff.1 he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · refine ⟨⟨hvu, ?_⟩, Or.inl rfl⟩
          rw [Function.update_self, Function.update_of_ne hu, hcu]
        · refine ⟨⟨hvu.symm, ?_⟩, Or.inr rfl⟩
          rw [Function.update_self, Function.update_of_ne hu, hcu]
  have card_at_v : ∀ t : Bool, ((mono G (Function.update c v t)).filter (fun e => v ∈ e)).card =
      ((G.neighborFinset v).filter (fun u => c u = t)).card := by
    intro t
    rw [at_v t, card_image_of_injective _ (fun x y h => Sym2.congr_right.1 h)]
  have split : ∀ t : Bool, (mono G (Function.update c v t)).card =
      ((mono G c).filter (fun e => v ∉ e)).card +
        ((G.neighborFinset v).filter (fun u => c u = t)).card := by
    intro t
    rw [← card_at_v t, ← away t, add_comm]
    exact (card_filter_add_card_filter_not (s := mono G (Function.update c v t))
      (fun e => v ∈ e)).symm
  have total : ((G.neighborFinset v).filter (fun u => c u = true)).card +
      ((G.neighborFinset v).filter (fun u => c u = false)).card = G.degree v := by
    rw [← card_neighborFinset_eq_degree]
    have := card_filter_add_card_filter_not (s := G.neighborFinset v) (fun u => c u = true)
    simpa using this
  by_cases h : ((G.neighborFinset v).filter (fun u => c u = true)).card ≤
      ((G.neighborFinset v).filter (fun u => c u = false)).card
  · exact ⟨true, by rw [split]; omega⟩
  · exact ⟨false, by rw [split]; omega⟩

end Contribution.ErdosTwentyThreeVertexStep
