import Mathlib

/-!
# Erdős Problem 23: the recursion `a(n) ≤ a(n-1) + n/5`, assembled

Every triangle-free graph on `N` vertices can be made bipartite by deleting at most
`N(N+1)/10` edges; for `N = 5n` that is at most `n(5n+1)/2` edges. This is the bound that the
recursion `a(n) ≤ a(n-1) + n/5` of OEIS A389646 (proof attributed to Martin Fuller) gives, now
proved end to end in the form of `Erdos23.erdos_23` (a bipartite `H ≤ G` and a count of
`G.edgeFinset \ H.edgeFinset`).

Ingredients, all in this file so it stands alone:

* the vertex step: recolouring one vertex costs at most `deg/2` new monochromatic edges,
  and the colouring-to-bipartite-subgraph bridge (as in contribution `366e8690…`);
* the Andrásfai–Erdős–Sós degree bound (as in contribution `b490f881…`), sharpened so that
  `n` counts only a set `T` containing every non-isolated vertex, which is what the induction
  needs when it works inside a vertex subset;
* the induction over vertex subsets that joins them.

This is far from `n²`; the point is a complete, checked chain from the two lemmas to the
target's form, which later sharper arguments can reuse.
-/

open SimpleGraph Finset

namespace Contribution.ErdosTwentyThreeRecursion

section VertexStep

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

end VertexStep

section AES

open scoped Classical

variable {V : Type*} {G : SimpleGraph V}

/-- A walk of length exactly `b - a` between positions `a ≤ b ≤ length` of a walk. -/
lemma exists_subwalk {u v : V} (w : G.Walk u v) {a b : ℕ} (hab : a ≤ b) (hb : b ≤ w.length) :
    ∃ q : G.Walk (w.getVert a) (w.getVert b), q.length = b - a := by
  refine ⟨((w.drop a).take (b - a)).copy rfl ?_, ?_⟩
  · rw [Walk.drop_getVert]
    congr 1
    omega
  · simp only [Walk.length_copy, Walk.take_length, Walk.drop_length]
    omega

/-- Two edges from `x` closing a walk give a closed walk two longer. -/
lemma closed_through {x y z : V} (q : G.Walk y z) (hy : G.Adj x y) (hz : G.Adj x z) :
    ∃ c : G.Walk x x, c.length = q.length + 2 := by
  refine ⟨Walk.cons hy (q.concat hz.symm), ?_⟩
  simp [Walk.length_concat]

/-- The property used to pick a shortest odd closed walk. -/
def OddClosed (G : SimpleGraph V) (L : ℕ) : Prop := ∃ u, ∃ w : G.Walk u u, w.length = L ∧ Odd L


variable [Fintype V]

/-- **Andrásfai–Erdős–Sós degree bound**, relative form: if `G` is triangle-free and not
bipartite and `T` contains every vertex that has a neighbour, then some vertex with a
neighbour has `5 · deg ≤ 2 · |T|`. -/
theorem exists_degree_le_of_support (hT : G.CliqueFree 3) (hnb : ¬ G.IsBipartite)
    (T : Finset V) (hTs : ∀ x y, G.Adj x y → x ∈ T) :
    ∃ v : V, (∃ y, G.Adj v y) ∧ 5 * G.degree v ≤ 2 * T.card := by
  have hex : ∃ L, OddClosed G L := by
    have : ¬ ∀ (u : V) (w : G.Walk u u), Even w.length := fun h =>
      hnb (two_colorable_iff_forall_loop_even.2 h)
    push_neg at this
    obtain ⟨u, w, hw⟩ := this
    exact ⟨w.length, u, w, rfl, Nat.not_even_iff_odd.1 hw⟩
  set L := Nat.find hex with hLdef
  obtain ⟨u, w, hwL, hLodd⟩ := Nat.find_spec hex
  rw [← hLdef] at hwL hLodd
  have hmin : ∀ m < L, ¬ OddClosed G m := fun m hm => Nat.find_min hex hm
  -- L ≥ 5
  have hL1 : L ≠ 1 := by
    intro h
    have hadj := w.adj_getVert_succ (i := 0) (by omega)
    rw [Walk.getVert_zero, show (0 + 1 : ℕ) = w.length by omega, Walk.getVert_length] at hadj
    exact G.loopless.irrefl _ hadj
  have hL3 : L ≠ 3 := by
    intro h
    have h01 := w.adj_getVert_succ (i := 0) (by omega)
    have h12 := w.adj_getVert_succ (i := 1) (by omega)
    have h23 := w.adj_getVert_succ (i := 2) (by omega)
    rw [show (2 + 1 : ℕ) = w.length by omega, Walk.getVert_length] at h23
    rw [Walk.getVert_zero] at h01
    apply hT {u, w.getVert 1, w.getVert 2}
    rw [is3Clique_triple_iff]
    exact ⟨h01, h23.symm, h12⟩
  have hL5 : 5 ≤ L := by
    obtain ⟨k, hk⟩ := hLodd
    omega
  -- no vertex sees three positions
  have no_three : ∀ (x : V) (a b c : ℕ), a < b → b < c → c < L →
      G.Adj x (w.getVert a) → G.Adj x (w.getVert b) → G.Adj x (w.getVert c) → False := by
    intro x a b c hab hbc hcL ha hb hc
    have key : ((b - a) % 2 = 1 ∧ (c - b) + (L - c + a) > 2) ∨
        ((c - b) % 2 = 1 ∧ (b - a) + (L - c + a) > 2) ∨
        ((L - c + a) % 2 = 1 ∧ (b - a) + (c - b) > 2) := by
      obtain ⟨k, hk⟩ := hLodd
      omega
    have short : ∀ m, m % 2 = 1 → m + 2 < L → (∃ c : G.Walk x x, c.length = m + 2) → False := by
      rintro m hm hlt ⟨cw, hcw⟩
      exact hmin (m + 2) hlt ⟨x, cw, hcw, by rw [Nat.odd_iff]; omega⟩
    rcases key with ⟨hp, hgt⟩ | ⟨hq, hgt⟩ | ⟨hr, hgt⟩
    · obtain ⟨q, hq⟩ := exists_subwalk w hab.le (by omega)
      obtain ⟨cw, hcw⟩ := closed_through q ha hb
      exact short (b - a) hp (by omega) ⟨cw, by rw [hcw, hq]⟩
    · obtain ⟨q, hq'⟩ := exists_subwalk w hbc.le (by omega)
      obtain ⟨cw, hcw⟩ := closed_through q hb hc
      exact short (c - b) hq (by omega) ⟨cw, by rw [hcw, hq']⟩
    · obtain ⟨q1, hq1⟩ := exists_subwalk w hcL.le (le_of_eq hwL.symm)
      obtain ⟨q2, hq2⟩ := exists_subwalk w (Nat.zero_le a) (by omega)
      have e1 : w.getVert L = u := by rw [← hwL, Walk.getVert_length]
      have e2 : w.getVert 0 = u := Walk.getVert_zero w
      let q : G.Walk (w.getVert c) (w.getVert a) :=
        (q1.copy rfl e1).append (q2.copy e2 rfl)
      have hql : q.length = L - c + a := by
        simp only [q, Walk.length_append, Walk.length_copy, hq1, hq2]
        omega
      obtain ⟨cw, hcw⟩ := closed_through q hc ha
      exact short (L - c + a) hr (by omega) ⟨cw, by rw [hcw, hql]⟩
  have at_most_two : ∀ x : V,
      ((range L).filter (fun i => G.Adj x (w.getVert i))).card ≤ 2 := by
    intro x
    by_contra hcon
    push_neg at hcon
    set s := (range L).filter (fun i => G.Adj x (w.getVert i))
    have hne : s.Nonempty := by
      rw [← card_pos]; omega
    set a := s.min' hne
    set c := s.max' hne
    have hcard : 0 < ((s.erase a).erase c).card := by
      have h1 := card_erase_le (s := s.erase a) (a := c)
      have h2 : (s.erase a).card = s.card - 1 := card_erase_of_mem (min'_mem s hne)
      have h3 : ((s.erase a).erase c).card ≥ (s.erase a).card - 1 := by
        have := pred_card_le_card_erase (s := s.erase a) (a := c)
        omega
      omega
    obtain ⟨b, hb⟩ := card_pos.1 hcard
    have hbc : b ≠ c := (mem_erase.1 hb).1
    have hba : b ≠ a := (mem_erase.1 (mem_erase.1 hb).2).1
    have hbs : b ∈ s := (mem_erase.1 (mem_erase.1 hb).2).2
    have hab : a < b := lt_of_le_of_ne (min'_le s b hbs) (Ne.symm hba)
    have hbc' : b < c := lt_of_le_of_ne (le_max' s b hbs) hbc
    have hcs : c ∈ s := max'_mem s hne
    have has : a ∈ s := min'_mem s hne
    simp only [s, mem_filter, mem_range] at hcs has hbs
    exact no_three x a b c hab hbc' hcs.1 has.2 hbs.2 hcs.2
  have hsum : ∑ i ∈ range L, G.degree (w.getVert i) ≤ 2 * T.card := by
    have : ∑ i ∈ range L, G.degree (w.getVert i) =
        ∑ x : V, ((range L).filter (fun i => G.Adj x (w.getVert i))).card := by
      simp_rw [← card_neighborFinset_eq_degree, card_eq_sum_ones, sum_filter]
      rw [sum_comm]
      refine sum_congr rfl (fun i _ => ?_)
      rw [← sum_filter]
      refine sum_congr ?_ (fun _ _ => rfl)
      ext y
      simp [mem_neighborFinset, G.adj_comm]
    rw [this, ← sum_subset (subset_univ T)]
    · calc ∑ x ∈ T, ((range L).filter (fun i => G.Adj x (w.getVert i))).card
          ≤ ∑ _x ∈ T, 2 := sum_le_sum (fun x _ => at_most_two x)
        _ = 2 * T.card := by simp [mul_comm]
    · intro x _ hx
      rw [card_eq_zero, filter_eq_empty_iff]
      intro i _ hadj
      exact hx (hTs x _ hadj)
  have hpos : (range L).Nonempty := nonempty_range_iff.2 (by omega)
  obtain ⟨i, hi, hle⟩ := exists_le_of_sum_le hpos (f := fun i => L * G.degree (w.getVert i))
    (g := fun _ => 2 * T.card) (by
      rw [← mul_sum, sum_const, card_range, smul_eq_mul]
      exact Nat.mul_le_mul_left L hsum)
  refine ⟨w.getVert i, ⟨_, w.adj_getVert_succ (by rw [mem_range] at hi; omega)⟩, ?_⟩
  calc 5 * G.degree (w.getVert i) ≤ L * G.degree (w.getVert i) := Nat.mul_le_mul_right _ hL5
    _ ≤ 2 * T.card := hle

end AES

section Assembly

open scoped Classical

variable {V : Type*} [Fintype V] (G : SimpleGraph V)

/-- `G` restricted to a vertex set `S`, kept on the same vertex type. -/
def restrict (S : Finset V) : SimpleGraph V where
  Adj a b := G.Adj a b ∧ a ∈ S ∧ b ∈ S
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h => G.loopless.irrefl _ h.1⟩

omit [Fintype V] in
@[simp] lemma restrict_adj (S : Finset V) (a b : V) :
    (restrict G S).Adj a b ↔ G.Adj a b ∧ a ∈ S ∧ b ∈ S := Iff.rfl

omit [Fintype V] in
lemma restrict_le (S : Finset V) : restrict G S ≤ G := fun _ _ h => h.1

/-- A bipartite graph has a 2-colouring with no monochromatic edge. -/
lemma exists_mono_empty_of_bipartite (H : SimpleGraph V) (h : H.IsBipartite) :
    ∃ c : V → Bool, (mono H c).card = 0 := by
  obtain ⟨C⟩ := h
  refine ⟨fun v => decide (C v = 0), ?_⟩
  rw [card_eq_zero, eq_empty_iff_forall_notMem]
  intro e he
  induction e using Sym2.ind with
  | h a b =>
    simp only [mono, mem_filter, mem_edgeFinset, mem_edgeSet, sameColor_mk] at he
    have hv := C.valid he.1
    revert hv he
    generalize C a = x
    generalize C b = y
    intro he hv
    fin_cases x <;> fin_cases y <;> simp_all

/-- The induction: inside any vertex set `S`, a triangle-free `G` has a colouring with
`10 · #(monochromatic edges inside S) ≤ |S|·(|S|+1)`. -/
theorem exists_coloring_restrict (h3 : G.CliqueFree 3) (S : Finset V) :
    ∃ c : V → Bool, 10 * (mono (restrict G S) c).card ≤ S.card * (S.card + 1) := by
  induction S using Finset.strongInduction with
  | H S ih =>
    by_cases hb : (restrict G S).IsBipartite
    · obtain ⟨c, hc⟩ := exists_mono_empty_of_bipartite _ hb
      exact ⟨c, by rw [hc]; omega⟩
    · have h3' : (restrict G S).CliqueFree 3 := h3.anti (restrict_le G S)
      obtain ⟨v, ⟨y, hvy⟩, hdeg⟩ := exists_degree_le_of_support h3' hb S
        (fun x y h => h.2.1)
      have hvS : v ∈ S := hvy.2.1
      obtain ⟨c, hc⟩ := ih (S.erase v) (erase_ssubset hvS)
      obtain ⟨t, ht⟩ := exists_recolor (restrict G S) c v
      have hsub : (mono (restrict G S) c).filter (fun e => v ∉ e) ⊆
          mono (restrict G (S.erase v)) c := by
        intro e he
        induction e using Sym2.ind with
        | h a b =>
          simp only [mono, mem_filter, mem_edgeFinset, mem_edgeSet, sameColor_mk, restrict_adj,
            Sym2.mem_iff, not_or, mem_erase] at he ⊢
          obtain ⟨⟨⟨hab, ha, hb⟩, hc⟩, hva, hvb⟩ := he
          exact ⟨⟨hab, ⟨Ne.symm hva, ha⟩, ⟨Ne.symm hvb, hb⟩⟩, hc⟩
      have hcard := card_le_card hsub
      have hk : (S.erase v).card + 1 = S.card := card_erase_add_one hvS
      refine ⟨Function.update c v t, ?_⟩
      set k := (S.erase v).card
      rw [← hk]
      nlinarith [hc, ht, hcard, hdeg, hk]

/-- **The recursion bound in the target's form.** A triangle-free graph on `N` vertices can be
made bipartite by deleting at most `N(N+1)/10` edges. -/
theorem exists_bipartite_subgraph (h3 : G.CliqueFree 3) :
    ∃ H ≤ G, H.IsBipartite ∧
      10 * (G.edgeFinset \ H.edgeFinset).card ≤ Fintype.card V * (Fintype.card V + 1) := by
  obtain ⟨c, hc⟩ := exists_coloring_restrict G h3 univ
  have hG : restrict G univ = G := by ext a b; simp
  rw [hG, card_univ] at hc
  obtain ⟨H, hH, hbip, hcard⟩ := exists_bipartite_of_coloring G c
  exact ⟨H, hH, hbip, by rw [hcard]; exact hc⟩

/-- On `5n` vertices: at most `n(5n+1)/2` deletions suffice. -/
theorem erdos_23_recursion_bound (n : ℕ) (hV : Fintype.card V = 5 * n) (h3 : G.CliqueFree 3) :
    ∃ H ≤ G, H.IsBipartite ∧ 2 * (G.edgeFinset \ H.edgeFinset).card ≤ n * (5 * n + 1) := by
  obtain ⟨H, hH, hbip, hcard⟩ := exists_bipartite_subgraph G h3
  rw [hV] at hcard
  refine ⟨H, hH, hbip, ?_⟩
  have e : 5 * n * (5 * n + 1) = 5 * (n * (5 * n + 1)) := by ring
  omega

end Assembly

end Contribution.ErdosTwentyThreeRecursion
