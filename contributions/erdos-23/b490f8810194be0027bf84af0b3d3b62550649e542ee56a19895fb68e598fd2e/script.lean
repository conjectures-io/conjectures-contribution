import Mathlib

/-!
# Erdős Problem 23: the Andrásfai–Erdős–Sós degree bound

A triangle-free graph on `n` vertices that is not bipartite has a vertex of degree at most
`2n/5`. Together with the vertex step (recolour one vertex for at most `deg/2` new monochromatic
edges) this gives the recursion `a(n) ≤ a(n-1) + n/5` for the bipartization number recorded in
OEIS A389646.

Proof. Take an odd closed walk `w` of minimal length `L`. Then `L ≥ 5`: `L = 1` is a loop and
`L = 3` is a triangle. No vertex `x` is adjacent to three positions `a < b < c` of `w`: the three
arcs between them have lengths `p + q + r = L`, which is odd, and some odd arc together with the
two edges to `x` is an odd closed walk shorter than `L`. So every vertex is adjacent to at most two
positions, hence `∑_{i < L} deg (w i) ≤ 2n`, and some position has `L · deg ≤ 2n`.
-/

open SimpleGraph Finset

namespace Contribution.ErdosTwentyThreeLowDegree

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

/-- **Andrásfai–Erdős–Sós degree bound.** A triangle-free graph that is not bipartite has a
vertex of degree at most `2n/5`. -/
theorem exists_degree_le (hT : G.CliqueFree 3) (hnb : ¬ G.IsBipartite) :
    ∃ v : V, 5 * G.degree v ≤ 2 * Fintype.card V := by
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
  -- double counting
  have hsum : ∑ i ∈ range L, G.degree (w.getVert i) ≤ 2 * Fintype.card V := by
    have : ∑ i ∈ range L, G.degree (w.getVert i) =
        ∑ x : V, ((range L).filter (fun i => G.Adj x (w.getVert i))).card := by
      simp_rw [← card_neighborFinset_eq_degree, card_eq_sum_ones, sum_filter]
      rw [sum_comm]
      refine sum_congr rfl (fun i _ => ?_)
      rw [← sum_filter]
      refine sum_congr ?_ (fun _ _ => rfl)
      ext y
      simp [mem_neighborFinset, G.adj_comm]
    rw [this]
    calc ∑ x : V, ((range L).filter (fun i => G.Adj x (w.getVert i))).card
        ≤ ∑ _x : V, 2 := sum_le_sum (fun x _ => at_most_two x)
      _ = 2 * Fintype.card V := by simp [mul_comm]
  have hpos : (range L).Nonempty := nonempty_range_iff.2 (by omega)
  obtain ⟨i, hi, hle⟩ := exists_le_of_sum_le hpos (f := fun i => L * G.degree (w.getVert i))
    (g := fun _ => 2 * Fintype.card V) (by
      rw [← mul_sum, sum_const, card_range, smul_eq_mul]
      exact Nat.mul_le_mul_left L hsum)
  refine ⟨w.getVert i, ?_⟩
  calc 5 * G.degree (w.getVert i) ≤ L * G.degree (w.getVert i) := Nat.mul_le_mul_right _ hL5
    _ ≤ 2 * Fintype.card V := hle

end Contribution.ErdosTwentyThreeLowDegree
