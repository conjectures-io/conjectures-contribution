/-
Copyright 2026 Vasily Psykovsky
SPDX-License-Identifier: Apache-2.0

Sparse halves from two-step walk counts. Prepared with substantial AI assistance.
The final implication uses the exact threshold and odd-order convention of Erdos128.
See sources.md for the antecedents and the relation to the cycle-spectrum project.
-/
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Set.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open scoped Classical
open SimpleGraph Finset
noncomputable section
namespace Contribution.SparseHalf

private def inducedCount {V : Type} [Fintype V] (G : SimpleGraph V) (T : Finset V) : ℕ :=
  (G.edgeFinset.filter fun e => e.toFinset ⊆ T).card

/-- An induced edge survives deletion of every vertex except its two endpoints. -/
private lemma sum_erase_count {V : Type} [Fintype V] (G : SimpleGraph V) (T : Finset V) :
    (∑ x ∈ T, inducedCount G (T.erase x)) = inducedCount G T * (T.card - 2) := by
  let E := G.edgeFinset.filter fun e => e.toFinset ⊆ T
  calc
    _ = ∑ x ∈ T, ∑ e ∈ E, if x ∉ e.toFinset then 1 else 0 := by
      apply Finset.sum_congr rfl
      intro x _
      rw [Finset.sum_boole, Nat.cast_id]
      simp only [inducedCount, E, Finset.filter_filter, Finset.subset_erase]
    _ = ∑ _e ∈ E, (T.card - 2) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro e he
      obtain ⟨hmem, hsub⟩ := Finset.mem_filter.mp he
      have h2 : e.toFinset.card = 2 := G.card_toFinset_mem_edgeFinset ⟨e, hmem⟩
      rw [Finset.sum_boole, Nat.cast_id, ← Finset.sdiff_eq_filter,
        Finset.card_sdiff_of_subset hsub, h2]
    _ = _ := by rw [Finset.sum_const, smul_eq_mul]; rfl

private lemma thin_count {V : Type} [Fintype V] (G : SimpleGraph V) (m : ℕ)
    (hm : 2 ≤ m) (T : Finset V) (ht : m ≤ T.card) :
    ∃ S : Finset V, S.card = m ∧
      inducedCount G S * T.card * (T.card - 1) ≤ inducedCount G T * m * (m - 1) := by
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    rcases ht.eq_or_lt with heq | hlt
    · exact ⟨T, heq.symm, by rw [heq]⟩
    have hsum : (∑ x ∈ T, inducedCount G (T.erase x) * T.card) ≤
        ∑ _x ∈ T, inducedCount G T * (T.card - 2) := by
      rw [← Finset.sum_mul, sum_erase_count, Finset.sum_const, smul_eq_mul, mul_comm]
    obtain ⟨x, hx, hcount⟩ := Finset.exists_le_of_sum_le (Finset.card_pos.mp (by omega)) hsum
    obtain ⟨S, hS, hs⟩ := ih (T.erase x) (Finset.erase_ssubset hx)
      (by rw [Finset.card_erase_of_mem hx]; omega)
    rw [Finset.card_erase_of_mem hx, Nat.sub_sub] at hs
    refine ⟨S, hS, Nat.le_of_mul_le_mul_right ?_ (show 0 < T.card - 2 by omega)⟩
    calc
      _ = inducedCount G S * (T.card - 1) * (T.card - 2) * T.card := by ac_rfl
      _ ≤ inducedCount G (T.erase x) * m * (m - 1) * T.card := Nat.mul_le_mul_right _ hs
      _ = inducedCount G (T.erase x) * T.card * m * (m - 1) := by ac_rfl
      _ ≤ inducedCount G T * (T.card - 2) * m * (m - 1) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hcount)
      _ = _ := by ac_rfl

/-- At each prescribed order some induced subgraph has at most the ambient edge
density. The integral version includes orders zero and one without division. -/
theorem half_average {V : Type} [Fintype V] (G : SimpleGraph V) (m : ℕ)
    (hm : m ≤ Fintype.card V) :
    ∃ S : Set V, S.ncard = m ∧ (G.induce S).edgeSet.ncard * Fintype.card V *
      (Fintype.card V - 1) ≤ G.edgeSet.ncard * m * (m - 1) := by
  have hn : m ≤ (Finset.univ : Finset V).card := by simpa using hm
  by_cases h : 2 ≤ m
  · obtain ⟨S, hs, hb⟩ := thin_count G m h Finset.univ hn
    refine ⟨↑S, (Set.ncard_coe_finset S).trans hs, ?_⟩
    have he : inducedCount G S = (G.induce (S : Set V)).edgeFinset.card :=
      SimpleGraph.card_filter_edgeFinset_toFinset_subset S
    have hall : inducedCount G Finset.univ = G.edgeFinset.card := by simp [inducedCount]
    rw [he, hall, Finset.card_univ] at hb
    rw [Set.ncard_eq_toFinset_card', Set.ncard_eq_toFinset_card']
    exact hb
  · obtain ⟨S, _, hs⟩ := Finset.exists_subset_card_eq hn
    refine ⟨↑S, (Set.ncard_coe_finset S).trans hs, ?_⟩
    have hb := (G.induce (S : Set V)).card_edgeFinset_le_card_choose_two
    have hl : Fintype.card (S : Set V) < 2 := by simp [hs, Nat.lt_of_not_ge h]
    rw [Nat.choose_eq_zero_of_lt hl] at hb
    have he : (G.induce (S : Set V)).edgeSet.ncard = 0 := by
      rw [Set.ncard_eq_toFinset_card']
      exact Nat.eq_zero_of_le_zero hb
    rw [he, zero_mul, zero_mul]
    exact Nat.zero_le _

/-- Count two-edge walks (including returns) by their middle vertex. -/
theorem codegree_sum {V : Type} [Fintype V] (G : SimpleGraph V) :
    (∑ x, ∑ y, (G.commonNeighbors x y).ncard) = ∑ x, G.degree x ^ 2 := by
  have count (x y : V) :
      (G.commonNeighbors x y).ncard =
        ∑ z ∈ G.neighborFinset x, if G.Adj z y then (1 : ℕ) else 0 := by
    have eq : (G.neighborFinset x).filter (fun z => G.Adj z y) =
        (G.commonNeighbors x y).toFinset := by
      ext z
      simp only [mem_filter, mem_neighborFinset, Set.mem_toFinset, mem_commonNeighbors]
      rw [G.adj_comm z y]
    rw [← sum_filter, eq, sum_const, smul_eq_mul, mul_one, Set.ncard_eq_toFinset_card']
  have row (x : V) :
      (∑ y, (G.commonNeighbors x y).ncard) = ∑ z, if G.Adj z x then G.degree z else 0 := by
    simp_rw [count]
    rw [sum_comm, ← sum_filter]
    have eq : univ.filter (fun z => G.Adj z x) = G.neighborFinset x := by
      ext z
      simp [G.adj_comm z x]
    rw [eq]
    apply sum_congr rfl
    intro z _
    rw [← sum_filter, ← G.neighborFinset_eq_filter, sum_const, smul_eq_mul, mul_one,
      card_neighborFinset_eq_degree]
  simp_rw [row]
  rw [sum_comm]
  apply sum_congr rfl
  intro z _
  rw [← sum_filter, ← G.neighborFinset_eq_filter, sum_const, smul_eq_mul,
    card_neighborFinset_eq_degree, pow_two]

/-- Off the diagonal, adjacent endpoints cannot support any two-edge walk. -/
theorem codegree_row {V : Type} [Fintype V] (G : SimpleGraph V) (c : ℕ)
    (tri : G.CliqueFree 3) (bound : ∀ x y : V, x ≠ y → (G.commonNeighbors x y).ncard ≤ c)
    (x : V) :
    (∑ y, (G.commonNeighbors x y).ncard) + c * G.degree x ≤
      G.degree x + c * (Fintype.card V - 1) := by
  have off : (∑ y ∈ univ.erase x, ((G.commonNeighbors x y).ncard +
      if G.Adj x y then c else 0)) ≤ ∑ _y ∈ univ.erase x, c := by
    apply sum_le_sum
    intro y hy
    by_cases adj : G.Adj x y
    · have eq : G.commonNeighbors x y = ∅ := by
        apply Set.eq_empty_of_forall_notMem
        intro z hz
        obtain ⟨hx, hyz⟩ := (G.mem_commonNeighbors.mp hz)
        apply tri {x,y,z}
        simp [isNClique_iff, adj, hx, hyz, adj.ne, hx.ne, hyz.ne]
      simp [adj, eq]
    · rw [if_neg adj, add_zero]
      exact bound x y (mem_erase.mp hy).1.symm
  have eq : (univ.erase x).filter (fun y => G.Adj x y) = G.neighborFinset x := by
    ext y
    simp only [mem_filter, mem_erase, mem_univ, and_true, mem_neighborFinset]
    exact ⟨And.right, fun h => ⟨h.ne.symm, h⟩⟩
  rw [sum_add_distrib, ← sum_filter, eq, sum_const, sum_const, smul_eq_mul, smul_eq_mul,
    card_erase_of_mem (mem_univ x), card_univ, card_neighborFinset_eq_degree, mul_comm _ c,
    mul_comm _ c] at off
  have diag : (G.commonNeighbors x x).ncard = G.degree x := by
    rw [commonNeighbors_eq, Set.inter_self, ← Set.fintypeCard_eq_ncard, card_neighborSet_eq_degree]
  rw [← add_sum_erase _ (fun y => (G.commonNeighbors x y).ncard) (mem_univ x),
    diag, add_assoc]
  exact Nat.add_le_add_left off _

theorem walk_bound {V : Type} [Fintype V] (G : SimpleGraph V) (c : ℕ)
    (tri : G.CliqueFree 3) (bound : ∀ x y : V, x ≠ y → (G.commonNeighbors x y).ncard ≤ c) :
    (2 * G.edgeSet.ncard)^2 + c * Fintype.card V * (2 * G.edgeSet.ncard) ≤
      Fintype.card V * (2 * G.edgeSet.ncard) + c * (Fintype.card V)^2 * (Fintype.card V - 1) := by
  have h := sum_le_sum (s := univ) (fun x _ => codegree_row G c tri bound x)
  rw [sum_add_distrib, sum_add_distrib, codegree_sum, ← mul_sum, sum_const, smul_eq_mul,
    card_univ] at h
  have cs := sq_sum_le_card_mul_sum_sq (s := univ) (f := fun x : V => G.degree x)
  rw [card_univ, Nat.cast_id] at cs
  have hand : 2 * G.edgeSet.ncard = ∑ x, G.degree x := by
    rw [Set.ncard_eq_toFinset_card']
    exact G.sum_degrees_eq_twice_card_edges.symm
  rw [hand]
  calc
    _ ≤ Fintype.card V * (∑ x, G.degree x ^ 2) +
        c * Fintype.card V * (∑ x, G.degree x) := Nat.add_le_add_right cs _
    _ = Fintype.card V * ((∑ x, G.degree x ^ 2) + c * (∑ x, G.degree x)) := by ring
    _ ≤ _ := (Nat.mul_le_mul_left (Fintype.card V) h).trans (by exact le_of_eq (by ring))

/-- Twice the integral lower bound for a half, times n−1. -/
def demand (n : ℕ) : ℕ := 2 * (n^2 / 50 + 1) * (n - 1)

def pairs (n : ℕ) : ℕ := n / 2 * (n / 2 - 1)

/-- The cap on distinct-pair codegrees is c+1. -/
def feasible (n c : ℕ) : Prop :=
  demand n * (demand n + c * pairs n) ≤ (c+1) * (n-1) * pairs n ^ 2

theorem combine {n x c b t : ℕ} (hn : 0 < n)
    (lower : n * t ≤ x * b)
    (upper : x ^ 2 + (c+1)*n*x ≤ n*x + (c+1)*n^2*(n-1)) :
    t * (t + c*b) ≤ (c+1) * (n-1) * b^2 := by
  have h : x * (x + c*n) ≤ (c+1)*n^2*(n-1) := by linarith only [upper]
  apply Nat.le_of_mul_le_mul_left _ (show 0 < n^2 by positivity)
  calc
    n^2 * (t * (t + c*b)) = n*t * (n*t + c*n*b) := by ring
    _ ≤ x*b * (x*b + c*n*b) := Nat.mul_le_mul lower (Nat.add_le_add_right lower _)
    _ = (x * (x + c*n)) * b^2 := by ring
    _ ≤ ((c+1)*n^2*(n-1)) * b^2 := Nat.mul_le_mul_right _ h
    _ = _ := by ring

/-- The short numerical interval. No graph enumeration is needed. -/
theorem small_range : ∀ i : Fin 166,
    let n := i.val + 34
    let c := (3*n-1)/100 - 1
    (c+1) * (n-1) * pairs n ^ 2 < demand n * (demand n + c * pairs n) := by
  decide +kernel

theorem pairs_upper {n : ℕ} (hn : 4 ≤ n) : 4 * pairs n ≤ n * (n-2) := by
  unfold pairs
  have a : 2 * (n/2) ≤ n := by omega
  have b : 2 * (n/2 - 1) ≤ n-2 := by omega
  calc
    _ = 2 * (n/2) * (2 * (n/2 - 1)) := by ring
    _ ≤ _ := Nat.mul_le_mul a b

theorem demand_lower {n : ℕ} (hn : 4 ≤ n) :
    4 * (n+1) * pairs n < 25 * demand n := by
  have a := Nat.mul_le_mul_left (n+1) (pairs_upper hn)
  have b : n^2 < 50 * (n^2 / 50 + 1) := by omega
  have v := Nat.mul_lt_mul_of_pos_right b (show 0 < n - 1 by omega)
  have c : (n+1) * (n * (n-2)) < n^2 * (n-1) := by
    have x : n - 2 + 2 = n := by omega
    have y : n - 1 = (n-2) + 1 := by omega
    rw [y]
    generalize n - 2 = r at x ⊢
    rw [← x]
    nlinarith
  unfold demand
  linarith only [a,v,c]

theorem asymptotic {n c : ℕ} (hn : 4 ≤ n) (ok : feasible n c) :
    16*n^2 + 725*(c+1) < 525*n*(c+1) + 68*n + 84 := by
  have h := demand_lower hn
  have bpos : 0 < pairs n := Nat.mul_pos (by omega) (by omega)
  have h' := Nat.mul_lt_mul_of_pos_right h (show 0 < 4*(n+1)*pairs n + 25*c*pairs n by positivity)
  have a : (4*(n+1)) * (4*(n+1)+25*c) < 625*(c+1)*(n-1) := by
    by_contra! e
    have z := Nat.mul_le_mul_right (pairs n ^ 2) e
    have j := Nat.mul_le_mul_left (25*demand n) (Nat.add_le_add_right h.le (25*c*pairs n))
    unfold feasible at ok
    linarith only [h',j,ok,z]
  have e : n-1+1=n := by omega
  have u := congrArg (fun k => 625 * (c+1)*k) e
  linarith only [a,u]

theorem large_range {n c : ℕ} (hn : 200 ≤ n) (small : 100*(c+1) < 3*n) :
    ¬feasible n c := by
  intro ok
  have h := asymptotic (by omega) ok
  have m := Nat.mul_le_mul_right (525*n - 725) small.le
  have eq : 525*n - 725 + 725 = 525*n := by omega
  have x := congrArg (fun k => 100*(c+1)*k) eq
  have y := congrArg (fun k => 3*n*k) eq
  have g : 200*n ≤ n*n := Nat.mul_le_mul_right _ hn
  linarith only [h,m,x,y,g,hn]

variable {V : Type} [Fintype V] {G : SimpleGraph V}

/-- If every half is too dense, double-counting edges fixes the lower
bound on the directed edge count, retaining the strict integer threshold. -/
theorem lower_count
    (dense : ∀ U : Set V, 2 * U.ncard + 1 ≥ Fintype.card V →
        50 * (G.induce U).edgeSet.ncard > Fintype.card V ^ 2) :
    Fintype.card V * demand (Fintype.card V) ≤
      (2 * G.edgeSet.ncard) * pairs (Fintype.card V) := by
  let n := Fintype.card V
  obtain ⟨U,hu,hb⟩ := half_average G (n/2) (Nat.div_le_self _ _)
  have hd := dense U (by change 2 * U.ncard + 1 ≥ n; omega)
  have hl : n^2 / 50 + 1 ≤ (G.induce U).edgeSet.ncard := by
    change n^2 < 50 * _ at hd
    omega
  have v := Nat.mul_le_mul_right (n-1) (Nat.mul_le_mul_right n hl)
  change _ * n * (n-1) ≤ _ at hb
  change n * (2 * (n^2 / 50 + 1) * (n - 1)) ≤ _ * (n / 2 * (n / 2 - 1))
  linarith only [v,hb]

theorem order_four
    (dense : ∀ U : Set V, 2 * U.ncard + 1 ≥ Fintype.card V →
        50 * (G.induce U).edgeSet.ncard > Fintype.card V ^ 2) :
    4 ≤ Fintype.card V := by
  by_contra! h
  obtain ⟨U,hU,_⟩ := half_average G (Fintype.card V / 2) (Nat.div_le_self _ _)
  have b := dense U (by omega)
  have k : Fintype.card U < 2 := by rw [Set.fintypeCard_eq_ncard]; omega
  have x := (G.induce U).card_edgeFinset_le_card_choose_two
  rw [Nat.choose_eq_zero_of_lt k] at x
  rw [Set.ncard_eq_toFinset_card' (G.induce U).edgeSet] at b
  change 50 * (G.induce U).edgeFinset.card > _ at b
  omega

/-- A cap-dependent sufficient condition for an actual sparse half. -/
theorem sparse_of_infeasible (c : ℕ) (tri : G.CliqueFree 3)
    (cap : ∀ x y : V, x ≠ y → (G.commonNeighbors x y).ncard ≤ c+1)
    (no : ¬ feasible (Fintype.card V) c) :
    ∃ U : Set V, 2 * U.ncard + 1 ≥ Fintype.card V ∧
        50 * (G.induce U).edgeSet.ncard ≤ Fintype.card V ^ 2 := by
  by_contra! dense
  have hn := order_four dense
  exact no (combine (by omega) (lower_count dense) (walk_bound G (c+1) tri cap))

theorem small_order_bound {n : ℕ} (h : 4 ≤ n) : pairs n < demand n := by
  by_cases hn : 6 ≤ n
  · have a := demand_lower h
    have w : 25 * pairs n ≤ 4 * (n+1) * pairs n :=
      Nat.mul_le_mul_right _ (by omega)
    omega
  have : n = 4 ∨ n = 5 := by omega
  rcases this with rfl|rfl <;> decide

/-- The exact public implication on the subfamily with small codegrees.
No minimum degree, parity or lower order hypotheses are imposed. -/
theorem sparse_half_low_codegree
    (cap : ∀ x y : V, x ≠ y → 100 * (G.commonNeighbors x y).ncard < 3 * Fintype.card V)
    (dense : ∀ U : Set V, 2 * U.ncard + 1 ≥ Fintype.card V →
        50 * (G.induce U).edgeSet.ncard > Fintype.card V ^ 2) :
    ¬ G.CliqueFree 3 := by
  intro tri
  let n := Fintype.card V
  have hn : 4 ≤ n := order_four dense
  have lo : n * demand n ≤ (2 * G.edgeSet.ncard) * pairs n := lower_count dense
  by_cases short : n < 34
  · have z := walk_bound G 0 tri (by
      intro x y ne
      have := cap x y ne
      change 100 * _ < 3*n at this
      omega)
    let d := 2 * G.edgeSet.ncard
    have h : d ^ 2 ≤ n*d := by simpa [d,n] using z
    have dd : d ≤ n := by nlinarith
    have small := Nat.mul_lt_mul_of_pos_left (small_order_bound hn) (show 0 < n by omega)
    exact small.not_ge (lo.trans (Nat.mul_le_mul_right _ dd))
  let c := (3*n-1)/100 - 1
  have upper := walk_bound G (c+1) tri (by
    intro x y ne
    have := cap x y ne
    change 100 * _ < 3*n at this
    unfold c
    omega)
  have ok : feasible n c := combine (by omega) lo upper
  by_cases large : 200 ≤ n
  · exact large_range large (by unfold c; omega) ok
  have a := small_range ⟨n-34, by omega⟩
  dsimp only at a
  rw [show n-34+34=n by omega] at a
  exact a.not_ge ok

/-- The pair returned is the obstruction left to a subsequent proof. -/
theorem forced_pair
    (tri : G.CliqueFree 3)
    (dense : ∀ U : Set V, 2 * U.ncard + 1 ≥ Fintype.card V →
        50 * (G.induce U).edgeSet.ncard > Fintype.card V ^ 2) :
    ∃ x y : V, x ≠ y ∧ 3 * Fintype.card V ≤ 100 * (G.commonNeighbors x y).ncard := by
  by_contra! h
  exact sparse_half_low_codegree h dense tri

/-- Two nonadjacent vertices and an independent common neighborhood in
any counterexample. Together these induce a complete bipartite graph. -/
theorem forced_fan
    (tri : G.CliqueFree 3)
    (dense : ∀ U : Set V, 2 * U.ncard + 1 ≥ Fintype.card V →
        50 * (G.induce U).edgeSet.ncard > Fintype.card V ^ 2) :
    ∃ x y : V, x ≠ y ∧ ¬ G.Adj x y ∧
      3 * Fintype.card V ≤ 100 * (G.commonNeighbors x y).ncard ∧
      ∀ u ∈ G.commonNeighbors x y, ∀ v ∈ G.commonNeighbors x y, ¬ G.Adj u v := by
  obtain ⟨x,y,ne,h⟩ := forced_pair tri dense
  have hn := order_four dense
  have adjfree {a b d : V} (ha : G.Adj a d) (hb : G.Adj b d) : ¬ G.Adj a b := by
    intro ab
    apply tri {a,b,d}
    simp [isNClique_iff, ab, ha, hb, ab.ne, ha.ne, hb.ne]
  have pos : 0 < (G.commonNeighbors x y).ncard := by omega
  obtain ⟨z,hz⟩ := (Set.ncard_pos (Set.toFinite (G.commonNeighbors x y))).mp pos
  obtain ⟨xz,yz⟩ := G.mem_commonNeighbors.mp hz
  refine ⟨x,y,ne,adjfree xz yz,h,?_⟩
  intro u hu v hv
  exact adjfree (G.mem_commonNeighbors.mp hu).1.symm (G.mem_commonNeighbors.mp hv).1.symm

end Contribution.SparseHalf
end
