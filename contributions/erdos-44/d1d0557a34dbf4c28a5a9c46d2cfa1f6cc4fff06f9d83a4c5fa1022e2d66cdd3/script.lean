import Mathlib
import FormalConjectures.ErdosProblems.«44»

/-!
# Extending a Sidon prefix by pruning a second Sidon set

Keep every old mark. Pay once per shared positive gap and once per point
of a cover of the remaining three-mark collisions. The cover need not
select the same position (first, second, or third) in every collision.
-/

namespace Contribution.Erdos44Pruning

/-- Positive differences already occupied by the prefix. -/
def oldGaps (A : Finset ℕ) : Finset ℕ :=
  ((A.product A).image (fun p => p.1 - p.2)).erase 0

/-- Only gaps present in both pieces need to be paid for. -/
def commonGaps (A D : Finset ℕ) : Finset ℕ :=
  oldGaps A ∩ oldGaps D

theorem gapMem {A : Finset ℕ} {a b : ℕ} (ha : a ∈ A) (hb : b ∈ A) (h : a < b) :
    b - a ∈ oldGaps A := by
  apply Finset.mem_erase.mpr
  refine ⟨by omega, ?_⟩
  exact Finset.mem_image.mpr ⟨(b,a), Finset.mem_product.mpr ⟨hb,ha⟩, rfl⟩

/-- A cover can hit any of the three new marks. Repeated marks are allowed. -/
def Covers (A D Z : Finset ℕ) : Prop :=
  ∀ a ∈ A, ∀ x ∈ D, ∀ y ∈ D, ∀ z ∈ D,
    x + y = a + z → x ∈ Z ∨ y ∈ Z ∨ z ∈ Z

/-- A positive gap has at most one upper endpoint in a Sidon set. -/
theorem topSelector {D : Finset ℕ} (hD : IsSidon (D : Set ℕ)) :
    ∃ f : ℕ → ℕ, ∀ g : ℕ, ∀ x ∈ D, ∀ y ∈ D,
      0 < g → x = y + g → x = f g := by
  classical
  have pick : ∀ g : ℕ, ∃ t : ℕ, ∀ x ∈ D, ∀ y ∈ D,
      0 < g → x = y + g → x = t := by
    intro g
    by_cases h : ∃ u ∈ D, ∃ v ∈ D, u = v + g
    · obtain ⟨u, hu, v, hv, huv⟩ := h
      refine ⟨u, ?_⟩
      intro x hx y hy hg hxy
      rcases hD x hx u hu v hv y hy (by omega) with he | he
      · exact he.1
      · have := he.1
        omega
    · refine ⟨0, ?_⟩
      intro x hx y hy _ hxy
      exact (h ⟨x, hx, y, hy, hxy⟩).elim
  exact ⟨fun g => Classical.choose (pick g), fun g => Classical.choose_spec (pick g)⟩

/-- A separated union reduces to two mixed collision checks. -/
theorem glue {A B : Finset ℕ} {N : ℕ}
    (hA : IsSidon (A : Set ℕ)) (hB : IsSidon (B : Set ℕ))
    (ha : ∀ a ∈ A, a ≤ N) (hb : ∀ b ∈ B, 2 * N < b)
    (cross : ∀ a ∈ A, ∀ b ∈ A, ∀ x ∈ B, ∀ y ∈ B, a < b → a + x ≠ b + y)
    (apart : ∀ a ∈ A, ∀ x ∈ B, ∀ y ∈ B, ∀ z ∈ B, x + y ≠ a + z) :
    IsSidon ((A : Set ℕ) ∪ (B : Set ℕ)) := by
  have mixed : ∀ a ∈ A, ∀ b ∈ A, ∀ x ∈ B, ∀ y ∈ B,
      a + x = b + y → a = b ∧ x = y := by
    intro a ha' b hb' x hx y hy eq
    rcases lt_trichotomy a b with lt | eq' | gt
    · exact (cross a ha' b hb' x hx y hy lt eq).elim
    · exact ⟨eq', by omega⟩
    · exact (cross b hb' a ha' y hy x hx gt eq.symm).elim
  have tag : ∀ t ∈ ((A : Set ℕ) ∪ (B : Set ℕ)),
      (t ∈ A ∧ t ≤ N) ∨ (t ∈ B ∧ 2 * N < t) := by
    intro t ht
    change t ∈ A ∨ t ∈ B at ht
    rcases ht with h | h
    · exact Or.inl ⟨h, ha t h⟩
    · exact Or.inr ⟨h, hb t h⟩
  intro i hi j hj k hk l hl e
  rcases tag i hi with ⟨ia, si⟩ | ⟨ib, si⟩ <;>
    rcases tag k hk with ⟨ka, sk⟩ | ⟨kb, sk⟩ <;>
    rcases tag j hj with ⟨ja, sj⟩ | ⟨jb, sj⟩ <;>
    rcases tag l hl with ⟨la, sl⟩ | ⟨lb, sl⟩
  · exact hA i ia j ja k ka l la e
  · omega
  · omega
  · omega
  · omega
  · exact Or.inl (mixed i ia j ja k kb l lb e)
  · exact Or.inr (mixed i ia l la k kb j jb (by omega))
  · exact (apart i ia j jb l lb k kb (by omega)).elim
  · omega
  · have h := mixed k ka j ja i ib l lb (by omega)
    exact Or.inr ⟨h.2, h.1⟩
  · have h := mixed k ka l la i ib j jb (by omega)
    exact Or.inl ⟨h.2, h.1⟩
  · exact (apart k ka j jb l lb i ib (by omega)).elim
  · omega
  · exact (apart j ja i ib k kb l lb e).elim
  · exact (apart l la i ib k kb j jb (by omega)).elim
  · exact hB i ib j jb k kb l lb e

/-- Delete at most one endpoint per shared gap, in addition to a given cover.
Only points from the new block are deleted. -/
theorem prune {A D Z : Finset ℕ} {N : ℕ}
    (hA : IsSidon (A : Set ℕ)) (hD : IsSidon (D : Set ℕ))
    (ha : ∀ a ∈ A, a ≤ N) (hd : ∀ x ∈ D, 2 * N < x)
    (cover : Covers A D Z) :
    ∃ B : Finset ℕ, B ⊆ D ∧ IsSidon ((A : Set ℕ) ∪ (B : Set ℕ)) ∧
      D.card ≤ B.card + (commonGaps A D).card + Z.card := by
  obtain ⟨f, hf⟩ := topSelector hD
  let R := (commonGaps A D).image f ∪ Z
  let B := D \ R
  have sub : B ⊆ D := fun _ h => (Finset.mem_sdiff.mp h).1
  have keep : ∀ x ∈ B, x ∉ R := fun _ h => (Finset.mem_sdiff.mp h).2
  have clean : ∀ x ∈ B, x ∉ Z := by
    intro x hx hz
    exact keep x hx (Finset.mem_union.mpr (Or.inr hz))
  have hB : IsSidon (B : Set ℕ) := by
    intro i hi j hj k hk l hl eq
    exact hD i (sub hi) j (sub hj) k (sub hk) l (sub hl) eq
  refine ⟨B, sub, ?_, ?_⟩
  · apply glue (N := N) hA hB ha (fun x hx => hd x (sub hx))
    · intro a ha' b hb' x hx y hy lt eq
      have gap : b - a ∈ commonGaps A D := by
        refine Finset.mem_inter.mpr ⟨gapMem ha' hb' lt, ?_⟩
        have xy : b - a = x - y := by omega
        rw [xy]
        exact gapMem (sub hy) (sub hx) (by omega)
      have top := hf (b - a) x (sub hx) y (sub hy) (by omega) (by omega)
      exact keep x hx (Finset.mem_union.mpr (Or.inl
        (Finset.mem_image.mpr ⟨b - a, gap, top.symm⟩)))
    · intro a ha' x hx y hy z hz eq
      rcases cover a ha' x (sub hx) y (sub hy) z (sub hz) eq with h | h | h
      · exact clean x hx h
      · exact clean y hy h
      · exact clean z hz h
  · have h₁ : D.card ≤ B.card + R.card := Finset.card_le_card_sdiff_add_card
    have h₂ : R.card ≤ ((commonGaps A D).image f).card + Z.card := Finset.card_union_le _ _
    have h₃ : ((commonGaps A D).image f).card ≤ (commonGaps A D).card := Finset.card_image_le
    omega

/-- Sufficient finite budget in precisely the extension format of Problem 44.
No claim is made here that a block meeting the budget always exists. -/
theorem extendOfBudget {A D Z : Finset ℕ} {N M : ℕ} {ε : ℝ}
    (hM : N < M) (ha : A ⊆ Finset.Icc 1 N)
    (hA : IsSidon (A : Set ℕ)) (hD : IsSidon (D : Set ℕ))
    (hd : D ⊆ Finset.Icc (2 * N + 1) M) (cover : Covers A D Z)
    (budget : (1 - ε) * Real.sqrt M + ((commonGaps A D).card : ℝ) + (Z.card : ℝ)
      ≤ (A.card : ℝ) + (D.card : ℝ)) :
    ∃ m > N, ∃ B ⊆ Finset.Icc (N + 1) m,
      IsSidon ((A : Set ℕ) ∪ (B : Set ℕ)) ∧
      (1 - ε) * Real.sqrt m ≤ ((A ∪ B).card : ℝ) := by
  have left : ∀ a ∈ A, a ≤ N := fun _ h => (Finset.mem_Icc.mp (ha h)).2
  have right : ∀ x ∈ D, 2 * N < x := by
    intro x hx
    have := (Finset.mem_Icc.mp (hd hx)).1
    omega
  obtain ⟨B, sub, hs, cnt⟩ := prune hA hD left right cover
  have dis : Disjoint A B := by
    apply Finset.disjoint_left.mpr
    intro x ax bx
    have u := left x ax
    have v := right x (sub bx)
    omega
  refine ⟨M, hM, B, ?_, hs, ?_⟩
  · intro x hx
    have u := Finset.mem_Icc.mp (hd (sub hx))
    exact Finset.mem_Icc.mpr ⟨by omega, u.2⟩
  · have bound : (D.card : ℝ) ≤ (B.card : ℝ) + ((commonGaps A D).card : ℝ) + (Z.card : ℝ) := by
      exact_mod_cast cnt
    rw [Finset.card_union_of_disjoint dis, Nat.cast_add]
    linarith only [budget, bound]

/-- A concrete use: blocks strictly above the midpoint need no cover. -/
theorem pruneHigh {A D : Finset ℕ} {N L M : ℕ}
    (ha : A ⊆ Finset.Icc 1 N) (hd : D ⊆ Finset.Icc L M)
    (hA : IsSidon (A : Set ℕ)) (hD : IsSidon (D : Set ℕ))
    (sep : 2 * N < L) (mid : N + M < 2 * L) :
    ∃ B : Finset ℕ, B ⊆ D ∧ IsSidon ((A : Set ℕ) ∪ (B : Set ℕ)) ∧
      D.card ≤ B.card + (commonGaps A D).card := by
  have left : ∀ a ∈ A, a ≤ N := fun _ h => (Finset.mem_Icc.mp (ha h)).2
  have right : ∀ x ∈ D, 2 * N < x := by
    intro x hx
    exact lt_of_lt_of_le sep (Finset.mem_Icc.mp (hd hx)).1
  have cov : Covers A D ∅ := by
    intro a ha' x hx y hy z hz eq
    have haN := left a ha'
    have hlx := (Finset.mem_Icc.mp (hd hx)).1
    have hly := (Finset.mem_Icc.mp (hd hy)).1
    have hzm := (Finset.mem_Icc.mp (hd hz)).2
    omega
  obtain ⟨B, sub, hs, cnt⟩ := prune hA hD left right cov
  exact ⟨B, sub, hs, by simpa using cnt⟩


/- A second interface checks finite outputs directly. This also covers
examples whose first new point lies below the separation threshold. -/

/-- It suffices to decode the smaller summand of each sum. This takes
one check per ordered pair, rather than one per ordered quadruple. -/
theorem sidonOfDecoder (s : List ℕ) (f : ℕ → ℕ)
    (test : (s.all fun x => s.all fun y => decide (f (x + y) = min x y)) = true) :
    IsSidon (s.toFinset : Set ℕ) := by
  simp only [List.all_eq_true, decide_eq_true_eq] at test
  intro i hi j hj k hk l hl e
  have he : min i k = min j l := by
    calc
      min i k = f (i + k) :=
        (test i (List.mem_toFinset.mp hi) k (List.mem_toFinset.mp hk)).symm
      _ = f (j + l) := congrArg f e
      _ = min j l := test j (List.mem_toFinset.mp hj) l (List.mem_toFinset.mp hl)
  rcases le_total i k with h | h <;> rcases le_total j l with g | g
  · rw [min_eq_left h, min_eq_left g] at he
    omega
  · rw [min_eq_left h, min_eq_right g] at he
    omega
  · rw [min_eq_right h, min_eq_left g] at he
    omega
  · rw [min_eq_right h, min_eq_right g] at he
    omega

def initial50 : List ℕ := [24, 28, 38, 41, 43, 49, 50]

def extra50 : List ℕ :=
  [82, 113, 143, 179, 199, 222, 246, 275, 291, 326, 353, 381, 399]

/-- Base-512 digit t stores the smaller summand at sum t. The
certificate is data only; the kernel must check every ordered pair. -/
def decoder50 (t : ℕ) : ℕ :=
  (Nat.shiftRight
    0x63c000000000000000000000000000000000000017d000000000000000000000000000000000000005f40000000000000000000161000000000000000000000000000000000000005840000000000000000028c00000000000000000000000000000000000000a358400000000000000000000000000000000048c0000000000000000000000a300000000044c012300000000000000000000000000000000011300000014600000000000001ed230000000000000000000000000000000001137b000000000001bc000000246000000000000000000000000000006f00226007b31c00000000000000000000000000000000048c00c7002cc00006f00000f60000000000044c00000000000b30000000000000000c70044c00de0000000000023c000000001ec000000000b3000000000000018e8f00001ec0000000000000001bc7100000000000001660000000000000001bc8f001c400f60031c000000000000000000a4000000000000031c0000002cd1ede001c40000290000000000000000002cc0000000006431000018ede000ac0029388004c002923c0000190c400000e001662b0c0a58e001323c0000000000000000003852000003071190c566000031c002b000a40000130011e71000000000000003800002cc303218800a400000005600148011e2600000000038acca4000007000000006000000000000000023c6431000000000388ac0029000004c520000064310023c00000e0ac00290c0004c710000000000000000520e00000000c000003218800007100000560014a3c002600000a40000000000000070003218860000000000560014800a426000000071000000000000706431000600000000ac0029000004c000000000000000064310e1c4a4000c0ac0029000004c000000000000000000000e00000000c0000000000000000290006431000000000000ac0029000004c000000000000000000000e00000000c0000052190c4000000000002b000a40000130000000000000000000003800000003000000000032188000000000005600148000026000000000000000000000700000000600000000000032188c4000000000562b148a40026130ac0029000a44c001307038260006030000e00038000c070300000060000000000001c000000018000000018000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
    (9 * t)) % 512

set_option maxHeartbeats 900000 in
theorem witness50 :
    IsSidon ((initial50.toFinset : Set ℕ) ∪ (extra50.toFinset : Set ℕ)) := by
  have test :
      ((initial50 ++ extra50).all fun x =>
        (initial50 ++ extra50).all fun y => decide (decoder50 (x + y) = min x y)) = true := by
    decide +kernel
  have hs := sidonOfDecoder (initial50 ++ extra50) decoder50 test
  have eq : ((initial50 ++ extra50).toFinset : Set ℕ) =
      ((initial50.toFinset : Set ℕ) ∪ (extra50.toFinset : Set ℕ)) := by
    ext x
    simp only [Finset.mem_coe, List.mem_toFinset, List.mem_append, Set.mem_union]
  rw [eq] at hs
  exact hs

/-- The specified seven-point prefix at N = 50 works at M = 399 for
every positive epsilon. This statement makes no minimality claim. -/
theorem extend50 (ε : ℝ) (hε : 0 < ε) :
    ∃ B ⊆ Finset.Icc 51 399,
      IsSidon ((initial50.toFinset : Set ℕ) ∪ (B : Set ℕ)) ∧
      (1 - ε) * Real.sqrt 399 ≤ ((initial50.toFinset ∪ B).card : ℝ) := by
  refine ⟨extra50.toFinset, ?_, witness50, ?_⟩
  · intro x hx
    have inside : ∀ y ∈ extra50.toFinset, 51 ≤ y ∧ y ≤ 399 := by decide +kernel
    exact Finset.mem_Icc.mpr (inside x hx)
  · have hc : (initial50.toFinset ∪ extra50.toFinset).card = 20 := by decide +kernel
    rw [hc]
    have hroot : Real.sqrt 399 ≤ (20 : ℝ) := by
      apply Real.sqrt_le_iff.mpr
      constructor <;> norm_num
    have hmul := mul_nonneg hε.le (Real.sqrt_nonneg (399 : ℝ))
    have cast : ((20 : ℕ) : ℝ) = 20 := by norm_num
    rw [cast]
    linarith only [hmul, hroot]

end Contribution.Erdos44Pruning
