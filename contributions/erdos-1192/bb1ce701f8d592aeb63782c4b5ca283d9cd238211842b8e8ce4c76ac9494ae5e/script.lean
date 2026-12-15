import Mathlib
import FormalConjectures.ErdosProblems.«1192»
/-!
# Erdős 1192 via local coverage, finite sets and lift obstructions

Avoid exceptional sums with a bounded number of translates, then control all
mixed sums of the resulting stages with a uniform Fourier estimate.
Theorems logarithmic_progressions and bounded_window_iff give the positive
approximation and the exact missing improvement. The final namespace gives
a necessary condition on families of cyclic order-three constructions.
-/

namespace Contribution.Erdos1192Blocks
open Finset Filter
open scoped Asymptotics
noncomputable section

def energy (r : ℕ) (B : Finset ℕ) : ℝ :=
  (Nat.card {u : (Fin r → B) × (Fin r → B) //
     ∑ i, (u.1 i : ℕ) = ∑ i, (u.2 i : ℕ)} : ℝ)

def holes (r L : ℕ) (B : Finset ℕ) : Finset ℕ :=
  (range (4*r*L)).filter (fun n => Erdos1192.f_r (↑B) r n = 0)

def Endpoint (r : ℕ) : Prop :=
  ∃ A : Set ℕ, (∀ᶠ n in atTop, 0 < Erdos1192.f_r A r n) ∧
    (fun x : ℕ => ∑ n ∈ range (x+1), (Erdos1192.f_r A r n : ℝ)^2) =O[atTop]
      (fun x : ℕ => (x : ℝ))

def NearBlocks (r : ℕ) : Prop :=
  ∃ (d : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ᶠ j : ℕ in atTop, ∃ B : Finset ℕ,
    energy r B ≤ C * 2^j ∧ 4*r*2^j * (holes r (2^j) B).card^d < (2^j)^d


/- The finite-fiber equivalence and locality argument below are adapted from
Erdős #1192 contribution da0f753c24cd (PR #183). -/
abbrev IntegerFiber (B : Finset ℕ) (r n : ℕ) :=
  {v : Fin r → B // ∑ i, (v i : ℕ) = n}

/-- The finite fiber counts exactly the ordered representations in the official problem. -/
theorem card_integerFiber (B : Finset ℕ) (r n : ℕ) :
    Nat.card (IntegerFiber B r n) = Erdos1192.f_r (↑B) r n := by
  change Nat.card _ = Nat.card {v : Fin r → ℕ // (∀ i, v i ∈ B) ∧ ∑ i, v i = n}
  apply Nat.card_congr
  exact {
    toFun := fun v => ⟨fun i => (v.1 i : ℕ), fun i => (v.1 i).2, v.2⟩
    invFun := fun v => ⟨fun i => ⟨v.1 i, v.2.1 i⟩, v.2.2⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }

/-- Truncating the basis above the target preserves every ordered representation. -/
theorem f_r_inter_Iic {A : Set ℕ} {n x : ℕ} (h : n ≤ x) (r : ℕ) :
    Erdos1192.f_r (A ∩ Set.Iic x) r n = Erdos1192.f_r A r n := by
  unfold Erdos1192.f_r
  congr 1
  ext v
  constructor
  · intro hv
    exact ⟨fun i => (hv.1 i).1, hv.2⟩
  · intro hv
    refine ⟨fun i => ⟨hv.1 i, ?_⟩, hv.2⟩
    have hvi : v i ≤ ∑ j, v j := Finset.single_le_sum (f := v) (by simp) (Finset.mem_univ i)
    exact hvi.trans (hv.2.le.trans h)

theorem card_integer_equalSums (B : Finset ℕ) (r X : ℕ) (hB : ∀ b ∈ B, b ≤ X) :
    Nat.card {u : (Fin r → B) × (Fin r → B) //
      ∑ i, (u.1 i : ℕ) = ∑ i, (u.2 i : ℕ)} =
      ∑ n ∈ Finset.range (r * X + 1), (Erdos1192.f_r (↑B) r n)^2 := by
  classical
  let bound (v : Fin r → B) : ∑ i, (v i : ℕ) < r * X + 1 := by
    apply Nat.lt_succ_of_le
    calc
      ∑ i, (v i : ℕ) ≤ ∑ _ : Fin r, X := Finset.sum_le_sum fun i _ => hB _ (v i).2
      _ = r * X := by simp
  let e : {u : (Fin r → B) × (Fin r → B) //
      ∑ i, (u.1 i : ℕ) = ∑ i, (u.2 i : ℕ)} ≃
      Σ n : Fin (r * X + 1), IntegerFiber B r n × IntegerFiber B r n := {
    toFun := fun u => ⟨⟨_, bound u.1.1⟩, ⟨u.1.1, rfl⟩, ⟨u.1.2, u.2.symm⟩⟩
    invFun := fun v => ⟨(v.2.1.1, v.2.2.1), v.2.1.2.trans v.2.2.2.symm⟩
    left_inv := fun _ => rfl
    right_inv := by
      rintro ⟨⟨n, hn⟩, ⟨v, hv⟩, ⟨w, hw⟩⟩
      change ∑ i, (v i : ℕ) = n at hv
      subst n
      rfl }
  rw [Nat.card_congr e, Nat.card_sigma, ← Fin.sum_univ_eq_sum_range]
  exact Finset.sum_congr rfl fun n _ => by rw [Nat.card_prod, card_integerFiber, pow_two]

/-- For a bounded input, the full energy is its real square moment through the
largest possible sum. -/
theorem energy_eq_square_sum (r X : ℕ) {B : Finset ℕ} (hB : ∀ b ∈ B, b ≤ X) :
    energy r B = ∑ n ∈ range (r * X + 1), (Erdos1192.f_r (↑B) r n : ℝ)^2 := by
  unfold energy
  rw [card_integer_equalSums B r X hB]
  push_cast
  rfl

/-- Enlarging the available set can only add representations. -/
theorem f_r_mono {A D : Set ℕ} (h : A ⊆ D) (r n : ℕ) :
    Erdos1192.f_r A r n ≤ Erdos1192.f_r D r n := by
  unfold Erdos1192.f_r
  refine Set.ncard_le_ncard ?_ ?_
  · intro v hv
    exact ⟨fun i => h (hv.1 i), hv.2⟩
  apply (Set.Finite.pi' (fun _ : Fin r => Set.finite_Iic n)).subset
  intro v hv i
  exact (Finset.single_le_sum (f := v) (by simp) (mem_univ i)).trans hv.2.le

theorem energy_mono (r : ℕ) {A B : Finset ℕ} (h : A ⊆ B) : energy r A ≤ energy r B := by
  have hb : ∀ b ∈ B, b ≤ B.sup id := fun _ h' => le_sup (f := id) h'
  rw [energy_eq_square_sum r (B.sup id) (fun a ha => hb a (h ha)), energy_eq_square_sum r _ hb]
  apply Finset.sum_le_sum
  intro n _
  exact pow_le_pow_left₀ (by positivity)
    (Nat.cast_le.mpr (f_r_mono (Finset.coe_subset.mpr h) r n)) 2

theorem prefix_le_energy {r : ℕ} (hr : 0 < r) (B : Finset ℕ) (x : ℕ) :
    (∑ n ∈ range (x+1), (Erdos1192.f_r (↑B) r n : ℝ)^2) ≤ energy r B := by
  let X := max x (B.sup id)
  have hb : ∀ b ∈ B, b ≤ X :=
    fun _ h' => (le_sup (f := id) h').trans (le_max_right _ _)
  rw [energy_eq_square_sum r _ hb]
  have hx : x ≤ r * X := (le_max_left _ _).trans (Nat.le_mul_of_pos_left X hr)
  exact sum_le_sum_of_subset_of_nonneg (range_mono (Nat.succ_le_succ hx))
    (fun _ _ _ => sq_nonneg _)

/-- Truncate an asymptotic basis at each desired scale. The full energy of
the truncation is controlled by one larger prefix of the original moment.
Only a bounded initial interval can supply holes, so exponent two suffices. -/
theorem necessary {r : ℕ} (hr : 0 < r) : Endpoint r → NearBlocks r := by
  classical
  rintro ⟨A, hcov, hbound⟩
  obtain ⟨C, hC, hO⟩ := hbound.exists_pos
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hcov.and hO.bound)
  refine ⟨2, C * r * (4*r), by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (4*r*N^2 + N)] with j hj
  let X := 4*r*2^j
  let B := (range (X + 1)).filter (· ∈ A)
  have hB : (↑B : Set ℕ) = A ∩ Set.Iic X := by
    ext n
    simp [B, and_comm]
  have hB' : ∀ b ∈ B, b ≤ X := by
    intro b hb
    exact (hB ▸ (show b ∈ (↑B : Set ℕ) from hb) : b ∈ A ∩ Set.Iic X).2
  have hj' : 4*r*N^2 + N < 2^j := hj.trans_lt Nat.lt_two_pow_self
  refine ⟨B, ?_, ?_⟩
  · have hNX : N ≤ X :=
      (show N ≤ 2^j by omega).trans (Nat.le_mul_of_pos_left _ (by positivity))
    have htop : N ≤ r * X := hNX.trans (Nat.le_mul_of_pos_left _ hr)
    have hnonneg : 0 ≤ ∑ n ∈ range (r*X+1), (Erdos1192.f_r A r n : ℝ)^2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    rw [energy_eq_square_sum r X hB']
    calc
      _ ≤ ∑ n ∈ range (r*X+1), (Erdos1192.f_r A r n : ℝ)^2 := by
        apply Finset.sum_le_sum
        intro n _
        have hsub : (↑B : Set ℕ) ⊆ A := hB ▸ Set.inter_subset_left
        exact pow_le_pow_left₀ (by positivity) (Nat.cast_le.mpr (f_r_mono hsub r n)) 2
      _ ≤ C * (↑(r * X) : ℝ) := by
        simpa [Real.norm_eq_abs, abs_of_nonneg hnonneg] using (hN _ htop).2
      _ = C * r * (4*r) * 2^j := by unfold X; push_cast; ring
  · have hsub : holes r (2^j) B ⊆ range N := by
      intro n hn
      obtain ⟨hn', hzero⟩ := mem_filter.mp hn
      have hnX : n < X := mem_range.mp hn'
      rw [hB, f_r_inter_Iic hnX.le] at hzero
      exact mem_range.mpr (lt_of_not_ge fun hnN => (hN n hnN).1.ne' hzero)
    have hc : (holes r (2^j) B).card ≤ N := (card_le_card hsub).trans (card_range N).le
    calc
      _ ≤ 4*r*2^j * N^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hc _)
      _ = 4*r*N^2 * 2^j := by ring
      _ < 2^j * 2^j := Nat.mul_lt_mul_of_pos_right (by omega) (by positivity)
      _ = _ := (pow_two _).symm

open scoped ComplexConjugate Topology

/- The orthogonality identity and character expansion adapt the proof techniques
from the parent contribution. Here we count integer collisions directly. -/
private theorem orth {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] (a b : G) :
    ∑ χ : AddChar G ℂ, χ a * conj (χ b) = if a = b then (Fintype.card G : ℂ) else 0 := by
  simp_rw [← AddChar.inv_apply_eq_conj, ← div_eq_mul_inv, ← AddChar.map_sub_eq_div]
  simpa only [sub_eq_zero] using AddChar.sum_apply_eq_ite (a-b)

private theorem character_sum {D J : Type*} [AddCommGroup D] (χ : AddChar D ℂ)
    (s : Finset J) (z : J → D) : χ (∑ j ∈ s, z j) = ∏ j ∈ s, χ (z j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih => simp [hj, χ.map_add_eq_mul, ih]

/-- At a modulus larger than all the sums, a Fourier moment counts precisely
the integer collisions, with no error from wraparound. -/
theorem spectral {N : ℕ} [NeZero N] (r : ℕ) (B : Finset ℕ)
    (hN : ∀ v : Fin r → B, ∑ i, (v i : ℕ) < N) :
    (∑ χ : AddChar (ZMod N) ℂ, ‖∑ b ∈ B, χ (b : ZMod N)‖ ^ (2*r)) =
      (N : ℝ) * energy r B := by
  classical
  let s (v : Fin r → B) : ℕ := ∑ i, (v i : ℕ)
  have he (χ : AddChar (ZMod N) ℂ) :
      (∑ b ∈ B, χ (b : ZMod N))^r = ∑ v : Fin r → B, χ (s v : ZMod N) := by
    simp_rw [s, Nat.cast_sum, character_sum]
    rw [← Fintype.prod_sum (fun (_ : Fin r) (b : B) => χ (b.val : ZMod N))]
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      Finset.sum_coe_sort B (fun b => χ (b : ZMod N))]
  have hc (v w : Fin r → B) : (s v : ZMod N) = (s w : ZMod N) ↔ s v = s w := by
    refine ⟨fun h => ?_, fun h => congrArg _ h⟩
    simpa only [ZMod.val_natCast_of_lt (show s v < N from hN v),
      ZMod.val_natCast_of_lt (show s w < N from hN w)] using congrArg ZMod.val h
  have hp (χ : AddChar (ZMod N) ℂ) :
      ‖∑ b ∈ B, χ (b : ZMod N)‖ ^ (2*r) =
      Complex.normSq ((∑ b ∈ B, χ (b : ZMod N))^r) := by
    rw [Complex.normSq_eq_norm_sq, norm_pow, ← pow_mul, mul_comm]
  apply Complex.ofReal_injective
  simp_rw [hp, he]
  unfold energy
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter]
  push_cast
  simp only [← Complex.mul_conj, map_sum, Finset.sum_mul, Finset.mul_sum]
  conv_lhs => rw [Finset.sum_comm]; arg 2; ext a; rw [Finset.sum_comm]
  simp_rw [orth, hc]
  simp [ZMod.card, Fintype.sum_prod_type, s, Finset.sum_comm,
    eq_comm]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
  split <;> simp

/-- A relative bound that loses less than the doubling between adjacent scales. -/
private theorem split_power (p : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ z w : ℂ, ‖z+w‖^p ≤ (3/2:ℝ)*‖z‖^p + K*‖w‖^p := by
  have hev : ∀ᶠ t : ℝ in 𝓝 0, (1+t)^p < (3/2:ℝ) :=
    ContinuousAt.eventually_lt (f := fun t : ℝ => (1+t)^p)
      (by fun_prop) continuousAt_const (by simp; norm_num)
  obtain ⟨t, ht, ht'⟩ := ((hev.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin : Set.Ioi (0 : ℝ) ∈ 𝓝[>] 0)).exists
  change 0 < t at ht'
  refine ⟨(1+t⁻¹)^p, by positivity, ?_⟩
  intro z w
  refine le_trans (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le z w) p) ?_
  by_cases h : ‖w‖ ≤ t * ‖z‖
  · have hh : ‖z‖ + ‖w‖ ≤ (1+t)*‖z‖ := by linarith
    refine le_trans (pow_le_pow_left₀ (by positivity) hh p) ?_
    rw [mul_pow]
    exact (mul_le_mul_of_nonneg_right ht.le (by positivity)).trans
      (le_add_of_nonneg_right (by positivity))
  · have h' : ‖z‖ ≤ t⁻¹ * ‖w‖ := (le_inv_mul_iff₀ ht').mpr (le_of_not_ge h)
    have hh : ‖z‖ + ‖w‖ ≤ (1+t⁻¹)*‖w‖ := by linarith
    refine le_trans (pow_le_pow_left₀ (by positivity) hh p) ?_
    rw [mul_pow]
    exact le_add_of_nonneg_left (by positivity)

/-- The constant is uniform in both sets and their locations. -/
private theorem two_sets (r : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ A B : Finset ℕ, Disjoint A B →
      energy r (A ∪ B) ≤ (3/2:ℝ)*energy r A + K*energy r B := by
  obtain ⟨K,hK,hs⟩ := split_power (2*r)
  refine ⟨K,hK,?_⟩
  intro A B hd
  let X := (A ∪ B).sup id
  let N := r * X + 1
  have hn : 0 < N := by unfold N; omega
  let : NeZero N := ⟨hn.ne'⟩
  have large (S : Finset ℕ) (hS : S ⊆ A ∪ B) (v : Fin r → S) :
      ∑ i, (v i : ℕ) < N := by
    refine Nat.lt_succ_of_le ?_
    calc
      _ ≤ ∑ _ : Fin r, X := Finset.sum_le_sum fun i _ =>
        Finset.le_sup (f := id) (hS (v i).2)
      _ = r*X := by simp
  have hn' : 0 < (N : ℝ) := by exact_mod_cast hn
  apply le_of_mul_le_mul_left _ hn'
  rw [mul_add, mul_left_comm (N : ℝ) (3/2), mul_left_comm (N : ℝ) K,
      ← spectral r _ (large _ (Finset.Subset.refl _)),
      ← spectral r _ (large _ Finset.subset_union_left),
      ← spectral r _ (large _ Finset.subset_union_right),
      Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun χ _ => by rw [Finset.sum_union hd]; exact hs _ _

private theorem energy_nonneg (r : ℕ) (B : Finset ℕ) : 0 ≤ energy r B := by
  unfold energy
  positivity

private theorem energy_empty {r : ℕ} (hr : 0 < r) : energy r ∅ = 0 := by
  let : NeZero r := ⟨hr.ne'⟩
  have he : IsEmpty (Fin r → (∅ : Finset ℕ)) :=
    ⟨fun v => (Finset.notMem_empty _ (v 0).2).elim⟩
  simp [energy]

def shift (B : Finset ℕ) (t : ℕ) : Finset ℕ := B.image (· + t)

theorem energy_shift (r : ℕ) (B : Finset ℕ) (t : ℕ) :
    energy r (shift B t) = energy r B := by
  classical
  let f : B → shift B t := fun b => ⟨b.val+t, Finset.mem_image_of_mem _ b.2⟩
  have hbij : Function.Bijective f := by
    constructor
    · intro a b hab
      exact Subtype.ext (Nat.add_right_cancel (congrArg Subtype.val hab))
    · intro x
      obtain ⟨a,ha,he⟩ := Finset.mem_image.mp x.2
      exact ⟨⟨a,ha⟩,Subtype.ext he⟩
  let e := Equiv.ofBijective f hbij
  let g := Equiv.arrowCongr (Equiv.refl (Fin r)) e
  have hg (v : Fin r → B) : ∑ i, (g v i : ℕ) = (∑ i, (v i : ℕ)) + r*t := by
    change (∑ i, ((v i : ℕ)+t)) = _
    simp [Finset.sum_add_distrib]
  unfold energy
  congr 1
  symm
  apply Nat.card_congr
  apply Equiv.subtypeEquiv (Equiv.prodCongr g g)
  intro x
  change _ ↔ (∑ i, (g x.1 i : ℕ)) = ∑ i, (g x.2 i : ℕ)
  rw [hg, hg, Nat.add_right_cancel_iff]

/-- The coefficient of the previous union is strictly smaller than two.
Thus we can combine intervals at consecutive dyadic scales without a logarithmic loss. -/
theorem energy_union (r : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ A B : Finset ℕ,
      energy r (A ∪ B) ≤ (3/2:ℝ)*energy r A + K*energy r B := by
  obtain ⟨K,hK,hs⟩ := two_sets r
  refine ⟨K,hK,fun A B => ?_⟩
  have h := hs A (B \ A) Finset.disjoint_sdiff
  rw [Finset.union_sdiff_self_eq_union] at h
  exact h.trans (add_le_add_right
    (mul_le_mul_of_nonneg_left (energy_mono r Finset.sdiff_subset) hK) _)

/-- A bounded number of arbitrary translates costs a uniform factor in energy. -/
theorem translates {r : ℕ} (hr : 0 < r) (d : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (B : Finset ℕ) (u : Fin d → ℕ),
      energy r (univ.biUnion (fun i => shift B (u i))) ≤ K * energy r B := by
  obtain ⟨K,hK,hs⟩ := energy_union r
  let factor : ℕ → ℝ := Nat.rec 0 (fun _ z => 3/2*z+K)
  have hn (n : ℕ) : 0 ≤ factor n := by
    induction n with
    | zero => exact le_rfl
    | succ n ih => change 0 ≤ (3/2:ℝ)*factor n+K; positivity
  have aux (B : Finset ℕ) (u : Fin d → ℕ) (s : Finset (Fin d)) :
      energy r (s.biUnion (fun i => shift B (u i))) ≤ factor s.card * energy r B := by
    induction s using Finset.induction_on with
    | empty => simp [energy_empty hr, factor]
    | insert i s hi ih =>
      rw [biUnion_insert, Finset.union_comm, card_insert_of_notMem hi]
      refine (hs _ _).trans ?_
      rw [energy_shift]
      change _ ≤ (3/2 * factor s.card + K) * energy r B
      linarith
  exact ⟨_,hn (univ : Finset (Fin d)).card, fun B u => aux B u univ⟩

/-- Each stage is independent. No energy bound on a sum of stages is assumed. -/
def Stages (r : ℕ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ j : ℕ in atTop, ∃ B : Finset ℕ,
    energy r B ≤ C * 2^j ∧ (∀ b ∈ B, 2^j ≤ b) ∧
    (∀ n : ℕ, 2*r*2^j ≤ n → n < 4*r*2^j → 0 < Erdos1192.f_r (↑B) r n)
/-- A small set of exceptional sums can be avoided throughout the whole block
by one fixed family of shifts.  A failed family would be encoded by a witness
and its exceptional sums, but there are too few such encodings. -/
theorem choose_shifts {r L d : ℕ} (hr : 0 < r) (_hL : 0 < L) (H : Finset ℕ)
    (h : 4*r*L * H.card^d < L^d) :
    ∃ t : Fin d → Fin L, ∀ n : ℕ, 2*r*L ≤ n → n < 4*r*L →
      ∃ i : Fin d, n - r*(L + (t i : ℕ)) ∉ H := by
  classical
  by_contra! hbad
  choose n hnlo hnhi hmem using hbad
  let encode : (Fin d → Fin L) → Fin (4*r*L) × (Fin d → H) := fun t =>
    (⟨n t, hnhi t⟩, fun i => ⟨n t - r*(L + (t i : ℕ)), hmem t i⟩)
  have bound (t : Fin d → Fin L) (i : Fin d) : r * (L + (t i : ℕ)) ≤ n t := by
    calc
      _ ≤ r * (L + L) := Nat.mul_le_mul_left _ (Nat.add_le_add_left (t i).isLt.le _)
      _ = 2*r*L := by ring
      _ ≤ _ := hnlo t
  have inj : Function.Injective encode := by
    intro t u he
    have en : n t = n u := congrArg (fun z => z.1.val) he
    funext i
    have ei : n t - r*(L + (t i : ℕ)) = n u - r*(L + (u i : ℕ)) :=
      congrArg (fun z => (z.2 i).val) he
    have ee : r * (L + (t i : ℕ)) = r * (L + (u i : ℕ)) := by
      have ht := bound t i
      have hu := bound u i
      omega
    exact Fin.ext (Nat.add_left_cancel (Nat.eq_of_mul_eq_mul_left hr ee))
  apply h.not_ge
  simpa using Fintype.card_le_of_injective encode inj

/-- A representation with all terms translated by t gives a representation
of the original sum plus r times t. -/
private theorem move_sum (B : Finset ℕ) {r n t : ℕ} (ht : r*t ≤ n)
    (h : 0 < Erdos1192.f_r (↑B) r (n-r*t)) :
    0 < Erdos1192.f_r (↑(shift B t)) r n := by
  rw [← card_integerFiber, Nat.card_eq_fintype_card, Fintype.card_pos_iff] at h ⊢
  obtain ⟨v,hv⟩ := h
  refine ⟨⟨fun i => ⟨(v i).val+t, Finset.mem_image_of_mem _ (v i).2⟩, ?_⟩⟩
  change (∑ i, ((v i : ℕ)+t)) = n
  simp only [Finset.sum_add_distrib, hv, Finset.sum_const, card_univ, Fintype.card_fin,
    smul_eq_mul, Nat.sub_add_cancel ht]

/-- At each scale the same d shifts remove all the missing sums. -/
theorem repair {r : ℕ} (hr : 0 < r) : NearBlocks r → Stages r := by
  rintro ⟨d,C,hC,h⟩
  obtain ⟨K,hK,hu⟩ := translates hr d
  refine ⟨K*C,by positivity,?_⟩
  filter_upwards [h] with j hj
  obtain ⟨B,hB,hH⟩ := hj
  obtain ⟨t,ht⟩ := choose_shifts hr (by positivity) _ hH
  let u (i : Fin d) : ℕ := 2^j + (t i : ℕ)
  let V := univ.biUnion (fun i => shift B (u i))
  refine ⟨V,(hu B u).trans ?_,?_,?_⟩
  · rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hB hK
  · intro b hb
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hb
    obtain ⟨a,_,rfl⟩ := mem_image.mp hi
    dsimp [u]
    omega
  · intro n hn hn'
    obtain ⟨i,hi⟩ := ht n hn hn'
    have hle : r*u i ≤ n := calc
      _ ≤ r*(2^j+2^j) := Nat.mul_le_mul_left _ (Nat.add_le_add_left (t i).isLt.le _)
      _ = 2*r*2^j := by ring
      _ ≤ _ := hn
    have hpos : 0 < Erdos1192.f_r (↑B) r (n-r*u i) :=
      Nat.pos_of_ne_zero (fun he => hi (mem_filter.mpr
        ⟨mem_range.mpr ((Nat.sub_le n _).trans_lt hn'),he⟩))
    have hsub : (↑(shift B (u i)) : Set ℕ) ⊆ (↑V : Set ℕ) :=
      fun x hx => mem_biUnion.mpr ⟨i,mem_univ _,hx⟩
    exact (move_sum B hle hpos).trans_le (f_r_mono hsub r n)

private def through (B : ℕ → Finset ℕ) (j : ℕ) : Finset ℕ :=
  (range (j+1)).biUnion B

/-- The factor 3/2 in the old energy is absorbed by the dyadic growth.
Cross terms between *all* different scales are included in this estimate. -/
theorem across_scales {r : ℕ} (hr : 0 < r) {C : ℝ} (hC : 0 ≤ C)
    (B : ℕ → Finset ℕ) (h : ∀ j, energy r (B j) ≤ C * 2^j) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ j, energy r (through B j) ≤ D * 2^j := by
  obtain ⟨K,hK,hu⟩ := energy_union r
  let D := 4*K*C
  refine ⟨D,by unfold D; positivity,?_⟩
  intro j
  induction j with
  | zero =>
    have h0 := hu ∅ (B 0)
    rw [empty_union,energy_empty hr] at h0
    have h1 := mul_le_mul_of_nonneg_left (h 0) hK
    simp [through,D]
    simp only [pow_zero,mul_one] at h1
    nlinarith
  | succ j ih =>
    have hnext : through B (j+1) = through B j ∪ B (j+1) := by
      unfold through
      rw [range_add_one, biUnion_insert, Finset.union_comm]
    rw [hnext]
    refine (hu _ _).trans ?_
    have he := mul_le_mul_of_nonneg_left (h (j+1)) hK
    rw [pow_succ] at he ⊢
    unfold D at *
    linarith

/-- Only stages with 2^j ≤ x can contribute to the prefix through x.
This also accounts for arbitrary overlaps between stages. -/
private theorem prefix_local (B : ℕ → Finset ℕ)
    (hs : ∀ j, ∀ b ∈ B j, 2^j ≤ b) (r x : ℕ) (_hx : 0 < x)
    (n : ℕ) (hn : n ≤ x) :
    Erdos1192.f_r {a | ∃ j, a ∈ B j} r n =
      Erdos1192.f_r (↑(through B (Nat.log 2 x))) r n := by
  have he : {a | ∃ j, a ∈ B j} ∩ Set.Iic x =
      (↑(through B (Nat.log 2 x)) : Set ℕ) ∩ Set.Iic x := by
    ext a
    constructor
    · rintro ⟨⟨j,hj⟩,ha⟩
      have hlog := Nat.le_log_of_pow_le (by decide : 1 < 2) ((hs j a hj).trans ha)
      exact ⟨mem_biUnion.mpr ⟨j,mem_range.mpr (Nat.lt_succ_of_le hlog),hj⟩,ha⟩
    · rintro ⟨hb,ha⟩
      obtain ⟨j,_,hj⟩ := mem_biUnion.mp hb
      exact ⟨⟨j,hj⟩,ha⟩
  rw [← f_r_inter_Iic hn, he, f_r_inter_Iic hn]

/-- Assemble the stages without asking the constructor to estimate any mixed sums. -/
theorem glue {r : ℕ} (hr : 0 < r) : Stages r → Endpoint r := by
  classical
  rintro ⟨C,hC,h⟩
  obtain ⟨J,hJ⟩ := eventually_atTop.mp h
  have hB (j : ℕ) : ∃ B : Finset ℕ, energy r B ≤ C * 2^j ∧ (∀ b ∈ B, 2^j ≤ b) ∧
      (J ≤ j → ∀ n : ℕ, 2*r*2^j ≤ n → n < 4*r*2^j → 0 < Erdos1192.f_r (↑B) r n) := by
    by_cases hj : J ≤ j
    · obtain ⟨B,h1,h2,h3⟩ := hJ j hj
      exact ⟨B,h1,h2,fun _ => h3⟩
    · refine ⟨∅,?_,by simp,fun hh => (hj hh).elim⟩
      rw [energy_empty hr]
      positivity
  choose B hE hs hc using hB
  obtain ⟨D,hD,hbound⟩ := across_scales hr hC B hE
  let A : Set ℕ := {a | ∃ j, a ∈ B j}
  refine ⟨A,?_,Asymptotics.IsBigO.of_bound D ?_⟩
  · filter_upwards [eventually_ge_atTop (2^J*(2*r))] with n hn
    have hr' : 0 < 2*r := by positivity
    let j := Nat.log 2 (n / (2*r))
    have hj : 2^J ≤ n / (2*r) := (Nat.le_div_iff_mul_le hr').mpr hn
    have hpos : 0 < n / (2*r) := lt_of_lt_of_le (by positivity) hj
    have hj' : J ≤ j := Nat.le_log_of_pow_le (by decide) hj
    have hlo : 2*r*2^j ≤ n := by
      rw [mul_comm]
      exact (Nat.le_div_iff_mul_le hr').mp (Nat.pow_log_le_self _ hpos.ne')
    have hhi : n < 4*r*2^j := by
      rw [show 4*r*2^j = 2^(j+1)*(2*r) by ring]
      exact (Nat.div_lt_iff_lt_mul hr').mp (Nat.lt_pow_succ_log_self (by decide) _)
    have hsub : (↑(B j) : Set ℕ) ⊆ A := fun _ hmem => ⟨j,hmem⟩
    exact (hc j hj' n hlo hhi).trans_le (f_r_mono hsub r n)
  · filter_upwards [eventually_ge_atTop 1] with x hx
    have hx' : 0 < x := hx
    have hsum : 0 ≤ ∑ n ∈ range (x+1), (Erdos1192.f_r A r n : ℝ)^2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    simp only [Real.norm_eq_abs,abs_of_nonneg hsum,Nat.abs_cast]
    calc
      _ = ∑ n ∈ range (x+1),
          (Erdos1192.f_r (↑(through B (Nat.log 2 x))) r n : ℝ)^2 := by
        apply Finset.sum_congr rfl
        intro n hn
        rw [show Erdos1192.f_r A r n = _ from
          prefix_local B hs r x hx' n (Nat.le_of_lt_succ (mem_range.mp hn))]
      _ ≤ energy r (through B (Nat.log 2 x)) := prefix_le_energy hr _ _
      _ ≤ D * (2:ℝ)^(Nat.log 2 x) := hbound _
      _ ≤ D * x := mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.pow_log_le_self 2 hx'.ne') hD

/-- The fixed-order Erdős target is equivalent to independent finite
near-covers with one energy bound each. -/
theorem endpoint_iff_near_blocks {r : ℕ} (hr : 0 < r) :
    Endpoint r ↔ NearBlocks r := ⟨necessary hr, fun h => glue hr (repair hr h)⟩

/-- Missing residues in the cyclic r-fold sumset. Use least representatives
for the elements of the input set. -/
def cyclicHoles (r L : ℕ) (B : Finset ℕ) : Finset ℕ :=
  range L \ univ.image (fun v : Fin r → B => (∑ i, (v i : ℕ)) % L)

/-- Ordered collisions modulo L, including those due to wraparound. -/
def cyclicEnergy (r L : ℕ) (B : Finset ℕ) : ℝ :=
  (Nat.card {u : (Fin r → B) × (Fin r → B) //
     (∑ i, (u.1 i : ℕ)) % L = (∑ i, (u.2 i : ℕ)) % L} : ℝ)

/-- Independent cyclic witnesses with a power saving in the uncovered set. -/
def CyclicBlocks (r : ℕ) : Prop :=
  ∃ (d : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ᶠ j : ℕ in atTop, ∃ B : Finset ℕ,
    B ⊆ range (2^j) ∧ cyclicEnergy r (2^j) B ≤ C * 2^j ∧
    2^j * (cyclicHoles r (2^j) B).card^d < (2^j)^d

theorem energy_le_cyclicEnergy (r L : ℕ) (B : Finset ℕ) :
    energy r B ≤ cyclicEnergy r L B := by
  unfold energy cyclicEnergy
  apply Nat.cast_le.mpr
  apply Nat.card_le_card_of_injective (fun u => ⟨u.1, congrArg (· % L) u.2⟩)
  intro u v he
  have huv := congrArg Subtype.val he
  exact Subtype.ext huv

/-- Choose d translations simultaneously. A failed choice would be encoded
by one missed residue and the resulting d exceptional residues. -/
theorem cyclic_shifts {L d : ℕ} (H : Finset ℕ) (h : L * H.card^d < L^d) :
    ∃ t : Fin d → Fin L, ∀ n : Fin L, ∃ i : Fin d, (n.val + (t i).val) % L ∉ H := by
  classical
  by_contra! hbad
  choose n hmem using hbad
  let encode : (Fin d → Fin L) → Fin L × (Fin d → H) := fun t =>
    (n t, fun i => ⟨((n t).val + (t i).val) % L, hmem t i⟩)
  have inj : Function.Injective encode := by
    intro t u he
    have en : n t = n u := congrArg Prod.fst he
    funext i
    have ei := congrArg (fun z => (z.2 i).val) he
    change (n t).val + (t i).val ≡ (n u).val + (u i).val [MOD L] at ei
    rw [en] at ei
    exact Fin.ext ((Nat.ModEq.add_left_cancel (Nat.ModEq.refl _) ei).eq_of_lt_of_lt
      (t i).isLt (u i).isLt)
  apply h.not_ge
  simpa using Fintype.card_le_of_injective encode inj

/-- Write a cyclic representation as an ordinary sum with bounded nonnegative
corrections. The lower edge of the interval leaves at least r copies of L
for the offsets, even when the correction L-t equals L. -/
private theorem cyclic_carry {r L S n t : ℕ} (hS : S < r*L) (ht : t < L)
    (hlo : 2*r*L ≤ n) (hhi : n < 4*r*L) (he : S ≡ n + t [MOD L]) :
    ∃ k : Fin (4*r), S + r*L + (L-t+k.val*L) = n := by
  have hc : S + (L-t) ≡ n [MOD L] := by
    have eq := he.add_right (L-t)
    rw [Nat.add_assoc n, Nat.add_sub_of_le ht.le] at eq
    exact eq.trans (show n+L ≡ n [MOD L] by simp [Nat.ModEq])
  have h2 : 2*r*L = r*L + r*L := by ring
  have hL : L ≤ r*L := Nat.le_mul_of_pos_left L (Nat.pos_of_mul_pos_right (show 0 < r*L by omega))
  obtain ⟨a, ha⟩ := (Nat.modEq_iff_dvd' (show S+(L-t) ≤ n by omega)).mp hc
  rw [Nat.mul_comm L a] at ha
  have har : r ≤ a := by
    by_contra! halt
    have hmul := Nat.mul_le_mul_right L (Nat.succ_le_of_lt halt)
    rw [Nat.succ_mul] at hmul
    omega
  have ha4 : a < 4*r := Nat.lt_of_mul_lt_mul_right (by rw [← ha]; omega)
  refine ⟨⟨a-r, (Nat.sub_le _ _).trans_lt ha4⟩, ?_⟩
  change S + r*L + (L-t+(a-r)*L) = n
  rw [Nat.sub_mul]
  have hmul := Nat.mul_le_mul_right L har
  omega

private def cyclicOffset {r L d : ℕ} (t : Fin d → Fin L) :
    Option (Fin d × Fin (4*r)) → ℕ
  | none => L
  | some (i,k) => L + (L - (t i).val + k.val*L)

/-- A finite family of shifts turns a cyclic near-cover into an integer stage.
Only the first summand needs to absorb the residual shift and carry. -/
private theorem cyclic_stage {r L d : ℕ} (hr : 0 < r) (hL : 0 < L)
    {B : Finset ℕ} (hB : B ⊆ range L)
    (t : Fin d → Fin L)
    (hhit : ∀ n : Fin L, ∃ i : Fin d, (n.val + (t i).val) % L ∉ cyclicHoles r L B) :
    ∃ u : Fin (Fintype.card (Option (Fin d × Fin (4*r)))) → ℕ,
    let D := univ.biUnion (fun i => shift B (u i))
    (∀ b ∈ D, L ≤ b) ∧ (∀ n : ℕ, 2*r*L ≤ n → n < 4*r*L → 0 < Erdos1192.f_r (↑D) r n) := by
  classical
  let e := Fintype.equivFin (Option (Fin d × Fin (4*r)))
  let u := fun j => cyclicOffset (r := r) t (e.symm j)
  let D := univ.biUnion (fun j => shift B (u j))
  have mem (a : B) (j : Option (Fin d × Fin (4*r))) :
      a.val + cyclicOffset t j ∈ D := by
    refine mem_biUnion.mpr ⟨e j, mem_univ _, ?_⟩
    simp only [u, e.symm_apply_apply]
    exact mem_image_of_mem _ a.2
  refine ⟨u, ?_, ?_⟩
  · intro b hb
    obtain ⟨j, _, hj⟩ := mem_biUnion.mp hb
    obtain ⟨a, _, rfl⟩ := mem_image.mp hj
    have hu : L ≤ u j := by
      unfold u
      cases e.symm j with
      | none => exact le_rfl
      | some x => exact Nat.le_add_right _ _
    exact hu.trans (Nat.le_add_left _ _)
  · intro n hnlo hnhi
    obtain ⟨i, hi⟩ := hhit ⟨n % L, Nat.mod_lt n hL⟩
    change (n % L + (t i).val) % L ∉ cyclicHoles r L B at hi
    have hh' : (n % L + (t i).val) % L ∈
        univ.image (fun v : Fin r → B => (∑ a, (v a : ℕ)) % L) := by
      by_contra hneg
      exact hi (mem_sdiff.mpr ⟨mem_range.mpr (Nat.mod_lt _ hL), hneg⟩)
    obtain ⟨v, _, hvs⟩ := mem_image.mp hh'
    let z : Fin r := ⟨0, hr⟩
    have hS : (∑ a, (v a : ℕ)) < r*L := by
      calc
        _ < ∑ _ : Fin r, L :=
          Finset.sum_lt_sum_of_nonempty ⟨z, mem_univ _⟩
            (fun a _ => mem_range.mp (hB (v a).2))
        _ = _ := by simp
    have hm : (∑ a, (v a : ℕ)) ≡ n + (t i).val [MOD L] := by
      exact hvs.trans ((Nat.mod_modEq n L).add_right (t i).val)
    obtain ⟨k, hk⟩ := cyclic_carry hS (t i).isLt hnlo hnhi hm
    let extra := L - (t i).val + k.val*L
    let w : Fin r → ℕ := fun a => ((v a : ℕ) + L) + if a = z then extra else 0
    have hw (a : Fin r) : w a ∈ D := by
      by_cases ha : a = z
      · simp only [w, ha, ↓reduceIte, Nat.add_assoc]
        exact mem (v z) (some (i,k))
      · simp only [w, ha, ↓reduceIte, Nat.add_zero]
        exact mem (v a) none
    have hsum : ∑ a, w a = n := by
      simpa [w, Finset.sum_add_distrib, extra] using hk
    rw [← card_integerFiber]
    let : Nonempty (IntegerFiber D r n) := ⟨⟨fun a => ⟨w a, hw a⟩, hsum⟩⟩
    exact Nat.card_pos

/-- It suffices to find independent low-energy cyclic near-covers at each
large dyadic order. No inter-scale or cross-translate hypothesis is needed. -/
theorem cyclic_sufficient {r : ℕ} (hr : 0 < r) : CyclicBlocks r → Stages r := by
  rintro ⟨d,C,hC,h⟩
  obtain ⟨K,hK,ht⟩ := translates hr (Fintype.card (Option (Fin d × Fin (4*r))))
  refine ⟨K*C, mul_nonneg hK hC, ?_⟩
  filter_upwards [h] with j hj
  obtain ⟨B,hB,he,hh⟩ := hj
  obtain ⟨t,hts⟩ := cyclic_shifts _ hh
  obtain ⟨u,hs,hcov⟩ := cyclic_stage hr (by positivity) hB t hts
  refine ⟨_, ?_, hs, hcov⟩
  rw [mul_assoc]
  exact (ht B u).trans (mul_le_mul_of_nonneg_left ((energy_le_cyclicEnergy _ _ _).trans he) hK)

/-- Count ordered collisions by summing the squares of the fiber sizes. -/
private theorem collision_fibers {X I : Type*} [Finite X] [Fintype I] (g : X → I) :
    Nat.card {u : X × X // g u.1 = g u.2} = ∑ i, (Nat.card {x : X // g x = i})^2 := by
  let e : {u : X × X // g u.1 = g u.2} ≃
      Σ i : I, {x : X // g x = i} × {x : X // g x = i} := {
    toFun := fun u => ⟨_, ⟨u.1.1, rfl⟩, ⟨u.1.2, u.2.symm⟩⟩
    invFun := fun v => ⟨(v.2.1.1, v.2.2.1), v.2.1.2.trans v.2.2.2.symm⟩
    left_inv := fun _ => rfl
    right_inv := by
      rintro ⟨i, ⟨x, hx⟩, ⟨y, hy⟩⟩
      subst i
      rfl }
  rw [Nat.card_congr e, Nat.card_sigma]
  exact sum_congr rfl fun _ _ => by rw [Nat.card_prod, pow_two]

/-- Forgetting a label with r possible values costs at most a factor r. -/
private theorem collision_forget {X I : Type*} [Finite X] [Fintype I] {r : ℕ}
    (g : X → I) (q : X → Fin r) :
    Nat.card {u : X × X // g u.1 = g u.2} ≤
      r * Nat.card {u : X × X // (g u.1, q u.1) = (g u.2, q u.2)} := by
  rw [collision_fibers g, collision_fibers (fun x => (g x, q x)), Fintype.sum_prod_type,
    Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  let e : {x : X // g x = i} ≃ Σ a : Fin r, {x : X // (g x, q x) = (i, a)} := {
    toFun := fun x => ⟨q x.1, ⟨x.1, Prod.ext x.2 rfl⟩⟩
    invFun := fun x => ⟨x.2.1, congrArg Prod.fst x.2.2⟩
    left_inv := fun _ => rfl
    right_inv := by
      rintro ⟨a, ⟨x, hx⟩⟩
      have ha : q x = a := congrArg Prod.snd hx
      subst a
      rfl }
  rw [Nat.card_congr e, Nat.card_sigma]
  simpa using Finset.sum_mul_sq_le_sq_mul_sq (R := ℕ) univ 1
    (fun a : Fin r => Nat.card {x : X // (g x, q x) = (i, a)})

/-- A sum of r least representatives has quotient strictly below r. -/
theorem cyclicEnergy_le {r L : ℕ} (hr : 0 < r) (hL : 0 < L)
    {B : Finset ℕ} (hB : B ⊆ range L) :
    cyclicEnergy r L B ≤ r * energy r B := by
  let S (v : Fin r → B) := ∑ a, (v a : ℕ)
  let g (v : Fin r → B) : Fin L := ⟨S v % L, Nat.mod_lt _ hL⟩
  have hb (v : Fin r → B) : S v < r * L := by
    calc
      _ < ∑ _ : Fin r, L :=
        Finset.sum_lt_sum_of_nonempty ⟨⟨0, hr⟩, mem_univ _⟩
          (fun a _ => mem_range.mp (hB (v a).2))
      _ = _ := by simp
  let q (v : Fin r → B) : Fin r := ⟨S v / L, (Nat.div_lt_iff_lt_mul hL).mpr (hb v)⟩
  have key (u : (Fin r → B) × (Fin r → B)) :
      (g u.1, q u.1) = (g u.2, q u.2) ↔ S u.1 = S u.2 := by
    simp only [Prod.mk.injEq, Fin.ext_iff, g, q]
    constructor
    · rintro ⟨hm, hd⟩
      have h := Nat.mod_add_div (S u.1) L
      rw [hm, hd, Nat.mod_add_div] at h
      exact h.symm
    · intro he
      simp only [he, and_self]
  have h := collision_forget g q
  simp_rw [key, g, Fin.ext_iff] at h
  unfold cyclicEnergy energy
  exact_mod_cast h

/-- Truncating at L preserves every ordinary sum strictly below L. Hence a
missing residue must already have been an exceptional ordinary sum. -/
theorem cyclicHoles_subset {r : ℕ} (hr : 0 < r) (L : ℕ) (B : Finset ℕ) :
    cyclicHoles r L (B ∩ range L) ⊆ holes r L B := by
  intro n hn
  obtain ⟨hn', hmiss⟩ := mem_sdiff.mp hn
  have hnL : n < L := mem_range.mp hn'
  refine mem_filter.mpr ⟨mem_range.mpr (hnL.trans_le (Nat.le_mul_of_pos_left L (by positivity))), ?_⟩
  rw [← card_integerFiber]
  by_contra hne
  obtain ⟨⟨v,hv⟩⟩ := (Nat.card_pos_iff.mp (Nat.pos_of_ne_zero hne)).1
  have hvL (i : Fin r) : (v i : ℕ) < L := by
    have hi : (v i : ℕ) ≤ ∑ j, (v j : ℕ) :=
      single_le_sum (f := fun j => (v j : ℕ)) (by simp) (mem_univ i)
    exact hi.trans_lt (hv.trans_lt hnL)
  let w : Fin r → (B ∩ range L : Finset ℕ) :=
    fun i => ⟨(v i).val, mem_inter.mpr ⟨(v i).2, mem_range.mpr (hvL i)⟩⟩
  apply hmiss
  refine mem_image.mpr ⟨w, mem_univ _, ?_⟩
  change (∑ i, (v i : ℕ)) % L = n
  rw [hv, Nat.mod_eq_of_lt hnL]

/-- Passing to the cyclic formulation preserves the exceptional exponent,
and costs only a factor r in the energy constant. -/
theorem cyclic_necessary {r : ℕ} (hr : 0 < r) : NearBlocks r → CyclicBlocks r := by
  rintro ⟨d,C,hC,h⟩
  refine ⟨d, r*C, by positivity, ?_⟩
  filter_upwards [h] with j hj
  obtain ⟨B,hE,hh⟩ := hj
  refine ⟨B ∩ range (2^j), inter_subset_right, ?_, ?_⟩
  · rw [mul_assoc]
    refine (cyclicEnergy_le hr (by positivity) inter_subset_right).trans ?_
    exact mul_le_mul_of_nonneg_left ((energy_mono r inter_subset_left).trans hE) (by positivity)
  · apply lt_of_le_of_lt _ hh
    exact Nat.mul_le_mul (Nat.le_mul_of_pos_left _ (by positivity))
      (Nat.pow_le_pow_left (card_le_card (cyclicHoles_subset hr _ B)) d)

/-- The complete fixed-order criterion in a single cyclic group at each scale. -/
theorem endpoint_iff_cyclic {r : ℕ} (hr : 0 < r) :
    Endpoint r ↔ CyclicBlocks r :=
  ⟨fun h => cyclic_necessary hr (necessary hr h), fun h => glue hr (cyclic_sufficient hr h)⟩

/-- Count only those holes that survive one prescribed extra shift. -/
def pairedHoles (L a : ℕ) (H : Finset ℕ) : Finset ℕ :=
  H.filter (fun x => (x+a)%L ∈ H)

/-- A single low-overlap shift suffices even for dense exceptional sets.
Using d shifts for the surviving pairs gives 2d shifts for the original holes. -/
theorem paired_shifts {L a d : ℕ} (hL : 0 < L) (H : Finset ℕ)
    (h : L * (pairedHoles L a H).card^d < L^d) :
    ∃ t : Fin (d+d) → Fin L, ∀ n : Fin L, ∃ i : Fin (d+d), (n.val + (t i).val) % L ∉ H := by
  obtain ⟨t,ht⟩ := cyclic_shifts _ h
  let u (i : Fin d) : Fin L := ⟨((t i).val+a)%L, Nat.mod_lt _ hL⟩
  refine ⟨Fin.append t u, fun n => ?_⟩
  obtain ⟨i,hi⟩ := ht n
  by_cases hm : (n.val + (t i).val) % L ∈ H
  · refine ⟨Fin.natAdd d i, ?_⟩
    rw [Fin.append_right]
    change (n.val + (((t i).val+a)%L))%L ∉ H
    intro hh
    apply hi
    refine mem_filter.mpr ⟨hm,?_⟩
    simpa only [Nat.add_mod_mod, Nat.mod_add_mod, Nat.add_assoc] using hh
  · exact ⟨Fin.castAdd d i, by rw [Fin.append_left]; exact hm⟩

/-- Only one autocorrelation of the missing set needs a power saving.
The lag a can be chosen independently at each level. -/
def PairedBlocks (r : ℕ) : Prop :=
  ∃ (d : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ᶠ j : ℕ in atTop, ∃ (B : Finset ℕ) (a : ℕ),
    B ⊆ range (2^j) ∧ cyclicEnergy r (2^j) B ≤ C * 2^j ∧
    2^j * (pairedHoles (2^j) a (cyclicHoles r (2^j) B)).card^d < (2^j)^d

theorem endpoint_iff_paired {r : ℕ} (hr : 0 < r) :
    Endpoint r ↔ PairedBlocks r := by
  constructor
  · intro h
    obtain ⟨d,C,hC,hb⟩ := (endpoint_iff_cyclic hr).mp h
    refine ⟨d,C,hC,?_⟩
    filter_upwards [hb] with j hj
    obtain ⟨B,hB,he,hh⟩ := hj
    refine ⟨B,0,hB,he,?_⟩
    exact lt_of_le_of_lt (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_left (card_le_card (filter_subset _ _)) _)) hh
  · rintro ⟨d,C,hC,h⟩
    obtain ⟨K,hK,ht⟩ := translates hr (Fintype.card (Option (Fin (d+d) × Fin (4*r))))
    apply glue hr
    refine ⟨K*C, mul_nonneg hK hC, ?_⟩
    filter_upwards [h] with j hj
    obtain ⟨B,a,hB,he,hh⟩ := hj
    obtain ⟨t,hts⟩ := paired_shifts (by positivity) _ hh
    obtain ⟨u,hs,hcov⟩ := cyclic_stage hr (by positivity) hB t hts
    refine ⟨_, ?_, hs, hcov⟩
    rw [mul_assoc]
    exact (ht B u).trans (mul_le_mul_of_nonneg_left ((energy_le_cyclicEnergy _ _ _).trans he) hK)

/-- Public interface written against the full body of the target. -/
theorem all_orders_iff :
    (∀ r : ℕ, r ≥ 2 → ∃ A : Set ℕ,
      (∀ᶠ n in atTop, 0 < Erdos1192.f_r A r n) ∧
      (fun x : ℕ => ∑ n ∈ range (x+1), (Erdos1192.f_r A r n : ℝ)^2) =O[atTop]
        (fun x : ℕ => (x : ℝ))) ↔
    ∀ r : ℕ, r ≥ 2 → PairedBlocks r :=
  ⟨fun h r hr => (endpoint_iff_paired (by omega : 0 < r)).mp (h r hr),
   fun h r hr => (endpoint_iff_paired (by omega : 0 < r)).mpr (h r hr)⟩

/-
## Near-complete coverage with a linear square moment for every order
The density loss is adjustable but fixed before passing to the infinite set.
-/

abbrev Slots (r : ℕ) := Fin r ⊕ Fin r

def signed {G : Type} [AddCommGroup G] {r : ℕ} (i : Slots r) (x : G) : G :=
  Sum.elim (fun _ => x) (fun _ => -x) i

variable {r M : ℕ} {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]

def total (F : Fin M → G) (v : Slots r → Fin M) : G :=
  ∑ i, signed i (F (v i))

/-- If more than r labels occur in 2r places, some label occurs once. -/
theorem singleton_slot (v : Slots r → Fin M) (h : r < (univ.image v).card) :
    ∃ i, ∀ j, j ≠ i → v j ≠ v i := by
  by_contra hn
  have two (x) (hx : x ∈ univ.image v) : 2 ≤ (univ.filter (fun i => v i = x)).card := by
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    have hpos : 0 < (univ.filter (fun j => v j = v i)).card :=
      card_pos.mpr ⟨i,by simp⟩
    by_contra! hsmall
    obtain ⟨j,hj⟩ := card_eq_one.mp (show (univ.filter (fun k => v k = v i)).card = 1 by omega)
    have hi : i = j := by simpa [hj] using
      (show i ∈ univ.filter (fun k => v k = v i) from by simp)
    exact hn ⟨i, fun k hki he => hki (by
      have hk : k ∈ univ.filter (fun a => v a = v i) := by simp [he]
      simpa [hj, ← hi] using hk)⟩
  have he := sum_le_sum two
  rw [sum_card_fiberwise_eq_card_filter, filter_true_of_mem (fun i hi => mem_image_of_mem v hi)] at he
  simp [Slots] at he
  omega

/-- Encode every small-support word by at most r labels and a pattern. -/
theorem small_words (hM : 0 < M) (r : ℕ) :
    (univ.filter (fun v : Slots r → Fin M => (univ.image v).card ≤ r)).card ≤
    M^r * r^(2*r) := by
  let decode (p : (Fin r → Fin M) × (Slots r → Fin r)) := p.1 ∘ p.2
  have he : (univ : Finset ((Fin r → Fin M) × (Slots r → Fin r))).card =
      M^r * r^(2*r) := by simp [Slots,  two_mul]
  rw [← he]
  apply card_le_card_of_surjOn decode
  intro v hv
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (univ.image v) ≤ Fintype.card (Fin r) by
      simpa only [Fintype.card_coe, Fintype.card_fin] using (mem_filter.mp hv).2)
  let a (i : Slots r) : univ.image v := ⟨v i,mem_image_of_mem v (mem_univ i)⟩
  let b := Function.extend e (fun x => x.val) (fun _ => (⟨0,hM⟩ : Fin M))
  refine ⟨(b,e ∘ a),mem_univ _,?_⟩
  funext i
  exact e.injective.extend_apply (fun x => x.val) (fun _ => (⟨0,hM⟩ : Fin M)) (a i)

/-- Replacing the unique label by an arbitrary group element encodes the
collision together with a free parameter. No division in the group is used. -/
theorem singleton_at (z : G) (v : Slots r → Fin M) (h : r < (univ.image v).card) :
    Fintype.card G * (univ.filter (fun F : Fin M → G => total F v = z)).card ≤
      Fintype.card (Fin M → G) := by
  obtain ⟨i,hi⟩ := singleton_slot v h
  let S := univ.filter (fun F : Fin M → G => total F v = z)
  let encode (p : G × S) := Function.update p.2.val (v i) p.1
  have inj : Function.Injective encode := by
    rintro ⟨x,⟨F,hF⟩⟩ ⟨y,⟨U,hU⟩⟩ he
    change Function.update F (v i) x = Function.update U (v i) y at he
    have hxy : x = y := by simpa using congrFun he (v i)
    have same (a : Fin M) (ha : a ≠ v i) : F a = U a := by
      simpa [Function.update_of_ne ha] using congrFun he a
    have hs : total F v = total U v := (mem_filter.mp hF).2.trans (mem_filter.mp hU).2.symm
    unfold total at hs
    rw [← add_sum_erase _ _ (mem_univ i), ← add_sum_erase _ (fun j => signed j (U (v j)))
          (mem_univ i)] at hs
    have ht : ∑ j ∈ univ.erase i, signed j (F (v j)) =
        ∑ j ∈ univ.erase i, signed j (U (v j)) := by
      apply sum_congr rfl
      intro j hj
      rw [same _ (hi j (mem_erase.mp hj).1)]
    rw [ht] at hs
    have hu := add_right_cancel hs
    have hu' : F (v i) = U (v i) := by cases i <;> simpa [signed] using hu
    have hFu : F = U := by
      funext a
      by_cases ha : a = v i
      · rwa [ha]
      exact same a ha
    subst y U
    rfl
  simpa only [Fintype.card_prod, Fintype.card_coe, S] using Fintype.card_le_of_injective encode inj

theorem singleton_bound (v : Slots r → Fin M) (h : r < (univ.image v).card) :
    Fintype.card G * (univ.filter (fun F : Fin M → G => total F v = 0)).card ≤
      Fintype.card (Fin M → G) :=
  singleton_at 0 v h

def countWords (r : ℕ) (F : Fin M → G) : ℕ :=
  (univ.filter (fun v : Slots r → Fin M => total F v = 0)).card

/-- A sharp main term plus a uniform diagonal error, for every finite abelian group. -/
theorem good_table (hM : 0 < M) (r : ℕ) :
    ∃ F : Fin M → G, Fintype.card G * countWords r F ≤
      (M^r)^2 + Fintype.card G * (M^r * r^(2*r)) := by
  let L := Fintype.card G
  let T := Fintype.card (Fin M → G)
  let N (v : Slots r → Fin M) := (univ.filter (fun F : Fin M → G => total F v = 0)).card
  have hb (v : Slots r → Fin M) :
      L * N v ≤ T + (if (univ.image v).card ≤ r then L*T else 0) := by
    split
    · exact le_add_left (Nat.mul_le_mul_left _ (card_filter_le _ _ |>.trans_eq card_univ))
    · rename_i h
      rw [add_zero]
      exact singleton_bound v (lt_of_not_ge h)
  have he : ∑ F : Fin M → G, L * countWords r F =
      ∑ v : Slots r → Fin M, L * N v := by
    simp only [N, countWords, card_filter, ← Finset.mul_sum]
    rw [sum_comm]
  have hcard : (univ : Finset (Slots r → Fin M)).card = (M^r)^2 := by
    simp [Slots, pow_add,pow_two]
  have hsum : ∑ F : Fin M → G, L * countWords r F ≤
      ∑ _F : Fin M → G, ((M^r)^2 + L * (M^r * r^(2*r))) := by
    rw [he]
    refine (sum_le_sum (fun v _ => hb v)).trans ?_
    rw [sum_add_distrib, ← sum_filter, sum_const, sum_const, sum_const, hcard, card_univ]
    simp only [smul_eq_mul]
    change _ ≤ T * _
    calc
      _ ≤ (M^r)^2 * T + (M^r * r^(2*r)) * (L*T) :=
        Nat.add_le_add_left (Nat.mul_le_mul_right _ (small_words hM r)) _
      _ = _ := by ring
  obtain ⟨F,_,hF⟩ := exists_le_of_sum_le univ_nonempty hsum
  exact ⟨F,hF⟩

def labelSum (r : ℕ) (F : Fin M → G) (v : Fin r → Fin M) := ∑ i, F (v i)

omit [Fintype G] [DecidableEq G] in
theorem signed_sum (F : Fin M → G) (v : Slots r → Fin M) :
    total F v = labelSum r F (v ∘ Sum.inl) - labelSum r F (v ∘ Sum.inr) := by
  simp [total, Fintype.sum_sum_type, labelSum, signed, sub_eq_add_neg, Slots]

omit [Fintype G] in
theorem pairs_le (r : ℕ) (F : Fin M → G) :
    Nat.card {u : (Fin r → Fin M) × (Fin r → Fin M) //
      labelSum r F u.1 = labelSum r F u.2} ≤ countWords r F := by
  let S := univ.filter (fun v : Slots r → Fin M => total F v = 0)
  rw [show countWords r F = Nat.card S by rw [Nat.card_eq_fintype_card, Fintype.card_coe]; rfl]
  apply Nat.card_le_card_of_injective (fun u =>
    ⟨Sum.elim u.1.1 u.1.2, mem_filter.mpr ⟨mem_univ _, by
      rw [signed_sum,sub_eq_zero]; exact u.2⟩⟩)
  intro x y he
  have he' := congrArg Subtype.val he
  exact Subtype.ext (Prod.ext (funext fun i => congrFun he' (Sum.inl i))
    (funext fun i => congrFun he' (Sum.inr i)))

theorem cauchy_image {X I : Type} [Fintype X] [Fintype I] [DecidableEq I] (g : X → I) :
    (Fintype.card X)^2 ≤ (univ.image g).card * Nat.card {u : X × X // g u.1 = g u.2} := by
  let S := univ.image g
  let R (i : I) := (univ.filter (fun x => g x = i)).card
  have hs : ∑ i ∈ S, R i = Fintype.card X := by
    unfold R
    rw [sum_card_fiberwise_eq_card_filter, filter_true_of_mem (fun i hi => mem_image_of_mem g hi),
      card_univ]
  have hc := sum_mul_sq_le_sq_mul_sq S (fun _ => (1 : ℕ)) R
  simp only [one_mul, one_pow, sum_const, smul_eq_mul, mul_one, hs] at hc
  refine hc.trans (Nat.mul_le_mul_left _ ?_)
  rw [collision_fibers]
  have he (i : I) : Nat.card {x : X // g x = i} = R i := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  simp only [he]
  exact sum_le_sum_of_subset (subset_univ _)

def missed (r : ℕ) (F : Fin M → G) := univ \ univ.image (labelSum r F)

/-- The same sample controls the full energy and all missing residues. -/
theorem finite_density (hM : 0 < M) (r : ℕ) :
    ∃ F : Fin M → G, Fintype.card G * countWords r F ≤
      (M^r)^2 + Fintype.card G * (M^r * r^(2*r)) ∧
      (missed r F).card * M^r ≤ r^(2*r) * (Fintype.card G)^2 := by
  obtain ⟨F,hF⟩ := good_table (G := G) hM r
  refine ⟨F,hF,?_⟩
  let L := Fintype.card G
  let A := (univ.image (labelSum r F)).card
  let D := (missed r F).card
  have hsum : D + A = L := by
    unfold D A L missed
    rw [card_sdiff_add_card_eq_card (subset_univ _),card_univ]
  have hc : (M^r)^2 ≤ A * countWords r F := by
    have H := (cauchy_image (labelSum r F)).trans (Nat.mul_le_mul_left _ (pairs_le r F))
    simpa [A] using H
  apply le_of_mul_le_mul_right _ (show 0 < M^r by positivity)
  change D * M^r * M^r ≤ r^(2*r) * L^2 * M^r
  have ha : A ≤ L := by omega
  suffices h : D * M^r * M^r + (M^r)^2 * A ≤ r^(2*r) * L^2 * M^r + (M^r)^2 * A from Nat.le_of_add_le_add_right h
  calc
    _ = L * (M^r)^2 := by rw [← hsum]; ring
    _ ≤ L * (A * countWords r F) := Nat.mul_le_mul_left _ hc
    _ = A * (L * countWords r F) := by ring
    _ ≤ A * ((M^r)^2 + L * (M^r * r^(2*r))) := Nat.mul_le_mul_left _ hF
    _ ≤ _ := by
      rw [mul_add]
      have ht := Nat.mul_le_mul_right (L * (M^r * r^(2*r))) ha
      nlinarith only [ht]

theorem root_bracket (hr : 0 < r) {T : ℕ} (ht : 0 < T) :
    ∃ M : ℕ, 0 < M ∧ T ≤ M^r ∧ M^r ≤ 2^r*T := by
  have hex : ∃ n : ℕ, T ≤ n^r := ⟨T, Nat.le_self_pow hr.ne' T⟩
  let m := Nat.find hex
  have hm : T ≤ m^r := Nat.find_spec hex
  have hp : 0 < m := by
    by_contra! h
    rw [show m = 0 by omega, zero_pow hr.ne'] at hm
    omega
  refine ⟨m,hp,hm,?_⟩
  by_cases h : m = 1
  · rw [h,one_pow]
    exact Nat.one_le_iff_ne_zero.mpr (by positivity)
  have he : (m-1)^r < T := lt_of_not_ge (Nat.find_min hex (m := m-1) (by change m-1 < m; omega))
  calc
    _ ≤ (2*(m-1))^r := Nat.pow_le_pow_left (by omega) _
    _ ≤ _ := by rw [mul_pow]; exact Nat.mul_le_mul_left _ he.le

/-- All moduli are allowed. The constant depends only on the fixed order
and on the desired reciprocal density K. -/
theorem critical_tables (hr : 0 < r) {K : ℕ} (hK : 0 < K) :
    ∃ C : ℕ, ∀ L : ℕ, [NeZero L] → ∃ M : ℕ, ∃ F : Fin M → ZMod L,
      countWords r F ≤ C * L ∧ K * (missed r F).card ≤ L := by
  let A := K * r^(2*r)
  let U := 2^r * A
  refine ⟨U^2 + U * r^(2*r), ?_⟩
  intro L h
  have hL : 0 < L := NeZero.pos _
  have hA : 0 < A := by unfold A; positivity
  obtain ⟨M,hM,hlo,hhi⟩ := root_bracket hr (show 0 < A*L by positivity)
  have hu : M^r ≤ U*L := by unfold U; rwa [mul_assoc]
  obtain ⟨F,hF,hD⟩ := finite_density (G := ZMod L) hM r
  rw [ZMod.card] at hF hD
  refine ⟨M,F,?_,?_⟩
  · apply le_of_mul_le_mul_left _ hL
    refine hF.trans ?_
    calc
      _ ≤ (U*L)^2 + L * (U*L * r^(2*r)) := by gcongr
      _ = _ := by ring
  · apply le_of_mul_le_mul_right _ (show 0 < r^(2*r)*L by positivity)
    calc
      _ = (missed r F).card * (A*L) := by unfold A; ring
      _ ≤ (missed r F).card * M^r := Nat.mul_le_mul_left _ hlo
      _ ≤ _ := by convert hD using 1; ring

variable {L Q : ℕ} [NeZero L]

def baseSet (F : Fin M → ZMod L) : Finset ℕ := univ.image (fun i => (F i).val)

theorem base_energy (r : ℕ) (F : Fin M → ZMod L) :
    energy r (baseSet F) ≤ (countWords r F : ℝ) := by
  let B := baseSet F
  have pick (x : B) : ∃ i, (F i).val = (x : ℕ) := by
    obtain ⟨i,_,hi⟩ := mem_image.mp x.2
    exact ⟨i,hi⟩
  choose g hg using pick
  have hinj : Function.Injective g := fun x y h =>
    Subtype.ext ((hg x).symm.trans (by rw [h]; exact hg y))
  have hs (v : Fin r → B) : labelSum r F (g ∘ v) = ((∑ i, (v i : ℕ) : ℕ) : ZMod L) := by
    unfold labelSum
    rw [Nat.cast_sum]
    apply sum_congr rfl
    intro i _
    simp only [Function.comp_apply, ← hg (v i), ZMod.natCast_zmod_val]
  unfold energy
  apply Nat.cast_le.mpr
  refine le_trans ?_ (pairs_le r F)
  apply Nat.card_le_card_of_injective (fun u =>
    ⟨(g ∘ u.val.1,g ∘ u.val.2), by dsimp only; rw [hs,hs,u.2]⟩)
  intro x y he
  have hp := congrArg Subtype.val he
  exact Subtype.ext (Prod.ext (funext fun i => hinj (congrFun (congrArg Prod.fst hp) i))
    (funext fun i => hinj (congrFun (congrArg Prod.snd hp) i)))

def stage (F : Fin M → ZMod L) (Q : ℕ) :=
  univ.biUnion (fun i : Fin Q => shift (baseSet F) (L + i.val*L))

omit [NeZero L] in
theorem stage_lower (F : Fin M → ZMod L) (b : ℕ) (hb : b ∈ stage F Q) :
    L ≤ b := by
  obtain ⟨i,_,hi⟩ := mem_biUnion.mp hb
  obtain ⟨a,_,rfl⟩ := mem_image.mp hi
  omega

/-- Each cyclic hit supplies every compatible integer in the stage interval. -/
theorem stage_hit (hr : 0 < r) (F : Fin M → ZMod L) {n : ℕ} (hlo : 2*r*L ≤ n)
    (hhi : n < Q * L) (hit : (n : ZMod L) ∉ missed r F) :
    0 < Erdos1192.f_r (↑(stage F Q)) r n := by
  classical
  have hL : 0 < L := NeZero.pos _
  have hQ : 0 < Q := Nat.pos_of_mul_pos_right (Nat.zero_le n |>.trans_lt hhi)
  have h : (n : ZMod L) ∈ univ.image (labelSum r F) := by
    by_contra hn
    exact hit (mem_sdiff.mpr ⟨mem_univ _,hn⟩)
  obtain ⟨v, _, hv⟩ := mem_image.mp h
  let S := ∑ i, (F (v i)).val
  have hs : S ≤ r*L := by
    calc
      _ ≤ ∑ _ : Fin r, L := sum_le_sum (fun i _ => (ZMod.val_lt _).le)
      _ = _ := by simp
  have hsn : S + r*L ≤ n := by nlinarith
  have hm : S + r*L ≡ n [MOD L] := by
    have hc : ((S + r*L : ℕ) : ZMod L) = (n : ZMod L) := by
      simpa [S, Nat.cast_sum, labelSum] using hv
    exact (ZMod.natCast_eq_natCast_iff _ _ _).mp hc
  obtain ⟨a,ha⟩ := (Nat.modEq_iff_dvd' hsn).mp hm
  rw [Nat.mul_comm L a] at ha
  have haQ : a < Q := Nat.lt_of_mul_lt_mul_right (by rw [← ha]; omega)
  let z : Fin r := ⟨0, hr⟩
  let w (i : Fin r) : ℕ := (F (v i)).val + L + if i = z then a*L else 0
  have hw (i : Fin r) : w i ∈ stage F Q := by
    have hb : (F (v i)).val ∈ baseSet F := mem_image_of_mem _ (mem_univ (v i))
    let j : Fin Q := if i = z then ⟨a,haQ⟩ else ⟨0,hQ⟩
    refine mem_biUnion.mpr ⟨j,mem_univ _, mem_image.mpr ⟨_,hb,?_⟩⟩
    by_cases hz : i = z <;> simp [j,hz,w,Nat.add_assoc]
  have hw' : ∑ i, w i = n := by
    have he : S + r*L + a*L = n := by omega
    simpa [w, S, sum_add_distrib] using he
  rw [← card_integerFiber]
  let : Nonempty (IntegerFiber (stage F Q) r n) := ⟨⟨fun i => ⟨_,hw i⟩,hw'⟩⟩
  exact Nat.card_pos

def gaps (A : Set ℕ) (r x : ℕ) :=
  (range (x+1)).filter (fun n => Erdos1192.f_r A r n = 0)

/-- Losses consist of one initial interval and at most Q integers per missed residue. -/
theorem stage_loss (hr : 0 < r) (F : Fin M → ZMod L) {A : Set ℕ}
    (hA : (↑(stage F Q) : Set ℕ) ⊆ A) {x : ℕ} (hx : x < Q*L) :
    (gaps A r x).card ≤ 2*r*L + Q*(missed r F).card := by
  let E := (range Q ×ˢ missed r F).image (fun a => a.2.val + L*a.1)
  have hs : gaps A r x ⊆ range (2*r*L) ∪ E := by
    intro n hn
    obtain ⟨hn',hn0⟩ := mem_filter.mp hn
    have hnhi : n < Q*L := (Nat.le_of_lt_succ (mem_range.mp hn')).trans_lt hx
    by_cases hlo : n < 2*r*L
    · exact mem_union_left _ (mem_range.mpr hlo)
    have hmiss : (n : ZMod L) ∈ missed r F := by
      by_contra hhit
      exact (Nat.ne_of_gt ((stage_hit hr F (le_of_not_gt hlo) hnhi hhit).trans_le
        (f_r_mono hA r n))) hn0
    apply mem_union_right
    refine mem_image.mpr ⟨(n / L, n), mem_product.mpr ⟨mem_range.mpr
      ((Nat.div_lt_iff_lt_mul (NeZero.pos L)).mpr hnhi), hmiss⟩, ?_⟩
    simp [ZMod.val_natCast,Nat.mod_add_div]
  refine (card_le_card hs).trans ((card_union_le _ _).trans ?_)
  rw [card_range]
  exact Nat.add_le_add_left (card_image_le.trans_eq (by rw [card_product,card_range])) _

/-- For every positive integer K the exceptional set has upper density at most
1/K. The linear square-moment constant may depend on K as well as r. -/
theorem density_endpoint (hr : 0 < r) {K : ℕ} (hK : 0 < K) :
    ∃ A : Set ℕ, (∀ᶠ x : ℕ in atTop, K * (gaps A r x).card ≤ x) ∧
      (fun x : ℕ => ∑ n ∈ range (x+1), (Erdos1192.f_r A r n : ℝ)^2) =O[atTop]
        (fun x : ℕ => (x : ℝ)) := by
  classical
  let Q := 8*r*K
  let Z := 4*r*K
  have hZ : 0 < Z := by unfold Z; positivity
  obtain ⟨C,hC⟩ := critical_tables hr (show 0 < 4*K by positivity)
  have hc (j : ℕ) : ∃ M : ℕ, ∃ F : Fin M → ZMod (2^j), countWords r F ≤ C * 2^j ∧
      4*K * (missed r F).card ≤ 2^j := hC (2^j)
  choose M F hE hD using hc
  let B (j : ℕ) := stage (F j) Q
  obtain ⟨P,hP,htr⟩ := translates hr Q
  have he (j : ℕ) : energy r (B j) ≤ (P*C) * 2^j := by
    refine (htr (baseSet (F j)) (fun i => 2^j + i.val*2^j)).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left ((base_energy r (F j)).trans (by exact_mod_cast hE j)) hP
  obtain ⟨D,hD0,hbound⟩ := across_scales hr (by positivity) B he
  have hs (j : ℕ) (b : ℕ) (hb : b ∈ B j) : 2^j ≤ b := stage_lower (F j) b hb
  let A : Set ℕ := {a | ∃ j, a ∈ B j}
  refine ⟨A,?_,Asymptotics.IsBigO.of_bound D ?_⟩
  · filter_upwards [eventually_ge_atTop Z] with x hx
    let j := Nat.log 2 (x/Z)
    have hpos : 0 < x/Z := Nat.div_pos hx hZ
    have hlo : Z * 2^j ≤ x := by
      rw [mul_comm]
      exact (Nat.le_div_iff_mul_le hZ).mp (Nat.pow_log_le_self _ hpos.ne')
    have hhi : x < Q * 2^j := by
      rw [show Q * 2^j = 2^(j+1)*Z by unfold Q Z; ring]
      exact (Nat.div_lt_iff_lt_mul hZ).mp (Nat.lt_pow_succ_log_self (by decide) _)
    have hsub : (↑(B j) : Set ℕ) ⊆ A := fun _ hmem => ⟨j,hmem⟩
    refine (Nat.mul_le_mul_left K (stage_loss hr (F j) hsub hhi)).trans (le_trans ?_ hlo)
    have he' := Nat.mul_le_mul_left (2*r*K) (hD j)
    unfold Z Q
    nlinarith only [he']
  · filter_upwards [eventually_ge_atTop 1] with x hx
    have hx' : 0 < x := hx
    have hsum : 0 ≤ ∑ n ∈ range (x+1), (Erdos1192.f_r A r n : ℝ)^2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    simp only [Real.norm_eq_abs,abs_of_nonneg hsum,Nat.abs_cast]
    calc
      _ = ∑ n ∈ range (x+1),
          (Erdos1192.f_r (↑(through B (Nat.log 2 x))) r n : ℝ)^2 := by
        apply Finset.sum_congr rfl
        intro n hn
        rw [show Erdos1192.f_r A r n = _ from
          prefix_local B hs r x hx' n (Nat.le_of_lt_succ (mem_range.mp hn))]
      _ ≤ energy r (through B (Nat.log 2 x)) := prefix_le_energy hr _ _
      _ ≤ D * (2:ℝ)^(Nat.log 2 x) := hbound _
      _ ≤ D * x := mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.pow_log_le_self 2 hx'.ne') hD0

open scoped Classical in
theorem size_from_gaps (A : Set ℕ) {x : ℕ} (hx : 0 < x)
    (hg : 2 * (gaps A r (x-1)).card ≤ x-1) :
    x ≤ 2 * (Nat.count (· ∈ A) x)^r := by
  let B := (range x).filter (· ∈ A)
  let H := gaps A r (x-1)
  have he : x-1+1 = x := by omega
  have hh : H ⊆ range x := by
    intro n hn
    have := (mem_filter.mp hn).1
    rwa [he] at this
  have sub : range x \ H ⊆ univ.image (fun v : Fin r → B => ∑ i, (v i : ℕ)) := by
    intro n hn
    obtain ⟨hl,hu⟩ := mem_sdiff.mp hn
    have hf : Erdos1192.f_r A r n ≠ 0 := by
      intro hz
      exact hu (mem_filter.mpr ⟨by rwa [he],hz⟩)
    obtain ⟨v,hv,hv'⟩ := Set.nonempty_of_ncard_ne_zero hf
    have hmem (i : Fin r) : v i ∈ B := by
      refine mem_filter.mpr ⟨mem_range.mpr ?_,hv i⟩
      have hle : v i ≤ ∑ j, v j := single_le_sum (f := v) (by simp) (mem_univ i)
      exact hle.trans_lt (hv'.trans_lt (mem_range.mp hl))
    exact mem_image.mpr ⟨fun i => ⟨v i,hmem i⟩,mem_univ _,hv'⟩
  have hb : (range x \ H).card ≤ (Nat.count (· ∈ A) x)^r := by
    refine (card_le_card sub).trans (card_image_le.trans_eq ?_)
    simp [B,Nat.count_eq_card_filter_range]
  have hc := card_sdiff_add_card_eq_card hh
  rw [card_range] at hc
  change 2 * H.card ≤ x-1 at hg
  omega

open scoped Classical in
/-- The precise Erdős–Rényi variant in the reference file, obtained as a
corollary of the density statement. No theorem about that variant is used. -/
theorem renyi :
    ∀ r ≥ 2, ∃ A : Set ℕ,
      ((fun x : ℕ => ∑ n ∈ range (x+1), (Erdos1192.f_r A r n : ℝ)^2) =O[atTop]
        (fun x : ℕ => (x : ℝ))) ∧
      ((fun x : ℕ => (x : ℝ) ^ (1 / (r : ℝ))) =O[atTop]
        (fun x : ℕ => (Nat.count (· ∈ A) x : ℝ))) := by
  intro r hr
  have hr' : 0 < r := by omega
  obtain ⟨A,hg,he⟩ := density_endpoint hr' (by decide : 0 < 2)
  obtain ⟨N,hN⟩ := eventually_atTop.mp hg
  refine ⟨A,he,Asymptotics.IsBigO.of_bound 2 ?_⟩
  filter_upwards [eventually_ge_atTop (N+1)] with x hx
  have h := size_from_gaps A (show 0 < x by omega) (hN (x-1) (by omega))
  have hr2 : 2 ≤ (2:ℕ)^r := Nat.le_self_pow hr'.ne' 2
  have hu := h.trans (Nat.mul_le_mul_right _ hr2)
  rw [← mul_pow] at hu
  simp only [Real.norm_eq_abs, Nat.abs_cast, one_div, abs_of_nonneg (Real.rpow_nonneg
    (Nat.cast_nonneg x : (0:ℝ) ≤ x) _)]
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) hr'.ne').mp
  rw [Real.rpow_inv_natCast_pow (by positivity) hr'.ne']
  exact_mod_cast hu

/- The local estimate uses the signed difference set of a prescribed window. -/
def closeWords (r : ℕ) (D : Finset G) (F : Fin M → G) :=
  (univ.filter (fun v : Slots r → Fin M => total F v ∈ D)).card

theorem two_costs {X : Type} [Fintype X] [Nonempty X] {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    {f g : X → ℕ} (hf : ∑ x, f x ≤ Fintype.card X * a)
    (hg : ∑ x, g x ≤ Fintype.card X * b) :
    ∃ x, f x ≤ 2*a ∧ g x ≤ 2*b := by
  have hc : ∑ x, (f x * b + g x * a) ≤ ∑ _x : X, 2*a*b := by
    rw [sum_add_distrib, ← sum_mul, ← sum_mul, sum_const, card_univ, smul_eq_mul]
    exact (Nat.add_le_add (Nat.mul_le_mul_right _ hf) (Nat.mul_le_mul_right _ hg)).trans_eq
      (by ring)
  obtain ⟨x,_,hx⟩ := exists_le_of_sum_le univ_nonempty hc
  refine ⟨x, le_of_mul_le_mul_right (le_trans (Nat.le_add_right _ _) hx) hb, ?_⟩
  apply le_of_mul_le_mul_right _ ha
  exact (le_trans (Nat.le_add_left _ _) hx).trans_eq (by ring)

theorem close_mean (hM : 0 < M) (r : ℕ) (D : Finset G) :
    Fintype.card G * (∑ F : Fin M → G, closeWords r D F) ≤
      Fintype.card (Fin M → G) *
        (D.card * (M^r)^2 + Fintype.card G * (M^r * r^(2*r))) := by
  let L := Fintype.card G
  let T := Fintype.card (Fin M → G)
  let N (v : Slots r → Fin M) := (univ.filter (fun F : Fin M → G => total F v ∈ D)).card
  have hb (v : Slots r → Fin M) :
      L * N v ≤ D.card*T + (if (univ.image v).card ≤ r then L*T else 0) := by
    split
    · exact le_add_left (Nat.mul_le_mul_left _ (card_filter_le _ _ |>.trans_eq card_univ))
    · rename_i h
      rw [add_zero]
      have hsum := sum_le_sum (s := D) (fun z _ => singleton_at (G := G) z v (lt_of_not_ge h))
      rw [← mul_sum, sum_card_fiberwise_eq_card_filter, sum_const, smul_eq_mul] at hsum
      exact hsum
  have he : ∑ F : Fin M → G, closeWords r D F = ∑ v : Slots r → Fin M, N v := by
    simp only [N, closeWords, card_filter]
    rw [sum_comm]
  have hcard : (univ : Finset (Slots r → Fin M)).card = (M^r)^2 := by
    simp [Slots, pow_add,pow_two]
  rw [he, mul_sum]
  refine (sum_le_sum (fun v _ => hb v)).trans ?_
  rw [sum_add_distrib, ← sum_filter, sum_const, sum_const, hcard]
  simp only [smul_eq_mul]
  change _ ≤ T * (_ + L * _)
  calc
    _ ≤ (M^r)^2 * (D.card*T) + (M^r * r^(2*r)) * (L*T) :=
      Nat.add_le_add_left (Nat.mul_le_mul_right _ (small_words hM r)) _
    _ = _ := by ring

/-- Average word count when the expected off-diagonal term is at most B per word. -/
theorem close_budget (hM : 0 < M) (r : ℕ) (D : Finset G) {B : ℕ}
    (hB : D.card * M^r ≤ B * Fintype.card G) :
    ∑ F : Fin M → G, closeWords r D F ≤
      Fintype.card (Fin M → G) * ((B + r^(2*r)) * M^r) := by
  apply le_of_mul_le_mul_left _ (Fintype.card_pos (α := G))
  refine (close_mean hM r D).trans ?_
  calc
    _ ≤ Fintype.card (Fin M → G) *
        (B * Fintype.card G * M^r + Fintype.card G * (M^r*r^(2*r))) := by
      rw [pow_two, ← mul_assoc D.card]
      gcongr
    _ = _ := by ring

theorem words_budget (hM : 0 < M) (r : ℕ) {B : ℕ}
    (hB : M^r ≤ B * Fintype.card G) :
    ∑ F : Fin M → G, countWords r F ≤
      Fintype.card (Fin M → G) * ((B + r^(2*r)) * M^r) := by
  simpa only [closeWords, mem_singleton, countWords] using
    (close_budget hM r ({0} : Finset G) (B := B) (by simpa using hB))

def differences (W : Finset G) := (W ×ˢ W).image (fun p => p.1 - p.2)

def aim (r : ℕ) (F : Fin M → G) (E : Finset G) (p : E × (Fin r → Fin M)) : G :=
  p.1.val - labelSum r F p.2

def targets (r : ℕ) (F : Fin M → G) (E : Finset G) : Finset G :=
  univ.image (aim r F E)

/-- Close pairs in the parent window control the *same* estimate on every subset. -/
theorem target_collisions (r : ℕ) (F : Fin M → G) {E W : Finset G} (h : E ⊆ W) :
    Nat.card {u : (E × (Fin r → Fin M)) × (E × (Fin r → Fin M)) //
      aim r F E u.1 = aim r F E u.2} ≤ E.card * closeWords r (differences W) F := by
  let S := univ.filter (fun v : Slots r → Fin M => total F v ∈ differences W)
  have he : E.card * closeWords r (differences W) F = Nat.card (E × S) := by
    rw [Nat.card_prod, Nat.card_eq_fintype_card, Fintype.card_coe, Nat.card_eq_fintype_card,
        Fintype.card_coe]
    rfl
  rw [he]
  apply Nat.card_le_card_of_injective (fun u =>
    (u.val.1.1, ⟨Sum.elim u.val.1.2 u.val.2.2, mem_filter.mpr ⟨mem_univ _, by
      refine mem_image.mpr ⟨(_, _), mem_product.mpr ⟨h u.val.1.1.2,h u.val.2.1.2⟩,?_⟩
      rw [signed_sum]
      change u.val.1.1.val - u.val.2.1.val = labelSum r F u.val.1.2 - labelSum r F u.val.2.2
      have hu := u.2
      unfold aim at hu
      exact sub_eq_sub_iff_sub_eq_sub.mp hu⟩⟩))
  · intro x y heq
    have hxy := congrArg Prod.fst heq
    have hs := congrArg (fun p : E × S => p.2.val) heq
    have h1 : x.val.1.2 = y.val.1.2 := funext fun i => congrFun hs (Sum.inl i)
    have h2 : x.val.2.2 = y.val.2.2 := funext fun i => congrFun hs (Sum.inr i)
    have h3 : x.val.1 = y.val.1 := Prod.ext hxy h1
    have h4 : aim r F E x.val.2 = aim r F E y.val.2 :=
      x.2.symm.trans ((congrArg (aim r F E) h3).trans y.2)
    unfold aim at h4
    rw [h2] at h4
    exact Subtype.ext (Prod.ext h3 (Prod.ext (Subtype.ext (sub_left_inj.mp h4)) h2))

theorem targets_large (hM : 0 < M) (r : ℕ) (F : Fin M → G) {E W : Finset G}
    (h : E ⊆ W) {C : ℕ} (hc : closeWords r (differences W) F ≤ C * M^r) :
    E.card * M^r ≤ C * (targets r F E).card := by
  by_cases hE : E.card = 0
  · simp [hE]
  have hs := (cauchy_image (aim r F E)).trans
    (Nat.mul_le_mul_left _ ((target_collisions r F h).trans (Nat.mul_le_mul_left _ hc)))
  simp only [Fintype.card_prod, Fintype.card_coe, Fintype.card_fun, Fintype.card_fin] at hs
  apply le_of_mul_le_mul_left _ (show 0 < E.card * M^r by positivity)
  rw [← pow_two]
  exact hs.trans_eq (by unfold targets; ring)

def massCost (r : ℕ) := 2 * (2^r + r^(2*r))

theorem first_table (hM : 0 < M) (r : ℕ) (W : Finset G)
    (hhi : M^(r+1) ≤ 2^(r+1) * Fintype.card G) (hW : W.card^2 ≤ M) :
    ∃ F : Fin M → G, countWords (r+1) F ≤ massCost (r+1) * M^(r+1) ∧
      ∀ E ⊆ W, E.card * M^r ≤ (2*(2^(r+1)+r^(2*r))) * (targets r F E).card := by
  have hd : (differences W).card * M^r ≤ 2^(r+1) * Fintype.card G := by
    refine le_trans ?_ hhi
    rw [pow_succ']
    apply Nat.mul_le_mul_right
    exact card_image_le.trans (by rwa [card_product, ← pow_two])
  obtain ⟨F,hF,hc⟩ := two_costs (by positivity) (by positivity)
    (words_budget hM (r+1) hhi) (close_budget hM r (differences W) hd)
  rw [← mul_assoc] at hF hc
  exact ⟨F,hF,fun _ h => targets_large hM r F h hc⟩


theorem half_power {a z b : ℕ} (hb : 0 < b) (h : a ≤ b*z) :
    2 * a^b ≤ (a+z)^b := by
  by_cases ha : a = 0
  · rw [ha,zero_pow hb.ne', mul_zero]; exact Nat.zero_le _
  have aux (n : ℕ) : (a+n*z)*a^n ≤ a*(a+z)^n := by
    induction n with
    | zero => simp
    | succ n ih =>
      have h' := Nat.pow_le_pow_left (Nat.le_add_right a z) n
      rw [pow_succ, pow_succ]
      nlinarith only [Nat.mul_le_mul_right a ih, Nat.mul_le_mul_left (z*a) h']
  apply le_of_mul_le_mul_left _ (Nat.pos_of_ne_zero ha)
  exact (le_trans (show a * (2*a^b) ≤ (a+b*z)*a^b from by
    nlinarith only [Nat.mul_le_mul_right (a^b) h]) (aux b))

theorem outside_cost {X : Type} [Fintype X] [DecidableEq X] [Nonempty X]
    (S : Finset X) (hS : 2*S.card ≤ Fintype.card X)
    {f : X → ℕ} {a : ℕ} (h : ∑ x, f x ≤ Fintype.card X * a) :
    ∃ x ∉ S, f x ≤ 2*a := by
  have hc := card_add_card_compl S
  have hp := Fintype.card_pos (α := X)
  have he : ∑ x ∈ Sᶜ, f x ≤ ∑ _x ∈ Sᶜ, 2*a := by
    refine le_trans (sum_le_sum_of_subset (subset_univ _)) (h.trans ?_)
    rw [sum_const, smul_eq_mul, ← mul_assoc]
    exact Nat.mul_le_mul_right _ (by omega)
  obtain ⟨x,hx,hx'⟩ := exists_le_of_sum_le (card_pos.mp (by omega)) he
  exact ⟨x,mem_compl.mp hx,hx'⟩

/-- A second table can hit all prescribed sets without losing its energy budget. -/
theorem hit_family {I : Type} [Fintype I] (S : I → Finset G) {b e : ℕ}
    (hb : 0 < b) (he : 0 < e) (hI : 2 * Fintype.card I ≤ 2^e)
    (hS : ∀ i, Fintype.card G ≤ b * (S i).card)
    (r : ℕ) {B : ℕ} (hB : (b*e)^r ≤ B * Fintype.card G) :
    ∃ H : Fin (b*e) → G, countWords r H ≤ 2 * ((B + r^(2*r)) * (b*e)^r) ∧
      ∀ i, ∃ j, H j ∈ S i := by
  classical
  let L := Fintype.card G
  let N := b*e
  let bad (i : I) := univ.filter (fun H : Fin N → G => ∀ j, H j ∉ S i)
  have hbad (i : I) : 2^e * (bad i).card ≤ L^N := by
    let V := (S i)ᶜ
    have hc : V.card + (S i).card = L := by
      rw [add_comm]; exact card_add_card_compl _
    have hs : V.card ≤ b * (S i).card := (Nat.le_add_right _ _).trans (hc.le.trans (hS i))
    have hcard : (bad i).card ≤ V.card^N := by
      let g (H : bad i) (j : Fin N) : V := ⟨H.val j,mem_compl.mpr ((mem_filter.mp H.2).2 j)⟩
      have gi : Function.Injective g := fun _ _ h => Subtype.ext (funext fun j =>
        congrArg Subtype.val (congrFun h j))
      simpa only [Fintype.card_coe, Fintype.card_fun, Fintype.card_fin] using
        Fintype.card_le_of_injective g gi
    refine (Nat.mul_le_mul_left _ hcard).trans ?_
    unfold N
    rw [pow_mul, pow_mul, ← mul_pow, ← hc]
    exact Nat.pow_le_pow_left (half_power hb hs) e
  have htotal : 2 * (univ.biUnion bad).card ≤ Fintype.card (Fin N → G) := by
    rw [Fintype.card_fun, Fintype.card_fin]
    change _ ≤ L^N
    apply le_of_mul_le_mul_left _ (show 0 < 2^e by positivity)
    have hsum := sum_le_sum (s := univ) (fun i _ => hbad i)
    rw [← mul_sum, sum_const, smul_eq_mul, card_univ] at hsum
    refine le_trans ?_ (show 2*(Fintype.card I * L^N) ≤ 2^e * L^N by
      rw [← mul_assoc]; exact Nat.mul_le_mul_right _ hI)
    rw [mul_left_comm]
    exact Nat.mul_le_mul_left _ ((Nat.mul_le_mul_left _ card_biUnion_le).trans hsum)
  obtain ⟨H,hH,hcost⟩ := outside_cost (univ.biUnion bad) htotal
    (words_budget (by unfold N; positivity) r hB)
  refine ⟨H,hcost,fun i => ?_⟩
  by_contra! hno
  exact hH (mem_biUnion.mpr ⟨i,mem_univ i,mem_filter.mpr ⟨mem_univ _, hno⟩⟩)


def TwoTableHit {N : ℕ} (r K t : ℕ) (pool : Finset (Finset G)) (F : Fin M → G) (H : Fin N → G) :=
  ∀ x : G, ∀ E ∈ pool, t ≤ K * E.card →
    ∃ d ∈ E, ∃ v : Fin r → Fin M, ∃ i : Fin N, H i + labelSum r F v = x + d

def expansionCost (r : ℕ) := 2 * (2^(r+1) + r^(2*r))

def secondCost (r K : ℕ) :=
  (6*K*expansionCost r)^(r+1) * 2^(r+1)

/-- A finite critical-energy construction for every translated copy of an arbitrary
family of patterns. Each member of the pool lies in a single ambient set W. -/
theorem local_tables (r : ℕ) {K : ℕ} (hK : 0 < K) (W : Finset G)
    {t : ℕ} (ht : 0 < t) (htW : t ≤ W.card)
    (pool : Finset (Finset G)) (hpool : ∀ E ∈ pool, E ⊆ W)
    (hsize : 2 * (Fintype.card G * pool.card) ≤ 2^(3*t))
    (hm : (W.card^2)^(r+1) ≤ Fintype.card G) :
    ∃ M N : ℕ, ∃ F : Fin M → G, ∃ H : Fin N → G,
      countWords (r+1) F ≤ (massCost (r+1) * 2^(r+1)) * Fintype.card G ∧
      countWords (r+1) H ≤ (2 * (secondCost r K + (r+1)^(2*(r+1))) * secondCost r K) *
        Fintype.card G ∧ TwoTableHit r K t pool F H := by
  classical
  obtain ⟨M,hM,hlo,hhi⟩ := root_bracket (show 0 < r+1 by omega) (Fintype.card_pos (α := G))
  have hW : W.card^2 ≤ M := (Nat.pow_le_pow_iff_left (by omega : r+1 ≠ 0)).mp (hm.trans hlo)
  obtain ⟨F,hF,hcov⟩ := first_table hM r W hhi hW
  let C := expansionCost r
  have hc : 0 < C := by unfold C expansionCost; positivity
  let A := pool.filter (fun E => t ≤ K * E.card)
  let I := G × A
  let e := 3 * t
  let b := K*C*(M/t+1)
  have he : 0 < e := by unfold e; positivity
  have hb : 0 < b := by unfold b; positivity
  have hI : 2 * Fintype.card I ≤ 2^e := by
    unfold I e
    rw [Fintype.card_prod, Fintype.card_coe]
    exact (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left _ (card_filter_le _ _))).trans hsize
  let S (i : I) := (targets r F i.2.val).image (fun y => i.1+y)
  have hS (i : I) : Fintype.card G ≤ b * (S i).card := by
    have hsub := hpool _ (mem_filter.mp i.2.2).1
    have hbig := (mem_filter.mp i.2.2).2
    have htarg := hcov i.2.val hsub
    have hz : (S i).card = (targets r F i.2.val).card :=
      card_image_of_injective _ (fun _ _ h => add_left_cancel h)
    rw [hz]
    let a := M/t+1
    calc
      _ ≤ M^(r+1) := hlo
      _ = M * M^r := pow_succ' _ _
      _ ≤ (t*a) * M^r := Nat.mul_le_mul_right _ (Nat.lt_mul_div_succ _ ht).le
      _ ≤ (K*i.2.val.card*a) * M^r := by gcongr
      _ = K*a*(i.2.val.card*M^r) := by ring
      _ ≤ K*a*(C*(targets r F i.2.val).card) := Nat.mul_le_mul_left _ htarg
      _ = _ := by unfold b a; ring
  have hN : (b*e)^(r+1) ≤ secondCost r K * Fintype.card G := by
    have hwt : t * (M/t+1) ≤ 2*M := by
      rw [mul_add,mul_one]
      have := Nat.mul_div_le M t
      have := (Nat.le_self_pow (by decide : (2:ℕ) ≠ 0) W.card).trans hW
      omega
    have hbe : b*e ≤ 6*K*C*M := by
      unfold b e
      nlinarith only [Nat.mul_le_mul_left (3*K*C) hwt]
    refine (Nat.pow_le_pow_left hbe (r+1)).trans ?_
    rw [mul_pow, secondCost, mul_assoc _ (2^(r+1))]
    exact Nat.mul_le_mul_left _ hhi
  obtain ⟨H,hH,hhit⟩ := hit_family S hb he hI hS (r+1) hN
  refine ⟨M,b*e,F,H,hF.trans ?_,hH.trans ?_,?_⟩
  · rw [mul_assoc]; exact Nat.mul_le_mul_left _ hhi
  · rw [← mul_assoc, mul_assoc _ (secondCost r K)]
    exact Nat.mul_le_mul_left _ hN
  · intro x E hsub hbig
    let i : I := (x,⟨E,mem_filter.mpr ⟨hsub, hbig⟩⟩)
    obtain ⟨j,hj⟩ := hhit i
    obtain ⟨y,hy,hxy⟩ := mem_image.mp hj
    obtain ⟨⟨d,v⟩,_,rfl⟩ := mem_image.mp hy
    refine ⟨d.val,d.2,v,j,?_⟩
    change x + (d.val - labelSum r F v) = H j at hxy
    rw [← hxy,add_assoc, sub_add_cancel]


theorem mixed_hit {N : ℕ} (F : Fin M → ZMod L) (H : Fin N → ZMod L)
    {n : ℕ} (hlo : 2*(r+1)*L ≤ n) (hhi : n < Q * L)
    {v : Fin r → Fin M} {i : Fin N} (hit : H i + labelSum r F v = (n : ZMod L)) :
    0 < Erdos1192.f_r (↑(stage F Q ∪ stage H Q) : Set ℕ) (r+1) n := by
  let T : Fin (M+1) → ZMod L := Fin.cons (H i) F
  let u : Fin (r+1) → Fin (M+1) := Fin.cons 0 (Fin.succ ∘ v)
  have he : labelSum (r+1) T u = (n : ZMod L) := by
    simpa [labelSum,u,T, Fin.sum_univ_succ] using hit
  have ht : (n : ZMod L) ∉ missed (r+1) T :=
    fun hn => (mem_sdiff.mp hn).2 (mem_image.mpr ⟨u,mem_univ _,he⟩)
  refine (stage_hit (by omega) T hlo hhi ht).trans_le (f_r_mono ?_ _ _)
  intro x hx
  obtain ⟨a,ha,ha'⟩ := mem_biUnion.mp hx
  obtain ⟨b,hb,rfl⟩ := mem_image.mp ha'
  obtain ⟨j,_,rfl⟩ := mem_image.mp hb
  refine Fin.cases ?_ (fun k => ?_) j
  · apply mem_union_right
    refine mem_biUnion.mpr ⟨a,ha,mem_image.mpr ⟨_,mem_image_of_mem _ (mem_univ i),?_⟩⟩
    simp [T]
  · apply mem_union_left
    refine mem_biUnion.mpr ⟨a,ha,mem_image.mpr ⟨_,mem_image_of_mem _ (mem_univ k),?_⟩⟩
    simp [T]

def window (L t : ℕ) : Finset (ZMod L) := (range t).image Nat.cast

omit [NeZero L] in
theorem cast_inj {t : ℕ} (ht : t ≤ L) :
    Set.InjOn (fun i : ℕ => (i : ZMod L)) (↑(range t)) := by
  intro i hi j hj he
  have hi' := (mem_range.mp hi).trans_le ht
  have hj' := (mem_range.mp hj).trans_le ht
  simpa only [ZMod.val_natCast_of_lt hi',ZMod.val_natCast_of_lt hj'] using congrArg ZMod.val he

omit [NeZero L] in
theorem window_card {t : ℕ} (ht : t ≤ L) : (window L t).card = t := by
  rw [window, card_image_of_injOn (cast_inj ht), card_range]

theorem eventual_size (r : ℕ) :
    ∀ᶠ j : ℕ in atTop, ((2*j)^2)^(r+1) ≤ 2^j := by
  let k := 2*(r+1)
  have ht := (tendsto_pow_const_div_const_pow_of_one_lt k (by norm_num : (1:ℝ) < 2)).const_mul
    ((2:ℝ)^k)
  rw [mul_zero] at ht
  filter_upwards [ht.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1))] with j hj
  change (2:ℝ)^k * ((j:ℝ)^k/2^j) < 1 at hj
  rw [← mul_div_assoc, div_lt_iff₀ (by positivity), one_mul, ← mul_pow] at hj
  rw [← pow_mul]
  exact_mod_cast hj.le


def steps (r L : ℕ) := Nat.findGreatest (fun d => d^(4*r) ≤ L) L

theorem step_room (hr : 0 < r) {t : ℕ} (ht : (t^2)^(2*r) ≤ L) :
    0 < steps r L ∧ t * steps r L ≤ L ∧ ((t * steps r L)^2)^r ≤ L := by
  have hp : 1 ≤ L := Nat.one_le_iff_ne_zero.mpr (NeZero.ne L)
  have hs : 1 ≤ steps r L := by
    unfold steps
    exact Nat.le_findGreatest hp (by simpa using hp)
  have hc : (steps r L)^(4*r) ≤ L := Nat.findGreatest_spec (P := fun d => d^(4*r) ≤ L)
    hp (by simpa using hp)
  have h : ((t * steps r L)^2)^r ≤ L := by
    apply (Nat.pow_le_pow_iff_left (by decide : (2:ℕ) ≠ 0)).mp
    rw [← pow_mul, mul_comm r 2, mul_pow, mul_pow, ← pow_mul (steps r L),
      show 2*(2*r) = 4*r by ring, pow_two L]
    exact Nat.mul_le_mul ht hc
  exact ⟨hs,(Nat.le_self_pow (by decide : (2:ℕ) ≠ 0) _).trans
    ((Nat.le_self_pow hr.ne' _).trans h),h⟩

def progression (L t d : ℕ) := (range t).image (fun i => ((i*d : ℕ) : ZMod L))

def patterns (L t S : ℕ) :=
  (Icc 1 S).biUnion (fun d => (progression L t d).powerset)

theorem pattern_size {S j : ℕ} (hj : 0 < j) (hS : S ≤ 2^j) :
    2 * (Fintype.card (ZMod (2^j)) * (patterns (2^j) (2*j) S).card) ≤
      2^(3*(2*j)) := by
  have hc : (patterns (2^j) (2*j) S).card ≤ 2^j * 2^(2*j) := by
    refine card_biUnion_le.trans ?_
    have ht (d : ℕ) (_hd : d ∈ Icc 1 S) :
        (progression (2^j) (2*j) d).powerset.card ≤ 2^(2*j) := by
      rw [card_powerset]
      exact Nat.pow_le_pow_right (by decide) (card_image_le.trans_eq (card_range _))
    refine (sum_le_sum ht).trans ?_
    rw [sum_const, smul_eq_mul,Nat.card_Icc]
    simpa using Nat.mul_le_mul_right (2^(2*j)) hS
  rw [ZMod.card]
  refine (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left _ hc)).trans ?_
  rw [← pow_add, ← pow_add, ← pow_succ']
  exact Nat.pow_le_pow_right (by decide) (by omega)

omit [NeZero L] in
theorem pattern_subset {S t : ℕ} (E : Finset (ZMod L)) (he : E ∈ patterns L t S) :
    E ⊆ window L (t*S) := by
  obtain ⟨d,hd,hd'⟩ := mem_biUnion.mp he
  refine (mem_powerset.mp hd').trans ?_
  intro x hx
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  have h := mem_Icc.mp hd
  refine mem_image_of_mem _ (mem_range.mpr ?_)
  exact (Nat.mul_lt_mul_of_pos_right (mem_range.mp hi) h.1).trans_le (Nat.mul_le_mul_left t h.2)

def alongGaps (A : Set ℕ) (r n d t : ℕ) :=
  (range t).filter (fun i => Erdos1192.f_r A r (n+i*d) = 0)

/-- Every progression in the family inherits the loss bound, including those
crossing a multiple of L. -/
theorem local_stage {N t S K : ℕ} (F : Fin M → ZMod L) (H : Fin N → ZMod L)
    (ht : t*S ≤ L) (hits : TwoTableHit r K t (patterns L t S) F H)
    {n : ℕ} (hlo : 2*(r+1)*L ≤ n) (hhi : n+t*S ≤ Q * L) {d : ℕ} (hd : 0 < d) (hdS : d ≤ S) :
    K * (alongGaps (↑(stage F Q ∪ stage H Q)) (r+1) n d t).card < t := by
  let D := alongGaps (↑(stage F Q ∪ stage H Q)) (r+1) n d t
  let E := D.image (fun i => ((i*d : ℕ) : ZMod L))
  have hD : D ⊆ range t := filter_subset _ _
  have hb (i : ℕ) (hi : i ∈ D) : i*d < t*S :=
    (Nat.mul_lt_mul_of_pos_right (mem_range.mp (hD hi)) hd).trans_le (Nat.mul_le_mul_left _ hdS)
  have hs : E ∈ patterns L t S :=
    mem_biUnion.mpr ⟨d,mem_Icc.mpr ⟨hd,hdS⟩,mem_powerset.mpr (image_mono _ hD)⟩
  have hc : E.card = D.card := by
    apply card_image_of_injOn
    intro i hi j hj hij
    exact Nat.eq_of_mul_eq_mul_right hd (cast_inj ht (mem_range.mpr (hb _ hi))
      (mem_range.mpr (hb _ hj)) hij)
  by_contra! h
  have hbig : t ≤ K * E.card := by rwa [hc]
  obtain ⟨x,hx,v,i,hvi⟩ := hits n E hs hbig
  obtain ⟨m,hm,rfl⟩ := mem_image.mp hx
  have hm' := hb m hm
  have he : H i + labelSum r F v = ((n+m*d : ℕ) : ZMod L) := by rwa [Nat.cast_add]
  have hp := mixed_hit (Q := Q) F H (by omega : 2*(r+1)*L ≤ n+m*d) (by omega) he
  exact (Nat.ne_of_gt hp) (mem_filter.mp hm).2

theorem window_stages (r : ℕ) {K : ℕ} (hK : 0 < K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ j : ℕ in atTop, ∃ B : Finset ℕ,
      energy (r+1) B ≤ C * 2^j ∧ (∀ b ∈ B, 2^j ≤ b) ∧
      ∀ n : ℕ, 2*(r+1)*2^j ≤ n → n < 4*(r+1)*2^j →
        ∀ d : ℕ, 0 < d → d ≤ steps (r+1) (2^j) →
        K * (alongGaps (↑B) (r+1) n d (2*j)).card < 2*j := by
  let R := r+1
  let Q := 4*R+1
  let U := massCost R * 2^R
  let V := 2 * (secondCost r K + R^(2*R)) * secondCost r K
  obtain ⟨P,hP,htr⟩ := translates (r := R) (by unfold R; omega) Q
  obtain ⟨T,hT,hu⟩ := energy_union R
  refine ⟨3/2 * (P*U) + T * (P*V),by positivity,?_⟩
  filter_upwards [eventual_size (2*r+1),eventually_ge_atTop 1] with j hj hj'
  rw [show 2*r+1+1 = 2*(r+1) by omega] at hj
  let S := steps (r+1) (2^j)
  have hS : S ≤ 2^j := Nat.findGreatest_le _
  obtain ⟨hp,ht,hm⟩ := step_room (by omega : 0 < r+1) hj
  have hc := window_card ht
  obtain ⟨M,N,F,H,hF,hH,hhit⟩ := local_tables r hK (window (2^j) (2*j*S))
    (by omega : 0 < 2*j) (by rw [hc]; exact Nat.le_mul_of_pos_right _ hp)
    (patterns (2^j) (2*j) S) (pattern_subset) (pattern_size hj' hS)
    (by rw [hc,ZMod.card]; exact hm)
  rw [ZMod.card] at hF hH
  have est {m A : ℕ} (D : Fin m → ZMod (2^j)) (h : countWords R D ≤ A * 2^j) :
      energy R (stage D Q) ≤ P * A * 2^j := by
    refine (htr (baseSet D) (fun i => 2^j + i.val*2^j)).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left ((base_energy R D).trans (by exact_mod_cast h)) hP
  refine ⟨stage F Q ∪ stage H Q,?_,?_,?_⟩
  · have h1 := est (A := U) F hF
    have h2 := est (A := V) H hH
    refine (hu _ _).trans ?_
    rw [add_mul, mul_assoc (3/2:ℝ), mul_assoc T]
    gcongr
  · intro b hb
    rcases mem_union.mp hb with hh|hh
    · exact stage_lower F b hh
    · exact stage_lower H b hh
  · intro n hnlo hnhi d hd hdS
    refine local_stage F H ht hhit hnlo ?_ hd hdS
    unfold Q R
    rw [add_mul,one_mul]
    omega

theorem gaps_mono {A D : Set ℕ} (ha : A ⊆ D) (r n d : ℕ) {t u : ℕ} (ht : t ≤ u) :
    alongGaps D r n d t ⊆ alongGaps A r n d u := by
  intro i hi
  obtain ⟨h1,h2⟩ := mem_filter.mp hi
  exact mem_filter.mpr ⟨range_mono ht h1,Nat.eq_zero_of_le_zero ((f_r_mono ha r (n+i*d)).trans_eq h2)⟩

/-- For every fixed reciprocal accuracy K, at every sufficiently large starting
point n, simultaneously for every step with d^(8r) ≤ n, fewer than one in K
numbers in the first floor(log₂ n) terms of that arithmetic progression are
unrepresented. The same infinite set has the required linear square moment. -/
theorem logarithmic_progressions (hr : 0 < r) {K : ℕ} (hK : 0 < K) :
    ∃ A : Set ℕ,
      (∀ᶠ n : ℕ in atTop, ∀ d : ℕ, 0 < d → d^(8*r) ≤ n →
        K * (alongGaps A r n d (Nat.log 2 n)).card < Nat.log 2 n) ∧
      (fun x : ℕ => ∑ n ∈ range (x+1), (Erdos1192.f_r A r n : ℝ)^2) =O[atTop]
        (fun x : ℕ => (x : ℝ)) := by
  classical
  obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
  obtain ⟨C,hC,h⟩ := window_stages r (show 0 < 2*K by positivity)
  obtain ⟨J,hJ⟩ := eventually_atTop.mp h
  have blocks (j : ℕ) : ∃ B : Finset ℕ,
      energy (r+1) B ≤ C * 2^j ∧ (∀ b ∈ B, 2^j ≤ b) ∧
      (J ≤ j → ∀ n : ℕ, 2*(r+1)*2^j ≤ n → n < 4*(r+1)*2^j →
        ∀ d : ℕ, 0 < d → d ≤ steps (r+1) (2^j) →
        2*K * (alongGaps (↑B) (r+1) n d (2*j)).card < 2*j) := by
    by_cases hj : J ≤ j
    · obtain ⟨B,h1,h2,h3⟩ := hJ j hj
      exact ⟨B,h1,h2,fun _ => h3⟩
    · refine ⟨∅,?_,by simp,fun hh => (hj hh).elim⟩
      rw [energy_empty hr]
      positivity
  choose B hE hs hc using blocks
  obtain ⟨D,hD,hbound⟩ := across_scales hr hC B hE
  let A : Set ℕ := {a | ∃ j, a ∈ B j}
  refine ⟨A,?_,Asymptotics.IsBigO.of_bound D ?_⟩
  · let J' := max J (4*(r+1))
    let Z := 2*(r+1)
    have hZ : 0 < Z := by unfold Z; positivity
    filter_upwards [eventually_ge_atTop (2^J'*Z)] with n hn
    intro d hd hdn
    let j := Nat.log 2 (n / Z)
    have hj : 2^J' ≤ n / Z := (Nat.le_div_iff_mul_le hZ).mpr hn
    have hpos : 0 < n / Z := lt_of_lt_of_le (by positivity) hj
    have hj' : J' ≤ j := Nat.le_log_of_pow_le (by decide) hj
    have hlo : Z*2^j ≤ n := by
      rw [mul_comm]
      exact (Nat.le_div_iff_mul_le hZ).mp (Nat.pow_log_le_self _ hpos.ne')
    have hhi : n < 4*(r+1)*2^j := by
      rw [show 4*(r+1)*2^j = 2^(j+1)*Z by unfold Z; ring]
      exact (Nat.div_lt_iff_lt_mul hZ).mp (Nat.lt_pow_succ_log_self (by decide) _)
    have hn0 : 0 < n := lt_of_lt_of_le (by positivity) hn
    have hj1 : j ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by decide)
      ((Nat.le_mul_of_pos_left _ hZ).trans hlo)
    have hn2 : n < 2^(2*j) := by
      have hh : 4*(r+1) ≤ 2^j :=
        ((le_max_right _ _).trans hj').trans (Nat.lt_two_pow_self.le)
      rw [two_mul, pow_add]
      exact hhi.trans_le (Nat.mul_le_mul_right _ hh)
    have hj2 : Nat.log 2 n ≤ 2*j := (Nat.log_lt_of_lt_pow hn0.ne' hn2).le
    have hds : d ≤ steps (r+1) (2^j) := by
      have hdd : d^(4*(r+1)) ≤ 2^j := by
        apply (Nat.pow_le_pow_iff_left (by decide : (2:ℕ) ≠ 0)).mp
        rw [← pow_mul, ← pow_mul, mul_comm j, show 4*(r+1)*2 = 8*(r+1) by ring]
        exact hdn.trans hn2.le
      exact Nat.le_findGreatest ((Nat.le_self_pow (by omega : 4*(r+1) ≠ 0) d).trans hdd) hdd
    have hsub : (↑(B j) : Set ℕ) ⊆ A := fun _ hmem => ⟨j,hmem⟩
    have hmiss := hc j ((le_max_left _ _).trans hj') n hlo hhi d hd hds
    refine (Nat.mul_le_mul_left K (card_le_card (gaps_mono hsub _ _ d hj2))).trans_lt ?_
    rw [mul_assoc] at hmiss
    exact (Nat.lt_of_mul_lt_mul_left hmiss).trans_le hj1
  · filter_upwards [eventually_ge_atTop 1] with x hx
    have hx' : 0 < x := hx
    have hsum : 0 ≤ ∑ n ∈ range (x+1), (Erdos1192.f_r A (r+1) n : ℝ)^2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    simp only [Real.norm_eq_abs,abs_of_nonneg hsum,Nat.abs_cast]
    calc
      _ = ∑ n ∈ range (x+1),
          (Erdos1192.f_r (↑(through B (Nat.log 2 x))) (r+1) n : ℝ)^2 := by
        apply Finset.sum_congr rfl
        intro n hn
        rw [show Erdos1192.f_r A (r+1) n = _ from
          prefix_local B hs (r+1) x hx' n (Nat.le_of_lt_succ (mem_range.mp hn))]
      _ ≤ energy (r+1) (through B (Nat.log 2 x)) := prefix_le_energy hr _ _
      _ ≤ D * (2:ℝ)^(Nat.log 2 x) := hbound _
      _ ≤ D * x := mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.pow_log_le_self 2 hx'.ne') hD

/-- The outstanding improvement is a constant bound on the number of misses.
For this direction a single spacing, equal to the order, already suffices. -/
def BoundedWindowLoss (r : ℕ) : Prop :=
  ∃ (A : Set ℕ) (D : ℕ),
    (∀ᶠ n : ℕ in atTop, (alongGaps A r n r (Nat.log 2 n)).card ≤ D) ∧
    (fun x : ℕ => ∑ n ∈ range (x+1), (Erdos1192.f_r A r n : ℝ)^2) =O[atTop]
      (fun x : ℕ => (x : ℝ))

theorem bounded_window_iff (hr : 0 < r) : Endpoint r ↔ BoundedWindowLoss r := by
  classical
  constructor
  · rintro ⟨A,hc,he⟩
    obtain ⟨N,hN⟩ := eventually_atTop.mp hc
    refine ⟨A,0,?_,he⟩
    filter_upwards [eventually_ge_atTop N] with n hn
    have hz : alongGaps A r n r (Nat.log 2 n) = ∅ := by
      apply eq_empty_of_forall_notMem
      intro i hi
      exact (hN (n+i*r) (by omega)).ne' (mem_filter.mp hi).2
    simp [hz]
  rintro ⟨A,D,hc,he⟩
  have look : ∀ᶠ n : ℕ in atTop, ∃ i : Fin (D+1), 0 < Erdos1192.f_r A r (n+i.val*r) := by
    filter_upwards [hc,eventually_ge_atTop (2^(D+1))] with n hn hn'
    have hlog := Nat.le_log_of_pow_le (by decide : 1 < 2) hn'
    by_contra! h
    have hs : range (D+1) ⊆ alongGaps A r n r (Nat.log 2 n) := by
      intro i hi
      exact mem_filter.mpr ⟨range_mono hlog hi,Nat.eq_zero_of_le_zero (h ⟨i,mem_range.mp hi⟩)⟩
    have := (card_le_card hs).trans hn
    rw [card_range] at this
    omega
  apply glue hr
  obtain ⟨C,hC,hO⟩ := he.exists_pos
  obtain ⟨N,hN⟩ := eventually_atTop.mp (look.and hO.bound)
  obtain ⟨K,hK,hu⟩ := translates hr (D+1)
  refine ⟨K*(C*r*(4*r)),by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (N+D)] with j hj
  let L := 2^j
  let X := 4*r*L
  let B := (range (X+1)).filter (· ∈ A)
  let u (i : Fin (D+1)) := L + (D-i.val)
  have hL : N+D ≤ L := hj.trans Nat.lt_two_pow_self.le
  have hB : (↑B : Set ℕ) = A ∩ Set.Iic X := by
    ext x
    simp [B,and_comm]
  have hB' : ∀ b ∈ B, b ≤ X := by
    intro b hb
    exact (hB ▸ (show b ∈ (↑B : Set ℕ) from hb) : b ∈ A ∩ Set.Iic X).2
  refine ⟨_,(hu B u).trans ?_,?_,?_⟩
  · rw [mul_assoc K]
    apply mul_le_mul_of_nonneg_left _ hK
    have hNX : N ≤ X :=
      (show N ≤ L by omega).trans (Nat.le_mul_of_pos_left _ (by positivity))
    have htop : N ≤ r * X := hNX.trans (Nat.le_mul_of_pos_left _ hr)
    have hnonneg : 0 ≤ ∑ n ∈ range (r*X+1), (Erdos1192.f_r A r n : ℝ)^2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    rw [energy_eq_square_sum r X hB']
    calc
      _ ≤ ∑ n ∈ range (r*X+1), (Erdos1192.f_r A r n : ℝ)^2 := by
        apply Finset.sum_le_sum
        intro n _
        have hsub : (↑B : Set ℕ) ⊆ A := hB ▸ Set.inter_subset_left
        exact pow_le_pow_left₀ (by positivity) (Nat.cast_le.mpr (f_r_mono hsub r n)) 2
      _ ≤ C * (↑(r * X) : ℝ) := by
        simpa [Real.norm_eq_abs, abs_of_nonneg hnonneg] using (hN _ htop).2
      _ = C * r * (4*r) * 2^j := by unfold X L; push_cast; ring
  · intro b hb
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hb
    obtain ⟨a,_,rfl⟩ := mem_image.mp hi
    change L ≤ a + (L + (D-i.val))
    omega
  · intro n hnlo hnhi
    let x := n-r*(L+D)
    have hbase : N + r*(L+D) ≤ n := by
      have hN' := Nat.le_mul_of_pos_left N hr
      have he' := Nat.mul_le_mul_left r hL
      change 2*r*L ≤ n at hnlo
      nlinarith
    have hx : N ≤ x := by unfold x; omega
    obtain ⟨i,hi⟩ := (hN x hx).1
    have heq : x + i.val*r + r*u i = n := by
      have hi' := Nat.le_of_lt_succ i.isLt
      have hu' : i.val*r + r*u i = r*(L+D) := by
        unfold u
        rw [mul_comm i.val, ← mul_add, show i.val + (L + (D-i.val)) = L+D by omega]
      rw [add_assoc,hu']
      unfold x
      omega
    have hlt : n < X := hnhi
    have hsub : (↑(shift B (u i)) : Set ℕ) ⊆
        (↑(univ.biUnion (fun a => shift B (u a))) : Set ℕ) :=
      fun b hb => mem_biUnion.mpr ⟨i,mem_univ _,hb⟩
    refine (move_sum B (by omega : r*u i ≤ n) ?_).trans_le (f_r_mono hsub r n)
    rw [show n-r*u i = x+i.val*r by omega,hB, f_r_inter_Iic (by omega : x+i.val*r ≤ X)]
    exact hi

end
end Contribution.Erdos1192Blocks

/-
# Robust projection bounds for order-three cyclic lifts
-/
namespace Contribution.Erdos1192Lifts
open Finset
open scoped ComplexConjugate
noncomputable section

/- The following finite Fourier identities are adapted from the previous
contribution da0f753c24cd, PR #183. All projections below are cyclic. -/
variable {G : Type*} [AddCommGroup G] [Fintype G]
variable {I : Type*} [Fintype I]

/-- Unnormalized finite Fourier sum, with the positive sign convention. -/
def fourier (f : G → ℂ) (χ : AddChar G ℂ) : ℂ := ∑ x, f x * χ x

/-- Two characters evaluated on a difference give the diagonal kernel. -/
theorem dual_orthogonality [DecidableEq G] (a b : G) :
    ∑ χ : AddChar G ℂ, χ a * conj (χ b) = if a = b then (Fintype.card G : ℂ) else 0 := by
  simp_rw [← AddChar.inv_apply_eq_conj, ← div_eq_mul_inv, ← AddChar.map_sub_eq_div]
  simpa only [sub_eq_zero] using AddChar.sum_apply_eq_ite (a-b)

/-- Parseval for unnormalized sums on a finite abelian group. -/
theorem fourier_parseval (f : G → ℂ) :
    ∑ χ : AddChar G ℂ, Complex.normSq (fourier f χ) =
      Fintype.card G * ∑ x, Complex.normSq (f x) := by
  classical
  apply Complex.ofReal_injective
  push_cast
  simp only [← Complex.mul_conj, fourier, map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]
  calc
    _ = ∑ a : G, ∑ b : G, ∑ χ : AddChar G ℂ, f b * conj (f a) * (χ b * conj (χ a)) := by
      conv_lhs => rw [Finset.sum_comm]; arg 2; ext a; rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro b _
      apply Finset.sum_congr rfl
      intro χ _
      ring
    _ = _ := by
      simp_rw [← Finset.mul_sum, dual_orthogonality]
      simp [mul_comm, Finset.mul_sum]

private theorem character_sum {D J : Type*} [AddCommGroup D] (χ : AddChar D ℂ)
    (s : Finset J) (z : J → D) : χ (∑ j ∈ s, z j) = ∏ j ∈ s, χ (z j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih => simp [hj, χ.map_add_eq_mul, ih]


section
variable [DecidableEq G]
/-- Ordered r-sum representation count for a finite collection of base points. -/
def baseCount (x : I → G) (r : ℕ) (g : G) : ℕ :=
  ∑ u : Fin r → I, if ∑ i, x (u i) = g then 1 else 0

/-- The same Fourier-energy identity on the base group alone. -/
theorem fourier_base_energy (x : I → G) (r : ℕ) :
    (∑ ξ : AddChar G ℂ, Complex.normSq (∑ i, ξ (x i))^r) =
    Fintype.card G * ∑ g, ((baseCount x r g : ℕ) : ℝ)^2 := by
  classical
  let f (g : G) : ℂ := baseCount x r g
  have he (ξ : AddChar G ℂ) : fourier f ξ = (∑ i, ξ (x i))^r := by
    unfold fourier f baseCount
    push_cast
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    simp [ite_mul]
    simp_rw [character_sum]
    rw [← Fintype.prod_sum (fun (_ : Fin r) (i : I) => ξ (x i))]
    simp
  have hn (g : G) : Complex.normSq (f g) = ((baseCount x r g : ℕ) : ℝ)^2 := by
    simp [f, Complex.normSq_apply, pow_two]
  simpa only [he, map_pow, hn] using fourier_parseval f

end

abbrev Level (j : ℕ) := ZMod (8^j)
abbrev Freq (j : ℕ) := AddChar (Level j) ℂ

/-- Count triples from the list x whose sum projects to the prescribed residue. -/
def energy (x : I → ℕ) (j : ℕ) : ℝ :=
  ∑ g : Level j, (baseCount (fun i => (x i : Level j)) 3 g : ℝ)^2

private def power (x : I → ℕ) (j : ℕ) (χ : Freq j) : ℝ :=
  Complex.normSq (∑ i, χ (x i : Level j))

private def mass (x : I → ℕ) (j : ℕ) : ℝ := ∑ χ : Freq j, power x j χ

private def sixth (x : I → ℕ) (j : ℕ) : ℝ := ∑ χ : Freq j, power x j χ ^ 3

private def load (x : I → ℕ) (j : ℕ) : ℝ := mass x j / (4:ℝ)^j

private theorem sixth_eq (x : I → ℕ) (j : ℕ) :
    sixth x j = (8:ℝ)^j * energy x j := by
  simpa only [sixth, power, energy, Level, ZMod.card, Nat.cast_pow, Nat.cast_ofNat] using
    fourier_base_energy (fun i => (x i : Level j)) 3

private theorem power_nonneg (x : I → ℕ) (j : ℕ) (χ : Freq j) : 0 ≤ power x j χ :=
  Complex.normSq_nonneg _

private theorem load_nonneg (x : I → ℕ) (j : ℕ) : 0 ≤ load x j :=
  div_nonneg (sum_nonneg (fun _ _ => power_nonneg x j _)) (by positivity)

private def down (j : ℕ) : Level (j+1) →+* Level j :=
  ZMod.castHom (pow_dvd_pow 8 (Nat.le_succ j)) (Level j)

private def pull (j : ℕ) (χ : Freq j) : Freq (j+1) :=
  χ.compAddMonoidHom (down j).toAddMonoidHom

private theorem pull_inj (j : ℕ) : Function.Injective (pull j) := by
  intro χ ξ h
  apply AddChar.ext
  intro v
  obtain ⟨w,rfl⟩ := ZMod.ringHom_surjective (down j) v
  exact congrArg (fun ψ : Freq (j+1) => ψ w) h

private theorem pull_power (x : I → ℕ) (j : ℕ) (χ : Freq j) :
    power x (j+1) (pull j χ) = power x j χ := by
  change Complex.normSq (∑ i, χ (down j (x i : Level (j+1)))) = _
  simp only [map_natCast, power]

private theorem shell_bound (x : I → ℕ) (j : ℕ) (s : Finset (Freq j)) :
    ((∑ χ ∈ s, power x j χ) / (4:ℝ)^j)^3 ≤ ∑ χ ∈ s, power x j χ ^ 3 := by
  have hc : (s.card : ℝ) ≤ (8:ℝ)^j := by
    have hh := Finset.card_le_univ s
    rw [AddChar.card_eq, ZMod.card] at hh
    exact_mod_cast hh
  have hn : 0 ≤ ∑ χ ∈ s, power x j χ ^ 3 :=
    sum_nonneg (fun χ _ => pow_nonneg (power_nonneg x j χ) _)
  rw [div_pow, div_le_iff₀ (by positivity), mul_comm]
  have he : ((4:ℝ)^j)^3 = ((8:ℝ)^j)^2 := by
    rw [← pow_mul, mul_comm, pow_mul, ← pow_mul 8, mul_comm j, pow_mul]
    norm_num
  rw [he]
  refine (pow_sum_le_card_mul_sum_pow (s := s) (f := power x j)
    (fun χ _ => power_nonneg x j χ) 2).trans ?_
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hc _) hn

private theorem step (x : I → ℕ) (j : ℕ) :
    (load x (j+1))^3 ≤ (load x j)^3 / 4 + (16/9:ℝ)*(sixth x (j+1)-sixth x j) := by
  classical
  let S := univ.image (pull j)
  let T := univ \ S
  have h1 : (∑ χ ∈ S, power x (j+1) χ) = mass x j := by
    unfold S
    rw [sum_image (pull_inj j).injOn]
    simp only [pull_power, mass]
  have h3 : (∑ χ ∈ S, power x (j+1) χ ^ 3) = sixth x j := by
    unfold S
    rw [sum_image (pull_inj j).injOn]
    simp only [pull_power, sixth]
  let b := (∑ χ ∈ T, power x (j+1) χ) / (4:ℝ)^(j+1)
  have he : load x (j+1) = load x j / 4 + b := by
    unfold b T load
    rw [sum_sdiff_eq_sub (subset_univ _), h1]
    unfold mass
    rw [pow_succ (4:ℝ) j]
    field_simp
    ring
  have hb : 0 ≤ b :=
    div_nonneg (sum_nonneg (fun _ _ => power_nonneg x (j+1) _)) (by positivity)
  have hh : b^3 ≤ sixth x (j+1) - sixth x j := by
    have h := shell_bound x (j+1) T
    rw [show (∑ χ ∈ T, power x (j+1) χ ^ 3) = sixth x (j+1) - sixth x j by
      unfold T; rw [sum_sdiff_eq_sub (subset_univ _), h3]; rfl] at h
    exact h
  rw [he]
  have ha := load_nonneg x j
  have hsq := mul_nonneg (sq_nonneg (3*(load x j/4)-b))
    (show 0 ≤ 5*(load x j/4)/3+7*b/9 by positivity)
  linarith


/-- The factor 4 in load normalizes the shell size to its natural two-thirds
power. The coefficient 1/4 of the old cubic load makes the sum convergent. -/
private theorem total_load (x : I → ℕ) (m : ℕ) :
    (∑ j ∈ range (m+1), (load x j)^3) ≤ (64/27:ℝ) * sixth x m := by
  have inv (n : ℕ) :
      3 * (∑ j ∈ range n, (load x j)^3) / 4 + (load x n)^3 ≤ (16/9:ℝ) * sixth x n := by
    induction n with
    | zero =>
      have h : (load x 0)^3 ≤ sixth x 0 := shell_bound x 0 univ
      rw [sum_range_zero]
      linarith [pow_nonneg (load_nonneg x 0) 3]
    | succ n ih =>
      rw [sum_range_succ]
      linarith [step x n]
  rw [sum_range_succ]
  linarith [inv m, pow_nonneg (load_nonneg x m) 3]

/-- Number of labels whose residues at a given scale fall in a given set. -/
def captured (x : I → ℕ) (j : ℕ) (H : Finset (Level j)) : ℝ :=
  (univ.filter (fun i => (x i : Level j) ∈ H)).card

private def counts (x : I → ℕ) (j : ℕ) (g : Level j) : ℝ :=
  (univ.filter (fun i => (x i : Level j) = g)).card

private theorem captured_eq (x : I → ℕ) (j : ℕ) (H : Finset (Level j)) :
    captured x j H = ∑ g ∈ H, counts x j g := by
  unfold captured counts
  rw [← Nat.cast_sum, sum_card_fiberwise_eq_card_filter]

private theorem load_eq (x : I → ℕ) (j : ℕ) :
    load x j = (2:ℝ)^j * ∑ g : Level j, (counts x j g)^2 := by
  let f (g : Level j) : ℂ := counts x j g
  have he (ξ : Freq j) : fourier f ξ = ∑ i, ξ (x i : Level j) := by
    unfold fourier f counts
    simp only [card_filter]
    push_cast
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    simp [ite_mul, apply_ite Complex.ofReal]
  have hn (g : Level j) : Complex.normSq (f g) = (counts x j g)^2 := by
    simp [f, Complex.normSq_apply, pow_two]
  have h := fourier_parseval f
  simp only [he, hn] at h
  change mass x j = _ at h
  unfold load
  rw [h, ZMod.card]
  push_cast
  rw [div_eq_iff (by positivity)]
  have he' : (8:ℝ)^j = 2^j * 4^j := by rw [← mul_pow]; norm_num
  rw [he']
  ring

private theorem capture_load (x : I → ℕ) (j : ℕ) (H : Finset (Level j))
    {C : ℝ} (h : H.card ≤ C * 2^j) :
    captured x j H ^ 6 ≤ C^3 * load x j ^ 3 := by
  have h2 : captured x j H ^ 2 ≤ C * load x j := by
    rw [captured_eq, load_eq, ← mul_assoc]
    refine sq_sum_le_card_mul_sum_sq.trans ?_
    exact mul_le_mul h
      (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _))
      (sum_nonneg fun _ _ => sq_nonneg _) ((by positivity : 0 ≤ (H.card : ℝ)).trans h)
  rw [show 6=2*3 by decide, pow_mul, ← mul_pow]
  exact pow_le_pow_left₀ (sq_nonneg _) h2 _

/-- A sixth-power bound for the mass captured by arbitrary sparse sets of
residues at many resolutions of one terminal list. No nesting is assumed. -/
theorem retention_budget (x : I → ℕ) (m : ℕ) (H : ∀ j, Finset (Level j))
    {C : ℝ} (hC : 0 ≤ C) (S : Finset ℕ) (hS : S ⊆ range (m+1))
    (hH : ∀ j ∈ S, (H j).card ≤ C * 2^j) :
    (∑ j ∈ S, captured x j (H j) ^ 6) ≤ (64/27:ℝ) * C^3 * 8^m * energy x m := by
  calc
    _ ≤ ∑ j ∈ S, C^3 * load x j ^ 3 :=
      sum_le_sum fun j hj => capture_load x j (H j) (hH j hj)
    _ ≤ C^3 * ((64/27:ℝ) * sixth x m) := by
      rw [← mul_sum]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact (sum_le_sum_of_subset_of_nonneg hS
        (fun j _ _ => pow_nonneg (load_nonneg x j) _)).trans (total_load x m)
    _ = _ := by rw [sixth_eq]; ring

/-- The extra residues that a lift uses outside the preceding base set. -/
def fresh (H : ∀ j, Finset (Level j)) : ∀ j, Finset (Level j)
  | 0 => ∅
  | j+1 => (H (j+1)).filter (fun a => down j a ∉ H j)

private theorem capture_nonneg (x : I → ℕ) (j : ℕ) (H : Finset (Level j)) :
    0 ≤ captured x j H := by unfold captured; positivity

private theorem lost_one (x : I → ℕ) (H : ∀ j, Finset (Level j)) (j : ℕ) :
    captured x (j+1) (H (j+1)) ≤ captured x j (H j) + captured x (j+1) (fresh H (j+1)) := by
  classical
  let Hl := univ.filter (fun i => (x i : Level j) ∈ H j)
  let Hr := univ.filter (fun i => (x i : Level (j+1)) ∈ fresh H (j+1))
  have hs : univ.filter (fun i => (x i : Level (j+1)) ∈ H (j+1)) ⊆ Hl ∪ Hr := by
    intro i hi
    by_cases hm : (x i : Level j) ∈ H j
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, hm⟩)
    · apply mem_union_right
      exact mem_filter.mpr ⟨mem_univ _, mem_filter.mpr ⟨(mem_filter.mp hi).2,
        by rw [map_natCast]; exact hm⟩⟩
  unfold captured
  exact_mod_cast (card_le_card hs).trans (card_union_le Hl Hr)

private theorem lost_window (x : I → ℕ) (H : ∀ j, Finset (Level j)) {a m : ℕ}
    (ham : a ≤ m) : captured x m (H m) ≤ captured x a (H a) +
      ∑ j ∈ Ico (a+1) (m+1), captured x j (fresh H j) := by
  induction m, ham using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    rw [sum_Ico_succ_top (Nat.succ_le_succ hm), ← add_assoc]
    exact (lost_one x H m).trans (add_le_add ih le_rfl)


/-- Joint control of all exceptional fibers. D counts how many terminal
labels pass through a fresh residue, with each fresh level counted once. -/
theorem defects_budget (x : I → ℕ) (H : ∀ j, Finset (Level j)) (a m : ℕ)
    {δ : ℝ} (hδ : 0 ≤ δ)
    (hd : ∀ j ∈ Ico (a+1) (m+1), (fresh H j).card ≤ δ * 2^j) :
    (∑ j ∈ Ico (a+1) (m+1), captured x j (fresh H j))^6 ≤
      ((m-a : ℕ) : ℝ)^5 * ((64/27:ℝ) * δ^3 * 8^m * energy x m) := by
  let T := Ico (a+1) (m+1)
  have ht : T ⊆ range (m+1) := fun j hj => mem_range.mpr (mem_Ico.mp hj).2
  have hc : T.card = m-a := by rw [show T = _ from rfl, Nat.card_Ico]; omega
  have hh := pow_sum_le_card_mul_sum_pow (s := T)
    (f := fun j => captured x j (fresh H j)) (fun j _ => capture_nonneg _ _ _) 5
  rw [hc] at hh
  exact hh.trans (mul_le_mul_of_nonneg_left (retention_budget x m (fresh H) hδ T ht hd)
    (by positivity))

/-- A terminal block cannot spend a long window on critical-size supports
unless the sequence introduces enough fresh residues in that window. -/
theorem window_bound (x : I → ℕ) (H : ∀ j, Finset (Level j)) {a m : ℕ}
    (_ham : a ≤ m) {C δ : ℝ} (hC : 0 ≤ C) (hδ : 0 ≤ δ)
    (hs : ∀ j ∈ Ico a m, (H j).card ≤ C * 2^j)
    (hd : ∀ j ∈ Ico (a+1) (m+1), (fresh H j).card ≤ δ * 2^j) :
    ((m-a : ℕ) : ℝ) * captured x m (H m)^6 ≤
      (2048/27:ℝ) * (C^3 + ((m-a : ℕ) : ℝ)^6 * δ^3) * 8^m * energy x m := by
  let D := ∑ j ∈ Ico (a+1) (m+1), captured x j (fresh H j)
  have hD : 0 ≤ D := sum_nonneg fun _ _ => capture_nonneg _ _ _
  have aux (j : ℕ) (hj : j ∈ Ico a m) :
      captured x m (H m)^6 ≤ 32 * (captured x j (H j)^6 + D^6) := by
    obtain ⟨hl,hu⟩ := mem_Ico.mp hj
    have h1 : captured x m (H m) ≤ captured x j (H j)+D := by
      refine (lost_window x H hu.le).trans (add_le_add le_rfl ?_)
      exact sum_le_sum_of_subset_of_nonneg (Ico_subset_Ico_left (Nat.succ_le_succ hl))
        (fun _ _ _ => capture_nonneg _ _ _)
    refine (pow_le_pow_left₀ (capture_nonneg _ _ _) h1 _).trans ?_
    simpa only [show (2:ℝ)^(6-1:ℕ) = 32 by norm_num] using add_pow_le (capture_nonneg x j (H j)) hD 6
  have hsum := sum_le_sum aux
  rw [← mul_sum, sum_add_distrib, sum_const, sum_const, Nat.card_Ico,
    nsmul_eq_mul, nsmul_eq_mul] at hsum
  have hsub : Ico a m ⊆ range (m+1) :=
    fun j hj => mem_range.mpr ((mem_Ico.mp hj).2.trans (Nat.lt_succ_self _))
  have hs' := retention_budget x m H hC (Ico a m) hsub hs
  have hd' := defects_budget x H a m hδ hd
  refine hsum.trans ?_
  refine (mul_le_mul_of_nonneg_left (add_le_add hs'
    (mul_le_mul_of_nonneg_left hd' (by positivity : 0 ≤ ((m-a : ℕ) : ℝ))))
    (by norm_num : (0 : ℝ) ≤ 32)).trans ?_
  ring_nf
  exact le_rfl


/-- The order-three cyclic energy of one finite set. -/
def cyclicEnergy (j : ℕ) (H : Finset (Level j)) : ℝ :=
  energy (fun x : H => x.val.val) j

private theorem captured_all (j : ℕ) (H : Finset (Level j)) :
    captured (fun x : H => x.val.val) j H = H.card := by
  unfold captured
  simp

/-- At a uniformly bounded terminal energy, every sufficiently long window
must contain a step introducing a positive proportion of fresh residues. -/
theorem forced_refresh (H : ∀ j, Finset (Level j)) {a m : ℕ} (ham : a ≤ m)
    {α C K δ : ℝ} (hα : 0 ≤ α) (hC : 0 ≤ C) (hδ : 0 ≤ δ)
    (hs : ∀ j ∈ Ico a m, (H j).card ≤ C * 2^j)
    (hm : α * 2^m ≤ (H m).card)
    (he : cyclicEnergy m (H m) ≤ K * 8^m)
    (hgap : (2048/27:ℝ) * (C^3 + ((m-a : ℕ) : ℝ)^6 * δ^3) * K <
      ((m-a : ℕ) : ℝ) * α^6) :
    ∃ j ∈ Ico (a+1) (m+1), δ * 2^j < (fresh H j).card := by
  by_contra! hbad
  have hh := window_bound (fun x : H m => x.val.val) H ham hC hδ hs hbad
  rw [captured_all] at hh
  let W : ℝ := ((m-a : ℕ) : ℝ)
  let A : ℝ := 2048/27 * (C^3 + W^6 * δ^3)
  have hA : 0 ≤ A := by unfold A W; positivity
  have hW : 0 ≤ W := by unfold W; positivity
  have hpow : ((2:ℝ)^m)^6 = 8^m * 8^m := by
    rw [← pow_mul, mul_comm, pow_mul, ← pow_two, ← pow_mul 8, mul_comm m, pow_mul]
    norm_num
  apply hgap.not_ge
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < 8^m * 8^m by positivity)
  calc
    W * α^6 * (8^m * 8^m) = W * (α * 2^m)^6 := by rw [← hpow, mul_pow, mul_assoc]
    _ ≤ W * ((H m).card : ℝ)^6 := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) hm _) hW
    _ ≤ A * 8^m * cyclicEnergy m (H m) := hh
    _ ≤ A * 8^m * (K * 8^m) := mul_le_mul_of_nonneg_left he (by positivity)
    _ = A * K * (8^m * 8^m) := by ring


/-- The window length and the positive proportion are independent of the
starting level and of the choice of finite sets. -/
theorem recurring_refresh {α C K : ℝ} (hα : 0 < α) (hC : 0 < C) (hK : 0 ≤ K) :
    ∃ W : ℕ, 0 < W ∧ ∃ δ : ℝ, 0 < δ ∧
      ∀ H : ∀ j, Finset (Level j),
      (∀ j, (H j).card ≤ C * 2^j) → (∀ j, α * 2^j ≤ (H j).card) →
      (∀ j, cyclicEnergy j (H j) ≤ K * 8^j) →
      ∀ a : ℕ, ∃ j ∈ Ico (a+1) (a+W+1), δ * 2^j < (fresh H j).card := by
  obtain ⟨W, hw⟩ := exists_nat_gt ((4096/27:ℝ) * C^3 * K / α^6)
  have hw' : 0 < (W:ℝ) := lt_of_le_of_lt (by positivity) hw
  let δ : ℝ := C / (W:ℝ)^2
  have hd : 0 < δ := by unfold δ; positivity
  refine ⟨W,by exact_mod_cast hw',δ,hd,?_⟩
  intro H hs hl he a
  apply forced_refresh H (Nat.le_add_right a W) hα.le hC.le hd.le
    (fun j _ => hs j) (hl _) (he _)
  rw [Nat.add_sub_cancel_left]
  have hid : (W:ℝ)^6 * δ^3 = C^3 := by unfold δ; field_simp
  rw [hid]
  have hh := (div_lt_iff₀ (show 0 < α^6 by positivity)).mp hw
  linarith


/-- The number of residues that can be represented as three terms in H. -/
def coverage (j : ℕ) (H : Finset (Level j)) : ℝ :=
  (univ.image (fun v : Fin 3 → H => ∑ i, (v i : Level j))).card

theorem size_of_coverage {j : ℕ} {H : Finset (Level j)}
    {α : ℝ} (h : α^3 * 8^j ≤ coverage j H) : α * 2^j ≤ (H.card : ℝ) := by
  apply le_of_pow_le_pow_left₀ (n := 3) (by decide) (by positivity)
  have he : ((2:ℝ)^j)^3 = 8^j := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  rw [mul_pow, he]
  refine h.trans ?_
  unfold coverage
  have hc := card_image_le (s := univ) (f := fun v : Fin 3 → H => ∑ i, (v i : Level j))
  simp only [card_univ, Fintype.card_fun, Fintype.card_coe, Fintype.card_fin] at hc
  exact_mod_cast hc

theorem size_of_energy {j : ℕ} {H : Finset (Level j)}
    {C : ℝ} (hC : 0 ≤ C) (h : cyclicEnergy j H ≤ C^6 * 8^j) :
    (H.card : ℝ) ≤ C * 2^j := by
  let x (i : H) := i.val.val
  have h0 : power x j 0 = (H.card : ℝ)^2 := by
    simp [power, Complex.normSq_apply, pow_two]
  have h1 : (power x j 0)^3 ≤ sixth x j :=
    single_le_sum (f := fun χ => (power x j χ)^3)
      (fun χ _ => pow_nonneg (power_nonneg x j χ) _) (mem_univ 0)
  rw [h0, ← pow_mul, sixth_eq] at h1
  apply le_of_pow_le_pow_left₀ (n := 6) (by decide) (by positivity)
  have he : ((2:ℝ)^j)^6 = 8^j * 8^j := by
    rw [← pow_mul, mul_comm, pow_mul, ← pow_two, ← pow_mul 8, mul_comm j, pow_mul]
    norm_num
  rw [mul_pow, he]
  refine h1.trans ((mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (8:ℝ)^j)).trans ?_)
  exact le_of_eq (by ring)

/-- Positive coverage density alone, together with a linear energy bound,
forces a uniform positive refresh rate. -/
theorem coverage_forces_refresh {α C : ℝ} (hα : 0 < α) (hC : 0 < C) :
    ∃ W : ℕ, 0 < W ∧ ∃ δ : ℝ, 0 < δ ∧
      ∀ H : ∀ j, Finset (Level j),
      (∀ j, α^3 * 8^j ≤ coverage j (H j)) →
      (∀ j, cyclicEnergy j (H j) ≤ C^6 * 8^j) →
      ∀ a : ℕ, ∃ j ∈ Ico (a+1) (a+W+1), δ * 2^j < (fresh H j).card := by
  obtain ⟨W,hw,δ,hd,h⟩ := recurring_refresh hα hC (pow_nonneg hC.le 6)
  exact ⟨W,hw,δ,hd,fun H hs he =>
    h H (fun j => size_of_energy hC.le (he j)) (fun j => size_of_coverage (hs j)) he⟩

end
end Contribution.Erdos1192Lifts
/-
# A single base triple in a two-point lift by eight
-/
namespace Contribution.Erdos1192Lifts

/-- After subtracting the first digit in each of the three two-point fibers,
the high digits form these eight subset sums. -/
def complete (a b c : Fin 8) : Prop :=
  ∀ x : Fin 8, x=0 ∨ x=a ∨ x=b ∨ x=c ∨ x=a+b ∨ x=a+c ∨ x=b+c ∨ x=a+b+c

/-- Three distinct binary valuations in the range from zero to two. -/
def rainbow (a b c : Fin 8) : Prop :=
  (a.val%2=1 ∨ b.val%2=1 ∨ c.val%2=1) ∧
  (a.val%4=2 ∨ b.val%4=2 ∨ c.val%4=2) ∧ (a=4 ∨ b=4 ∨ c=4)

/-- Exact criterion including the cases of repeated labels and zero differences. -/
theorem complete_iff_rainbow (a b c : Fin 8) : complete a b c ↔ rainbow a b c := by
  revert a b c
  unfold complete rainbow
  decide +kernel

end Contribution.Erdos1192Lifts
