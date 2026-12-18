import Init

/-!
# Pair sums in a collision of two sums of fifth powers

Use the smaller entry x and the gap r, so both variables are natural
and there is no subtraction in the local forms.
-/
namespace Contribution.QuinticRatio

def S (x r : Nat) := 2*x+r
def V (x r : Nat) := x^5+(x+r)^5
def Q (x r : Nat) := x^4+2*x^3*r+4*x^2*r^2+3*x*r^3+r^4

theorem split_five (x r : Nat) : V x r = S x r * Q x r := by
  unfold S V Q
  grind

theorem centered (x r : Nat) :
    16*Q x r = (S x r)^4+10*(S x r)^2*r^2+5*r^4 := by
  unfold S Q
  grind

theorem scaleQ (p x r : Nat) : Q (p*x) (p*r) = p^4*Q x r := by
  unfold Q
  grind

theorem scaleS (p x r : Nat) : S (p*x) (p*r) = p*S x r := by
  unfold S
  grind

theorem scaleV (p x r : Nat) : V (p*x) (p*r) = p^5*V x r := by
  rw [split_five,scaleS,scaleQ,split_five]
  grind

structure Match (u v x r y t : Nat) : Prop where
  eq : V x r = V y t
  linear : v*S x r = u*S y t
  quartic : u*Q x r = v*Q y t

def Primitive (x r y t : Nat) := ∀ p, 1 < p → p ∣ x → p ∣ r → p ∣ y → p ∣ t → False

theorem descend {u v x r y t : Nat} (hr : 0 < r) (h : Match u v x r y t) :
    ∃ a b c d, Match u v a b c d ∧ Primitive a b c d := by
  induction r using Nat.strongRecOn generalizing x y t with
  | ind r ih =>
    by_cases hp : Primitive x r y t
    · exact ⟨x,r,y,t,h,hp⟩
    apply Classical.byContradiction
    intro hnone
    apply hp
    intro p hp' hx hr' hy ht
    have hpos : 0 < p := by omega
    obtain ⟨a,rfl⟩ := hx
    obtain ⟨b,rfl⟩ := hr'
    obtain ⟨c,rfl⟩ := hy
    obtain ⟨d,rfl⟩ := ht
    have hb : 0 < b := by
      cases b with
      | zero => simp at hr
      | succ => omega
    have hlt : b < p*b := by
      have := Nat.mul_lt_mul_of_pos_right hp' hb
      simpa using this
    apply hnone
    apply ih b hlt (x:=a) (y:=c) (t:=d) hb
    obtain ⟨he,hl,hq⟩ := h
    rw [scaleV,scaleV] at he
    rw [scaleS,scaleS,Nat.mul_left_comm v,Nat.mul_left_comm u] at hl
    rw [scaleQ,scaleQ,Nat.mul_left_comm u,Nat.mul_left_comm v] at hq
    exact ⟨Nat.eq_of_mul_eq_mul_left (Nat.pow_pos hpos) he,
      Nat.eq_of_mul_eq_mul_left hpos hl,Nat.eq_of_mul_eq_mul_left (Nat.pow_pos hpos) hq⟩

theorem modQ (p x r : Nat) : Q x r % p = Q (x%p) (r%p) % p := by
  unfold Q
  simp only [Nat.add_mod,Nat.mul_mod,Nat.pow_mod,Nat.mod_mod]

def Rigid (p : Nat) := ∀ x r : Nat, p ∣ Q x r → p ∣ x ∧ p ∣ r
theorem rigid_test {p : Nat} (hp : 0 < p)
    (ht : ∀ a b : Fin p, Q a.val b.val%p=0 → a.val=0 ∧ b.val=0) :
    Rigid p := by
  intro x r hd
  have h := Nat.mod_eq_zero_of_dvd hd
  rw [modQ] at h
  have he := ht ⟨x%p,Nat.mod_lt _ hp⟩ ⟨r%p,Nat.mod_lt _ hp⟩ h
  exact ⟨Nat.dvd_of_mod_eq_zero he.1,Nat.dvd_of_mod_eq_zero he.2⟩

def Prime (p : Nat) := 1 < p ∧ ∀ d : Nat, d ∣ p → d=1 ∨ d=p

private theorem prime_test {p : Nat} (hp : 1 < p)
    (h : ∀ d : Fin (p+1), d.val ∣ p → d.val=1 ∨ d.val=p) : Prime p :=
  ⟨hp,fun d hd => h ⟨d,Nat.lt_succ_of_le (Nat.le_of_dvd (by omega) hd)⟩ hd⟩

theorem cop {p a : Nat} (hp : Prime p) (ha : ¬ p ∣ a) : p.Coprime a := by
  apply Nat.coprime_iff_gcd_eq_one.mpr
  rcases hp.2 _ (Nat.gcd_dvd_left p a) with he|he
  · exact he
  · exact False.elim (ha (he ▸ Nat.gcd_dvd_right p a))

theorem four_dvd {p x r : Nat} (hx : p ∣ x) (hr : p ∣ r) : p^4 ∣ Q x r := by
  obtain ⟨a,rfl⟩ := hx
  obtain ⟨b,rfl⟩ := hr
  rw [scaleQ]
  exact Nat.dvd_mul_right _ _

/-- A rigid prime occurring in the reduced numerator occurs at least four times. -/
theorem force_four {p u v x r y t : Nat} (hp : Prime p) (hR : Rigid p)
    (h : Match u v x r y t) (hm : Primitive x r y t) (hc : u.Coprime v)
    (hd : p ∣ u) : p^4 ∣ u := by
  have hv : p.Coprime v := Nat.Coprime.coprime_dvd_left hd hc
  have hy := hR y t (hv.dvd_of_dvd_mul_left (by
    rw [← h.quartic]
    exact Nat.dvd_trans hd (Nat.dvd_mul_right _ _)))
  have hn : ¬ p ∣ Q x r := by
    intro hq
    obtain ⟨hx,hr⟩ := hR x r hq
    exact hm p hp.1 hx hr hy.1 hy.2
  apply ((cop hp hn).pow_left 4).dvd_of_dvd_mul_right
  rw [h.quartic]
  exact Nat.dvd_trans (four_dvd hy.1 hy.2) (Nat.dvd_mul_left _ _)

private theorem r2 : Rigid 2 := rigid_test (by decide) (by decide +kernel)
private theorem r3 : Rigid 3 := rigid_test (by decide) (by decide +kernel)
private theorem r7 : Rigid 7 := rigid_test (by decide) (by decide +kernel)
private theorem r47 : Rigid 47 := rigid_test (by decide) (by decide +kernel)

theorem rev {u v x r y t : Nat} (h : Match u v x r y t) : Match v u y t x r :=
  ⟨h.eq.symm,h.linear.symm,h.quartic.symm⟩

theorem rev_prim {x r y t : Nat} (hm : Primitive x r y t) : Primitive y t x r :=
  fun p hp hy ht hx hr => hm p hp hx hr hy ht

private theorem at5 {x r : Nat} (h : 5 ∣ S x r) :
    Q x r%25=5 ∨ (5 ∣ x ∧ 5 ∣ r) := by
  have aux : ∀ a b : Fin 25, (2*a.val+b.val)%5=0 →
      Q a.val b.val%25=5 ∨ (a.val%5=0 ∧ b.val%5=0) := by decide +kernel
  have he := Nat.mod_eq_zero_of_dvd h
  unfold S at he
  have ht := aux ⟨x%25,Nat.mod_lt _ (by decide)⟩ ⟨r%25,Nat.mod_lt _ (by decide)⟩
  change (2*(x%25)+r%25)%5=0 → Q (x%25) (r%25)%25=5 ∨
    (x%25%5=0 ∧ r%25%5=0) at ht
  rw [modQ]
  rcases ht (by omega) with hq|⟨hx,hr⟩
  · exact Or.inl hq
  · exact Or.inr ⟨Nat.dvd_of_mod_eq_zero (by omega),Nat.dvd_of_mod_eq_zero (by omega)⟩

theorem force_five {u v x r y t : Nat} (h : Match u v x r y t)
    (hm : Primitive x r y t) (hc : u.Coprime v) (hd : 5 ∣ u) : 125 ∣ u := by
  have hv : Nat.Coprime 5 v := Nat.Coprime.coprime_dvd_left hd hc
  have hs : 5 ∣ S x r := hv.dvd_of_dvd_mul_left (by
    rw [h.linear]
    exact Nat.dvd_trans hd (Nat.dvd_mul_right _ _))
  have hf : 5 ∣ Q x r := by
    rcases at5 hs with he|⟨hx,hr⟩
    · exact Nat.dvd_of_mod_eq_zero (by omega)
    · exact Nat.dvd_trans (by decide : 5 ∣ 5^4) (four_dvd hx hr)
  have hh : 25 ∣ Q y t := (hv.pow_left 2).dvd_of_dvd_mul_left (by
    rw [← h.quartic]
    exact Nat.mul_dvd_mul hd hf)
  have hb : 5 ∣ y ∧ 5 ∣ t := by
    have aux : ∀ a b : Fin 25, Q a.val b.val%25=0 →
        a.val%5=0 ∧ b.val%5=0 := by decide +kernel
    have he := Nat.mod_eq_zero_of_dvd hh
    rw [modQ] at he
    have ht := aux ⟨y%25,Nat.mod_lt _ (by decide)⟩ ⟨t%25,Nat.mod_lt _ (by decide)⟩ he
    change y%25%5=0 ∧ t%25%5=0 at ht
    exact ⟨Nat.dvd_of_mod_eq_zero (by omega),Nat.dvd_of_mod_eq_zero (by omega)⟩
  have he : Q x r%25=5 := (at5 hs).resolve_right fun bad =>
    hm 5 (by decide) bad.1 bad.2 hb.1 hb.2
  obtain ⟨z,hz⟩ := hf
  have hcop : Nat.Coprime 5 z :=
    cop (prime_test (by decide) (by decide)) (by
      intro hn
      have := Nat.mod_eq_zero_of_dvd hn
      omega)
  have big : 625 ∣ u * Q x r := by
    rw [h.quartic]
    exact Nat.dvd_trans (four_dvd hb.1 hb.2) (Nat.dvd_mul_left _ _)
  rw [hz,Nat.mul_left_comm] at big
  obtain ⟨w,hw⟩ := big
  exact (hcop.pow_left 3).dvd_of_dvd_mul_right (n:=z) (m:=u)
    ⟨w,by change u*z=125*w; omega⟩

private theorem at3 {x r : Nat} (h : 3 ∣ S x r) :
    Q x r%3=2 ∨ (3 ∣ x ∧ 3 ∣ r) := by
  have aux : ∀ a b : Fin 3, (2*a.val+b.val)%3=0 →
      Q a.val b.val%3=2 ∨ (a.val=0 ∧ b.val=0) := by decide +kernel
  have he := Nat.mod_eq_zero_of_dvd h
  unfold S at he
  rw [modQ]
  have ht := aux ⟨x%3,Nat.mod_lt _ (by decide)⟩ ⟨r%3,Nat.mod_lt _ (by decide)⟩
  change (2*(x%3)+r%3)%3=0 → Q (x%3) (r%3)%3=2 ∨ (x%3=0 ∧ r%3=0) at ht
  rcases ht (by omega) with hq|⟨hx,hr⟩
  · exact Or.inl hq
  · exact Or.inr ⟨Nat.dvd_of_mod_eq_zero hx,Nat.dvd_of_mod_eq_zero hr⟩

private theorem reduce_sum {p : Nat} (hp : 0 < p)
    (ht : ∀ i : Fin p, i.val^5%p=i.val) (x r : Nat) :
    V x r%p = S x r%p := by
  have aux : ∀ z : Nat, z^5%p=z%p := by
    intro z
    rw [Nat.pow_mod]
    exact ht ⟨z%p,Nat.mod_lt _ hp⟩
  unfold V S
  rw [Nat.add_mod,aux,aux,← Nat.add_mod,show x+(x+r)=2*x+r by omega]

private theorem cancel_residue {p a b c d : Nat} (hp : Prime p)
    (he : b*c=a*d) (hm : c%p=d%p) (hn : ¬ p ∣ c) : a%p=b%p := by
  have ht : b*c%p=a*c%p := by
    rw [he,Nat.mul_mod a d,← hm,← Nat.mul_mod]
  have hq : ∀ x y : Nat, y ≤ x → x*c%p=y*c%p → x%p=y%p := by
    intro x y hy hz
    have hd : p ∣ (x-y)*c := by
      rw [Nat.sub_mul]
      have h1 := Nat.mod_add_div (x*c) p
      have h2 := Nat.mod_add_div (y*c) p
      refine ⟨x*c/p - y*c/p,?_⟩
      rw [Nat.mul_sub]
      omega
    obtain ⟨w,hw⟩ := (cop hp hn).dvd_of_dvd_mul_right hd
    rw [show x=y+p*w by omega,Nat.add_mul_mod_self_left]
  rcases Nat.le_total a b with h|h
  · exact (hq b a h ht).symm
  · exact hq a b h ht.symm

private theorem residue3 {u v x r y t : Nat} (h : Match u v x r y t)
    (hm : Primitive x r y t) (hu : ¬ 3 ∣ u) (hv : ¬ 3 ∣ v) : u%3=v%3 := by
  have red := reduce_sum (by decide : 0<3) (by decide)
  have he : S x r%3=S y t%3 := by rw [← red,h.eq,red]
  by_cases hs : 3 ∣ S x r
  · have ht : 3 ∣ S y t := Nat.dvd_of_mod_eq_zero (he.symm.trans (Nat.mod_eq_zero_of_dvd hs))
    have hq := congrArg (fun n : Nat => n%3) h.quartic
    change u*Q x r%3=v*Q y t%3 at hq
    rw [Nat.mul_mod,Nat.mul_mod v] at hq
    have hu' : u%3≠0 := fun e => hu (Nat.dvd_of_mod_eq_zero e)
    have hv' : v%3≠0 := fun e => hv (Nat.dvd_of_mod_eq_zero e)
    rcases at3 hs with ha|⟨hx,hr⟩ <;> rcases at3 ht with hb|⟨hy,ht'⟩
    · rw [ha,hb] at hq; omega
    · rw [ha,Nat.mod_eq_zero_of_dvd (Nat.dvd_trans (by decide : 3 ∣ 3^4)
        (four_dvd hy ht')),Nat.mul_zero] at hq
      omega
    · rw [hb,Nat.mod_eq_zero_of_dvd (Nat.dvd_trans (by decide : 3 ∣ 3^4)
        (four_dvd hx hr)),Nat.mul_zero] at hq
      omega
    · exact False.elim (hm 3 (by decide) hx hr hy ht')
  · exact cancel_residue (prime_test (by decide) (by decide)) h.linear he hs
private theorem residue5 {u v x r y t : Nat} (h : Match u v x r y t)
    (hm : Primitive x r y t) (hu : ¬ 5 ∣ u) (hv : ¬ 5 ∣ v) : u%5=v%5 := by
  have red := reduce_sum (by decide : 0<5) (by decide)
  have he : S x r%5=S y t%5 := by rw [← red,h.eq,red]
  by_cases hs : 5 ∣ S x r
  · have ht : 5 ∣ S y t := Nat.dvd_of_mod_eq_zero (he.symm.trans (Nat.mod_eq_zero_of_dvd hs))
    have hq := congrArg (fun n : Nat => n%25) h.quartic
    change u*Q x r%25=v*Q y t%25 at hq
    rw [Nat.mul_mod,Nat.mul_mod v] at hq
    have hu' : u%5≠0 := fun e => hu (Nat.dvd_of_mod_eq_zero e)
    have hv' : v%5≠0 := fun e => hv (Nat.dvd_of_mod_eq_zero e)
    rcases at5 hs with ha|⟨hx,hr⟩ <;> rcases at5 ht with hb|⟨hy,ht'⟩
    · rw [ha,hb] at hq; omega
    · rw [ha,Nat.mod_eq_zero_of_dvd (Nat.dvd_trans (by decide : 25 ∣ 5^4)
        (four_dvd hy ht')),Nat.mul_zero] at hq
      omega
    · rw [hb,Nat.mod_eq_zero_of_dvd (Nat.dvd_trans (by decide : 25 ∣ 5^4)
        (four_dvd hx hr)),Nat.mul_zero] at hq
      omega
    · exact False.elim (hm 5 (by decide) hx hr hy ht')
  · exact cancel_residue (prime_test (by decide) (by decide)) h.linear he hs

/-- Restrictions on a small component of the reduced pair-sum ratio. -/
def Allowed (u : Nat) :=
  (2 ∣ u → 16 ∣ u) ∧ ¬ 3 ∣ u ∧ ¬ 5 ∣ u ∧ ¬ 7 ∣ u ∧ ¬ 47 ∣ u

private theorem allowed {u v x r y t : Nat} (h : Match u v x r y t)
    (hm : Primitive x r y t) (hc : u.Coprime v) (hu : 0 < u) (hl : u < 71) :
    Allowed u := by
  refine ⟨force_four (prime_test (by decide) (by decide)) r2 h hm hc,?_,?_,?_,?_⟩
  · intro hd
    have := Nat.le_of_dvd hu (force_four (prime_test (by decide) (by decide)) r3 h hm hc hd)
    omega
  · intro hd
    have := Nat.le_of_dvd hu (force_five h hm hc hd)
    omega
  · intro hd
    have := Nat.le_of_dvd hu (force_four (prime_test (by decide) (by decide)) r7 h hm hc hd)
    omega
  · intro hd
    have := Nat.le_of_dvd hu (force_four (prime_test (by decide) (by decide)) r47 h hm hc hd)
    omega

private theorem filter_small {u v : Nat} (hu : u < 71) (hv : 0 < v) (hlt : v < u)
    (hs : 4*u < 7*v) (h2 : ¬ (2 ∣ u ∧ 2 ∣ v)) (ha : Allowed u) (hb : Allowed v)
    (h3 : u%3=v%3) (h5 : u%5=v%5) : False := by
  unfold Allowed at ha hb
  have hr : (u=47 ∧ v=32) ∨ (u=64 ∧ v=49) := by
    have h15 : 15 ∣ u-v := by
      have h3' : 3 ∣ u-v := Nat.dvd_of_mod_eq_zero (by omega)
      have h5' : 5 ∣ u-v := Nat.dvd_of_mod_eq_zero (by omega)
      obtain ⟨a,ha'⟩ := h3'
      obtain ⟨b,hb'⟩ := h5'
      have hb3 : 3 ∣ b := (show Nat.Coprime 3 5 by decide).dvd_of_dvd_mul_left
        ⟨a,hb'.symm.trans ha'⟩
      obtain ⟨c,hc⟩ := hb3
      exact ⟨c,by omega⟩
    have he : u=v+15 := by omega
    have hd : 16 ∣ u ∨ 16 ∣ v := by
      rcases Nat.mod_two_eq_zero_or_one u with hu'|hu'
      · exact Or.inl (ha.1 (Nat.dvd_of_mod_eq_zero hu'))
      · exact Or.inr (hb.1 (Nat.dvd_of_mod_eq_zero (by omega)))
    rcases hd with hd|hd <;> omega
  rcases hr with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ha.2.2.2.2 (by decide)
  · exact hb.2.2.2.1 (by decide)

theorem size {x r y t : Nat} (h : V x r=V y t) (ht : 0<t) :
    4*S x r < 7*S y t := by
  have hlow : (S x r)^5 ≤ 16*V x r := by
    have hl : (S x r)^4 ≤ 16*Q x r := by rw [centered]; omega
    have hz := Nat.mul_le_mul_left (S x r) hl
    rw [split_five,Nat.mul_left_comm 16,Nat.pow_succ']
    exact hz
  have hhigh : V y t ≤ (S y t)^5 := by
    have he : (S y t)^5 = V y t + (5*y^4*(y+t) + 10*y^3*(y+t)^2 +
        10*y^2*(y+t)^3 + 5*y*(y+t)^4) := by unfold V S; grind
    rw [he]
    omega
  have hp : 0 < S y t := by unfold S; omega
  have hpos := Nat.pow_pos (n:=5) hp
  rw [h] at hlow
  apply Nat.lt_of_not_ge
  intro hge
  have he := Nat.pow_le_pow_left hge 5
  rw [Nat.mul_pow,Nat.mul_pow] at he
  omega

/-- Any coprime positive ratio u/v > 1 of pair sums in a collision
has numerator at least 71. No primitivity of either pair is required. -/
theorem ratio {x r y t u v : Nat} (hr : 0 < r) (ht : 0 < t)
    (h : V x r=V y t) (hl : v*S x r=u*S y t)
    (hc : u.Coprime v) (hv : 0<v) (hlt : v<u) : 71 ≤ u := by
  have hp : 0 < S y t := by unfold S; omega
  have hq : u*Q x r=v*Q y t := by
    apply Nat.eq_of_mul_eq_mul_left hp
    rw [← Nat.mul_assoc,Nat.mul_comm (S y t) u,← hl,Nat.mul_assoc,
      ← split_five,h,split_five,Nat.mul_left_comm]
  have hs : 4*u < 7*v := by
    have hi := Nat.mul_lt_mul_of_pos_left (size h ht) hv
    rw [Nat.mul_left_comm v 4,hl,← Nat.mul_assoc,Nat.mul_left_comm v 7,
        ← Nat.mul_assoc 7] at hi
    exact Nat.lt_of_mul_lt_mul_right hi
  obtain ⟨a,b,c,d,hm,hp'⟩ := descend hr (show Match u v x r y t from ⟨h,hl,hq⟩)
  apply Nat.le_of_not_lt
  intro hsmall
  have ha := allowed hm hp' hc (by omega) hsmall
  have hb := allowed (rev hm) (rev_prim hp') hc.symm hv (by omega)
  have h2 : ¬ (2 ∣ u ∧ 2 ∣ v) := by
    rintro ⟨hu,hv'⟩
    have he := Nat.dvd_gcd hu hv'
    rw [hc.gcd_eq_one] at he
    contradiction
  exact filter_small hsmall hv hlt hs h2 ha hb (residue3 hm hp' ha.2.1 hb.2.1)
    (residue5 hm hp' ha.2.2.1 hb.2.2.1)

private theorem unique_gap {x r y t : Nat} (hr : 0 < r)
    (he : V x r=V y t) (hs : S x r=S y t) : ¬ r<t := by
  intro hlt
  have hpos : 0 < S x r := by unfold S; omega
  rw [split_five,split_five,← hs] at he
  have hq := Nat.eq_of_mul_eq_mul_left hpos he
  have ha := centered x r
  have hb := centered y t
  rw [hs,hq] at ha
  have h1 := Nat.mul_le_mul_left (10*(S y t)^2) (Nat.pow_le_pow_left (Nat.le_of_lt hlt) 2)
  have h2 := Nat.pow_lt_pow_left hlt (by decide : 4 ≠ 0)
  omega

theorem same_sum {a b c d : Nat} (hab : a<b) (hcd : c<d)
    (he : a^5+b^5=c^5+d^5) (hs : a+b=c+d) : a=c ∧ b=d := by
  have he' : V a (b-a) = V c (d-c) := by
    unfold V
    rwa [Nat.add_sub_of_le (by omega : a ≤ b),Nat.add_sub_of_le (by omega : c ≤ d)]
  have hs' : S a (b-a)=S c (d-c) := by unfold S; omega
  have := unique_gap (by omega) he' hs'
  have := unique_gap (by omega) he'.symm hs'.symm
  omega

theorem large_sum {a b c d : Nat} (hab : a<b) (hcd : c<d)
    (he : a^5+b^5=c^5+d^5) (hs : c+d<a+b) :
    71*Nat.gcd (a+b) (c+d) ≤ a+b := by
  let g := Nat.gcd (a+b) (c+d)
  let u := (a+b)/g
  let v := (c+d)/g
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ (by omega)
  have hux : u*g=a+b := Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
  have hvy : v*g=c+d := Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)
  have hr : 0 < b-a := by omega
  have ht : 0 < d-c := by omega
  have he' : V a (b-a)=V c (d-c) := by
    unfold V
    rwa [Nat.add_sub_of_le (by omega : a ≤ b),Nat.add_sub_of_le (by omega : c ≤ d)]
  have hl : v*S a (b-a)=u*S c (d-c) := by
    rw [show S a (b-a)=u*g by unfold S; omega,show S c (d-c)=v*g by unfold S; omega,
        Nat.mul_left_comm]
  have hv : 0<v := by
    by_cases hn : v=0
    · rw [hn,Nat.zero_mul] at hvy; omega
    · exact Nat.pos_of_ne_zero hn
  have hlt : v<u := Nat.lt_of_mul_lt_mul_right (a:=g) (by omega)
  have bound := ratio hr ht he' hl (Nat.coprime_div_gcd_div_gcd hg) hv hlt
  have hb := Nat.mul_le_mul_right g bound
  rw [hux] at hb
  exact hb

/-- Both sides of the reduced pair-sum ratio are bounded from below,
uniformly over all scales, whenever the pairs are distinct. -/
theorem obstruction {a b c d : Nat} (hab : a<b) (hcd : c<d)
    (he : a^5+b^5=c^5+d^5) (hne : ¬ (a=c ∧ b=d)) :
    71*Nat.gcd (a+b) (c+d) ≤ max (a+b) (c+d) ∧
    41*Nat.gcd (a+b) (c+d) ≤ min (a+b) (c+d) := by
  have he' : V a (b-a)=V c (d-c) := by
    unfold V
    rwa [Nat.add_sub_of_le (by omega : a ≤ b),Nat.add_sub_of_le (by omega : c ≤ d)]
  have hl : a+b ≠ c+d := fun h => hne (same_sum hab hcd he h)
  have hg : 0 < Nat.gcd (a+b) (c+d) := Nat.gcd_pos_of_pos_left _ (by omega)
  have step : ∀ x y g : Nat, g ∣ y → 0 < g → 71*g ≤ x → 4*x < 7*y → 41*g ≤ y := by
    intro x y g hd _ hx hs
    obtain ⟨v,rfl⟩ := hd
    rw [Nat.mul_comm 41]
    apply Nat.mul_le_mul_left
    exact Nat.lt_of_mul_lt_mul_left (a:=g) (b:=40) (c:=v) (by omega)
  rcases Nat.lt_or_gt_of_ne hl with h|h
  · have hh := large_sum hcd hab he.symm h
    rw [Nat.gcd_comm] at hh
    have hu := size he'.symm (by omega)
    unfold S at hu
    rw [Nat.max_eq_right (by omega : a+b ≤ c+d),Nat.min_eq_left (by omega : a+b ≤ c+d)]
    exact ⟨hh,step _ _ _ (Nat.gcd_dvd_left _ _) hg hh (by omega)⟩
  · have hh := large_sum hab hcd he h
    have hu := size he' (by omega)
    unfold S at hu
    rw [Nat.max_eq_left (by omega : c+d ≤ a+b),Nat.min_eq_right (by omega : c+d ≤ a+b)]
    exact ⟨hh,step _ _ _ (Nat.gcd_dvd_right _ _) hg hh (by omega)⟩

theorem injective_on_small_ratios {a b c d : Nat} (hab : a<b) (hcd : c<d)
    (he : a^5+b^5=c^5+d^5)
    (h : max (a+b) (c+d) < 71*Nat.gcd (a+b) (c+d) ∨
         min (a+b) (c+d) < 41*Nat.gcd (a+b) (c+d)) : a=c ∧ b=d := by
  apply Classical.byContradiction
  intro hne
  obtain ⟨hu,hv⟩ := obstruction hab hcd he hne
  omega

end Contribution.QuinticRatio

#print axioms Contribution.QuinticRatio.force_four
#print axioms Contribution.QuinticRatio.force_five
#print axioms Contribution.QuinticRatio.ratio
#print axioms Contribution.QuinticRatio.same_sum
#print axioms Contribution.QuinticRatio.obstruction
#print axioms Contribution.QuinticRatio.injective_on_small_ratios
