import Init

/-!
# Local representations for Pollock's tetrahedral problem
The subfamily T(6x - 1) = 36x³ - x (including x = 0 by truncated
subtraction) suffices for two-term representations modulo every m > 0.
-/
namespace Contribution.PollockLocal

private theorem injMap {α β : Type} {l : List α} (hl : l.Nodup) (f : α → β)
    (hi : ∀ a ∈ l, ∀ b ∈ l, f a = f b → a = b) : (l.map f).Nodup :=
  List.pairwise_map.mpr (hl.imp_of_mem fun ha hb hne e => hne (hi _ ha _ hb e))

private theorem twice {α β : Type} {l : List α} (hl : l.Nodup) (f g : α → β)
    (hf : ∀ a ∈ l, ∀ b ∈ l, f a = f b → a = b)
    (hg : ∀ a ∈ l, ∀ b ∈ l, g a = g b → a = b)
    (hd : ∀ a ∈ l, ∀ b ∈ l, f a ≠ g b) : (l.map f ++ l.map g).Nodup := by
  refine List.nodup_append.mpr ⟨injMap hl f hf,injMap hl g hg,?_⟩
  intro _ ha _ hb
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ha
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hb
  exact hd x hx y hy

private theorem splitCount {α : Type} (l : List α) (f : α → Bool) :
    (l.filter f).length + (l.filter fun a => !(f a)).length = l.length := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    cases e : f x <;> simp [e] <;> omega

def Prime (p : Nat) : Prop := 1 < p ∧ ∀ d, d ∣ p → d = 1 ∨ d = p

variable {p : Nat} [NeZero p]

private theorem zprod (hp : Prime p) {a b : Fin p} (h : a*b = 0) :
    a = 0 ∨ b = 0 := by
  have hdiv : p ∣ a.val * b.val := Nat.dvd_of_mod_eq_zero (congrArg Fin.val h)
  rcases hp.2 _ (Nat.gcd_dvd_left p a.val) with he|he
  · have hc := Nat.coprime_iff_gcd_eq_one.mpr he
    exact Or.inr (Fin.ext (Nat.eq_zero_of_dvd_of_lt (hc.dvd_of_dvd_mul_left hdiv) b.isLt))
  · have hd := Nat.gcd_dvd_right p a.val
    rw [he] at hd
    exact Or.inl (Fin.ext (Nat.eq_zero_of_dvd_of_lt hd a.isLt))

private theorem cancel (hp : Prime p) {a b c : Fin p} (ha : a ≠ 0)
    (h : a*b = a*c) : b = c := by
  have h0 : a*(b-c) = 0 := by grind
  have := (zprod hp h0).resolve_left ha
  grind

private theorem divide (hp : Prime p) {a : Fin p} (ha : a ≠ 0) (b : Fin p) :
    ∃ x, a*x = b := by
  have hn := injMap (List.nodup_finRange p) (fun x => a*x) (fun _ _ _ _ => cancel hp ha)
  apply Classical.byContradiction
  intro he
  have hnot : b ∉ (List.finRange p).map (fun x => a*x) := by
    intro h
    obtain ⟨x,_,hx⟩ := List.mem_map.mp h
    exact he ⟨x,hx⟩
  have hlen := (List.nodup_cons.mpr ⟨hnot,hn⟩).length_le_of_subset
    (l₂ := List.finRange p) (fun {_} _ => List.mem_finRange _)
  simp at hlen
  omega

private def f (x : Fin p) := 36*x^3 - x
private def df (x : Fin p) := 108*x^2 - 1

private def S (x y : Fin p) := 3*(x+y)
private def D (x y : Fin p) := 3*(x-y)

-- Off-diagonal collisions give points on a conic. Project from (0,1)
-- to get an injection into p slopes and one exceptional point.
private theorem conic (hp : Prime p) (x y : Fin p) (he : f x = f y) (hne : x ≠ y) :
    3*S x y ^ 2 + D x y ^ 2 = 1 := by
  have h : (x-y) * (3*S x y ^ 2 + D x y ^ 2 - 1) = 0 := by
    unfold S D f at *
    grind
  have := (zprod hp h).resolve_left (by grind)
  grind

private theorem nz23 (h6 : (6 : Fin p) ≠ 0) : (2 : Fin p) ≠ 0 ∧ (3 : Fin p) ≠ 0 := by
  constructor <;> intro h <;> apply h6 <;> rw [show (6 : Fin p) = 2*3 by grind, h] <;> grind

private def Param (s d : Fin p) (t : Nat) : Prop :=
  (t = p ∧ d = 1) ∨ (t < p ∧ d ≠ 1 ∧ (1-d)*Fin.ofNat p t = s)

private theorem param_exists (hp : Prime p) (s d : Fin p) : ∃ t, Param s d t := by
  by_cases h : d = 1
  · exact ⟨p,.inl ⟨rfl,h⟩⟩
  obtain ⟨a,ha⟩ := divide hp (a := 1-d) (by grind) s
  have he : Fin.ofNat p a.val = a := Fin.ext (Nat.mod_eq_of_lt a.isLt)
  exact ⟨a.val,.inr ⟨a.isLt,h,by rw [he,ha]⟩⟩

private theorem slope (hp : Prime p) {s d t : Fin p} (he : 3*s^2+d^2 = 1)
    (hne : d ≠ 1) (ht : (1-d)*t = s) : (1+3*t^2)*(1-d) = 2 := by
  apply cancel hp (a := 1-d) (by grind)
  rw [← ht] at he
  grind

private theorem unique_point (hp : Prime p) (h6 : (6 : Fin p) ≠ 0)
    {s d u v : Fin p} {t : Nat} (he : 3*s^2+d^2 = 1) (hf : 3*u^2+v^2 = 1)
    (ha : Param s d t) (hb : Param u v t) : s = u ∧ d = v := by
  obtain ⟨h2,h3⟩ := nz23 h6
  rcases ha with ⟨rfl,rfl⟩|⟨hlt,hne,hta⟩
  · rcases hb with ⟨_,rfl⟩|⟨h,_,_⟩
    · have hs := (zprod hp (a := 3) (b := s*s) (by grind)).resolve_left h3
      have hu := (zprod hp (a := 3) (b := u*u) (by grind)).resolve_left h3
      have := zprod hp hs
      have := zprod hp hu
      grind
    · omega
  · rcases hb with ⟨h,_⟩|⟨_,hnv,htb⟩
    · omega
    have h := slope hp he hne hta
    have k := slope hp hf hnv htb
    have hn : 1+3*(Fin.ofNat p t)^2 ≠ 0 := by intro hz; apply h2; grind
    have := cancel hp hn (h.trans k.symm)
    grind

private def Collision (z : Fin p × Fin p) : Prop :=
  f z.1 = f z.2 ∧ z.1 ≠ z.2

private theorem collision_count (hp : Prime p) (h6 : (6 : Fin p) ≠ 0)
    {l : List (Fin p × Fin p)} (hl : l.Nodup) (hc : ∀ z ∈ l, Collision z) :
    l.length ≤ p+1 := by
  let code (z : Fin p × Fin p) :=
    Classical.choose (param_exists hp (S z.1 z.2) (D z.1 z.2))
  have spec (z : Fin p × Fin p) : Param (S z.1 z.2) (D z.1 z.2) (code z) :=
    Classical.choose_spec (param_exists hp _ _)
  have hi : (l.map code).Nodup := by
    apply injMap hl
    intro a ha b hb eq
    obtain ⟨e,n⟩ := hc a ha
    obtain ⟨e',n'⟩ := hc b hb
    have hs := spec a
    rw [eq] at hs
    obtain ⟨hu,hv⟩ := unique_point hp h6 (conic hp _ _ e n) (conic hp _ _ e' n') hs (spec b)
    unfold S at hu
    unfold D at hv
    exact Prod.ext (cancel hp h6 (by grind)) (cancel hp h6 (by grind))
  have hsub : l.map code ⊆ List.range (p+1) := by
    intro t ht
    obtain ⟨z,_,rfl⟩ := List.mem_map.mp ht
    apply List.mem_range.mpr
    rcases spec z with ⟨h,_⟩|⟨h,_⟩ <;> omega
  simpa using hi.length_le_of_subset hsub

private theorem reps (p : Nat) [NeZero p] : ∃ g : Fin p → Fin p,
    (∀ x, f (g x) = f x) ∧ (∀ x y, f x = f y → g x = g y) ∧ g 0 = 0 := by
  let pick (v : Fin p) := if v = f 0 then 0 else
    if h : ∃ x, f x = v then Classical.choose h else 0
  refine ⟨fun x => pick (f x),?_,fun x y h => congrArg pick h,?_⟩
  · intro x
    dsimp [pick]
    split
    · exact (by assumption : f x = f 0).symm
    · split
      · exact Classical.choose_spec (by assumption)
      · exact False.elim (by apply ‹¬ ∃ a, f a = f x›; exact ⟨x,rfl⟩)
  · simp [pick]

-- If n is missed, representatives occupy at most half the field.
-- Each nonrepresentative yields two ordered collisions. The zero fibre
-- gives another collision between two nonrepresentatives.
private theorem prime_pair (hp : Prime p) (h6 : (6 : Fin p) ≠ 0) (n : Fin p) :
    ∃ x y, f x + f y = n := by
  apply Classical.byContradiction
  intro hnone
  obtain ⟨g,hg,huniq,hzero⟩ := reps p
  let keep := fun x => decide (g x = x)
  let l := List.finRange p
  let A := l.filter keep
  let B := l.filter fun x => !(keep x)
  have hA : A.Nodup := List.Pairwise.filter _ (List.nodup_finRange p)
  have hB : B.Nodup := List.Pairwise.filter _ (List.nodup_finRange p)
  have htotal : A.length + B.length = p := (splitCount l keep).trans List.length_finRange
  have ha (x) (hx : x ∈ A) : g x = x := of_decide_eq_true (List.mem_filter.mp hx).2
  have hb (x) (hx : x ∈ B) : g x ≠ x := by
    simpa [keep] using (List.mem_filter.mp hx).2
  have hi (x) (hx : x ∈ A) (y) (hy : y ∈ A) (h : f x = f y) : x = y :=
    (ha x hx).symm.trans ((huniq x y h).trans (ha y hy))
  have bound : A.length + A.length ≤ p := by
    have h := twice hA f (fun x => n - f x) hi
      (fun x hx y hy he => hi x hx y hy (by grind))
      (fun x _ y _ he => hnone ⟨x,y,by grind⟩)
    simpa using h.length_le_of_subset (l₂ := List.finRange p) (fun {_} _ => List.mem_finRange _)
  let L := fun x => (x,g x)
  let R := fun x => (g x,x)
  have diff (x) (hx : x ∈ B) (y) : x ≠ g y := by
    intro he
    apply hb x hx
    rw [he]
    exact huniq _ _ (hg y)
  have nd := twice hB L R (fun _ _ _ _ => congrArg Prod.fst)
    (fun _ _ _ _ => congrArg Prod.snd) (fun x hx y _ e => diff x hx y (congrArg Prod.fst e))
  obtain ⟨r,hr⟩ := divide hp h6 1
  have fr : f r = f 0 := by unfold f; grind
  have fs : f (-r) = f 0 := by unfold f; grind
  have hne : (1 : Fin p) ≠ 0 := by
    intro h
    have h' : 1 % p = 0 := congrArg Fin.val h
    rw [Nat.mod_eq_of_lt hp.1] at h'
    contradiction
  have rn : r ≠ 0 := by intro e; apply hne; grind
  have rs : r ≠ -r := by
    intro e
    apply (nz23 h6).1
    have h : (2 : Fin p) = 2*(6*r) := by grind
    rw [h]
    grind
  have extra : (r,-r) ∉ B.map L ++ B.map R := by
    intro hm
    rcases List.mem_append.mp hm with h|h
    · obtain ⟨x,_,he⟩ := List.mem_map.mp h
      obtain ⟨e1,e2⟩ := Prod.mk.inj he
      have := huniq r 0 fr
      grind
    · obtain ⟨x,_,he⟩ := List.mem_map.mp h
      obtain ⟨e1,e2⟩ := Prod.mk.inj he
      have := huniq (-r) 0 fs
      grind
  have hc := collision_count hp h6 (List.nodup_cons.mpr ⟨extra,nd⟩) (by
    intro z hz
    rcases List.mem_cons.mp hz with h|h
    · rw [h]
      exact ⟨fr.trans fs.symm,rs⟩
    rcases List.mem_append.mp h with h|h
    · obtain ⟨x,hx,rfl⟩ := List.mem_map.mp h
      exact ⟨(hg x).symm,Ne.symm (hb x hx)⟩
    · obtain ⟨x,hx,rfl⟩ := List.mem_map.mp h
      exact ⟨hg x,hb x hx⟩)
  simp only [List.length_cons,List.length_append,List.length_map] at hc
  have hodd : p % 2 ≠ 0 := by
    intro hd
    rcases hp.2 2 (Nat.dvd_of_mod_eq_zero hd) with e|e
    · contradiction
    · apply (nz23 h6).1
      exact Fin.ext (show 2 % p = 0 by rw [← e])
  omega

-- At a critical x the same value occurs at the regular parameter -2x.
private theorem prime_regular (hp : Prime p) (n : Fin p) :
    ∃ x y, f x + f y = n ∧ df x ≠ 0 := by
  have hne : (1 : Fin p) ≠ 0 := by
    intro h
    have h' : 1 % p = 0 := congrArg Fin.val h
    rw [Nat.mod_eq_of_lt hp.1] at h'
    contradiction
  by_cases h6 : (6 : Fin p) = 0
  · refine ⟨-n,0,?_,?_⟩
    · unfold f
      rw [show (36 : Fin p) = 6*6 by grind,h6]
      grind
    · unfold df
      rw [show (108 : Fin p) = 6*18 by grind,h6]
      have hh (a b : Fin p) (h : a-b = 0) : b = a := by grind
      intro e
      apply hne
      rw [hh _ _ e]
      grind
  obtain ⟨x,y,h⟩ := prime_pair hp h6 n
  by_cases hs : df x = 0
  · unfold df at hs
    refine ⟨-2*x,y,?_,?_⟩
    · unfold f at *
      grind
    · unfold df
      intro hz
      apply (nz23 h6).2
      grind
  · exact ⟨x,y,h,hs⟩

private abbrev R (m : Nat) [NeZero m] (n : Nat) := Fin.ofNat m n

private theorem rv (a : Fin p) : R p a.val = a := Fin.ext (Nat.mod_eq_of_lt a.isLt)
private theorem radd (a b : Nat) : R p (a+b) = R p a + R p b := Fin.ext (Nat.add_mod _ _ _)
private theorem rmul (a b : Nat) : R p (a*b) = R p a * R p b := Fin.ext (Nat.mul_mod _ _ _)
private theorem rz {a : Nat} : R p a = 0 ↔ p ∣ a :=
  ⟨fun h => Nat.dvd_of_mod_eq_zero (congrArg Fin.val h),fun h => Fin.ext (Nat.mod_eq_zero_of_dvd h)⟩

variable {m q : Nat} [NeZero m]

private abbrev down (_ : p ∣ m) (x : Fin m) := R p x.val
private theorem dr (h : p ∣ m) (a : Nat) : down h (R m a) = R p a :=
  Fin.ext (Nat.mod_mod_of_dvd a h)
private theorem lift_down (h : p ∣ m) (x : Fin p) : down h (R m x.val) = x :=
  (dr h _).trans (rv x)
private theorem da (h : p ∣ m) (a b : Fin m) : down h (a+b) = down h a + down h b :=
  (dr h (a.val+b.val)).trans (radd _ _)
private theorem dm (h : p ∣ m) (a b : Fin m) : down h (a*b) = down h a * down h b :=
  (dr h (a.val*b.val)).trans (rmul _ _)
private theorem ds (h : p ∣ m) (a b : Fin m) : down h (a-b) = down h a - down h b := by
  have he := da h (a-b) b
  rw [show a-b+b = a by grind] at he
  grind
private theorem dz (h : p ∣ m) : down h 0 = 0 := dr h 0
private theorem dfun (h : p ∣ m) (a : Fin m) : down h (f a) = f (down h a) := by
  unfold f
  rw [show a^3 = a*a*a by grind,ds,dm,dm,dm, show down h 36 = 36 from dr h 36]
  grind
private theorem dd (h : p ∣ m) (a : Fin m) : down h (df a) = df (down h a) := by
  unfold df
  rw [show a^2 = a*a by grind,ds,dm,dm, show down h 108 = 108 from dr h 108,
    show down h 1 = 1 from dr h 1]
  grind

private theorem kernel (h : p ∣ m) {a : Fin m} (hz : down h a = 0) :
    ∃ k : Fin m, a = R m p*k := by
  obtain ⟨k,hk⟩ := rz.mp hz
  exact ⟨R m k,by rw [← rmul,← hk,rv]⟩

private theorem kill (h : p ∣ m) (hm : m = p*q) {a : Fin m} (hz : down h a = 0) :
    R m q*a = 0 := by
  obtain ⟨k,hk⟩ := kernel h hz
  have he : R m p*R m q = 0 := by rw [← rmul,← hm]; exact rz.mpr (Nat.dvd_refl _)
  rw [hk,show R m q*(R m p*k) = R m p*R m q*k by grind,he]
  grind


variable {m q : Nat} [NeZero m]

private theorem dshift [NeZero q] (h : q ∣ m) (x t : Fin m) :
    down h (x + R m q*t) = down h x := by
  rw [da,dm,dr,rz.mpr (Nat.dvd_refl q)]
  grind

private theorem canShift (h : p ∣ m) (hp : Prime p) (hn : ¬p ∣ q)
    (x : Fin m) (b : Fin p) : ∃ t : Fin m, down h (x + R m q*t) = b := by
  obtain ⟨a,ha⟩ := divide hp (a := R p q) (fun e => hn (rz.mp e)) (b-down h x)
  refine ⟨R m a.val,?_⟩
  rw [da,dm,dr,lift_down,ha]
  grind

private theorem squareZero (h : p ∣ m) (hm : m = p*q) (hd : p ∣ q)
    (x z : Fin m) : f (x + R m q*z) = f x + R m q*(df x*z) := by
  have hq : R m q * R m q = 0 := kill h hm ((dr h q).trans (rz.mpr hd))
  unfold f df
  grind

variable [NeZero q]

-- A repeated prime gives a square-zero increment and a linear equation.
-- For a new prime we may prescribe both parameters in its field.
private theorem join (hp : Prime p) (hm : m = p*q) (h : p ∣ m) (g : q ∣ m)
    (n x y : Fin m) (he : down g (f x + f y - n) = 0)
    (hn : p ∣ q → df (down h x) ≠ 0) :
    ∃ u v, f u + f v = n ∧ down g u = down g x ∧ down g v = down g y ∧
      df (down h u) ≠ 0 ∧ (p ∣ q → v = y) := by
  by_cases hd : p ∣ q
  · obtain ⟨k,hk⟩ := kernel g he
    obtain ⟨a,ha⟩ := divide hp (hn hd) (-down h k)
    let z := R m a.val
    have hz : down h z = a := lift_down h _
    have ht : down h (k + df x*z) = 0 := by
      rw [da,dm,dd,hz,ha]
      grind
    have hk' := kill h hm ht
    refine ⟨x + R m q*z,y,?_,dshift g _ _,rfl,?_,fun _ => rfl⟩
    · rw [squareZero h hm hd]
      grind
    · rw [da,dm,dr,rz.mpr hd,show down h x + 0 * down h z = down h x by grind]
      exact hn hd
  · obtain ⟨a,b,hab,hnz⟩ := prime_regular hp (down h n)
    obtain ⟨s,hs⟩ := canShift h hp hd x a
    obtain ⟨t,ht⟩ := canShift h hp hd y b
    let u := x + R m q*s
    let v := y + R m q*t
    have hu : down g u = down g x := dshift g _ _
    have hv : down g v = down g y := dshift g _ _
    refine ⟨u,v,?_,hu,hv,by rw [show down h u = a from hs]; exact hnz,fun d => False.elim (hd d)⟩
    have eqg : down g (f u + f v - n) = 0 := by
      rw [ds,da,dfun,dfun,hu,hv,← dfun,← dfun,← da,← ds]
      exact he
    have eqh : down h (f u + f v - n) = 0 := by
      rw [ds,da,dfun,dfun,show down h u = a from hs,show down h v = b from ht,hab]
      grind
    obtain ⟨k,hk⟩ := kernel g eqg
    rw [hk,dm,dr] at eqh
    have hz := kill h hm ((zprod hp eqh).resolve_left (fun e => hd (rz.mp e)))
    rw [hz] at hk
    grind

private theorem prime_divisor {n : Nat} (hn : 1<n) :
    ∃ p, Prime p ∧ p ∣ n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hh : Prime n
    · exact ⟨n,hh,Nat.dvd_refl _⟩
    apply Classical.byContradiction
    intro hnone
    apply hh
    refine ⟨hn,?_⟩
    intro d hd
    by_cases h1 : d=1
    · exact Or.inl h1
    right
    have hle := Nat.le_of_dvd (by omega : 0<n) hd
    have hpos := Nat.pos_of_dvd_of_pos hd (by omega : 0<n)
    apply Classical.byContradiction
    intro hne
    obtain ⟨p,hp,hpd⟩ := ih d (by omega) (by omega)
    exact hnone ⟨p,hp,Nat.dvd_trans hpd hd⟩

private theorem compose {q m : Nat} [NeZero q] [NeZero m]
    (h : p ∣ q) (g : q ∣ m) (j : p ∣ m) (x : Fin m) :
    down h (down g x) = down j x := dr h x.val


private def Smooth {m : Nat} [NeZero m] (x : Fin m) : Prop :=
  ∀ r : Nat, ∀ [NeZero r], Prime r → ∀ hr : r ∣ m, df (down hr x) ≠ 0

private theorem sub_self_zero (x : Fin p) : x - x = 0 := by grind

/-- Every prime of m is already a prime of s. -/
def Supported (s m : Nat) : Prop := ∀ r, Prime r → r ∣ m → r ∣ s

-- Keep w as the fifth parameter when no new prime appears.
private theorem extend {s : Nat} [NeZero s] (i j : Fin s)
    (hi : Smooth i) (m : Nat) [NeZero m] (n : Fin m)
    (d : s ∣ m) (he0 : f i + f j = down d n) (w : Fin m) (hw : down d w = j) :
    ∃ x y, f x + f y = n ∧ Smooth x ∧ down d x = i ∧ down d y = j ∧ (Supported s m → y = w) := by
  revert n d w
  revert ‹NeZero m›
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro im n d he0 w hw
    have hpos : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
    obtain ⟨k,hk⟩ := id d
    have hkpos : 0 < k := Nat.pos_of_dvd_of_pos ⟨s,hk.trans (Nat.mul_comm _ _)⟩ hpos
    by_cases h1 : k = 1
    · have heq : m = s := by simpa [h1] using hk
      clear hk
      subst m
      exact ⟨i,j,he0.trans (rv n),hi,rv i,rv j,fun _ => hw.symm.trans (rv w)⟩
    obtain ⟨p,hp,z,hz⟩ := prime_divisor (show 1 < k by omega)
    let q := s*z
    have hsq : s ∣ q := ⟨z,rfl⟩
    have hm : m = p*q := by rw [hk,hz]; unfold q; ac_rfl
    have h : p ∣ m := ⟨q,hm⟩
    have g : q ∣ m := ⟨p,hm.trans (Nat.mul_comm _ _)⟩
    have hq := Nat.pos_of_dvd_of_pos g hpos
    letI : NeZero q := ⟨by omega⟩
    letI : NeZero p := ⟨Nat.ne_of_gt (Nat.lt_trans Nat.zero_lt_one hp.1)⟩
    have hlt : q < m := by
      rw [hm]
      simpa using Nat.mul_lt_mul_of_pos_right hp.1 hq
    obtain ⟨a,b,e,reg,ai,bj,bw⟩ := ih q hlt (down g n) hsq (by rw [compose hsq g d]; exact he0)
      (down g w) (by rw [compose hsq g d]; exact hw)
    let x := R m a.val
    let y := if down g w = b then w else R m b.val
    have hx : down g x = a := lift_down g a
    have hy : down g y = b := by
      unfold y
      split
      · assumption
      · exact lift_down g b
    have he : down g (f x + f y - n) = 0 := by
      rw [ds,da,dfun,dfun,hx,hy,e]
      exact sub_self_zero _
    have hn (d : p ∣ q) : df (down h x) ≠ 0 := by
      rw [← compose d g h,hx]
      exact reg p hp d
    obtain ⟨u,v,huv,hu,hv,hr,fixy⟩ := join hp hm h g n x y he hn
    refine ⟨u,v,huv,?_,?_,?_,?_⟩
    case refine_2 => rw [← compose hsq g d,hu,hx,ai]
    case refine_3 => rw [← compose hsq g d,hv,hy,bj]
    case refine_4 =>
      intro hs
      have hb := bw (fun r er dr => hs r er (Nat.dvd_trans dr g))
      rw [fixy (Nat.dvd_trans (hs p hp h) hsq)]
      exact if_pos hb.symm
    intro r _ hpr hd
    by_cases heq : r = p
    · subst r
      exact hr
    have hcop : r.Coprime p := by
      apply Nat.coprime_iff_gcd_eq_one.mpr
      rcases hpr.2 _ (Nat.gcd_dvd_left r p) with ea|ea
      · exact ea
      have hdv := Nat.gcd_dvd_right r p
      rw [ea] at hdv
      have := (hp.2 _ hdv).resolve_right heq
      have := hpr.1
      omega
    have hd' := hd
    rw [hm] at hd'
    have d := hcop.dvd_of_dvd_mul_left hd'
    rw [← compose d g hd,hu,hx]
    exact reg r hpr d

private theorem represent (m : Nat) [NeZero m] (n : Fin m) :
    ∃ x y, f x + f y = n ∧ Smooth x := by
  have h0 : Smooth (0 : Fin 1) := by
    intro r _ hr hd
    have := Nat.le_of_dvd (by decide : 0<1) hd
    have := hr.1
    omega
  obtain ⟨x,y,e,hx,_⟩ := extend 0 0 h0 m n (Nat.one_dvd _) (Fin.ext (by omega)) 0 (Fin.ext (by omega))
  exact ⟨x,y,e,hx⟩

/-- Definitionally the same natural-number formula as the target. -/
def tetrahedral (i : Nat) : Nat := i*(i+1)*(i+2)/6

/-- The zero parameter uses T(0). -/
def idx (x : Nat) := 6*x-1

theorem cubic_identity (x : Nat) : tetrahedral (idx x) + x = 36*x*x*x := by
  cases x with
  | zero => decide
  | succ x =>
    unfold idx tetrahedral
    rw [show 6*(x+1)-1 = 6*x+5 by omega]
    have e : (6*x+5)*(6*x+5+1)*(6*x+5+2) = 6*((6*x+5)*(x+1)*(6*x+7)) := by grind
    rw [e,Nat.mul_div_cancel_left _ (by decide)]
    grind

private theorem cubic_down (x : Nat) : R p (tetrahedral (idx x)) = f (R p x) := by
  have e := congrArg (R p) (cubic_identity x)
  rw [radd,rmul,rmul,rmul,show R p 36 = 36 by rfl] at e
  unfold f
  grind

/-- The first cubic parameter is a regular point at every prime dividing m. -/
def Regular (m x : Nat) : Prop :=
  ∀ r, Prime r → r ∣ m → (108*x*x) % r ≠ 1 % r

private theorem regular_iff {m : Nat} [NeZero m] (x : Fin m) :
    Regular m x.val ↔ Smooth x := by
  have eq (r : Nat) [NeZero r] (h : r ∣ m) :
      (108*x.val*x.val) % r = 1 % r ↔ df (down h x) = 0 := by
    have hh : (108*x.val*x.val) % r = 1 % r ↔ R r (108*x.val*x.val) = 1 :=
      ⟨fun e => Fin.ext e,fun e => congrArg Fin.val e⟩
    rw [hh,rmul,rmul,show R r 108 = 108 by rfl]
    unfold down df
    constructor <;> intro <;> grind
  constructor
  · exact fun a r _ hr h e => a r hr h ((eq r h).mpr e)
  · intro a r hr h e
    letI : NeZero r := ⟨Nat.ne_of_gt (Nat.lt_trans Nat.zero_lt_one hr.1)⟩
    exact a r hr h ((eq r h).mp e)

/-- Any three terms may be fixed in advance. The two completing terms have
indices below 6m and the first cubic parameter is regular at all primes of m. -/
theorem complete_three (m n a b c : Nat) (hm : 0 < m) :
    ∃ x y : Nat, x < m ∧ y < m ∧ Regular m x ∧
      (tetrahedral a + tetrahedral b + tetrahedral c +
        tetrahedral (idx x) + tetrahedral (idx y)) % m = n % m := by
  letI : NeZero m := ⟨Nat.ne_of_gt hm⟩
  let k := tetrahedral a + tetrahedral b + tetrahedral c
  obtain ⟨x,y,he,hr⟩ := represent m (R m n - R m k)
  refine ⟨x.val,y.val,x.isLt,y.isLt,(regular_iff x).mpr hr,?_⟩
  have e : R m (k + tetrahedral (idx x.val) + tetrahedral (idx y.val)) = R m n := by
    rw [radd,radd,cubic_down,cubic_down,rv,rv]
    grind
  exact congrArg Fin.val e

theorem two_terms (m n : Nat) (hm : 0 < m) :
    ∃ i j, i < 6*m ∧ j < 6*m ∧
      (tetrahedral i + tetrahedral j) % m = n % m := by
  obtain ⟨x,y,hx,hy,_,he⟩ := complete_three m n 0 0 0 hm
  refine ⟨idx x,idx y,by unfold idx; omega,by unfold idx; omega,?_⟩
  simpa [show tetrahedral 0 = 0 by rfl] using he

/-- Lift the two completing parameters without changing their old residues.
The three fixed terms can be arbitrary, and the larger modulus can contain
both new primes and additional powers of old primes. -/
private theorem lift_at {s m n a b c x y : Nat} (hm : 0 < m) (d : s ∣ m)
    (w : Nat) (hw : w % s = y)
    (hx : x < s) (hy : y < s) (hr : Regular s x)
    (he : (tetrahedral a + tetrahedral b + tetrahedral c +
        tetrahedral (idx x) + tetrahedral (idx y)) % s = n % s) :
    ∃ u v : Nat, u < m ∧ v < m ∧ Regular m u ∧ u % s = x ∧ v % s = y ∧ (Supported s m → v = w % m) ∧
      (tetrahedral a + tetrahedral b + tetrahedral c +
        tetrahedral (idx u) + tetrahedral (idx v)) % m = n % m := by
  letI : NeZero s := ⟨by omega⟩
  letI : NeZero m := ⟨Nat.ne_of_gt hm⟩
  let i : Fin s := ⟨x,hx⟩
  let j : Fin s := ⟨y,hy⟩
  let k := tetrahedral a + tetrahedral b + tetrahedral c
  have h : R s (k + tetrahedral (idx i.val) + tetrahedral (idx j.val)) = R s n :=
    Fin.ext he
  rw [radd,radd,cubic_down,cubic_down,rv,rv] at h
  have e : f i + f j = down d (R m n - R m k) := by
    rw [ds,dr,dr]
    grind
  obtain ⟨u,v,eq,hu,hi,hj,hfix⟩ := extend i j ((regular_iff i).mp hr) m _ d e
    (R m w) ((dr d _).trans (Fin.ext hw))
  refine ⟨u.val,v.val,u.isLt,v.isLt,(regular_iff u).mpr hu,congrArg Fin.val hi,congrArg Fin.val hj,
    fun hs => congrArg Fin.val (hfix hs),?_⟩
  have e' : R m (k + tetrahedral (idx u.val) + tetrahedral (idx v.val)) = R m n := by
    rw [radd,radd,cubic_down,cubic_down,rv,rv]
    grind
  exact congrArg Fin.val e'

/-- Lift to an arbitrary multiple, keeping the old parameters modulo s. -/
theorem lift_completion {s m n a b c x y : Nat} (hm : 0 < m) (d : s ∣ m)
    (hx : x < s) (hy : y < s) (hr : Regular s x)
    (he : (tetrahedral a + tetrahedral b + tetrahedral c +
        tetrahedral (idx x) + tetrahedral (idx y)) % s = n % s) :
    ∃ u v : Nat, u < m ∧ v < m ∧ Regular m u ∧ u % s = x ∧ v % s = y ∧
      (tetrahedral a + tetrahedral b + tetrahedral c +
        tetrahedral (idx u) + tetrahedral (idx v)) % m = n % m := by
  obtain ⟨u,v,hu,hv,reg,eu,ev,_,e⟩ := lift_at hm d y (Nat.mod_eq_of_lt hy) hx hy hr he
  exact ⟨u,v,hu,hv,reg,eu,ev,e⟩

/-- When all primes are already present, the second parameter can range
freely over a full residue class. There are m/s distinct choices per triple. -/
theorem many_completions {s m : Nat} (hm : 0 < m) (d : s ∣ m) (hs : Supported s m)
    (n a b c : Nat) :
    ∃ x y : Nat, x < s ∧ y < s ∧ ∀ t : Nat, t < m/s →
      y+s*t < m ∧ ∃ u : Nat, u < m ∧ Regular m u ∧ u % s = x ∧
      (tetrahedral a + tetrahedral b + tetrahedral c +
        tetrahedral (idx u) + tetrahedral (idx (y+s*t))) % m = n % m := by
  have hp := Nat.pos_of_dvd_of_pos d hm
  obtain ⟨x,y,hx,hy,hr,he⟩ := complete_three s n a b c hp
  refine ⟨x,y,hx,hy,?_⟩
  intro t ht
  have hw : y+s*t < m := by
    have hh := Nat.le_trans (Nat.mul_le_mul_left s ht) (Nat.mul_div_le m s)
    rw [Nat.mul_succ] at hh
    omega
  have hmod : (y+s*t)%s = y := by rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hy]
  obtain ⟨u,v,hu,_,reg,eu,_,hv,e⟩ := lift_at hm d _ hmod hx hy hr he
  rw [hv hs,Nat.mod_eq_of_lt hw] at e
  exact ⟨hw,u,hu,reg,eu,e⟩

theorem supported_pow (s k : Nat) : Supported s (s^k) := by
  intro r hr d
  apply Classical.byContradiction
  intro h
  have cop : r.Coprime s := by
    apply Nat.coprime_iff_gcd_eq_one.mpr
    rcases hr.2 _ (Nat.gcd_dvd_left r s) with e|e
    · exact e
    exact False.elim (h (e ▸ Nat.gcd_dvd_right r s))
  have := (cop.pow_right k).eq_one_of_dvd d
  have := hr.1
  omega

/-- For each fixed triple, at least s^k distinct fifth parameters work
modulo s^(k+1), including for a composite base s. -/
theorem power_family (s k n a b c : Nat) (hp : 0 < s) :
    ∃ x y : Nat, x < s ∧ y < s ∧ ∀ t : Nat, t < s^k →
      y+s*t < s^(k+1) ∧ ∃ u : Nat, u < s^(k+1) ∧ Regular (s^(k+1)) u ∧ u % s = x ∧
      (tetrahedral a + tetrahedral b + tetrahedral c +
        tetrahedral (idx u) + tetrahedral (idx (y+s*t))) % (s^(k+1)) = n % (s^(k+1)) := by
  have d : s ∣ s^(k+1) := ⟨s^k,by rw [Nat.pow_succ,Nat.mul_comm]⟩
  have h := many_completions (Nat.pow_pos hp) d (supported_pow s _) n a b c
  rw [show s^(k+1)/s = s^k by rw [Nat.pow_succ,Nat.mul_div_cancel _ hp]] at h
  exact h

/-- One term cannot cover all residue classes, even allowing every index. -/
theorem one_term_fails (n : Nat) : tetrahedral n % 5 ≠ 2 := by
  have e : R 30 (n*(n+1)*(n+2)) =
      R 30 ((n%30)*(n%30+1)*(n%30+2)) := by
    have h : R 30 (n%30) = R 30 n := rv (R 30 n)
    rw [rmul,rmul,radd,radd,rmul,rmul,radd,radd,h]
  have eq : n*(n+1)*(n+2)%30 = (n%30)*(n%30+1)*(n%30+2)%30 := congrArg Fin.val e
  have h : ∀ z : Fin 30, z.val*(z.val+1)*(z.val+2) % 30 / 6 ≠ 2 := by decide
  have hh : (n%30)*(n%30+1)*(n%30+2)%30 / 6 ≠ 2 := h (Fin.ofNat 30 n)
  rw [← eq] at hh
  unfold tetrahedral
  omega

#print axioms cubic_identity
#print axioms complete_three
#print axioms two_terms
#print axioms lift_completion
#print axioms many_completions
#print axioms supported_pow
#print axioms power_family
#print axioms one_term_fails

end Contribution.PollockLocal
