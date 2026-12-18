import Init

/-!
# Erdős 11. A residue sieve for the cofactor budget

A representation means k + 2^i with k squarefree. Blocked exponents
outside the three small prime squares and a middle range force small
cofactors. We count these only in the admissible classes.
-/
namespace Contribution.CofactorSieve

def Prime (p : Nat) := 1 < p ∧ ∀ d : Nat, d ∣ p → d=1 ∨ d=p
def Squarefree (m : Nat) := ∀ d : Nat, d^2 ∣ m → d=1
def Represented (n : Nat) := ∃ k l : Nat, Squarefree k ∧ n = k + 2^l

private theorem cop {p d : Nat} (hp : Prime p) (h : ¬ p ∣ d) : p.Coprime d := by
  apply Nat.coprime_iff_gcd_eq_one.mpr
  rcases hp.2 _ (Nat.gcd_dvd_left p d) with he|he
  · exact he
  · exact False.elim (h (he ▸ Nat.gcd_dvd_right p d))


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
    have hpos : 0<d := by
      cases d with
      | zero => simp at hd; omega
      | succ => omega
    apply Classical.byContradiction
    intro hne
    obtain ⟨p,hp,hpd⟩ := ih d (by omega) (by omega)
    exact hnone ⟨p,hp,Nat.dvd_trans hpd hd⟩
/-- A blocker p at two exponents gives a return modulo p². -/
theorem repeat_dvd {p n i j : Nat} (hp : Prime p) (h2 : 2<p)
    (hij : i<j) (hl : 2^j<n) (hi : p^2 ∣ n-2^i) (hj : p^2 ∣ n-2^j) :
    p^2 ∣ 2^(j-i)-1 := by
  have hle := Nat.pow_le_pow_right (by decide : 0<2) (Nat.le_of_lt hij)
  have hd := Nat.dvd_sub hi hj
  rw [show n-2^i-(n-2^j) = 2^j-2^i by omega] at hd
  have hn : ¬p∣2 := by intro h; have := Nat.le_of_dvd (by decide : 0<2) h; omega
  apply (((cop hp hn).pow_left 2).pow_right i).dvd_of_dvd_mul_left
  rw [Nat.mul_sub,Nat.mul_one,←Nat.pow_add,Nat.add_sub_of_le (Nat.le_of_lt hij)]
  exact hd

def Window (n s w : Nat) := 0<s ∧ 2^(s+w-1)<n
def Blockers (n s w : Nat) (f : Nat → Nat) :=
  ∀ i : Nat, s≤i → i<s+w → Prime (f i) ∧ 2<f i ∧ (f i)^2 ∣ n-2^i

theorem blockers {n s w : Nat} (ho : n%2=1) (hw : Window n s w) (hf : ¬ Represented n) :
    ∃ f : Nat → Nat, Blockers n s w f := by
  have h : ∀ i : Nat, ∃ p : Nat, s≤i → i<s+w → Prime p ∧ 2<p ∧ p^2 ∣ n-2^i := by
    intro i
    by_cases he : s≤i ∧ i<s+w
    · have hl := Nat.lt_of_le_of_lt
        (Nat.pow_le_pow_right (by decide : 0<2) (show i≤s+w-1 by omega)) hw.2
      have hn : ¬Squarefree (n-2^i) := fun h => hf ⟨_,i,h,by omega⟩
      have hd : ∃ d : Nat, d^2 ∣ n-2^i ∧ d≠1 := by
        apply Classical.byContradiction
        intro h
        exact hn fun d h1 => Classical.byContradiction fun h2 => h ⟨d,h1,h2⟩
      obtain ⟨d,hd,hn1⟩ := hd
      have hd0 : d≠0 := by intro h; subst d; simp at hd; omega
      obtain ⟨p,hp,hpd⟩ := prime_divisor (show 1<d by omega)
      have hdiv : p^2 ∣ n-2^i := by
        apply Nat.dvd_trans _ hd
        rw [Nat.pow_two,Nat.pow_two]
        exact Nat.mul_dvd_mul hpd hpd
      refine ⟨p,fun _ _ => ⟨hp,?_,hdiv⟩⟩
      have := hp.1
      by_cases heq : p=2
      · subst p
        have hs := hw.1
        have hx : 2∣2^i := by
          have := Nat.pow_dvd_pow 2 (show 1≤i by omega)
          simpa only [Nat.pow_one] using this
        change 4 ∣ n-2^i at hdiv
        omega
      · omega
    · exact ⟨0,by intro h1 h2; exact (he ⟨h1,h2⟩).elim⟩
  exact ⟨fun i => Classical.choose (h i),fun i => Classical.choose_spec (h i)⟩


private theorem packing {m : Nat} (l : List Nat) (a b : Nat) (hab : a≤b+m)
    (hr : ∀ i ∈ l, a≤i ∧ i≤b) (hs : l.Pairwise (fun i j => i+m≤j)) :
    a + l.length*m ≤ b+m := by
  induction l generalizing a with
  | nil => simpa using hab
  | cons x l ih =>
    obtain ⟨hx,hb⟩ := hr x (by simp)
    obtain ⟨ha,ht⟩ := List.pairwise_cons.mp hs
    have h := ih (x+m) (by omega) (fun i hi => ⟨ha i hi,(hr i (by simp [hi])).2⟩) ht
    rw [List.length_cons,Nat.succ_mul]
    omega

private theorem range_mem {s w i : Nat} (hi : i ∈ List.range' s w) : s≤i ∧ i<s+w := by
  obtain ⟨k,hk,he⟩ := List.mem_range'.mp hi
  rw [Nat.one_mul] at he
  omega


private theorem separated {n i j k c p q r : Nat} (hij : i<j) (hjk : j<k)
    (hc : 0<c) (hcodd : c%2=1) (hp : p%2=1) (hq : q%2=1) (hr : r%2=1)
    (hi : n=2^i+c*p^2) (hj : n=2^j+c*q^2) (hk : n=2^k+c*r^2) : False := by
  have u := Nat.pow_lt_pow_right (by decide : 1<2) hij
  have v := Nat.pow_lt_pow_right (by decide : 1<2) hjk
  have h1 : q<p := by
    apply Nat.lt_of_not_ge
    intro h
    have := Nat.mul_le_mul_left c (Nat.pow_le_pow_left h 2)
    omega
  have h2 : r<q := by
    apply Nat.lt_of_not_ge
    intro h
    have := Nat.mul_le_mul_left c (Nat.pow_le_pow_left h 2)
    omega
  have diff (a b : Nat) (h : b≤a) :
      c*a^2-c*b^2 = c*((a-b)*(a+b)) := by
    rw [← Nat.mul_sub,Nat.pow_two,Nat.pow_two, Nat.sub_mul,Nat.mul_add,Nat.mul_add,
      Nat.mul_comm a b]
    apply congrArg (fun t => c*t)
    omega
  have hlow : 2*(q+r) ≤ c*p^2-c*q^2 := by
    rw [diff p q (by omega)]
    have hl := Nat.mul_le_mul (show 2≤p-q by omega) (show q+r≤p+q by omega)
    exact Nat.le_trans hl (Nat.le_mul_of_pos_left _ hc)
  have hdiv : 2^j ∣ c*((q-r)*(q+r)) := by
    rw [← diff q r (by omega),show c*q^2-c*r^2=2^k-2^j by omega]
    exact Nat.dvd_sub (Nat.pow_dvd_pow 2 (by omega)) (Nat.dvd_refl _)
  have ht : Prime 2 := by
    refine ⟨by decide,?_⟩
    intro d h
    have := Nat.le_of_dvd (by decide : 0<2) h
    have := Nat.pos_of_dvd_of_pos h (by decide : 0<2)
    omega
  have hd := ((cop ht (show ¬2∣c by omega)).pow_left j).dvd_of_dvd_mul_left hdiv
  have half : ∀ a b, 0<a → 0<b → a%4=2 → 2^j ∣ a*b → 2^j ≤ 2*b := by
    intro a b ha hb hm hd
    have hodd : ¬2∣a/2 := by omega
    rw [show a*b=a/2*(2*b) by rw [← Nat.mul_assoc, show a/2*2=a by omega]] at hd
    exact Nat.le_of_dvd (by omega) (((cop ht hodd).pow_left j).dvd_of_dvd_mul_left hd)
  have hbound : 2^j≤2*(q+r) := by
    by_cases h : (q-r)%4=2
    · exact half _ _ (by omega) (by omega) h hd
    rw [Nat.mul_comm] at hd
    have hb := half (q+r) (q-r) (by omega) (by omega) (by omega) hd
    omega
  have := Nat.pow_pos (by decide : 0<2) (n:=i)
  omega

def Lane (n c : Nat) : Prop :=
  c%8=n%8 ∧ c%3≠n%3 ∧ c%9≠0 ∧ c%25≠0

private instance (n c : Nat) : Decidable (Lane n c) := by unfold Lane; infer_instance

def cost (n : Nat) := if n%3=0 then 2 else 1
def fee (n a : Nat) := if Lane n a then 1 else 0
def tally (n a : Nat) : Nat → Nat
  | 0 => 0
  | t+1 => fee n a + tally n (a+1) t

/- A single period certificate. The reserve is the least slack needed for
every prefix, with 24 units also reserved at the period boundary. -/
private def reserve (n a : Nat) : Nat → Nat
  | 0 => 24
  | t+1 => 15*fee n a + reserve n (a+1) t - cost n

private theorem prefix_bound (n a t w : Nat) :
    15*tally n a w ≤ cost n*w + reserve n a t +
      (15*tally n (a+t) (w-t) - (cost n*(w-t)+24)) := by
  induction t generalizing a w with
  | zero =>
    simp only [reserve,Nat.sub_zero,Nat.add_zero]
    omega
  | succ t ih =>
    cases w with
    | zero => simp [tally]
    | succ w =>
      have h := ih (a+1) w
      rw [show a+1+t=a+(t+1) by omega] at h
      rw [tally,reserve,Nat.mul_succ,Nat.succ_sub_succ_eq_sub]
      omega

private theorem lane_period (n a : Nat) : Lane n (a+1800) ↔ Lane n a := by
  unfold Lane
  omega

private theorem tally_period (n w a : Nat) : tally n (a+1800) w = tally n a w := by
  induction w generalizing a with
  | zero => rfl
  | succ w ih =>
    simp only [tally,fee,lane_period,show a+1800+1=a+1+1800 by omega,ih]

set_option maxRecDepth 8192

private theorem data : ∀ i : Fin 12, reserve (2*i.val+1) 0 1800 ≤ 24 := by
  decide +kernel

private theorem reserve_bound {n : Nat} (ho : n%2=1) : reserve n 0 1800 ≤ 24 := by
  have hr : ∀ a t, reserve n a t = reserve (n%24) a t := by
    intro a t
    induction t generalizing a with
    | zero => rfl
    | succ t ih =>
      have he : Lane n a ↔ Lane (n%24) a := by unfold Lane; omega
      have hc : cost n=cost (n%24) := by unfold cost; rw [show n%24%3=n%3 by omega]
      simp only [reserve,fee,he,hc,ih]
  have h := data ⟨n%24/2,by omega⟩
  change reserve (2*(n%24/2)+1) 0 1800 ≤ 24 at h
  rw [show 2*(n%24/2)+1=n%24 by omega] at h
  rw [hr]
  exact h

theorem lane_bound {n : Nat} (ho : n%2=1) (w : Nat) :
    15*tally n 0 w ≤ cost n*w + 24 := by
  induction w using Nat.strongRecOn with
  | ind w ih =>
    have h := prefix_bound n 0 1800 w
    rw [tally_period n (w-1800) 0] at h
    have hr := reserve_bound ho
    have hx : 15*tally n 0 (w-1800) ≤ cost n*(w-1800)+24 := by
      by_cases he : w=0
      · subst w; simp [tally]
      · exact ih _ (by omega)
    omega

private theorem avoidThree (i : Nat) : ¬3∣2^i := by
  have h : Nat.Coprime 3 2 := by decide
  intro hd
  have he := Nat.dvd_gcd (Nat.dvd_refl _) hd
  rw [(h.pow_right i).gcd_eq_one,Nat.dvd_one] at he
  omega

private theorem residue {p n i c : Nat} (hp : Prime p) (hlo : 7<p)
    (hi : 3≤i) (he : n=2^i+c*p^2) (h9 : ¬9∣n-2^i) (h25 : ¬25∣n-2^i) : Lane n c := by
  have h2 : ¬2∣p := by intro h; rcases hp.2 2 h with h|h <;> omega
  have h3 : ¬3∣p := by intro h; rcases hp.2 3 h with h|h <;> omega
  have h8 : p^2%8=1 := by
    rw [Nat.pow_mod]
    have h : p%8=1 ∨ p%8=3 ∨ p%8=5 ∨ p%8=7 := by omega
    rcases h with h|h|h|h <;> rw [h] <;> decide
  have h31 : p^2%3=1 := by
    rw [Nat.pow_mod]
    have h : p%3=1 ∨ p%3=2 := by omega
    rcases h with h|h <;> rw [h] <;> decide
  have hv : 8∣2^i := Nat.pow_dvd_pow 2 hi
  have h81 := Nat.mul_mod c (p^2) 8
  have h32 := Nat.mul_mod c (p^2) 3
  rw [h8,Nat.mul_one,Nat.mod_mod] at h81
  rw [h31,Nat.mul_one,Nat.mod_mod] at h32
  have ha := avoidThree i
  refine ⟨by omega,by omega,?_,?_⟩
  · intro h
    exact h9 (by rw [he,Nat.add_sub_cancel_left]; exact Nat.dvd_trans (Nat.dvd_of_mod_eq_zero h) (Nat.dvd_mul_right _ _))
  · intro h
    exact h25 (by rw [he,Nat.add_sub_cancel_left]; exact Nat.dvd_trans (Nat.dvd_of_mod_eq_zero h) (Nat.dvd_mul_right _ _))

private theorem split_list (l : List Nat) (b : Nat → Bool) :
    l.length = (l.filter b).length + (l.filter (fun i => !(b i))).length := by
  induction l with
  | nil => rfl
  | cons i t ih =>
    cases h : b i <;> simp [h,ih] <;> omega

private def Hit (n i c : Nat) :=
  0<c ∧ Lane n c ∧ ∃ p, p%2=1 ∧ n=2^i+c*p^2

private theorem atMostTwo {n c : Nat} (ho : n%2=1) (l : List Nat)
    (hl : l.Pairwise (· < ·)) (hf : ∀ i ∈ l, Hit n i c) : l.length ≤ 2 := by
  match l with
  | [] | [_] | [_,_] => simp
  | i::j::k::t =>
    obtain ⟨hc,ha,p,hp,hi⟩ := hf i (by simp)
    obtain ⟨_,_,q,hq,hj⟩ := hf j (by simp)
    obtain ⟨_,_,r,hr,hk⟩ := hf k (by simp)
    have hij := (List.pairwise_cons.mp hl).1 j (by simp)
    have hjk := (List.pairwise_cons.mp (List.pairwise_cons.mp hl).2).1 k (by simp)
    have he := ha.1
    exact False.elim (separated hij hjk hc (by omega) hp hq hr hi hj hk)

private theorem count_hits {n : Nat} (ho : n%2=1) (a w : Nat) (l : List Nat)
    (hl : l.Pairwise (· < ·))
    (hf : ∀ i ∈ l, ∃ c, a≤c ∧ c<a+w ∧ Hit n i c) :
    l.length ≤ 2*tally n a w := by
  classical
  induction w generalizing l a with
  | zero =>
    cases l with
    | nil => simp
    | cons i t =>
      obtain ⟨c,hc,hc',_⟩ := hf i (by simp)
      omega
  | succ w ih =>
    let b := fun i => decide (Hit n i a)
    have h1 : (l.filter b).length ≤ 2*fee n a := by
      have h : ∀ i ∈ l.filter b, Hit n i a :=
        fun i hi => of_decide_eq_true (List.mem_filter.mp hi).2
      by_cases he : Lane n a
      · rw [fee,if_pos he,Nat.mul_one]
        exact atMostTwo ho _ (hl.filter _) h
      · cases hq : l.filter b with
        | nil => simp
        | cons i t =>
          have h' := h i (by rw [hq]; simp)
          exact (he h'.2.1).elim
    have h2 := ih (a+1) (l.filter (fun i => !(b i))) (hl.filter _) (by
      intro i hi
      obtain ⟨hi,hb⟩ := List.mem_filter.mp hi
      obtain ⟨c,hc,hu,hh⟩ := hf i hi
      have hne : a≠c := by
        intro he
        subst c
        simp [b,hh] at hb
      exact ⟨c,by omega,by omega,hh⟩)
    rw [tally]
    have := split_list l b
    omega

private def hitBy (n p i : Nat) := decide (p^2∣n-2^i)

private theorem limited {n s w p m : Nat} (hw : Window n s w)
    (hp : Prime p) (h2 : 2<p) (hw1 : 0<w) (hm : ∀ d : Fin m, d.val≠0 → ¬p^2 ∣ 2^d.val-1) :
    s + ((List.range' s w).filter (hitBy n p)).length*m ≤ s+w-1+m := by
  apply packing _ _ _ (by omega)
  · intro i hi
    have := range_mem (List.mem_filter.mp hi).1
    omega
  · apply List.pairwise_filter.mpr
    apply (List.pairwise_lt_range' (s:=s) (n:=w)).imp_of_mem
    intro i j hi hj hij he he'
    have hj' := range_mem hj
    have hl := Nat.lt_of_le_of_lt
      (Nat.pow_le_pow_right (by decide : 0<2) (show j≤s+w-1 by omega)) hw.2
    have h := repeat_dvd hp h2 hij hl (of_decide_eq_true he) (of_decide_eq_true he')
    exact Nat.le_of_not_lt fun hlt => hm ⟨j-i,by omega⟩ (by simp; omega) h

private theorem prime357 (p : Nat) (h : p=3 ∨ p=5 ∨ p=7) : Prime p := by
  refine ⟨by omega,?_⟩
  intro d hd
  have := Nat.le_of_dvd (by omega : 0<p) hd
  have := Nat.pos_of_dvd_of_pos hd (by omega : 0<p)
  have he : d=1 ∨ d=2 ∨ d=3 ∨ d=4 ∨ d=5 ∨ d=6 ∨ d=7 := by omega
  rcases he with he|he|he|he|he|he|he <;> subst d <;> omega

private theorem small_count {n s w : Nat} (hw : Window n s w) (hw1 : 0<w) :
    (let l := List.range' s w
     let u := (l.filter (hitBy n 3)).length
     let v := (l.filter (hitBy n 5)).length
     let z := (l.filter (hitBy n 7)).length
     420*(u+v+z) ≤ 111*w+1149 ∧ (n%3=0 → 420*(u+v+z) ≤ 41*w+799)) := by
  have a := limited (m:=6) hw (prime357 3 (by decide)) (by decide) hw1 (by decide +kernel)
  have b := limited (m:=20) hw (prime357 5 (by decide)) (by decide) hw1 (by decide +kernel)
  have c := limited (m:=21) hw (prime357 7 (by decide)) (by decide) hw1 (by decide +kernel)
  dsimp only
  refine ⟨by omega,?_⟩
  intro h
  have hem : (List.range' s w).filter (hitBy n 3) = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro i hi
    obtain ⟨hi,hd⟩ := List.mem_filter.mp hi
    have hr := range_mem hi
    have hl := Nat.lt_of_le_of_lt
      (Nat.pow_le_pow_right (by decide : 0<2) (show i≤s+w-1 by omega)) hw.2
    have hx : 9∣n-2^i := of_decide_eq_true hd
    have := avoidThree i
    omega
  rw [hem,List.length_nil]
  omega

def Middle (n C i : Nat) := ∃ p, Prime p ∧ 11≤p ∧ C*p^2<n ∧ p^2 ∣ n-2^i

noncomputable def middleIndices (n s w C : Nat) : List Nat := by
  classical
  exact (List.range' s w).filter fun i => decide (Middle n C i)

private theorem union_count (l : List Nat) (a b c d : Nat → Bool) :
    l.length ≤ (l.filter a).length + (l.filter b).length +
      (l.filter c).length + (l.filter d).length +
      (l.filter fun i => !(a i || b i || c i || d i)).length := by
  induction l with
  | nil => simp
  | cons i l ih =>
    cases ha : a i <;> cases hb : b i <;> cases hc : c i <;> cases hd : d i <;>
      simp only [List.filter_cons,ha,hb,hc,hd,Bool.false_or,Bool.true_or,Bool.not_true,
        Bool.not_false,if_true,Bool.false_eq_true,if_false,List.length_cons] <;> omega

private theorem big_hit {n i p C : Nat} (hi : 3≤i) (hu : 2^i<n)
    (hp : Prime p) (h2 : 2<p) (hd : p^2 ∣ n-2^i)
    (ha : ¬ 9∣n-2^i) (hb : ¬ 25∣n-2^i) (hc : ¬ 49∣n-2^i)
    (hm : ¬Middle n C i) :
    ∃ t, 0≤t ∧ t<0+C ∧ Hit n i t := by
  have hodd : ¬2∣p := by intro h; rcases hp.2 2 h with h|h <;> omega
  have h9 : p≠9 := by
    intro h
    subst p
    rcases hp.2 3 (by decide) with h|h <;> omega
  have hlo : 11≤p := by
    by_cases h3 : p=3
    · subst p; exact (ha hd).elim
    by_cases h5 : p=5
    · subst p; exact (hb hd).elim
    by_cases h7 : p=7
    · subst p; exact (hc hd).elim
    omega
  have ht : n≤C*p^2 := Nat.le_of_not_lt (fun h => hm ⟨p,hp,hlo,h,hd⟩)
  obtain ⟨t,he⟩ := hd
  rw [Nat.mul_comm] at he
  have hpos : 0<t := by
    by_cases h : t=0
    · subst t; simp at he; omega
    · omega
  have hl : t<C := by
    apply Nat.lt_of_not_ge
    intro h
    have := Nat.mul_le_mul_right (p^2) h
    have := Nat.pow_pos (by decide : 0<2) (n:=i)
    omega
  have heq : n=2^i+t*p^2 := by omega
  exact ⟨t,by omega,by omega,hpos,residue hp (by omega) hi heq ha hb,p,by omega,heq⟩

/-- The middle primes are counted by exponent, once per affected position.
Both the exponent window and the cofactor threshold are free parameters. -/
theorem obstruction_budget {n s w : Nat} (ho : n%2=1) (hs : 3≤s)
    (hw1 : 0<w) (hn : 2^(s+w-1)<n) (hf : ¬Represented n) (C : Nat) :
    309*w ≤ 420*(middleIndices n s w C).length + 56*C + 2493 ∨
    (n%3=0 ∧ 379*w ≤ 420*(middleIndices n s w C).length + 112*C + 2143) := by
  classical
  have hw : Window n s w := ⟨by omega,hn⟩
  obtain ⟨f,hf'⟩ := blockers ho hw hf
  let a := hitBy n 3
  let b := hitBy n 5
  let c := hitBy n 7
  let d := fun i => decide (Middle n C i)
  let l := (List.range' s w).filter (fun i => !(a i || b i || c i || d i))
  have hbig : l.length ≤ 2*tally n 0 C := by
    apply count_hits ho 0 C l ((List.pairwise_lt_range' (s:=s) (n:=w)).filter _)
    intro i hi
    obtain ⟨hi,h⟩ := List.mem_filter.mp hi
    have hh := range_mem hi
    have hu := Nat.lt_of_le_of_lt
      (Nat.pow_le_pow_right (by decide : 0<2) (show i≤s+w-1 by omega)) hn
    obtain ⟨hp,h2,hd⟩ := hf' i hh.1 hh.2
    simp only [a,b,c,d,hitBy,Bool.not_eq_true',Bool.or_eq_false_iff,decide_eq_false_iff_not] at h
    exact big_hit (by omega) hu hp h2 hd h.1.1.1 h.1.1.2 h.1.2 h.2
  have hall := union_count (List.range' s w) a b c d
  rw [List.length_range'] at hall
  have hsmall := small_count hw hw1
  have hco := lane_bound ho C
  change w ≤ ((List.range' s w).filter (hitBy n 3)).length +
    ((List.range' s w).filter (hitBy n 5)).length +
    ((List.range' s w).filter (hitBy n 7)).length + (middleIndices n s w C).length +
    l.length at hall
  dsimp only at hsmall
  by_cases he : n%3=0
  · rw [cost,if_pos he] at hco
    have h := hsmall.2 he
    exact Or.inr ⟨he,by omega⟩
  · rw [cost,if_neg he] at hco
    exact Or.inl (by omega)

/-- Uniform necessary density with all rounding errors included.
The bound also applies to any initial segment below n. -/
theorem middle_necessary {n L : Nat} (ho : n%2=1) (hl : 4≤L)
    (hn : 2^(L-1)<n) (hf : ¬Represented n) :
    253*L ≤ 420*(middleIndices n 3 (L-3) L).length + 3420 := by
  have h : 2^(3+(L-3)-1)<n := by rwa [Nat.add_sub_of_le (by omega : 3≤L)]
  rcases obstruction_budget ho (by decide : 3≤3) (by omega : 0<L-3) h hf L with h|⟨_,h⟩ <;> omega

theorem half_suffices {n L : Nat} (ho : n%2=1) (hl : 80≤L)
    (hn : 2^(L-1)<n) (hm : 2*(middleIndices n 3 (L-3) L).length ≤ L) :
    Represented n := by
  apply Classical.byContradiction
  intro hf
  have := middle_necessary ho (by omega : 4≤L) hn hf
  omega

theorem third_suffices {n L : Nat} (ho : n%2=1) (hl : 31≤L)
    (hn : 2^(L-1)<n) (hm : 3*(middleIndices n 3 (L-3) L).length ≤ L) :
    Represented n := by
  apply Classical.byContradiction
  intro hf
  have := middle_necessary ho (by omega : 4≤L) hn hf
  omega

/-- Reduction with a variable finite base. The large-n hypothesis is only
needed for the unique binary length L of n. -/
theorem global_of_sparse_middle (B : Nat) (hb : 4≤B)
    (base : ∀ n, n%2=1 → 1<n → n<2^(B-1) → Represented n)
    (large : ∀ n L, n%2=1 → B≤L → 2^(L-1)<n → n<2^L →
      420*(middleIndices n 3 (L-3) L).length + 3420 < 253*L) :
    ∀ n, n%2=1 → 1<n → Represented n := by
  intro n ho hn
  by_cases h : n<2^(B-1)
  · exact base n ho hn h
  let L := n.log2+1
  have hx : 2^(L-1)≤n := Nat.log2_self_le (by omega)
  have hu : n<2^L := Nat.lt_log2_self
  have hl : B≤L := by
    by_cases hh : L≤B-1
    · have := Nat.pow_le_pow_right (by decide : 0<2) hh
      omega
    · omega
  have hd : 2∣2^(L-1) := by
    have := Nat.pow_dvd_pow 2 (show 1≤L-1 by omega)
    simpa only [Nat.pow_one] using this
  have hlt : 2^(L-1)<n := by omega
  apply Classical.byContradiction
  intro hf
  exact Nat.not_lt_of_ge (middle_necessary ho (by omega : 4≤L) hlt hf) (large n L ho hl hlt hu)

#print axioms repeat_dvd
#print axioms blockers
#print axioms lane_bound
#print axioms obstruction_budget
#print axioms middle_necessary
#print axioms half_suffices
#print axioms third_suffices
#print axioms global_of_sparse_middle

end Contribution.CofactorSieve
