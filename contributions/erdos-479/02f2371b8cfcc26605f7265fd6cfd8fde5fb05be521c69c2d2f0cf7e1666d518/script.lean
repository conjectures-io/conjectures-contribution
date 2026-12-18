import Init

/-!
# Prime-power conditions for Erdős 479

Local lifting, a factor-by-factor test and a reduction to unbounded
prime support for the nonexceptional integer parameters.
-/
namespace Contribution.BinaryFixedPoints

def IsPrime (p : Nat) := 1 < p ∧ ∀ d : Nat, d ∣ p → d=1 ∨ d=p

def Sol (k : Int) (n : Nat) := (n : Int) ∣ (2:Int)^n-k

private def prod1 : List Nat → Nat
  | [] => 1
  | x::xs => (x+1)*prod1 xs

private theorem perm_prod {xs ys : List Nat} (h : xs.Perm ys) : prod1 xs=prod1 ys := by
  induction h with
  | nil => rfl
  | cons x h ih => simp only [prod1,ih]
  | swap x y xs => simp only [prod1,Nat.mul_left_comm (y+1) (x+1)]
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

private theorem double_prod {p : Nat} {f : Nat → Nat} {xs : List Nat}
    (h : ∀ i ∈ xs, f i+1=2*(i+1)%p) :
    prod1 (xs.map f)%p = (2^xs.length * prod1 xs)%p := by
  induction xs with
  | nil => simp [prod1]
  | cons x xs ih =>
    have hh := ih (fun i hi => h i (List.mem_cons_of_mem _ hi))
    simp only [List.map_cons,List.length_cons,prod1]
    rw [Nat.mul_mod,h x (by simp),Nat.mod_mod,hh,← Nat.mul_mod,Nat.pow_succ]
    congr 1
    ac_rfl

private theorem cop_prod {p : Nat} (hp : IsPrime p) (xs : List Nat)
    (h : ∀ i ∈ xs, i < p-1) : p.Coprime (prod1 xs) := by
  induction xs with
  | nil => simp [prod1]
  | cons x xs ih =>
    have h0 := h x (by simp)
    rw [prod1]
    apply Nat.Coprime.mul_right _ (ih (fun i hi => h i (List.mem_cons_of_mem _ hi)))
    apply Nat.coprime_iff_gcd_eq_one.mpr
    rcases hp.2 _ (Nat.gcd_dvd_left p (x+1)) with he|he
    · exact he
    · have := Nat.le_of_dvd (Nat.succ_pos x) (Nat.gcd_dvd_right p (x+1))
      omega

/-- Fermat for base two, by permuting the nonzero residues by doubling. -/
theorem fermat_two {p : Nat} (hp : IsPrime p) : 2^p%p=2%p := by
  by_cases h2 : p=2
  · subst p; decide
  have hp1 := hp.1
  have odd : p%2=1 := by
    rcases Nat.mod_two_eq_zero_or_one p with he|he
    · rcases hp.2 2 (Nat.dvd_of_mod_eq_zero he) with ha|ha <;> omega
    · exact he
  let f := fun i : Nat => if 2*(i+1)<p then 2*i+1 else 2*i+1-p
  let xs := List.range (p-1)
  have hmap : (xs.map f).Nodup := by
    unfold xs List.Nodup
    rw [List.pairwise_map]
    apply List.Pairwise.imp_of_mem _ List.pairwise_lt_range
    intro i j _ _ hij
    unfold f
    split <;> split <;> omega
  have he : (xs.map f).Perm xs := by
    apply (List.perm_ext_iff_of_nodup hmap List.nodup_range).mpr
    intro a
    simp only [xs,List.mem_map,List.mem_range]
    constructor
    · rintro ⟨i,hi,rfl⟩
      unfold f
      split <;> omega
    · intro ha
      rcases Nat.mod_two_eq_zero_or_one a with hm|hm
      · refine ⟨(a+p)/2,by omega,?_⟩
        unfold f
        split <;> omega
      · refine ⟨a/2,by omega,?_⟩
        unfold f
        split <;> omega
  have hd : ∀ i ∈ xs, f i+1=2*(i+1)%p := by
    intro i hi
    have := List.mem_range.mp hi
    unfold f
    split
    · rw [Nat.mod_eq_of_lt (by omega : 2*(i+1)<p)]
      omega
    · rw [Nat.mod_eq_sub_mod (by omega : p ≤ 2*(i+1)),Nat.mod_eq_of_lt (by omega)]
      omega
  have hr := double_prod hd
  rw [perm_prod he,show xs.length=p-1 from List.length_range] at hr
  have hc := cop_prod hp xs (fun _ h => List.mem_range.mp h)
  have hsub : p ∣ (2^(p-1)-1)*prod1 xs := by
    rw [Nat.sub_mul,Nat.one_mul]
    have x := Nat.mod_add_div (prod1 xs) p
    have y := Nat.mod_add_div (2^(p-1)*prod1 xs) p
    refine ⟨(2^(p-1)*prod1 xs)/p-(prod1 xs)/p,?_⟩
    rw [Nat.mul_sub]
    omega
  obtain ⟨d,hd'⟩ := hc.dvd_of_dvd_mul_right hsub
  have : 0 < 2^(p-1) := Nat.pow_pos (by decide)
  rw [show 2^p=2+p*(d*2) by
    rw [← Nat.mul_assoc p d,← hd']
    have hpow : 2^p=2^(p-1)*2 := by rw [← Nat.pow_succ,show (p-1).succ=p by omega]
    omega, Nat.add_mul_mod_self_left]

private theorem taylor (x y : Int) (n : Nat) :
    ∃ z : Int, (x+y)^(n+1) = x^(n+1) + ((n:Int)+1)*x^n*y + y^2*z := by
  induction n with
  | zero => exact ⟨0,by simp [Int.pow_one]⟩
  | succ n ih =>
    obtain ⟨z,h⟩ := ih
    refine ⟨((n:Int)+1)*x^n + z*(x+y),?_⟩
    rw [Int.pow_succ (x+y) (n+1),h,Int.pow_succ x (n+1),Int.pow_succ x n,
      Int.natCast_succ]
    grind

theorem gain {p a : Nat} {x y : Int} (hp : 0 < p)
    (h : (p:Int)^(a+1) ∣ x-y) : (p:Int)^(a+2) ∣ x^p-y^p := by
  obtain ⟨c,hc⟩ := h
  have hx : x=y+(p:Int)^(a+1)*c := by omega
  obtain ⟨z,hz⟩ := taylor y ((p:Int)^(a+1)*c) (p-1)
  rw [Nat.sub_add_cancel hp,show ((p-1:Nat):Int)+1=p by omega] at hz
  refine ⟨y^(p-1)*c+(p:Int)^a*c^2*z,?_⟩
  rw [hx,hz,Int.pow_succ (p:Int) (a+1),Int.pow_succ (p:Int) a]
  grind

private theorem mod_iff {p x y : Int} : p ∣ x-y ↔ x%p=y%p := by
  rw [Int.emod_eq_emod_iff_emod_sub_eq_zero,Int.dvd_iff_emod_eq_zero]

private theorem congr_pow {p x y : Int} (h : p ∣ x-y) (n : Nat) :
    p ∣ x^n-y^n := by
  rw [mod_iff] at *
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Int.pow_succ,Int.pow_succ,Int.mul_emod,Int.mul_emod (y^n),ih,h]

theorem fixed_base {p : Nat} (hp : IsPrime p) (m : Nat) :
    (p:Int) ∣ ((2:Int)^m)^p-2^m := by
  have h : (p:Int) ∣ (2:Int)^p-2 := by
    change (p:Int) ∣ ((2:Nat):Int)^p-((2:Nat):Int)
    rw [mod_iff,← Int.natCast_pow,
        ← Int.natCast_emod,← Int.natCast_emod,fermat_two hp]
  rw [← Int.pow_mul,Nat.mul_comm,Int.pow_mul]
  exact congr_pow h m

private theorem lower {p : Int} {a : Nat} {x : Int}
    (h : p^(a+1) ∣ x) : p^a ∣ x := by
  rw [Int.pow_succ] at h
  exact Int.dvd_trans (Int.dvd_mul_right _ _) h

private theorem first {p : Int} {a : Nat} {x : Int}
    (h : p^(a+1) ∣ x) : p ∣ x := by
  rw [Int.pow_succ] at h
  exact Int.dvd_trans (Int.dvd_mul_left _ _) h

private theorem chain {x y z d : Int} (h : d ∣ x-y) (h' : d ∣ y-z) : d ∣ x-z := by
  rw [mod_iff] at *
  exact h.trans h'

private theorem symm_d {x y d : Int} (h : d ∣ x-y) : d ∣ y-x := by
  rw [mod_iff] at *
  exact h.symm

/-- Lifting to higher powers selects at most one fixed point above a
given residue, even for a residue equal to zero. -/
theorem unique {p a : Nat} {x y : Int} (hp : 0<p)
    (hx : (p:Int)^(a+1) ∣ x^p-x) (hy : (p:Int)^(a+1) ∣ y^p-y)
    (h : (p:Int) ∣ x-y) : (p:Int)^(a+1) ∣ x-y := by
  induction a with
  | zero => simpa only [Nat.zero_add,Int.pow_one] using h
  | succ a ih =>
    have hh := ih (lower hx) (lower hy)
    exact chain (symm_d hx) (chain (gain hp hh) hy)

private theorem lift_base {p : Nat} (hp : IsPrime p) (m a : Nat) :
    let x := (2:Int)^(m*p^a)
    (p:Int)^(a+1) ∣ x^p-x ∧ (p:Int) ∣ x-2^m := by
  induction a with
  | zero =>
    simp only [Nat.pow_zero,Nat.mul_one,Nat.zero_add,Int.pow_one]
    exact ⟨fixed_base hp m,by simp⟩
  | succ a ih =>
    obtain ⟨h1,h2⟩ := ih
    rw [Nat.pow_succ p a,← Nat.mul_assoc,Int.pow_mul (a:=2) (n:=m*p^a)]
    exact ⟨gain (Nat.lt_trans (by decide) hp.1) h1,chain (first h1) h2⟩

/-- At p^(a+1) the exponential test needs only modulus p. The
higher-power test depends on k and p, independent of the cofactor m. -/
theorem local_iff {p : Nat} (hp : IsPrime p) (m a : Nat) (k : Int) :
    (p:Int)^(a+1) ∣ (2:Int)^(m*p^(a+1))-k ↔
    (p:Int) ∣ (2:Int)^m-k ∧ (p:Int)^(a+1) ∣ k^p-k := by
  have ⟨hx,h0⟩ := lift_base hp m (a+1)
  have ha := lower hx
  constructor
  · intro h
    exact ⟨chain (symm_d h0) (first h),chain (congr_pow (symm_d h) p) (chain ha h)⟩
  · rintro ⟨h,hk⟩
    exact unique (Nat.lt_trans (by decide) hp.1) ha hk (chain h0 h)

private theorem prime_divisor {n : Nat} (hn : 1<n) :
    ∃ p, IsPrime p ∧ p ∣ n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hh : IsPrime n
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

private theorem strip {p n : Nat} (hp : IsPrime p) (hn : 0<n) (hd : p ∣ n) :
    ∃ m a, n=m*p^(a+1) ∧ ¬ p ∣ m := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    obtain ⟨w,hw⟩ := hd
    have hw' : 0<w := by
      cases w with
      | zero => simp at hw; omega
      | succ => omega
    have hlt : w<n := by
      rw [hw]
      simpa using Nat.mul_lt_mul_of_pos_right hp.1 hw'
    by_cases hh : p ∣ w
    · obtain ⟨m,a,he,hm⟩ := ih w hlt hw' hh
      refine ⟨m,a+1,?_,hm⟩
      rw [hw,he,Nat.pow_succ p (a+1)]
      ac_rfl
    · exact ⟨w,0,by simp [hw,Nat.mul_comm],hh⟩

/-- A divisibility test by prime powers, peeling off a maximal power at each step. -/
private theorem assemble {n D : Nat} (hn : 0<n)
    (h : ∀ p a, IsPrime p → p^(a+1) ∣ n → p^(a+1) ∣ D) : n ∣ D := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h1 : n=1
    · simp [h1]
    obtain ⟨p,hp,hd⟩ := prime_divisor (by omega : 1<n)
    obtain ⟨m,a,he,hm⟩ := strip hp hn hd
    have hp1 := hp.1
    have hpow : 1<p^(a+1) := Nat.lt_of_lt_of_le hp1
      (by simpa using Nat.pow_le_pow_right (by omega : 0<p) (by omega : 1 ≤ a+1))
    have hm0 : 0<m := by
      cases m with
      | zero => simp at he; omega
      | succ => omega
    have hlt : m<n := by
      rw [he]
      simpa using Nat.mul_lt_mul_of_pos_left hpow hm0
    have hc : p.Coprime m := by
      apply Nat.coprime_iff_gcd_eq_one.mpr
      rcases hp.2 _ (Nat.gcd_dvd_left p m) with h'|h'
      · exact h'
      · exact False.elim (hm (h' ▸ Nat.gcd_dvd_right p m))
    have hmd : m ∣ n := ⟨_,he⟩
    have hi := ih m hlt hm0 (fun q b hq hqb => h q b hq (Nat.dvd_trans hqb hmd))
    have hj := h p a hp (by rw [he]; exact Nat.dvd_mul_left _ _)
    rw [he]
    exact (hc.symm.pow_right _).mul_dvd_of_dvd_of_dvd hi hj

theorem solution_iff {n : Nat} (hn : 0<n) (k : Int) :
    Sol k n ↔ ∀ p m a : Nat, IsPrime p → n=m*p^(a+1) →
      (p:Int) ∣ (2:Int)^m-k ∧ (p:Int)^(a+1) ∣ k^p-k := by
  constructor
  · intro h p m a hp he
    apply (local_iff hp m a k).mp
    rw [← he]
    have hd : p^(a+1) ∣ n := by rw [he]; exact Nat.dvd_mul_left _ _
    have hd' := Int.natCast_dvd_natCast.mpr hd
    rw [Int.natCast_pow] at hd'
    exact Int.dvd_trans hd' h
  · intro h
    unfold Sol
    rw [← Int.natAbs_dvd_natAbs,Int.natAbs_natCast]
    apply assemble hn
    intro p a hp hd
    obtain ⟨m,he⟩ := hd
    rw [Nat.mul_comm] at he
    have ht := (local_iff hp m a k).mpr (h p m a hp he)
    rw [← he,← Int.natCast_pow,← Int.natAbs_dvd_natAbs,Int.natAbs_natCast] at ht
    exact ht


/-- Only one test for each distinct prime divisor is needed. -/
theorem maximal_iff {n : Nat} (hn : 0<n) (k : Int) :
    Sol k n ↔ ∀ p m a : Nat, IsPrime p → n=m*p^(a+1) → ¬ p ∣ m →
      (p:Int) ∣ (2:Int)^m-k ∧ (p:Int)^(a+1) ∣ k^p-k := by
  constructor
  · exact fun h p m a hp he _ => (solution_iff hn k).mp h p m a hp he
  intro h
  unfold Sol
  rw [← Int.natAbs_dvd_natAbs,Int.natAbs_natCast]
  apply assemble hn
  intro p a hp hd
  have hp' : p ∣ n := Nat.dvd_trans
    (by rw [Nat.pow_succ]; exact Nat.dvd_mul_left _ _) hd
  obtain ⟨m,b,he,hm⟩ := strip hp hn hp'
  have hc : p.Coprime m := by
    apply Nat.coprime_iff_gcd_eq_one.mpr
    rcases hp.2 _ (Nat.gcd_dvd_left p m) with he'|he'
    · exact he'
    · exact False.elim (hm (he' ▸ Nat.gcd_dvd_right p m))
  have ht := (local_iff hp m b k).mpr (h p m b hp he hm)
  rw [← he,← Int.natCast_pow,← Int.natAbs_dvd_natAbs,Int.natAbs_natCast] at ht
  rw [he] at hd
  exact Nat.dvd_trans ((hc.pow_left _).dvd_of_dvd_mul_left hd) ht

/-- A common multiple for the part supported on primes at most B.
Composite indices are harmless extra factors. -/
def cap (k : Int) : Nat → Nat
  | 0 => 1
  | b+1 => cap k b * (k^(b+2)-k).natAbs

theorem cap_pos {k : Int} (hk : 1 < k.natAbs) (B : Nat) : 0 < cap k B := by
  induction B with
  | zero => exact Nat.zero_lt_one
  | succ b ih =>
    rw [cap]
    apply Nat.mul_pos ih
    apply Int.natAbs_pos.mpr
    intro he
    have heq : k^(b+2)=k := by omega
    have hh := congrArg Int.natAbs heq
    rw [Int.natAbs_pow] at hh
    have h2 : k.natAbs < k.natAbs^2 := by
      simpa only [Nat.pow_two,Nat.mul_one] using
        Nat.mul_lt_mul_of_pos_left hk (by omega : 0<k.natAbs)
    have := Nat.pow_le_pow_right (by omega : 0<k.natAbs) (by omega : 2 ≤ b+2)
    omega

private theorem cap_dvd (k : Int) {B p : Nat} (hp : 1<p) (hb : p ≤ B+1) :
    (k^p-k).natAbs ∣ cap k B := by
  induction B with
  | zero => omega
  | succ b ih =>
    rw [cap]
    by_cases h : p=b+2
    · rw [h]
      exact Nat.dvd_mul_left _ _
    · exact Nat.dvd_trans (ih (by omega)) (Nat.dvd_mul_right _ _)

/-- Any smooth divisor, even one that is not itself a solution,
divides a single number depending only on k and B. -/
theorem smooth_dvd {k : Int} {n d B : Nat} (hn : 0<n) (h : Sol k n)
    (hd : d ∣ n) (hs : ∀ p, IsPrime p → p ∣ d → p ≤ B) : d ∣ cap k B := by
  have hd0 : 0<d := by
    cases d with
    | zero => simp at hd; omega
    | succ => omega
  apply assemble hd0
  intro p a hp hpa
  have h1 : p ∣ d := Nat.dvd_trans
    (by rw [Nat.pow_succ]; exact Nat.dvd_mul_left _ _) hpa
  have hh := hs p hp h1
  obtain ⟨m,he⟩ := Nat.dvd_trans hpa hd
  rw [Nat.mul_comm] at he
  have hv := ((solution_iff hn k).mp h p m a hp he).2
  rw [← Int.natCast_pow,← Int.natAbs_dvd_natAbs,Int.natAbs_natCast] at hv
  exact Nat.dvd_trans hv (cap_dvd k hp.1 (by omega))

def Many (k : Int) : Prop := ∀ L : Nat, ∃ n : Nat, L<n ∧ Sol k n

theorem prime_support_iff {k : Int} (hk : 1 < k.natAbs) :
    Many k ↔ ∀ B : Nat, ∃ n p : Nat, 0<n ∧ Sol k n ∧ IsPrime p ∧ p ∣ n ∧ B<p := by
  constructor
  · intro h B
    obtain ⟨n,hl,hn⟩ := h (cap k B)
    have hn0 : 0<n := by omega
    apply Classical.byContradiction
    intro hnone
    have ht : n ∣ cap k B := by
      apply smooth_dvd hn0 hn (Nat.dvd_refl _)
      intro p hp hd
      exact Nat.le_of_not_lt fun hlt => hnone ⟨n,p,hn0,hn,hp,hd,hlt⟩
    exact Nat.not_lt_of_ge (Nat.le_of_dvd (cap_pos hk B) ht) hl
  · intro h L
    obtain ⟨n,p,hn,he,_,hd,hp⟩ := h L
    exact ⟨n,Nat.lt_of_lt_of_le hp (Nat.le_of_dvd hn hd),he⟩

def PairAbove (n B : Nat) : Prop :=
  ∃ p q : Nat, IsPrime p ∧ IsPrime q ∧ p ≠ q ∧ p ∣ n ∧ q ∣ n ∧ B<p ∧ B<q

def limit (k : Int) (B : Nat) := B + 2^(cap k B) + k.natAbs

/-- A prime past the explicit threshold forces a second large prime
unless the complementary factor m satisfies k = 2^m. -/
theorem second_prime {n p B : Nat} {k : Int} (hk : 1 < k.natAbs)
    (hn : 0<n) (h : Sol k n) (hp : IsPrime p) (hd : p ∣ n)
    (hl : limit k B < p) :
    PairAbove n B ∨ ∃ m a : Nat, n=m*p^(a+1) ∧ 0<m ∧ m ∣ cap k B ∧ k=(2:Int)^m := by
  obtain ⟨m,a,he,hm⟩ := strip hp hn hd
  have hm0 : 0<m := by
    cases m with
    | zero => simp at he; omega
    | succ => omega
  have hmn : m ∣ n := ⟨_,he⟩
  unfold limit at hl
  by_cases ho : PairAbove n B
  · exact Or.inl ho
  right
  have hcap : m ∣ cap k B := by
    apply smooth_dvd hn h hmn
    intro q hq hdm
    apply Nat.le_of_not_lt
    intro hbig
    have hne : p ≠ q := fun h' => hm (h' ▸ hdm)
    exact ho ⟨p,q,hp,hq,hne,hd,Nat.dvd_trans hdm hmn,
      Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)) hl,hbig⟩
  refine ⟨m,a,he,hm0,hcap,?_⟩
  have hb := Nat.le_of_dvd (cap_pos hk B) hcap
  have hmle := Nat.pow_le_pow_right (by decide : 0<2) hb
  have hlocal := ((solution_iff hn k).mp h p m a hp he).1
  rw [← Int.natAbs_dvd_natAbs,Int.natAbs_natCast] at hlocal
  have hcast : (2:Int)^m = ((2^m : Nat):Int) := (Int.natCast_pow _ _).symm
  apply Classical.byContradiction
  intro hne
  have hpos : 0 < ((2:Int)^m-k).natAbs := Int.natAbs_pos.mpr (by omega)
  have hle := Nat.le_trans (Nat.le_of_dvd hpos hlocal) (Int.natAbs_sub_le _ _)
  rw [hcast,Int.natAbs_natCast] at hle
  exact Nat.not_lt_of_ge (Nat.le_trans hle (Nat.add_le_add_right
    (Nat.le_trans hmle (Nat.le_add_left _ _)) _)) hl

/-- Explicit divisibility certificate for the part of the search with
at most one distinct prime above B. -/
theorem one_large_dvd {k : Int} (hk : 1 < k.natAbs)
    (hpow : ∀ m : Nat, 0<m → k ≠ (2:Int)^m)
    {n B : Nat} (hn : 0<n) (h : Sol k n) (hs : ¬ PairAbove n B) :
    n ∣ cap k (limit k B) := by
  apply smooth_dvd hn h (Nat.dvd_refl _)
  intro p hp hd
  apply Nat.le_of_not_lt
  intro hl
  obtain ⟨m,_,_,hm,_,he⟩ := (second_prime hk hn h hp hd hl).resolve_left hs
  exact hpow m hm he

theorem two_large_iff {k : Int} (hk : 1 < k.natAbs)
    (hpow : ∀ m : Nat, 0<m → k ≠ (2:Int)^m) :
    Many k ↔ ∀ B : Nat, ∃ n, 0<n ∧ Sol k n ∧ PairAbove n B := by
  constructor
  · intro h B
    obtain ⟨n,p,hn,hs,hp,hd,hl⟩ := (prime_support_iff hk).mp h (limit k B)
    refine ⟨n,hn,hs,?_⟩
    rcases second_prime hk hn hs hp hd hl with hh|⟨m,_,_,hm,_,he⟩
    · exact hh
    · exact False.elim (hpow m hm he)
  · intro h L
    obtain ⟨n,hn,hs,p,_,_,_,_,hd,_,hl,_⟩ := h L
    exact ⟨n,Nat.lt_of_lt_of_le hl (Nat.le_of_dvd hn hd),hs⟩

/-- A direct specialization for the parameter 3. -/
theorem three_iff : Many 3 ↔ ∀ B : Nat, ∃ n, 0<n ∧ Sol 3 n ∧ PairAbove n B := by
  apply two_large_iff (by decide)
  intro m hm he
  have hd : (2:Int) ∣ (2:Int)^m := by
    rw [show m=(m-1)+1 by omega,Int.pow_succ]
    exact Int.dvd_mul_left _ _
  rw [← he] at hd
  contradiction

/-- Bounded-depth modular squaring for checking individual witnesses. -/
def residue (d : Nat) : Nat → Nat → Nat
  | 0, _ => 1%d
  | b+1, n => ((residue d b (n/2))^2*(2^(n%2)%d))%d

theorem residue_spec (d b n : Nat) (hb : n < 2^b) :
    2^n%d = residue d b n := by
  induction b generalizing n with
  | zero =>
    rw [Nat.pow_zero] at hb
    rw [show n=0 by omega,Nat.pow_zero,residue]
  | succ b ih =>
    rw [Nat.pow_succ] at hb
    have hh := ih (n/2) (by omega)
    rw [residue,← hh]
    calc
      _ = (2^((n/2)*2+n%2))%d := by rw [show n/2*2+n%2=n by omega]
      _ = _ := by
        rw [Nat.pow_add,Nat.pow_mul,Nat.mul_mod,Nat.pow_mod (2^(n/2)),← Nat.mul_mod]
        conv => rhs; rw [Nat.mul_mod,Nat.mod_mod]
        rw [Nat.mul_mod]

theorem check_positive {k n b : Nat} (hb : n < 2^b)
    (h : residue n b n = k%n) : Sol (k:Int) n := by
  unfold Sol
  rw [mod_iff]
  change ((2:Nat):Int)^n%(n:Int)=(k:Int)%(n:Int)
  rw [← Int.natCast_pow,← Int.natCast_emod,← Int.natCast_emod,residue_spec n b n hb,h]

/-- Known nontrivial witness. No minimality is asserted. -/
theorem three_example : Sol 3 4700063497 := by
  exact check_positive (k:=3) (b:=33) (by decide) (by decide +kernel)

end Contribution.BinaryFixedPoints

#print axioms Contribution.BinaryFixedPoints.local_iff
#print axioms Contribution.BinaryFixedPoints.solution_iff
#print axioms Contribution.BinaryFixedPoints.maximal_iff
#print axioms Contribution.BinaryFixedPoints.smooth_dvd
#print axioms Contribution.BinaryFixedPoints.second_prime
#print axioms Contribution.BinaryFixedPoints.one_large_dvd
#print axioms Contribution.BinaryFixedPoints.two_large_iff
#print axioms Contribution.BinaryFixedPoints.three_iff
#print axioms Contribution.BinaryFixedPoints.three_example
