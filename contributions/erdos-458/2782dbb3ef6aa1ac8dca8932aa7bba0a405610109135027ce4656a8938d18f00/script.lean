import Init

/-!
# Erdős 458. LCM growth across a prime gap

At most three prime-power events in a short gap above 256 give an
exact obstruction at exponents 2, 3 and 5. No bound on the number
of events is required for the implication from that triple to failure.
-/
namespace Contribution.GapProduct

def Prime (p : Nat) := 1 < p ∧ ∀ d : Nat, d ∣ p → d=1 ∨ d=p

def L : Nat → Nat
  | 0 => 1
  | n+1 => Nat.lcm (L n) (n+1)

theorem pos (n : Nat) : 0 < L n := by
  induction n with
  | zero => decide
  | succ n ih => exact Nat.lcm_pos ih (Nat.succ_pos _)

theorem universal (n M : Nat) : L n ∣ M ↔ ∀ d : Nat, 0<d → d ≤ n → d ∣ M := by
  induction n with
  | zero => simp [L]; intro d h h'; omega
  | succ n ih =>
    rw [L]
    constructor
    · intro h d hd hb
      by_cases he : d=n+1
      · rw [he]; exact Nat.dvd_trans (Nat.dvd_lcm_right _ _) h
      · exact ih.mp (Nat.dvd_trans (Nat.dvd_lcm_left _ _) h) d hd (by omega)
    · intro h
      exact Nat.lcm_dvd (ih.mpr (fun d hd hb => h d hd (by omega))) (h _ (by omega) (by omega))

theorem included {d n : Nat} (hd : 0<d) (hle : d ≤ n) : d ∣ L n :=
  (universal _ _).mp (Nat.dvd_refl _) d hd hle

theorem monotone {m n : Nat} (h : m ≤ n) : L m ∣ L n :=
  (universal _ _).mpr fun _ hd hb => included hd (Nat.le_trans hb h)

private theorem cop {p d : Nat} (hp : Prime p) (h : ¬ p ∣ d) : p.Coprime d := by
  apply Nat.coprime_iff_gcd_eq_one.mpr
  rcases hp.2 _ (Nat.gcd_dvd_left p d) with he|he
  · exact he
  · exact False.elim (h (he ▸ Nat.gcd_dvd_right p d))

/-- No prime power enters the lcm before its own index. -/
theorem missing {r e n : Nat} (hr : Prime r) (h : n < r^e) (he : 0<e) :
    ¬ r^e ∣ L n := by
  intro hd
  have hr1 := hr.1
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : e ≠ 0)
  change n<r^(j+1) at h
  have hrl : r ∣ L n := Nat.dvd_trans
    (by rw [Nat.pow_succ]; exact Nat.dvd_mul_left _ _) hd
  obtain ⟨b,hb⟩ := hrl
  have hsmall : L n ∣ b := by
    apply (universal n b).mpr
    intro d hd0 hdle
    obtain ⟨t,ht⟩ := included hd0 hdle
    have hrt : r ∣ t := by
      apply Classical.byContradiction
      intro hnt
      rw [ht] at hd
      have hh := ((cop hr hnt).pow_left (j+1)).dvd_of_dvd_mul_right hd
      have := Nat.le_of_dvd hd0 hh
      omega
    obtain ⟨w,hw⟩ := hrt
    refine ⟨w,Nat.eq_of_mul_eq_mul_left (by omega : 0<r) ?_⟩
    rw [← hb,ht,hw,Nat.mul_left_comm]
  have hz := pos n
  have hb0 : 0<b := by
    cases b with
    | zero => simp at hb; omega
    | succ => omega
  have hgt := Nat.mul_lt_mul_of_pos_right hr.1 hb0
  rw [Nat.one_mul,← hb] at hgt
  exact Nat.not_lt_of_ge (Nat.le_of_dvd hb0 hsmall) hgt

def Event (p q r e : Nat) := Prime r ∧ 2 ≤ e ∧ p < r^e ∧ r^e < q
def Cross (p q r : Nat) := ∃ e, Event p q r e
def Fails (p q : Nat) := p*L p ≤ L (q-1)
def Triple (p q : Nat) :=
  (∃ x, Event p q x 2) ∧ (∃ y, Event p q y 3) ∧ ∃ z, Event p q z 5

def Clear (p q : Nat) := ∀ r, p<r → r<q → ¬ Prime r

theorem enters {p q r R : Nat} (hr : Cross p q r) (he : L (q-1) = L p*R) : r ∣ R := by
  obtain ⟨e,hpr,he2,h1,h2⟩ := hr
  have hv := included (Nat.pow_pos (by have := hpr.1; omega : 0<r))
    (show r^e ≤ q-1 from by omega)
  rw [he] at hv
  apply Classical.byContradiction
  intro hn
  exact missing hpr h1 (by omega) (((cop hpr hn).pow_left e).dvd_of_dvd_mul_right hv)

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

private theorem strip {p n : Nat} (hp : Prime p) (hn : 0<n) (hd : p ∣ n) :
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

/- Elementary reconstruction from prime powers. -/
private theorem assemble {n D : Nat} (hn : 0<n)
    (h : ∀ p a, Prime p → p^(a+1) ∣ n → p^(a+1) ∣ D) : n ∣ D := by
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


/-- The quotient has the universal property of the LCM of the crossed
bases. This works for all prime-free open intervals with q ≤ 2p. -/
theorem quotient_test {p q R : Nat} (hgap : Clear p q) (hd : q ≤ 2*p)
    (he : L (q-1)=L p*R) (M : Nat) :
    R ∣ M ↔ ∀ r, Cross p q r → r ∣ M := by
  constructor
  · exact fun h _ hr => Nat.dvd_trans (enters hr he) h
  intro h
  apply Nat.dvd_of_mul_dvd_mul_left (pos p)
  rw [← he]
  apply (universal _ _).mpr
  intro d hd0 hdl
  apply assemble hd0
  intro r a hr hv
  have hr1 := hr.1
  have h1 := Nat.le_of_dvd hd0 hv
  by_cases h2 : r^(a+1) ≤ p
  · exact Nat.dvd_trans (included (Nat.pow_pos (by omega : 0<r)) h2) (Nat.dvd_mul_right _ _)
  have h3 : r^(a+1)<q := by omega
  have ha : 2 ≤ a+1 := by
    by_cases hz : a=0
    · rw [hz,Nat.zero_add,Nat.pow_one] at h2 h3
      exact False.elim (hgap r (by omega) h3 hr)
    · omega
  have h4 := h r ⟨a+1,hr,ha,by omega,h3⟩
  have h5 : r^a ≤ p := by
    rw [Nat.pow_succ] at h3
    have := Nat.mul_le_mul_left (r^a) hr1
    omega
  rw [Nat.pow_succ]
  exact Nat.mul_dvd_mul (included (Nat.pow_pos (by omega : 0<r)) h5) h4

theorem fails_iff {p q : Nat} (hgap : Clear p q) (hpq : p<q) (hd : q ≤ 2*p) :
    Fails p q ↔ ∀ M, 0<M → (∀ r, Cross p q r → r ∣ M) → p ≤ M := by
  obtain ⟨R,he⟩ := monotone (by omega : p ≤ q-1)
  have hp := pos p
  have hq := pos (q-1)
  have hr : 0<R := by
    cases R with
    | zero => simp at he; omega
    | succ => omega
  unfold Fails
  rw [he,Nat.mul_comm p,Nat.mul_le_mul_left_iff hp]
  exact ⟨fun hl M hM hc => Nat.le_trans hl (Nat.le_of_dvd hM
    ((quotient_test hgap hd he M).mpr hc)),
    fun h => h R hr ((quotient_test hgap hd he R).mp (Nat.dvd_refl _))⟩

private theorem distinct_base {p q r a b : Nat} (hd : q ≤ 2*p)
    (ha : Event p q r a) (hb : Event p q r b) (hlt : a<b) : False := by
  have h1 := ha.1.1
  have h2 := ha.2.2.1
  have h3 := hb.2.2.2
  have he := Nat.pow_le_pow_right (by omega : 0<r) (show a+1≤b from hlt)
  rw [Nat.pow_succ] at he
  have := Nat.mul_le_mul_left (r^a) h1
  omega

private theorem cop_primes {x y : Nat} (hx : Prime x) (hy : Prime y) (hne : x≠y) :
    x.Coprime y := by
  apply cop hx
  intro hd
  rcases hy.2 x hd with h|h
  · have := hx.1; omega
  · exact hne h

/-- Square, cube and fifth power force failure, even with other events. -/
theorem triple_forces {p q : Nat} (hd : q ≤ 2*p) (h : Triple p q) : Fails p q := by
  obtain ⟨⟨x,hx⟩,⟨y,hy⟩,⟨z,hz⟩⟩ := h
  have hxy := cop_primes hx.1 hy.1 (by
    intro he; subst y; exact distinct_base hd hx hy (by decide))
  have hxz := cop_primes hx.1 hz.1 (by
    intro he; subst z; exact distinct_base hd hx hz (by decide))
  have hyz := cop_primes hy.1 hz.1 (by
    intro he; subst z; exact distinct_base hd hy hz (by decide))
  have hq := hx.2.2
  obtain ⟨R,he⟩ := monotone (by omega : p ≤ q-1)
  have hr : x*y*z ∣ R := (hxz.mul_left hyz).mul_dvd_of_dvd_of_dvd
    (hxy.mul_dvd_of_dvd_of_dvd (enters ⟨2,hx⟩ he) (enters ⟨3,hy⟩ he)) (enters ⟨5,hz⟩ he)
  have hr0 : 0<R := by
    have := pos (q-1)
    cases R with
    | zero => simp at he; omega
    | succ => omega
  have hxy0 : p ≤ x*y*z := by
    have h1 := Nat.pow_le_pow_left (Nat.le_of_lt hx.2.2.1) 15
    have h2 := Nat.pow_le_pow_left (Nat.le_of_lt hy.2.2.1) 10
    have h3 := Nat.pow_le_pow_left (Nat.le_of_lt hz.2.2.1) 6
    have hh := Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3
    rw [← Nat.pow_add,← Nat.pow_add,← Nat.pow_mul,← Nat.pow_mul,← Nat.pow_mul] at hh
    change p^31 ≤ x^30*y^30*z^30 at hh
    rw [← Nat.mul_pow,← Nat.mul_pow] at hh
    apply Nat.le_of_not_lt
    intro ht
    have hgt := Nat.pow_lt_pow_left ht (by decide : 30 ≠ 0)
    have := Nat.pow_le_pow_right (by omega : 0<p) (by decide : 30≤31)
    omega
  unfold Fails
  rw [he,Nat.mul_comm p]
  exact Nat.mul_le_mul_left _ (Nat.le_trans hxy0 (Nat.le_of_dvd hr0 hr))

def Short (p q : Nat) := (q-p)^2 ≤ 4*p

private theorem spaced {x y d : Nat} (hx : 1 < x) (h : x<y) (hd : 2 ≤ d) :
    4*x^d ≤ (y^d-x^d)^2 := by
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le hd
  rw [hk,Nat.pow_add,Nat.pow_add y]
  have he : x^k ≤ y^k := Nat.pow_le_pow_left (by omega) k
  have hu := Nat.mul_le_mul (Nat.pow_le_pow_left (show x+1 ≤ y from h) 2) he
  have hlow : 2*x*x^k ≤ y^2*y^k - x^2*x^k := by
    have h1 : x^2*x^k + 2*x*x^k ≤ (x+1)^2*x^k := by
      have ha : (x+1)^2*x^k = x^2*x^k + 2*x*x^k + x^k := by grind
      omega
    omega
  have hsq := Nat.pow_le_pow_left hlow 2
  rw [Nat.mul_pow,Nat.mul_pow 2 x] at hsq
  have hkk := Nat.pow_le_pow_right (Nat.pow_pos (n:=k) (by omega : 0<x)) (by decide : 1≤2)
  rw [Nat.pow_one] at hkk
  rw [← Nat.mul_assoc]
  exact Nat.le_trans (Nat.mul_le_mul_left _ hkk) hsq

private theorem no_twice {p q x y d : Nat} (hs : Short p q)
    (hx : 1<x) (hy : 1<y) (hd : 2≤d)
    (ha : p<x^d ∧ x^d<q) (hb : p<y^d ∧ y^d<q) : x=y := by
  unfold Short at hs
  rcases Nat.lt_trichotomy x y with h|h|h
  · have h1 := spaced hx h hd
    have h2 := Nat.pow_le_pow_left (by omega : y^d-x^d ≤ q-p) 2
    omega
  · exact h
  · have h1 := spaced hy h hd
    have h2 := Nat.pow_le_pow_left (by omega : x^d-y^d ≤ q-p) 2
    omega

theorem no_common_degree {p q x y a b d : Nat} (hs : Short p q)
    (hx : Event p q x a) (hy : Event p q y b) (hne : x≠y)
    (hd : 2≤d) (ha : d ∣ a) (hb : d ∣ b) : False := by
  obtain ⟨i,hi⟩ := ha
  obtain ⟨j,hj⟩ := hb
  rw [Nat.mul_comm] at hi hj
  have h1 := hx.1.1
  have h2 := hy.1.1
  have hi1 : 0<i := by
    have := hx.2.1
    cases i with
    | zero => simp at hi; omega
    | succ => omega
  have hj1 : 0<j := by
    have := hy.2.1
    cases j with
    | zero => simp at hj; omega
    | succ => omega
  have hx' : 1<x^i := by
    simpa using (Nat.pow_lt_pow_iff_right h1).mpr hi1
  have hy' : 1<y^j := by
    simpa using (Nat.pow_lt_pow_iff_right h2).mpr hj1
  have he := no_twice hs hx' hy' hd (by rw [← Nat.pow_mul,← hi]; exact hx.2.2)
    (by rw [← Nat.pow_mul,← hj]; exact hy.2.2)
  have hc := (cop_primes hx.1 hy.1 hne).pow_right j
  have hv : x ∣ y^j := by
    rw [← he]
    rw [show i=i-1+1 by omega,Nat.pow_succ]
    exact Nat.dvd_mul_left _ _
  have := Nat.dvd_gcd (Nat.dvd_refl _) hv
  rw [hc.gcd_eq_one,Nat.dvd_one] at this
  omega

theorem different {p q x y a b : Nat} (hs : Short p q)
    (hx : Event p q x a) (hy : Event p q y b) (hne : x≠y) : a≠b := by
  intro he
  subst b
  exact no_common_degree hs hx hy hne hx.2.1 (Nat.dvd_refl _) (Nat.dvd_refl _)

private theorem short_ratio {p q : Nat} (hp : 256 ≤ p) (hs : Short p q) : 8*q≤9*p := by
  unfold Short at hs
  have h1 := Nat.mul_le_mul_left 64 hs
  have h2 := Nat.mul_le_mul_right p hp
  have h3 : (8*(q-p))^2 ≤ p^2 := by
    rw [Nat.mul_pow,Nat.pow_two p]
    omega
  by_cases hh : p < 8*(q-p)
  · have := Nat.pow_lt_pow_left hh (by decide : 2≠0)
    omega
  · omega

private theorem slack {p q m : Nat} (hp : 256 ≤ p) (hs : Short p q)
    (hm : m≤41) : q^m < p^(m+1) := by
  have h1 : 9^m < 8^m*256 := by
    have ht : ∀ i : Fin 42, 9^i.val < 8^i.val*256 := by decide +kernel
    exact ht ⟨m,by omega⟩
  have h2 := Nat.pow_le_pow_left (short_ratio hp hs) m
  rw [Nat.mul_pow,Nat.mul_pow] at h2
  have h3 := Nat.mul_lt_mul_of_pos_right
    (Nat.lt_of_lt_of_le h1 (Nat.mul_le_mul_left _ hp)) (Nat.pow_pos (n:=m) (by omega : 0<p))
  rw [Nat.mul_assoc (8^m),← Nat.pow_succ'] at h3
  exact Nat.lt_of_mul_lt_mul_left (Nat.lt_of_le_of_lt h2 h3)

private theorem small237 {p q x y z : Nat} (hp : 256≤p) (hs : Short p q)
    (hx : x^2≤q) (hy : y^3≤q) (hz : z^7≤q) : x*y*z<p := by
  have he := Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_left hx 21)
    (Nat.pow_le_pow_left hy 14)) (Nat.pow_le_pow_left hz 6)
  rw [← Nat.pow_add,← Nat.pow_add,← Nat.pow_mul,← Nat.pow_mul,← Nat.pow_mul] at he
  change x^42*y^42*z^42 ≤ q^41 at he
  rw [← Nat.mul_pow,← Nat.mul_pow] at he
  have hh := Nat.lt_of_le_of_lt he (slack hp hs (by decide : 41≤41))
  apply Nat.lt_of_not_ge
  exact fun h => Nat.not_lt_of_ge (Nat.pow_le_pow_left h 42) hh

private theorem small344 {p q x y z : Nat} (hp : 256≤p) (hs : Short p q)
    (hx : x^3≤q) (hy : y^4≤q) (hz : z^4≤q) : x*y*z<p := by
  have he := Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_left hx 4)
    (Nat.pow_le_pow_left hy 3)) (Nat.pow_le_pow_left hz 3)
  rw [← Nat.pow_add,← Nat.pow_add,← Nat.pow_mul,← Nat.pow_mul,← Nat.pow_mul] at he
  change x^12*y^12*z^12 ≤ q^10 at he
  rw [← Nat.mul_pow,← Nat.mul_pow] at he
  have hh := Nat.lt_of_le_of_lt he (slack hp hs (by decide : 10≤41))
  have hl := Nat.pow_le_pow_right (by omega : 0<p) (by decide : 11≤12)
  apply Nat.lt_of_not_ge
  exact fun h => Nat.not_lt_of_ge (Nat.le_trans hl (Nat.pow_le_pow_left h 12)) hh

private theorem weaken {p q x a b : Nat} (h : Event p q x a) (hb : b≤a) :
    x^b≤q := Nat.le_trans (Nat.pow_le_pow_right (by have := h.1.1; omega : 0<x) hb)
      (Nat.le_of_lt h.2.2.2)

private theorem small_two {p q x y : Nat} (hp : 256≤p) (hs : Short p q) (hpq : p<q)
    (hx : Cross p q x) (hy : Cross p q y) (hne : x≠y) : x*y<p := by
  obtain ⟨a,ha⟩ := hx
  obtain ⟨b,hb⟩ := hy
  have he := different hs ha hb hne
  have ha2 := ha.2.1
  have hb2 := hb.2.1
  have h1 : 1^7≤q := by simp; omega
  by_cases ht : a<b
  · simpa using small237 hp hs (weaken ha ha2) (weaken hb (by omega : 3≤b)) h1
  · simpa [Nat.mul_comm] using small237 hp hs (weaken hb hb2) (weaken ha (by omega : 3≤a)) h1

private theorem sorted_three {p q x y z a b c : Nat} (hp : 256 ≤ p) (hs : Short p q)
    (hx : Event p q x a) (hy : Event p q y b) (hz : Event p q z c)
    (hxy : x≠y) (hxz : x≠z) (hab : a<b) (hbc : b<c)
    (hbig : p ≤ x*y*z) : Triple p q := by
  have ha := hx.2.1
  by_cases h : a=2
  · subst a
    have ho : ¬ 2 ∣ b := fun hv => no_common_degree hs hx hy hxy
      (by decide : 2≤2) (Nat.dvd_refl _) hv
    have ht : ¬ 2 ∣ c := fun hv => no_common_degree hs hx hz hxz
      (by decide : 2≤2) (Nat.dvd_refl _) hv
    by_cases hl : 7≤c
    · have hlt := small237 hp hs (weaken hx ha) (weaken hy (by omega : 3≤b)) (weaken hz hl)
      omega
    have h3 : b=3 := by omega
    have h5 : c=5 := by omega
    subst b; subst c
    exact ⟨⟨x,hx⟩,⟨y,hy⟩,⟨z,hz⟩⟩
  · have hlt := small344 hp hs (weaken hx (by omega : 3≤a)) (weaken hy (by omega : 4≤b))
      (weaken hz (by omega : 4≤c))
    omega

theorem three_large {p q x y z : Nat} (hp : 256 ≤ p) (hs : Short p q)
    (hx : Cross p q x) (hy : Cross p q y) (hz : Cross p q z)
    (hxy : x≠y) (hxz : x≠z) (hyz : y≠z) (hbig : p ≤ x*y*z) : Triple p q := by
  obtain ⟨a,ha⟩ := hx
  obtain ⟨b,hb⟩ := hy
  obtain ⟨c,hc⟩ := hz
  have hab := different hs ha hb hxy
  have hac := different hs ha hc hxz
  have hbc := different hs hb hc hyz
  have cases' : (a<b ∧ b<c) ∨ (a<c ∧ c<b) ∨ (b<a ∧ a<c) ∨ (b<c ∧ c<a) ∨
      (c<a ∧ a<b) ∨ (c<b ∧ b<a) := by omega
  rcases cases' with h|h|h|h|h|h
  · exact sorted_three hp hs ha hb hc hxy hxz h.1 h.2 hbig
  · exact sorted_three hp hs ha hc hb hxz hxy h.1 h.2
      (by rw [show x*z*y=x*y*z by ac_rfl]; exact hbig)
  · exact sorted_three hp hs hb ha hc hxy.symm hyz h.1 h.2
      (by rw [show y*x*z=x*y*z by ac_rfl]; exact hbig)
  · exact sorted_three hp hs hb hc ha hyz hxy.symm h.1 h.2
      (by rw [show y*z*x=x*y*z by ac_rfl]; exact hbig)
  · exact sorted_three hp hs hc ha hb hxz.symm hyz.symm h.1 h.2
      (by rw [show z*x*y=x*y*z by ac_rfl]; exact hbig)
  · exact sorted_three hp hs hc hb ha hyz.symm hxz.symm h.1 h.2
      (by rw [show z*y*x=x*y*z by ac_rfl]; exact hbig)

def Four (p q : Nat) :=
  ∃ x y z w : Nat, Cross p q x ∧ Cross p q y ∧ Cross p q z ∧ Cross p q w ∧
    x≠y ∧ x≠z ∧ y≠z ∧ x≠w ∧ y≠w ∧ z≠w

private theorem another {p q M : Nat} (hgap : Clear p q) (hpq : p<q) (hd : q≤2*p)
    (hf : Fails p q) (hm : 0<M) (hl : M<p) : ∃ r, Cross p q r ∧ ¬ r ∣ M := by
  apply Classical.byContradiction
  intro hnone
  apply Nat.not_lt_of_ge ((fails_iff hgap hpq hd).mp hf M hm _) hl
  exact fun r hr => Classical.byContradiction (fun hn => hnone ⟨r,hr,hn⟩)

private theorem cross_bounds {p q x : Nat} (hp : 256≤p) (hd : q≤2*p)
    (hx : Cross p q x) : 0<x ∧ x<p := by
  obtain ⟨a,ha⟩ := hx
  have := ha.1.1
  have hq := weaken ha ha.2.1
  by_cases hl : p≤x
  · have h1 := Nat.pow_le_pow_left hl 2
    rw [Nat.pow_two p] at h1
    have := Nat.mul_le_mul_right p hp
    omega
  · omega

/-- Complete list of alternatives needed by a solver in a short gap. -/
theorem dichotomy {p q : Nat} (hp : 256≤p) (hpq : p<q) (hs : Short p q)
    (hgap : Clear p q) (hf : Fails p q) : Triple p q ∨ Four p q := by
  have hd : q≤2*p := by have := short_ratio hp hs; omega
  obtain ⟨x,hx,_⟩ := another hgap hpq hd hf (by decide : 0<1) (by omega)
  obtain ⟨hx0,hxl⟩ := cross_bounds hp hd hx
  obtain ⟨y,hy,hy'⟩ := another hgap hpq hd hf hx0 hxl
  have hxy : x≠y := by intro h; subst y; exact hy' (Nat.dvd_refl _)
  have hy0 := (cross_bounds hp hd hy).1
  obtain ⟨z,hz,hz'⟩ := another hgap hpq hd hf (Nat.mul_pos hx0 hy0) (small_two hp hs hpq hx hy hxy)
  have hxz : x≠z := by intro h; subst z; exact hz' (Nat.dvd_mul_right _ _)
  have hyz : y≠z := by intro h; subst z; exact hz' (Nat.dvd_mul_left _ _)
  have hz0 := (cross_bounds hp hd hz).1
  by_cases hh : p≤x*y*z
  · exact Or.inl (three_large hp hs hx hy hz hxy hxz hyz hh)
  obtain ⟨w,hw,hw'⟩ := another hgap hpq hd hf (Nat.mul_pos (Nat.mul_pos hx0 hy0) hz0) (by omega)
  right
  refine ⟨x,y,z,w,hx,hy,hz,hw,hxy,hxz,hyz,?_,?_,?_⟩
  · intro h; subst w; exact hw' (Nat.dvd_trans (Nat.dvd_mul_right _ _) (Nat.dvd_mul_right _ _))
  · intro h; subst w; exact hw' (Nat.dvd_trans (Nat.dvd_mul_left _ _) (Nat.dvd_mul_right _ _))
  · intro h; subst w; exact hw' (Nat.dvd_mul_left _ _)

theorem short_gap_iff {p q : Nat} (hp : 256≤p) (hpq : p<q) (hs : Short p q)
    (hgap : Clear p q) (hf : ¬ Four p q) : Fails p q ↔ Triple p q :=
  ⟨fun h => (dichotomy hp hpq hs hgap h).resolve_right hf,
    triple_forces (by have := short_ratio hp hs; omega)⟩

/- Finite separation certificates. Each active slot provides a center r.
All lower and higher bases are rejected by monotonicity. -/
private def goodCenter (u a r : Nat) : Bool :=
  decide (4*u ≤ (u-(r-1)^a)^2 ∧ 4*u ≤ ((r+1)^a-u)^2 ∧
    (r^a=u ∨ 4*u ≤ (u-r^a)^2 ∨ 4*u ≤ (r^a-u)^2 ∨
      (2 < r ∧ 2 ∣ r) ∨ (3 < r ∧ 3 ∣ r)))

private theorem center_sound {p q x y b a r : Nat} (hs : Short p q)
    (hx : Event p q x b) (hy : Event p q y a) (hne : x≠y)
    (h : goodCenter (x^b) a r = true) : False := by
  have hu := hx.2.2
  have hv := hy.2.2
  have h1 : (x^b-y^a)^2 < 4*x^b := by
    have := Nat.pow_le_pow_left (by omega : x^b-y^a ≤ q-p) 2
    unfold Short at hs
    omega
  have h2 : (y^a-x^b)^2 < 4*x^b := by
    have := Nat.pow_le_pow_left (by omega : y^a-x^b ≤ q-p) 2
    unfold Short at hs
    omega
  unfold goodCenter at h
  obtain ⟨hlo,hhi,hc⟩ := of_decide_eq_true h
  have hr : y=r := by
    rcases Nat.lt_trichotomy y r with hlt|he|hgt
    · have := Nat.pow_le_pow_left (by omega : y≤r-1) a
      have := Nat.pow_le_pow_left (by omega : x^b-(r-1)^a≤x^b-y^a) 2
      omega
    · exact he
    · have := Nat.pow_le_pow_left (by omega : r+1≤y) a
      have := Nat.pow_le_pow_left (by omega : (r+1)^a-x^b≤y^a-x^b) 2
      omega
  subst r
  rcases hc with he|ha|hb|⟨hl,hd⟩|⟨hl,hd⟩
  · have hc := (cop_primes hx.1 hy.1 hne).pow_right a
    have hb := hx.2.1
    have hd : x ∣ y^a := by rw [he,show b=b-1+1 by omega,Nat.pow_succ]; exact Nat.dvd_mul_left _ _
    have := Nat.dvd_gcd (Nat.dvd_refl _) hd
    rw [hc.gcd_eq_one,Nat.dvd_one] at this
    have := hx.1.1
    omega
  · omega
  · omega
  · rcases hy.1.2 2 hd with h|h <;> omega
  · rcases hy.1.2 3 hd with h|h <;> omega

private def count (b : Nat) := if b=5 then 1 else b-5
private def degree (b i : Nat) := if b=5 then 3 else i+5
private def slot (b i code : Nat) := code >>> (i*(7+24*count b))

private def row (b x z : Nat) : Bool :=
  decide (x^b ≤ 256) ||
  decide (1<z%128 ∧ z%128<x ∧ z%128 ∣ x) ||
  (List.range (count b)).all fun j =>
    goodCenter (x^b) (degree b j) ((z >>> (7+24*j))%16777216)

private def block (b start len code : Nat) : Bool :=
  (List.range len).all fun i => row b (i+start) (slot b i code)

private def Safe (b x : Nat) : Prop :=
  ∀ p q y a : Nat, 256≤p → Short p q → Event p q x b → Event p q y a → x≠y →
    ((b=5 ∧ a=3) ∨ (5≤a ∧ a<b)) → False

private theorem block_ok {b s len code : Nat} (h : block b s len code = true)
    (x : Nat) (hl : s≤x) (hu : x<s+len) : Safe b x := by
  intro p q y a hp hs hx hy hn hr
  have hf := List.all_eq_true.mp h (x-s) (List.mem_range.mpr (by omega))
  rw [Nat.sub_add_cancel hl] at hf
  unfold row at hf
  simp only [Bool.or_eq_true,decide_eq_true_eq] at hf
  rcases hf with (hlo|⟨h1,h2,h3⟩)|hall
  · have := hx.2.2.1
    omega
  · rcases hx.1.2 _ h3 with he|he <;> omega
  · have hw : ∃ j, j<count b ∧ degree b j=a := by
      unfold count degree
      rcases hr with ⟨rfl,rfl⟩|⟨h1,h2⟩
      · exact ⟨0,by decide,rfl⟩
      · exact ⟨a-5,by rw [if_neg (by omega : b≠5)]; omega,by rw [if_neg (by omega : b≠5)]; omega⟩
    obtain ⟨j,hj,he⟩ := hw
    have hh := List.all_eq_true.mp hall j (List.mem_range.mpr hj)
    rw [he] at hh
    exact center_sound hs hx hy hn hh

private theorem merge {b lo mid hi : Nat}
    (h1 : ∀ x, lo ≤ x → x<mid → Safe b x) (h2 : ∀ x, mid ≤ x → x<hi → Safe b x) :
    ∀ x, lo ≤ x → x<hi → Safe b x := by
  intro x hl hu
  by_cases h : x < mid
  · exact h1 x hl h
  · exact h2 x (Nat.le_of_not_lt h) hu

private def Covered (b : Nat) := ∀ x, 2≤x → x^b<10^20 → Safe b x

private theorem maxSafe {b n : Nat} (hbound : 10^20 ≤ n^b)
    (h : ∀ x, 2≤x → x<n → Safe b x) : Covered b := by
  intro x hl hu
  exact h x hl (Nat.lt_of_not_ge (fun he =>
    (Nat.not_le_of_gt hu) (Nat.le_trans hbound (Nat.pow_le_pow_left he b))))

private theorem peel {b : Nat} (h : Covered b) (tail : ∀ n, b+1≤n → n<67 → Covered n) :
    ∀ n, b≤n → n<67 → Covered n := by
  intro n h1 h2
  by_cases he : b=n
  · exact he ▸ h
  · exact tail n (by omega) h2

set_option maxRecDepth 4096

private theorem checked5 : Covered 5 :=
  maxSafe (n:=10000) (by decide)
  (merge (mid:=5001)
  (merge (mid:=2501)
  (merge (mid:=1251)
  (merge (mid:=626)
  (merge (mid:=314)
  (merge (mid:=158)
  (merge (mid:=80)
  (block_ok (b:=5) (s:=2) (len:=78) (code:=0x16b80000000020000000e000000080000001800000020004fb000000000800130400000000200000006000000080011440000000020000000a000000080000001800000020003b10000000008000df800000000200000006000000080000002800000020002ec00000000080000001800000020000000e0000000800099000000000200000006000000080008400000000020001e7000000000800000018000000200019b000000000800000028000000200000006000000080004c800000000200011200000000080000001800000020000000a000000080002e8000000002000000060000000800021c000000002000070000000000800000018000000200004800000000080000d8000000002000000060000000800006800000000200000f0000000008000000000000000) (by decide +kernel))
  (block_ok (b:=5) (s:=80) (len:=78) (code:=0x47640000000020000000a000000080000001800000020010ba000000000800417000000000200000006000000080000002800000020000001600000008000000180000002000e9200000000080038e40000000020000000600000008000000380000002000d330000000008000000180000002000c89000000000800000028000000200000006000000080000005800000020000000e000000080000001800000020000000a0000000800294400000000200000006000000080026dc00000000200096c00000000080000001800000020008d7000000000800223800000000200000006000000080020000000000020000000a000000080000001800000020000000e00000008001bb8000000002000000060000000800000028000000200062b0000000008000000180000002) (by decide +kernel)))
  (merge (mid:=236)
  (block_ok (b:=5) (s:=158) (len:=78) (code:=0x280000002002277000000000800000018000000200217c00000000080083fc00000000200000006000000080080240000000020000001a000000080000001800000020000000e0000000800000028000000200000006000000080074d800000000200000016000000080000001800000020000000a0000000800000038000000200000006000000080069fc000000002001a0e000000000800000018000000200192e00000000080062fc00000000200000006000000080000005800000020000000a000000080000001800000020016a000000000080058d400000000200000006000000080000002800000020014fb00000000080000001800000020000001a00000008004f200000000020000000600000008004c000000000020000000e00000008000000180000002) (by decide +kernel))
  (block_ok (b:=5) (s:=236) (len:=78) (code:=0xe1740000000020037c40000000008000000180000002003693000000000800000028000000200000006000000080000003800000020000001a000000080000001800000020000000a0000000800c9f400000000200000006000000080000008800000020000000e00000008000000180000002002fa7000000000800bc5c000000002000000060000000800b7ec0000000020000000a00000008000000180000002002c55000000000800af280000000020000000600000008000000280000002002a2c00000000080000001800000020000000e0000000800a254000000002000000060000000800000058000000200270300000000080000001800000020000001a0000000800000028000000200000006000000080091d40000000020023f40000000008000000180000002) (by decide +kernel))))
  (merge (mid:=470)
  (merge (mid:=392)
  (block_ok (b:=5) (s:=314) (len:=78) (code:=0x8800000020050f900000000080000001800000020000000a00000008013b9c00000000200000006000000080136240000000020000001a00000008000000180000002004b80000000000800000038000000200000006000000080125f00000000020000000a000000080000001800000020000002600000008011b5800000000200000006000000080000002800000020044e000000000080000001800000020043940000000008010bbc00000000200000006000000080000003800000020000001600000008000000180000002003fc00000000008000000280000002000000060000000800f7780000000020000000e000000080000001800000020000000a0000000800000088000000200000006000000080000005800000020039920000000008000000180000002) (by decide +kernel))
  (block_ok (b:=5) (s:=392) (len:=78) (code:=0x380000002006dce0000000008000000180000002006c3e000000000801addc000000002000000060000000801a7a80000000020000000a000000080000001800000020000001600000008019b600000000020000000600000008000000280000002006490000000000800000018000000200630e0000000008000000980000002000000060000000801833c00000000200601000000000080000001800000020000000e000000080000002800000020000000600000008017180000000002005ba600000000080000001800000020000000a00000008000000380000002000000060000000801602000000000200000016000000080000001800000020000001a000000080154b80000000020000000600000008014f140000000020000000a00000008000000180000002) (by decide +kernel)))
  (merge (mid:=548)
  (block_ok (b:=5) (s:=470) (len:=78) (code:=0x23ba80000000020000000a00000008000000180000002008c4f000000000800000038000000200000006000000080000002800000020000001a000000080000001800000020000002e0000000800000088000000200000006000000080212780000000020083c6000000000800000018000000200000016000000080000002800000020000000600000008000000380000002007ec100000000080000001800000020000000a0000000801f118000000002000000060000000801ea840000000020000000e00000008000000180000002000000220000000801dd7c000000002000000060000000801d7040000000020000000a000000080000001800000020000001a0000000801ca3000000000200000006000000080000002800000020000001600000008000000180000002) (by decide +kernel))
  (block_ok (b:=5) (s:=548) (len:=78) (code:=0x2800000020000000e0000000800000018000000200af9f000000000802bab4000000002000000060000000802b32c0000000020000001a0000000800000018000000200a9fc00000000080000002800000020000000600000008029cc400000000200a64400000000080000001800000020000000a00000008028e00000000002000000060000000800000098000000200a0c10000000008000000180000002000000160000000800000038000000200000006000000080270dc0000000020000000a00000008000000180000002009984000000000802627c00000000200000006000000080000002800000020095f300000000080000001800000020000001a00000008024d2c00000000200000006000000080000003800000020000002600000008000000180000002) (by decide +kernel)))))
  (merge (mid:=938)
  (merge (mid:=782)
  (merge (mid:=704)
  (block_ok (b:=5) (s:=626) (len:=78) (code:=0x98000000200d816000000000800000018000000200000022000000080000002800000020000000600000008034be40000000020000001a000000080000001800000020000000a00000008033bac000000002000000060000000800000038000000200cbe5000000000800000018000000200c9e400000000080000005800000020000000600000008000000b800000020000000a0000000800000018000000200c3ed0000000008030bc4000000002000000060000000800000028000000200bffe0000000008000000180000002000000160000000802f43c000000002000000060000000802ec7800000000200ba2600000000080000001800000020000000e00000008000000280000002000000060000000802d5540000000020000002200000008000000180000002) (by decide +kernel))
  (block_ok (b:=5) (s:=704) (len:=78) (code:=0x58000000200000026000000080000001800000020000000a0000000803f950000000002000000060000000803f08c0000000020000001a000000080000001800000020000000e0000000803df20000000002000000060000000803d6740000000020000000a0000000800000018000000200f2610000000008000000380000002000000060000000800000028000000200ee17000000000800000018000000200ebf50000000008000000580000002000000060000000803a318000000002000000220000000800000018000000200e59b0000000008000000280000002000000060000000800000038000000200e16900000000080000001800000020000000a00000008000000b8000000200000006000000080370d80000000020000000e00000008000000180000002) (by decide +kernel)))
  (merge (mid:=860)
  (block_ok (b:=5) (s:=782) (len:=78) (code:=0x4bcdc000000002012e0a0000000008000000180000002012bb10000000008000000b8000000200000006000000080000003800000020000000a000000080000001800000020000003a00000008048e2800000000200000006000000080000002800000020000000e00000008000000180000002011dc5000000000804727c0000000020000000600000008046954000000002011930000000000800000018000000200000026000000080000002800000020000000600000008044e0400000000201125f00000000080000001800000020000000a000000080000005800000020000000600000008000000880000002010ba000000000080000001800000020000001a0000000800000038000000200000006000000080418340000000020000000a00000008000000180000002) (by decide +kernel))
  (block_ok (b:=5) (s:=860) (len:=78) (code:=0x579e80000000020000000a000000080000001800000020000000e0000000805660400000000200000006000000080000002800000020000001a0000000800000018000000201535400000000080000003800000020000000600000008000000580000002014e6b0000000008000000180000002014bfa000000000800000028000000200000006000000080000008800000020000003a000000080000001800000020000000a000000080000009800000020000000600000008000000380000002013fdd0000000008000000180000002013d77000000000804f110000000002000000060000000804e7800000000020000000a000000080000001800000020000001a0000000800000058000000200000006000000080000002800000020131920000000008000000180000002) (by decide +kernel))))
  (merge (mid:=1094)
  (merge (mid:=1016)
  (block_ok (b:=5) (s:=938) (len:=78) (code:=0x280000002018f200000000008000000180000002018c80000000000800000098000000200000006000000080000008800000020000000e000000080000001800000020184ad000000000800000028000000200000006000000080603240000000020000002e000000080000001800000020000000a0000000805ee7c00000000200000006000000080000005800000020177c400000000080000001800000020000000e0000000805cfb8000000002000000060000000805c5840000000020000000a000000080000001800000020000003e00000008000000380000002000000060000000800000028000000201688200000000080000001800000020000001a000000080592f00000000020000000600000008000000b800000020160f90000000008000000180000002) (by decide +kernel))
  (block_ok (b:=5) (s:=1016) (len:=78) (code:=0x7142000000000201c3a6000000000800000018000000201c0e500000000080000002800000020000000600000008000000b800000020000001a000000080000001800000020000000a00000008000000e80000002000000060000000806d24c000000002000000160000000800000018000000201b07f000000000806bc9000000000200000006000000080000003800000020000000a0000000800000018000000201a8640000000008069c2c00000000200000006000000080000002800000020000000e0000000800000018000000201a05800000000080000008800000020000000600000008067160000000002019b0400000000080000001800000020000001a0000000800000028000000200000006000000080651900000000020193130000000008000000180000002) (by decide +kernel)))
  (merge (mid:=1172)
  (block_ok (b:=5) (s:=1094) (len:=78) (code:=0x7f0bc0000000020000000e000000080000001800000020000000a0000000807d9a400000000200000006000000080000009800000020000001a0000000800000018000000201ef3b000000000807b7340000000020000000600000008000000f800000020000000a000000080000001800000020000000e000000080000008800000020000000600000008000000280000002000000160000000800000018000000201de2c000000000800000038000000200000006000000080767c4000000002000000260000000800000018000000201d5bb0000000008000000280000002000000060000000800000058000000201d02300000000080000001800000020000000a00000008072fd8000000002000000060000000800000038000000201c7cc0000000008000000180000002) (by decide +kernel))
  (block_ok (b:=5) (s:=1172) (len:=79) (code:=0x808d7600000000020000003a000000080000001800000020000001600000008000000880000002000000060000000808b3400000000020000000a000000080000001800000020228520000000008089b4c000000002000000060000000800000028000000202225a00000000080000001800000020000002e000000080877900000000020000000600000008086bb40000000020000000e000000080000001800000020000002200000008000000280000002000000060000000808484400000000200000016000000080000001800000020000000a000000080830c80000000020000000600000008000000e800000020207cf00000000080000001800000020000000e00000008080dc000000000200000006000000080000005800000020000000a00000008000000180000002) (by decide +kernel))))))
  (merge (mid:=1876)
  (merge (mid:=1563)
  (merge (mid:=1407)
  (merge (mid:=1329)
  (block_ok (b:=5) (s:=1251) (len:=78) (code:=0x10138fa8000000004000000140000001000000030000000404da7e0000000010135d700000000040000000c0000001000000050000000400000034000000100000003000000040000001c000000101312800000000040000000c0000001012f9a000000000404bb4e000000001000000030000000404b51a00000000100000005000000040000000c0000001012af4800000000404a8bc00000000100000003000000040000001400000010127e000000000040000000c0000001012656800000000404964a00000000100000003000000040000004c00000010000001f000000040000000c000000100000007000000040000001400000010000000300000004000000340000001011eb500000000040000000c000000100000005000000040000001c000000100000003) (by decide +kernel))
  (block_ok (b:=5) (s:=1329) (len:=78) (code:=0x100000005000000040000005c0000001000000030000000405572a0000000010000000b000000040000000c0000001000000070000000400000034000000100000003000000040000004c000000100000005000000040000000c0000001014e7e00000000040000001c00000010000000300000004000000140000001014b4500000000040000000c00000010000002500000004052370000000001000000030000000400000074000000101467500000000040000000c0000001000000170000000400000014000000100000003000000040000001c000000100000013000000040000000c00000010000000500000004000000440000001000000030000000400000034000000100000007000000040000000c00000010000001f000000040000002c000000100000003) (by decide +kernel)))
  (merge (mid:=1485)
  (block_ok (b:=5) (s:=1407) (len:=78) (code:=0x10178ac800000000405df5000000000100000003000000040000001c000000100000005000000040000000c000000101739b8000000004000000340000001000000030000000400000014000000100000007000000040000000c0000001016e9180000000040000007c0000001000000030000000405b03e000000001016b3980000000040000000c000000101698f000000000400000014000000100000003000000040000002c000000101663b80000000040000000c00000010000000500000004058efc000000001000000030000000405886000000000101614480000000040000000c0000001015f9e80000000040000001c0000001000000030000000400000034000000100000005000000040000000c0000001000000110000000405677c00000000100000003) (by decide +kernel))
  (block_ok (b:=5) (s:=1485) (len:=78) (code:=0x1000000070000000406659200000000100000003000000040000001400000010196c500000000040000000c000000101950680000000040000001c000000100000003000000040649a800000000100000017000000040000000c00000010000001d0000000400000014000000100000003000000040634d80000000010000000b000000040000000c0000001000000050000000406270800000000100000003000000040000001c000000100000025000000040000000c0000001000000110000000406126800000000100000003000000040000002c000000100000005000000040000000c0000001000000130000000405fde20000000010000000300000004000000140000001017cea80000000040000000c0000001017b37800000000405e97a00000000100000003) (by decide +kernel))))
  (merge (mid:=1719)
  (merge (mid:=1641)
  (block_ok (b:=5) (s:=1563) (len:=78) (code:=0x10000000b0000000406f06400000000100000003000000040000005c000000100000007000000040000000c000000101b7958000000004000000140000001000000030000000406d38c00000000101b3fd00000000040000000c0000001000000050000000406c532000000001000000030000000406be0a00000000101ae9d80000000040000000c0000001000000070000000406afc2000000001000000030000000406a8a200000000100000005000000040000000c000000100000025000000040000001c0000001000000030000000400000014000000101a3f380000000040000000c000000101a22f00000000040000004c000000100000003000000040000002c0000001019ea880000000040000000c0000001019ce6800000000400000014000000100000003) (by decide +kernel))
  (block_ok (b:=5) (s:=1641) (len:=78) (code:=0x10000001100000004000000140000001000000030000000400000074000000101dd2080000000040000000c0000001000000050000000400000034000000100000003000000040761ee00000000101d78e80000000040000000c000000101d5b480000000040000004c000000100000003000000040000001c000000100000005000000040000000c000000100000029000000040000005c0000001000000030000000400000014000000100000007000000040000000c000000101caa900000000040726fa0000000010000000300000004071fa80000000010000000b000000040000000c000000101c52d0000000004000000140000001000000030000000400000034000000100000011000000040000000c000000100000005000000040000007c000000100000003) (by decide +kernel)))
  (merge (mid:=1797)
  (block_ok (b:=5) (s:=1719) (len:=78) (code:=0x100000005000000040000002c00000010000000300000004080bb80000000010201f880000000040000000c000000102000e0000000004000000340000001000000030000000407f4be00000000100000005000000040000000c00000010000000700000004000000740000001000000030000000400000014000000100000029000000040000000c000000101f49e00000000040000001c0000001000000030000000407c71a00000000100000011000000040000000c000000101eef08000000004000000140000001000000030000000407b07000000000100000025000000040000000c0000001000000050000000407a16200000000100000003000000040000001c00000010000000b000000040000000c000000101e3a88000000004078ae400000000100000003) (by decide +kernel))
  (block_ok (b:=5) (s:=1797) (len:=79) (code:=0xc0000001022bda800000000408ab74000000001000000030000000408a38e00000000100000005000000040000000c00000010225ee00000000040000002c0000001000000030000000400000014000000100000011000000040000000c00000010000002b00000004087c3600000000100000003000000040000004c000000100000007000000040000000c00000010000000b000000040000001400000010000000300000004085cf00000000010000001f000000040000000c00000010000000500000004084d5e000000001000000030000000400000044000000100000017000000040000000c0000001000000070000000408361a000000001000000030000000400000034000000100000005000000040000000c00000010208b300000000040000001c000000100000003) (by decide +kernel)))))
  (merge (mid:=2188)
  (merge (mid:=2032)
  (merge (mid:=1954)
  (block_ok (b:=5) (s:=1876) (len:=78) (code:=0x18000000204a5ef0000000008128f9800000000200000006000000080000002800000020000003a000000080000001800000020000000e000000080000006800000020000000600000008124ec40000000020491ac00000000080000001800000020000005200000008000000280000002000000060000000800000088000000200000026000000080000001800000020000000a0000000811fe380000000020000000600000008000000b8000000204798b0000000008000000180000002000000160000000811ce2c00000000200000006000000080000003800000020000000a000000080000001800000020000003e00000008119e5000000000200000006000000080000002800000020000000e00000008000000180000002045da60000000008116ea8000000002) (by decide +kernel))
  (block_ok (b:=5) (s:=1954) (len:=78) (code:=0x18000000204f646000000000813d0c00000000020000000600000008000000380000002000000560000000800000018000000204e9c700000000080000002800000020000000600000008138e300000000020000000e000000080000001800000020000000a00000008136d080000000020000000600000008135c8000000000204d50f000000000800000018000000204d0ee00000000080000005800000020000000600000008132b000000000020000000a000000080000001800000020000000e00000008130a20000000002000000060000000800000028000000204bc610000000008000000180000002000000160000000800000038000000200000006000000080000006800000020000004a000000080000001800000020000002600000008000000280000002) (by decide +kernel)))
  (merge (mid:=2110)
  (block_ok (b:=5) (s:=2032) (len:=78) (code:=0x1800000020000000e00000008000000280000002000000060000000800000058000000205402600000000080000001800000020000000a00000008000000380000002000000060000000814d5f800000000205335e0000000008000000180000002052f1e000000000814b3f80000000020000000600000008000000f800000020000000a00000008000000180000002000000260000000814812000000000200000006000000080000002800000020519f200000000080000001800000020000003a000000080000005800000020000000600000008143da80000000020000000e000000080000001800000020000002e0000000800000028000000200000006000000080000006800000020500b900000000080000001800000020000000a00000008000000980000002) (by decide +kernel))
  (block_ok (b:=5) (s:=2110) (len:=78) (code:=0x1800000020000000a000000080000012800000020000000600000008165a740000000020000000e00000008000000180000002000000520000000800000068000000200000006000000080000005800000020000000a000000080000001800000020582f800000000080000008800000020000000600000008000000280000002057a4700000000080000001800000020000000e00000008000000980000002000000060000000815bdc0000000002056d4600000000080000001800000020568f3000000000800000028000000200000006000000081589e800000000205605200000000080000001800000020000000a0000000800000058000000200000006000000080000006800000020000003a00000008000000180000002054f2000000000081533ec000000002) (by decide +kernel))))
  (merge (mid:=2344)
  (merge (mid:=2266)
  (block_ok (b:=5) (s:=2188) (len:=78) (code:=0x1800000020000003e0000000800000038000000200000006000000080000012800000020000000a0000000800000018000000205e6430000000008000000680000002000000060000000800000028000000205dd54000000000800000018000000205d8de0000000008175a9000000000200000006000000080000003800000020000002e00000008000000180000002000000220000000800000028000000200000006000000081713780000000020000000e000000080000001800000020000000a0000000816f00c000000002000000060000000800000178000000205b562000000000800000018000000205b0f90000000008000000f8000000200000006000000080000006800000020000000a000000080000001800000020000000e00000008000000580000002) (by decide +kernel))
  (block_ok (b:=5) (s:=2266) (len:=78) (code:=0x180000002064c3d00000000081927c40000000020000000600000008000000280000002064311000000000800000018000000200000022000000080000006800000020000000600000008000000b8000000200000016000000080000001800000020000000e00000008000000280000002000000060000000818a7cc0000000020627ad00000000080000001800000020000000a000000080000003800000020000000600000008000000580000002061a0d00000000080000001800000020615850000000008000000e800000020000000600000008183af00000000020000000a000000080000001800000020607f50000000008000001580000002000000060000000800000028000000205fef2000000000800000018000000205fa72000000000817e0c8000000002) (by decide +kernel)))
  (merge (mid:=2422)
  (block_ok (b:=5) (s:=2344) (len:=78) (code:=0x18000000200000052000000081a91a80000000020000000600000008000000980000002069d6200000000080000001800000020000003a000000080000002800000020000000600000008000000380000002068f5c00000000080000001800000020000000a000000081a217800000000200000006000000081a0ed80000000020000000e00000008000000180000002067cbc000000000819e9a4000000002000000060000000819d7140000000020000000a00000008000000180000002066ed20000000008000000b80000002000000060000000800000028000000200000022000000080000001800000020000000e00000008197a9400000000200000006000000080000006800000020657bb00000000080000001800000020653210000000008000000280000002) (by decide +kernel))
  (block_ok (b:=5) (s:=2422) (len:=79) (code:=0x80000001800000020000001600000008000000280000002000000060000000800000178000000200000026000000080000001800000020000000a00000008000000680000002000000060000000800000128000000206eb59000000000800000018000000206e695000000000800000038000000200000006000000081b7dc40000000020000000a000000080000001800000020000002e000000081b57c8000000002000000060000000800000028000000200000016000000080000001800000020000003e000000081b1ef0000000002000000060000000800000038000000206c0a6000000000800000018000000206bbee000000000800000028000000200000006000000080000005800000020000000e000000080000001800000020000000a000000081aadd0000000002) (by decide +kernel)))))))
  (merge (mid:=3751)
  (merge (mid:=3126)
  (merge (mid:=2813)
  (merge (mid:=2657)
  (merge (mid:=2579)
  (block_ok (b:=5) (s:=2501) (len:=78) (code:=0x100000003000000040000001400000010000001f000000040000000c0000001000000070000000400000044000000100000003000000040000002c00000010000000d000000040000000c000000103a5dc000000000400000014000000100000003000000040e88d600000000103a0fe80000000040000000c000000100000005000000040e756a00000000100000003000000040e6bb60000000010000002b000000040000000c000000100000011000000040e585800000000100000003000000040000001c000000100000005000000040000000c000000103900c80000000040000002c0000001000000030000000400000014000000100000007000000040000000c00000010000000d000000040000005c000000100000003000000040e14e200000000100000029) (by decide +kernel))
  (block_ok (b:=5) (s:=2579) (len:=78) (code:=0x100000003000000040000001c00000010000000b000000040000000c000000103dd48000000000400000014000000100000003000000040000004c000000100000007000000040000000c000000100000005000000040f524e00000000100000003000000040000002c000000100000025000000040000000c00000010000002b000000040f348e00000000100000003000000040f2aaa00000000100000005000000040000000c000000100000007000000040f16e6000000001000000030000000400000014000000100000013000000040000000c000000100000017000000040000001c000000100000003000000040eef8000000000103baa580000000040000000c00000010000000d00000004000000140000001000000030000000400000074000000103b34a00) (by decide +kernel)))
  (merge (mid:=2735)
  (block_ok (b:=5) (s:=2657) (len:=78) (code:=0x100000003000000041048a00000000010410e280000000040000000c000000100000005000000040000001c00000010000000300000004102a240000000010000000b000000040000000c00000010406bc00000000041015de0000000010000000300000004100bc000000000100000005000000040000000c000000100000025000000040ff78a000000001000000030000000400000014000000103fa1980000000040000000c000000103f79500000000040fd94a00000000100000003000000040fcf3a00000000100000007000000040000000c000000103f00a000000000400000014000000100000003000000040fb11a00000000100000011000000040000000c000000100000005000000040f9d1200000000100000003000000040f931200000000103e38480) (by decide +kernel))
  (block_ok (b:=5) (s:=2735) (len:=78) (code:=0x10000000300000004000000d4000000100000007000000040000000c0000001044059800000000410fc3a000000001000000030000000410f1e200000000100000005000000040000000c0000001043898800000000410dd3800000000100000003000000040000001400000010000000b000000040000000c0000001000000070000000410be4e0000000010000000300000004000000bc000000100000011000000040000000c0000001042927000000000400000014000000100000003000000040000002c00000010000001f000000040000000c000000100000005000000041080be000000001000000030000000410768400000000100000029000000040000000c00000010000000d0000000410621800000000100000003000000040000001c000000100000005) (by decide +kernel))))
  (merge (mid:=2969)
  (merge (mid:=2891)
  (block_ok (b:=5) (s:=2813) (len:=78) (code:=0x1000000030000000411dd0000000000100000005000000040000000c00000010000002b0000000411c7e600000000100000003000000040000001400000010000000d000000040000000c00000010000001300000004000000bc000000100000003000000040000001c000000104662480000000040000000c000000104638500000000040000001400000010000000300000004117e5c00000000100000007000000040000000c0000001000000050000000411696e000000001000000030000000400000044000000104567100000000040000000c00000010453d580000000040000004c000000100000003000000040000002c000000100000005000000040000000c00000010000000700000004112ae600000000100000003000000040000001400000010000001d) (by decide +kernel))
  (block_ok (b:=5) (s:=2891) (len:=78) (code:=0x1000000030000000400000014000000104a9d980000000040000000c00000010000000b0000000412974a0000000010000000300000004128c900000000010000000d000000040000000c0000001000000070000000400000014000000100000003000000040000004400000010499c680000000040000000c000000100000005000000040000001c000000100000003000000040000007400000010491c580000000040000000c000000100000025000000040000005c00000010000000300000004122c7a00000000100000005000000040000000c0000001000000290000000412173a00000000100000003000000040000001400000010481d480000000040000000c00000010000000d0000000411f76e00000000100000003000000040000002c000000100000007) (by decide +kernel)))
  (merge (mid:=3047)
  (block_ok (b:=5) (s:=2969) (len:=78) (code:=0x1000000030000000400000044000000104deb000000000040000000c000000104dbf4800000000400000014000000100000003000000040000001c00000010000000d000000040000000c000000100000005000000041349a60000000010000000300000004133ec400000000100000007000000040000000c0000001000000170000000413290600000000100000003000000040000007c000000100000005000000040000000c000000104c37a000000000413087e000000001000000030000000400000014000000100000029000000040000000c0000001000000070000000400000074000000100000003000000040000004c00000010000000b000000040000000c00000010000000d00000004000000140000001000000030000000412bce800000000104ade180) (by decide +kernel))
  (block_ok (b:=5) (s:=3047) (len:=79) (code:=0x140000001000000030000000414574e00000000105146f80000000040000000c000000100000005000000040000002c000000100000003000000041435fa0000000010000000d000000040000000c00000010000001d000000040000001c000000100000003000000040000004c000000100000005000000040000000c00000010000000b0000000413fea0000000001000000030000000400000014000000104fb8400000000040000000c000000104f8c2800000000400000044000000100000003000000040000001c000000100000025000000040000000c000000104f0808000000004000000140000001000000030000000413b18800000000100000007000000040000000c00000010000000500000004000000ac000000100000003000000041390a20000000010000000b) (by decide +kernel)))))
  (merge (mid:=3438)
  (merge (mid:=3282)
  (merge (mid:=3204)
  (block_ok (b:=5) (s:=3126) (len:=78) (code:=0x2a7aa400000000200000006000000080000003800000020000002e000000080000001800000020000003e000000082a36d400000000200000006000000082a20400000000020000000a000000080000001800000020a7f9c0000000008000000580000002000000060000000800000028000000200000026000000080000001800000020a6ebc000000000829afb4000000002000000060000000829993c0000000020000003a000000080000001800000020000000e000000080000002800000020000000600000008000000b800000020000005e000000080000001800000020000000a0000000800000038000000200000006000000080000015800000020a41f000000000080000001800000020000001a00000008000000f800000020000000600000008000001a80000002) (by decide +kernel))
  (block_ok (b:=5) (s:=3204) (len:=78) (code:=0x8800000020000000600000008000000e800000020000000a000000080000001800000020aff89000000000800000038000000200000006000000080000002800000020000001a000000080000001800000020aee5700000000082badec00000000200000006000000082b970c0000000020ae2e700000000080000001800000020000002200000008000000280000002000000060000000800000038000000200000052000000080000001800000020000000a00000008000001a8000000200000006000000082b0e280000000020000000e0000000800000018000000200000016000000082ae0b000000000200000006000000082ac9f80000000020000000a000000080000001800000020000001a000000082a9c9c0000000020000000600000008000000280000002) (by decide +kernel)))
  (merge (mid:=3360)
  (block_ok (b:=5) (s:=3282) (len:=78) (code:=0x2dfba000000000200000006000000080000002800000020000000e0000000800000018000000200000022000000082db5a000000000200000006000000082d9e540000000020000001a000000080000001800000020000005e0000000800000028000000200000006000000082d588c0000000020b533b00000000080000001800000020000000a000000082d2a1c00000000200000006000000082d12ec0000000020000003e000000080000001800000020b3c0c000000000800000038000000200000006000000082ccd7c0000000020000000a000000080000001800000020b2ab400000000082c9f4400000000200000006000000080000002800000020000004a0000000800000018000000200000016000000080000009800000020000000600000008000000380000002) (by decide +kernel))
  (block_ok (b:=5) (s:=3360) (len:=78) (code:=0x38000000200000006000000082faf040000000020000005e000000080000001800000020000002e0000000800000028000000200000006000000080000005800000020000001a000000080000001800000020000000a000000082f38b800000000200000006000000080000003800000020bc5550000000008000000180000002000000520000000800000098000000200000006000000080000015800000020000000a000000080000001800000020badc800000000082eab60000000002000000060000000800000028000000200000022000000080000001800000020000003e0000000800000058000000200000006000000082e4d840000000020b907400000000080000001800000020000000e0000000800000028000000200000006000000082e0750000000002) (by decide +kernel))))
  (merge (mid:=3594)
  (merge (mid:=3516)
  (block_ok (b:=5) (s:=3438) (len:=78) (code:=0x28000000200000006000000083180c400000000200000016000000080000001800000020000000a00000008000000f8000000200000006000000083138a80000000020000001a000000080000001800000020000000e000000083108ac00000000200000006000000080000005800000020000000a00000008000000180000002000000760000000800000038000000200000006000000080000002800000020000002e000000080000001800000020c2147000000000830793000000000200000006000000083061540000000020c155a00000000080000001800000020c0f65000000000800000028000000200000006000000080000003800000020c037f00000000080000001800000020000000a000000080000005800000020000000600000008000000980000002) (by decide +kernel))
  (block_ok (b:=5) (s:=3516) (len:=78) (code:=0x3371e4000000002000000060000000800000128000000200000022000000080000001800000020ccd3700000000083328a800000000200000006000000080000003800000020000000a000000080000001800000020cbaf1000000000800000158000000200000006000000080000002800000020000000e000000080000001800000020ca8b500000000083296b400000000200000006000000080000005800000020000006a000000080000001800000020c9685000000000800000028000000200000006000000083235c00000000020c8a6a00000000080000001800000020000000a00000008320564000000002000000060000000831ed3c0000000020c784a00000000080000001800000020000001a00000008000000380000002000000060000000831a4e0000000002) (by decide +kernel)))
  (merge (mid:=3672)
  (block_ok (b:=5) (s:=3594) (len:=78) (code:=0x3551d400000000200000006000000080000009800000020000000a000000080000001800000020000000e0000000835078c00000000200000006000000080000002800000020000001a000000080000001800000020000005200000008000000380000002000000060000000834a4c000000000200000016000000080000001800000020d1ff200000000080000002800000020000000600000008345ad800000000200000026000000080000001800000020000000a000000083429ac00000000200000006000000080000003800000020d013500000000080000001800000020cfb130000000008000000b80000002000000060000000833c7880000000020000000a000000080000001800000020000001a00000008000001d800000020000000600000008000000280000002) (by decide +kernel))
  (block_ok (b:=5) (s:=3672) (len:=79) (code:=0x8000000b80000002000000060000000800000028000000200000026000000080000001800000020dbe750000000008000001280000002000000060000000836d4380000000020000000e000000080000001800000020daba900000000080000002800000020000000600000008000001e800000020d9f2600000000080000001800000020000000a000000080000017800000020000000600000008363e2400000000200000016000000080000001800000020000000e00000008360c40000000002000000060000000835f3580000000020000000a000000080000001800000020d7380000000000800000038000000200000006000000080000002800000020000003a000000080000001800000020000001a000000083577080000000020000000600000008355e3c000000002) (by decide +kernel))))))
  (merge (mid:=4376)
  (merge (mid:=4063)
  (merge (mid:=3907)
  (merge (mid:=3829)
  (block_ok (b:=5) (s:=3751) (len:=78) (code:=0x10000002b000000040000000c000000107219780000000041c800200000000100000003000000040000002c000000100000005000000040000000c0000001000000250000000400000034000000100000003000000040000001400000010711b400000000040000000c00000010000001d000000041c33ca00000000100000003000000041c271e00000000100000011000000040000000c0000001000000070000000400000014000000100000003000000040000004c000000106feb580000000040000000c000000100000005000000040000001c000000100000003000000041bdb4600000000106f53e00000000040000000c000000100000035000000041bc210000000001000000030000000400000034000000100000005000000040000000c00000010000000b) (by decide +kernel))
  (block_ok (b:=5) (s:=3829) (len:=78) (code:=0x100000005000000040000000c00000010000002f000000040000001c0000001000000030000000400000014000000100000011000000040000000c000000107566c000000000400000034000000100000003000000040000002c0000001074ffc80000000040000000c0000001074cc5800000000400000014000000100000003000000040000001c000000100000035000000040000000c000000100000005000000041d0628000000001000000030000000400000044000000100000007000000040000000c000000107398800000000041cdfba00000000100000003000000041cd2f000000000100000005000000040000000c000000100000017000000040000002c0000001000000030000000400000014000000107298f00000000040000000c000000100000007) (by decide +kernel)))
  (merge (mid:=3985)
  (block_ok (b:=5) (s:=3907) (len:=78) (code:=0x100000007000000040000000c00000010000001700000004000000a4000000100000003000000040000007400000010000000b000000040000000c00000010795a20000000004000000140000001000000030000000400000044000000100000025000000040000000c00000010000000500000004000000ec000000100000003000000040000002c000000107855880000000040000000c000000107821800000000040000001c000000100000003000000040000007c000000100000005000000040000000c000000107785b00000000041ddaee00000000100000003000000040000001400000010771df80000000040000000c0000001076ea280000000041db41200000000100000003000000040000001c000000107682a80000000040000000c00000010764ef80) (by decide +kernel))
  (block_ok (b:=5) (s:=3985) (len:=78) (code:=0x10000001f000000040000000c000000107df9a800000000400000014000000100000003000000041f6a8c00000000107d8fb80000000040000000c0000001000000050000000400000034000000100000003000000040000001c00000010000000b000000040000000c0000001000000250000000400000074000000100000003000000041f1b4c00000000100000005000000040000000c000000107c1e200000000041f00f2000000001000000030000000400000014000000107bb4d00000000040000000c000000100000013000000041ed97c00000000100000003000000041ecc5a00000000107b17280000000040000000c00000010000000700000004000000140000001000000030000000400000034000000107a79c80000000040000000c000000100000005) (by decide +kernel))))
  (merge (mid:=4219)
  (merge (mid:=4141)
  (block_ok (b:=5) (s:=4063) (len:=78) (code:=0x10823f580000000040000000c00000010000000500000004207bb40000000010000000300000004206e4c0000000010819e600000000040000000c0000001000000070000000400000034000000100000003000000040000005c000000100000005000000040000000c0000001080c8400000000040000001c000000100000003000000040000001400000010000000b000000040000000c0000001080280000000000400000044000000100000003000000041ff60000000000107fbd600000000040000000c00000010000003d0000000400000014000000100000003000000040000001c000000107f1da80000000040000000c000000100000005000000041fb37a000000001000000030000000400000034000000100000007000000040000000c000000100000011) (by decide +kernel))
  (block_ok (b:=5) (s:=4141) (len:=78) (code:=0x10865d280000000040000000c00000010000000b000000042182e800000000100000003000000040000001c000000100000005000000040000000c000000108583f0000000004000000340000001000000030000000400000014000000100000007000000040000000c00000010000003b00000004000000d400000010000000300000004000000bc000000100000025000000040000000c00000010843f180000000040000001400000010000000300000004000000ac00000010000000b000000040000000c000000100000005000000040000005c0000001000000030000000420d31400000000108331600000000040000000c0000001082fb880000000040000001c000000100000003000000040000002c000000100000005000000040000000c000000100000029) (by decide +kernel)))
  (merge (mid:=4297)
  (block_ok (b:=5) (s:=4219) (len:=78) (code:=0x100000005000000040000000c00000010000000700000004228d620000000010000000300000004000000140000001089e3180000000040000000c00000010000000b000000040000001c000000100000003000000042256760000000010893e680000000040000000c000000100000011000000040000001400000010000000300000004222d5a0000000010889a080000000040000000c000000100000005000000042211fe00000000100000003000000040000001c00000010000001f000000040000000c0000001087bf5800000000421e90400000000100000003000000040000004c000000100000005000000040000000c00000010871bb800000000421c01e000000001000000030000000400000014000000100000029000000040000000c000000108678600) (by decide +kernel))
  (block_ok (b:=5) (s:=4297) (len:=79) (code:=0x14000000108ebff80000000040000000c000000100000011000000040000002c00000010000000300000004238d3400000000100000007000000040000000c000000108de16800000000400000014000000100000003000000040000004c000000108d72500000000040000000c00000010000000500000004000000ac000000100000003000000042339ea00000000108ccbf00000000040000000c00000010000000700000004000000f40000001000000030000000423106200000000100000005000000040000000c00000010000001d000000040000001c0000001000000030000000400000014000000100000013000000040000000c00000010000001f00000004000000ec000000100000003000000040000003400000010000000b000000040000000c000000108aa3980) (by decide +kernel)))))
  (merge (mid:=4688)
  (merge (mid:=4532)
  (merge (mid:=4454)
  (block_ok (b:=5) (s:=4376) (len:=78) (code:=0x1e8000000212609a000000000800000018000000212598e00000000080000002800000020000000600000008493bfc0000000020000002e000000080000001800000020000000a0000000800000058000000200000006000000080000015800000020000002600000008000000180000002122f61000000000848af7c00000000200000006000000080000003800000020000000a000000080000001800000020000001600000008485b6000000000200000006000000080000002800000020000000e000000080000001800000020000006a0000000848076c0000000020000000600000008000000b8000000211f7610000000008000000180000002000000520000000800000028000000200000006000000080000006800000020000003a00000008000000180000002) (by decide +kernel))
  (block_ok (b:=5) (s:=4454) (len:=78) (code:=0xb800000020000000e000000080000001800000020000000a000000084b807c00000000200000006000000084b640000000000212d571000000000800000018000000212ce54000000000800000068000000200000006000000084b0ea80000000020000000a000000080000001800000020000000e00000008000000580000002000000060000000800000028000000212aad20000000008000000180000002000000860000000800000038000000200000006000000084a646c00000000212959100000000080000001800000020000001600000008000000280000002000000060000000800000088000000200000052000000080000001800000020000000a0000000849d7080000000020000000600000008000000380000002126b2d0000000008000000180000002) (by decide +kernel)))
  (merge (mid:=4610)
  (block_ok (b:=5) (s:=4532) (len:=78) (code:=0x5800000020000002200000008000000180000002136f67000000000800000158000000200000006000000084d92640000000020000000a000000080000001800000021359ce00000000080000006800000020000000600000008000000280000002134b6d00000000080000001800000020000002600000008000000b8000000200000006000000080000008800000020000000e00000008000000180000002132eb8000000000800000028000000200000006000000084c8fe40000000020000005e000000080000001800000020000000a00000008000000e8000000200000006000000084c3a04000000002130aee00000000080000001800000020000000e0000000800000098000000200000006000000080000006800000020000000a00000008000000180000002) (by decide +kernel))
  (block_ok (b:=5) (s:=4610) (len:=78) (code:=0x15800000020000000a000000080000001800000020000003e000000084fe448000000002000000060000000800000028000000213ee2600000000080000001800000020000000e0000000800000068000000200000006000000084f6fdc000000002000000760000000800000018000000213d111000000000800000028000000200000006000000084f18b400000000213c28c00000000080000001800000020000000a000000084edeb000000000200000006000000084ec1b400000000213acce0000000008000000180000002000000520000000800000058000000200000006000000080000003800000020000000a00000008000000180000002138fe00000000008000000f8000000200000006000000080000002800000020000000e00000008000000180000002) (by decide +kernel))))
  (merge (mid:=4844)
  (merge (mid:=4766)
  (block_ok (b:=5) (s:=4688) (len:=78) (code:=0x2800000020000001600000008000000180000002148b9a00000000080000021800000020000000600000008000000380000002147ce000000000080000001800000020000005e0000000800000028000000200000006000000080000005800000020000000e000000080000001800000020000000a00000008516f3000000000200000006000000085151d40000000020000003a00000008000000180000002144975000000000851172c0000000020000000600000008000001a800000020000000a000000080000001800000020000000e0000000800000088000000200000006000000080000002800000021424db00000000080000001800000020000004a000000080000003800000020000000600000008000000680000002140ef20000000008000000180000002) (by decide +kernel))
  (block_ok (b:=5) (s:=4766) (len:=78) (code:=0xe800000020000005e000000080000001800000020000000e00000008000000280000002000000060000000854439000000000200000016000000080000001800000020000000a000000080000003800000020000000600000008000001e8000000214f6df000000000800000018000000214ef72000000000800000088000000200000006000000080000005800000020000000a0000000800000018000000214d93100000000085355f4000000002000000060000000800000028000000214ca61000000000800000018000000214c2fa000000000852fd1c000000002000000060000000852df880000000020000000e00000008000000180000002000000220000000800000028000000200000006000000080000006800000020000002600000008000000180000002) (by decide +kernel)))
  (merge (mid:=4922)
  (block_ok (b:=5) (s:=4844) (len:=78) (code:=0x38000000215b59c00000000080000001800000020000000a000000080000008800000020000000600000008568b2c0000000020000000e0000000800000018000000215978400000000080000006800000020000000600000008000001d800000020000000a00000008000000180000002000000860000000855f4f0000000002000000060000000800000028000000200000026000000080000001800000020000000e00000008559afc0000000020000000600000008000000580000002155b8500000000080000001800000020000003e00000008000000280000002000000060000000855234c00000000200000056000000080000001800000020000000a00000008000000b8000000200000006000000080000006800000020000004a00000008000000180000002) (by decide +kernel))
  (block_ok (b:=5) (s:=4922) (len:=79) (code:=0x859344800000000200000026000000080000001800000021641a70000000008000000380000002000000060000000858d8fc0000000020000000a0000000800000018000000200000022000000080000006800000020000000600000008000000280000002161baa000000000800000018000000216141500000000085841280000000020000000600000008000000380000002000000160000000800000018000000215fd5a0000000008000000280000002000000060000000857c7fc0000000020000000e000000080000001800000020000000a00000008578b80000000002000000060000000800000058000000215d78c000000000800000018000000215cfff00000000085730e800000000200000006000000080000006800000020000000a00000008000000180000002) (by decide +kernel))))))))
  (merge (mid:=7500)
  (merge (mid:=6250)
  (merge (mid:=5625)
  (merge (mid:=5313)
  (merge (mid:=5157)
  (merge (mid:=5079)
  (block_ok (b:=5) (s:=5001) (len:=78) (code:=0x10b7127000000000400000014000000100000003000000040000002c000000100000025000000040000000c00000010000000500000004000000f4000000100000003000000042d7f760000000010000000d000000040000000c00000010000001f000000042d60c600000000100000003000000040000001c000000100000005000000040000000c000000100000047000000042d32d0000000001000000030000000400000014000000100000007000000040000000c00000010000002f000000040000002c000000100000003000000042cf5a60000000010b3b8080000000040000000c00000010000001d0000000400000014000000100000003000000042cc7da0000000010b300f00000000040000000c000000100000005000000042ca95e00000000100000003) (by decide +kernel))
  (block_ok (b:=5) (s:=5079) (len:=78) (code:=0x100000005000000042eea6200000000100000003000000040000004c00000010bb4c580000000040000000c00000010000002500000004000000d4000000100000003000000040000002c000000100000005000000040000000c000000100000007000000040000005c000000100000003000000040000001400000010000002f000000040000000c00000010b99a680000000040000001c000000100000003000000042e4f6800000000100000013000000040000000c00000010b8e0e800000000400000014000000100000003000000042e21120000000010b865680000000040000000c000000100000005000000040000002c000000100000003000000040000001c00000010b7ac680000000040000000c00000010000000d000000042dd40000000000100000003) (by decide +kernel)))
  (merge (mid:=5235)
  (block_ok (b:=5) (s:=5157) (len:=78) (code:=0x10c08b08000000004301ae80000000010000000300000004300b3800000000100000005000000040000000c0000001000000170000000400000044000000100000003000000040000001400000010000000d000000040000000c00000010bf12d8000000004000000a4000000100000003000000040000002c000000100000007000000040000000c00000010be573000000000400000014000000100000003000000040000007400000010bdda380000000040000000c000000100000005000000040000011c000000100000003000000042f4f8e0000000010000001f000000040000000c000000100000007000000042f306400000000100000003000000042f20d200000000100000005000000040000000c00000010000000d000000040000001c000000100000003) (by decide +kernel))
  (block_ok (b:=5) (s:=5235) (len:=78) (code:=0x10000002f00000004314e7a00000000100000003000000040000001400000010c4dad80000000040000000c00000010000000700000004311ef600000000100000003000000040000010c00000010000000b000000040000000c00000010000001100000004000000140000001000000030000000430dfb80000000010c35f480000000040000000c0000001000000050000000430c02600000000100000003000000040000002c000000100000017000000040000000c000000100000013000000043090d800000000100000003000000040000001c000000100000005000000040000000c00000010000003b00000004000000740000001000000030000000400000014000000100000007000000040000000c00000010000000d0000000430327600000000100000003) (by decide +kernel))))
  (merge (mid:=5469)
  (merge (mid:=5391)
  (block_ok (b:=5) (s:=5313) (len:=78) (code:=0x1000000110000000432851200000000100000003000000040000001c00000010c9b4480000000040000000c000000100000013000000040000001400000010000000300000004000000a4000000100000007000000040000000c000000100000005000000040000007c000000100000003000000040000005c00000010000000b000000040000000c0000001000000350000000431f558000000001000000030000000431e56a00000000100000005000000040000000c000000100000007000000040000004c000000100000003000000040000001400000010c6b6e00000000040000000c000000100000049000000040000001c0000001000000030000000431860000000000100000011000000040000000c00000010000000d0000000400000014000000100000003) (by decide +kernel))
  (block_ok (b:=5) (s:=5391) (len:=78) (code:=0x100000007000000040000001400000010000000300000004000000ac000000100000035000000040000000c000000100000005000000040000001c00000010000000300000004337e1a0000000010000000d000000040000000c00000010cd97b0000000004335dde0000000010000000300000004334dc200000000100000005000000040000000c00000010ccd670000000004000000f4000000100000003000000040000001400000010000000b000000040000000c00000010cc157800000000432fd56000000001000000030000000432ed4600000000100000007000000040000000c00000010cb54c800000000400000014000000100000003000000040000002c00000010cad4800000000040000000c00000010000000500000004329d1600000000100000003) (by decide +kernel)))
  (merge (mid:=5547)
  (block_ok (b:=5) (s:=5469) (len:=78) (code:=0x100000005000000040000005c0000001000000030000000400000074000000100000007000000040000000c00000010000000b0000000434ca62000000001000000030000000434ba1800000000100000005000000040000000c00000010d286b800000000434998c000000001000000030000000400000014000000100000025000000040000000c000000100000007000000043468ca000000001000000030000000434588c0000000010d141b80000000040000000c0000001000000170000000400000014000000100000003000000040000004400000010000000b000000040000000c0000001000000050000000434077a000000001000000030000000433f7480000000010cfbcc80000000040000000c00000010000000d0000000433d6ee00000000100000003) (by decide +kernel))
  (block_ok (b:=5) (s:=5547) (len:=78) (code:=0x10d90c700000000040000001c00000010000000300000004000000a4000000100000005000000040000000c00000010000001f000000040000011c000000100000003000000040000001400000010000000d000000040000000c00000010000000b0000000400000074000000100000003000000040000001c00000010d6fe680000000040000000c00000010000002500000004000000140000001000000030000000435969c00000000100000007000000040000000c000000100000005000000043575da000000001000000030000000435657c00000000100000013000000040000000c00000010d533c80000000040000010c0000001000000030000000435346e00000000100000005000000040000000c000000100000007000000040000007c000000100000003) (by decide +kernel)))))
  (merge (mid:=5937)
  (merge (mid:=5781)
  (merge (mid:=5703)
  (block_ok (b:=5) (s:=5625) (len:=78) (code:=0x10de16f8000000004000000a4000000100000003000000040000001400000010dd92100000000040000000c00000010dd4fa80000000040000002c00000010000000300000004373b060000000010000000d000000040000000c000000100000007000000040000001400000010000000300000004000000d400000010dc04180000000040000000c000000100000005000000040000001c0000001000000030000000436d7a60000000010db3d800000000040000000c00000010dafb6000000000436b696000000001000000030000000436a61000000000100000005000000040000000c00000010da353000000000436850c00000000100000003000000040000001400000010000002b000000040000000c00000010000000d0000000400000044000000100000003) (by decide +kernel))
  (block_ok (b:=5) (s:=5703) (len:=78) (code:=0x10e32d58000000004000000d4000000100000003000000040000005c00000010000001d000000040000000c0000001000000490000000400000014000000100000003000000040000001c00000010000000d000000040000000c000000100000005000000040000002c00000010000000300000004384dc200000000100000007000000040000000c00000010e0d2c8000000004382c580000000010000000300000004381ba600000000100000005000000040000000c00000010000000b0000000400000044000000100000003000000040000001400000010000003b000000040000000c0000001000000070000000437c84a00000000100000003000000040000007400000010debd480000000040000000c00000010000000d0000000400000014000000100000003) (by decide +kernel)))
  (merge (mid:=5859)
  (block_ok (b:=5) (s:=5781) (len:=78) (code:=0x10e84f78000000004000000140000001000000030000000439fa7e0000000010e7c8280000000040000000c0000001000000050000000439d8b0000000001000000030000000439c7cc0000000010000000d000000040000000c000000100000013000000040000001c0000001000000030000000439952a00000000100000005000000040000000c00000010e5ef800000000040000002c000000100000003000000040000001400000010e568b80000000040000000c000000100000025000000043940ee00000000100000003000000040000001c00000010e49ed00000000040000000c00000010000000b00000004000000140000001000000030000000438fdb000000000100000007000000040000000c0000001000000050000000438dc1c00000000100000003) (by decide +kernel))
  (block_ok (b:=5) (s:=5859) (len:=78) (code:=0x1000000050000000400000044000000100000003000000040000001c00000010ecf4d00000000040000000c00000010ecb0980000000040000007c00000010000000300000004000000f4000000100000005000000040000000c000000100000017000000040000004c000000100000003000000040000001400000010eb5bf80000000040000000c000000100000011000000043abd7c00000000100000003000000040000011c00000010000002b000000040000000c0000001000000070000000400000014000000100000003000000043a798c0000000010e9c4400000000040000000c000000100000005000000040000001c000000100000003000000043a46ac0000000010e8f8d00000000040000000c00000010000000b000000043a24cc00000000100000003) (by decide +kernel))))
  (merge (mid:=6093)
  (merge (mid:=6015)
  (block_ok (b:=5) (s:=5937) (len:=78) (code:=0x100000007000000043ca51c00000000100000003000000043c93e400000000100000005000000040000000c000000100000011000000040000001c000000100000003000000040000001400000010000000d000000040000000c000000100000035000000043c3dee00000000100000003000000040000007c00000010f090b80000000040000000c00000010000002b0000000400000014000000100000003000000040000001c00000010000002f000000040000000c000000100000005000000040000010c00000010000000300000004000000ec000000100000007000000040000000c00000010eeb0f80000000040000002c000000100000003000000040000004c000000100000005000000040000000c00000010000000d000000043b706a00000000100000003) (by decide +kernel))
  (block_ok (b:=5) (s:=6015) (len:=78) (code:=0x10f7fc000000000043df652000000001000000030000000400000014000000100000007000000040000000c00000010f72bb0000000004000000ec000000100000003000000043db0ea0000000010000000d000000040000000c00000010f65ba800000000400000014000000100000003000000040000002c000000100000049000000040000000c000000100000005000000043d5a5200000000100000003000000040000005c00000010f501880000000040000000c00000010f4bc680000000040000001c000000100000003000000043d153000000000100000005000000040000000c000000100000025000000043cf2aa000000001000000030000000400000014000000100000013000000040000000c00000010000000d000000040000002c000000100000003) (by decide +kernel)))
  (merge (mid:=6171)
  (block_ok (b:=5) (s:=6093) (len:=78) (code:=0x10000001f000000040000001c000000100000003000000043f38ea0000000010000003d000000040000000c00000010000002f0000000400000014000000100000003000000043f046c0000000010000000b000000040000000c000000100000005000000043ee17800000000100000003000000040000001c000000100000011000000040000000c00000010fad7480000000043ead1800000000100000003000000040000002c000000100000005000000040000000c00000010fa060000000000400000074000000100000003000000040000001400000010f97aa00000000040000000c000000100000029000000040000007c000000100000003000000040000004400000010f8a9d00000000040000000c0000001000000070000000400000014000000100000003) (by decide +kernel))
  (block_ok (b:=5) (s:=6171) (len:=79) (code:=0xc0000001102a8f800000000400000014000000100000003000000040000013c000000100000011000000040000000c000000100000005000000040000005c00000010000000300000004405ad00000000010000000d000000040000000c0000001000000070000000440379200000000100000003000000044025f400000000100000005000000040000000c00000011002e300000000040000001c000000100000003000000040000001400000010ffa1780000000040000000c00000010ff5b280000000043fce0000000000100000003000000040000002c000000100000029000000040000000c0000001000000170000000400000014000000100000003000000040000001c000000100000025000000040000000c000000100000005000000043f64b400000000100000003) (by decide +kernel))))))
  (merge (mid:=6875)
  (merge (mid:=6562)
  (merge (mid:=6406)
  (merge (mid:=6328)
  (block_ok (b:=5) (s:=6250) (len:=78) (code:=0x1800000020000000a0000000883f684000000002000000060000000800000238000000220f04700000000080000001800000020000007600000008838bbc00000000200000006000000080000003800000020000000a0000000800000018000000220ccb6000000000883211400000000200000006000000080000002800000020000000e00000008000000180000002000000260000000882b6900000000020000000600000008000001e800000020000001600000008000000180000002209779000000000800000028000000200000006000000088228c00000000022085c200000000080000001800000020000000a0000000881e1ec0000000020000000600000008000000580000002206b3700000000080000001800000020000001a00000008000000380000002) (by decide +kernel))
  (block_ok (b:=5) (s:=6328) (len:=78) (code:=0x18000000200000026000000080000012800000020000000600000008868c080000000020000000a000000080000001800000020000000e0000000886444400000000200000006000000080000002800000020000001a00000008000000180000002217aa90000000008000000380000002000000060000000885b4ec0000000020000002e00000008000000180000002215fcf00000000080000002800000020000000600000008854994000000002214dec00000000080000001800000020000000a0000000885021400000000200000006000000080000003800000020000001600000008000000180000002212a33000000000800000088000000200000006000000088473480000000020000000a000000080000001800000020000001a00000008842bf8000000002) (by decide +kernel)))
  (merge (mid:=6484)
  (block_ok (b:=5) (s:=6406) (len:=78) (code:=0x18000000222604900000000080000005800000020000000600000008000000280000002224e3000000000080000001800000022245250000000008000000e800000020000000600000008000000b800000020000000e00000008000000180000002000000160000000800000028000000200000006000000088871fc0000000022217fc00000000080000001800000020000000a00000008000000880000002000000060000000800000178000000200000052000000080000001800000020000000e00000008000001d8000000200000006000000088799ac0000000020000000a0000000800000018000000221d8eb0000000008000000380000002000000060000000800000028000000200000016000000080000001800000020000001a00000008000001580000002) (by decide +kernel))
  (block_ok (b:=5) (s:=6484) (len:=78) (code:=0x1800000020000000e0000000800000278000000200000006000000088c0f5400000000222ff46000000000800000018000000222f62800000000080000002800000020000000600000008000000f800000020000001a000000080000001800000020000000a0000000800000178000000200000006000000088b34bc0000000020000007a0000000800000018000000200000016000000088aebfc00000000200000006000000080000003800000020000000a000000080000001800000020000002200000008000000b8000000200000006000000080000002800000020000000e00000008000000180000002000000860000000800000248000000200000006000000080000015800000022276ed00000000080000001800000020000001a00000008000000280000002) (by decide +kernel))))
  (merge (mid:=6718)
  (merge (mid:=6640)
  (block_ok (b:=5) (s:=6562) (len:=78) (code:=0x18000000223c427000000000800000028000000200000006000000080000009800000020000000e000000080000001800000020000000a0000000800000128000000200000006000000088e6b380000000020000001a00000008000000180000002000000220000000800000058000000200000006000000088dfd200000000020000000a000000080000001800000020000000e000000088db3cc0000000020000000600000008000000280000002000000260000000800000018000000200000016000000080000003800000020000000600000008000000e800000022343c20000000008000000180000002233a9d000000000800000028000000200000006000000088cb3a000000000223285600000000080000001800000020000000a000000088c6a90000000002) (by decide +kernel))
  (block_ok (b:=5) (s:=6640) (len:=78) (code:=0x1800000020000000a00000008000000380000002000000060000000891a9340000000020000002600000008000000180000002245c680000000008915f1c00000000200000006000000080000012800000020000000a000000080000001800000022440a7000000000890f01c000000002000000060000000800000028000000200000052000000080000001800000022424ed00000000080000005800000020000000600000008905c500000000020000000e00000008000000180000002000000760000000800000028000000200000006000000088fed9c00000000223f6cb00000000080000001800000020000000a000000088fa3e40000000020000000600000008000001e8000000200000022000000080000001800000020000000e00000008000000e80000002) (by decide +kernel)))
  (merge (mid:=6796)
  (block_ok (b:=5) (s:=6718) (len:=78) (code:=0x180000002252da5000000000894a3e400000000200000006000000080000005800000020000000a000000080000001800000022511a300000000089433e400000000200000006000000080000002800000020000001a000000080000001800000020000000e000000080000021800000020000000600000008939ec400000000224e30900000000080000001800000020000003a00000008000000280000002000000060000000800000158000000200000022000000080000001800000020000000a000000080000005800000020000000600000008000000b8000000224ab3c000000000800000018000000224a1f20000000008000001a8000000200000006000000080000003800000020000000a0000000800000018000000200000016000000089205e0000000002) (by decide +kernel))
  (block_ok (b:=5) (s:=6796) (len:=79) (code:=0x800000018000000225e47b0000000008977f1c000000002000000060000000800000028000000225d1aa00000000080000001800000020000002600000008970e4000000000200000006000000080000003800000020000001a00000008000000180000002000000520000000800000028000000200000006000000089677f80000000020000000e000000080000001800000020000000a00000008962cec000000002000000060000000896076c000000002257d2c00000000080000001800000022573cd000000000800000098000000200000006000000080000008800000020000000a000000080000001800000020000000e00000008000000580000002000000060000000800000028000000225450100000000080000001800000020000001a00000008000000380000002) (by decide +kernel)))))
  (merge (mid:=7187)
  (merge (mid:=7031)
  (merge (mid:=6953)
  (block_ok (b:=5) (s:=6875) (len:=78) (code:=0x100000003000000044d396a000000001134bfc00000000040000000c000000100000035000000040000002c000000100000003000000040000001c000000100000005000000040000000c00000010000001d00000004000000340000001000000030000000400000014000000100000007000000040000000c00000010000000b000000044ca1ec00000000100000003000000040000007c000000113216480000000040000000c0000001131cab000000000400000014000000100000003000000040000010c000000113133a00000000040000000c00000010000000500000004000000f4000000100000003000000040000014c000000100000047000000040000000c000000113005e00000000040000001c0000001000000030000000400000034000000100000005) (by decide +kernel))
  (block_ok (b:=5) (s:=6953) (len:=78) (code:=0x100000003000000044eaca400000000100000005000000040000000c000000100000007000000044e86700000000010000000300000004000000140000001139a7380000000040000000c00000010000002b000000040000001c00000010000000300000004000000bc0000001138c2600000000040000000c0000001138762800000000400000014000000100000003000000044e00f60000000010000001d000000040000000c000000100000005000000044ddae400000000100000003000000040000001c0000001136f9700000000040000000c000000100000013000000044da1d800000000100000003000000044d8ed600000000100000005000000040000000c0000001135c9680000000044d68dc000000001000000030000000400000014000000100000011) (by decide +kernel)))
  (merge (mid:=7109)
  (block_ok (b:=5) (s:=7031) (len:=78) (code:=0x1000000030000000400000014000000114064000000000040000000c00000010000001f00000004000000bc00000010000000300000004000000a4000000100000007000000040000000c00000010000001300000004000000140000001000000030000000400000124000000113e96a00000000040000000c000000100000005000000040000002c000000100000003000000044f75ac00000000100000025000000040000000c000000100000007000000040000005c000000100000003000000044f3c2800000000100000005000000040000000c00000010000000b000000040000001c0000001000000030000000400000014000000113be4880000000040000000c000000113b98000000000040000007c000000100000003000000040000003400000010000004f) (by decide +kernel))
  (block_ok (b:=5) (s:=7109) (len:=78) (code:=0x100000003000000040000002c00000010000002b000000040000000c0000001145f91800000000400000014000000100000003000000040000011c000000100000043000000040000000c00000010000000500000004000000340000001000000030000000451272400000000100000011000000040000000c0000001000000170000000451007600000000100000003000000040000001c000000100000005000000040000000c000000100000025000000040000002c0000001000000030000000400000014000000100000007000000040000000c000000114258f8000000004508c9a0000000010000000300000004000000440000001141beb00000000040000000c00000010000000b000000040000001400000010000000300000004000000340000001140d7800) (by decide +kernel))))
  (merge (mid:=7343)
  (merge (mid:=7265)
  (block_ok (b:=5) (s:=7187) (len:=78) (code:=0x10000000300000004000000d4000000100000007000000040000000c0000001000000050000000452efc400000000100000003000000040000002c000000114b4a000000000040000000c000000114afc00000000004000000340000001000000030000000452a1c400000000100000005000000040000000c00000010000000700000004527ace00000000100000003000000040000001400000010000001f000000040000000c000000114928980000000040000001c00000010000000300000004522cfa0000000011488d000000000040000000c00000011483f4000000000400000014000000100000003000000040000004c000000100000017000000040000000c0000001000000050000000451cbd800000000100000003000000040000001c0000001146baf80) (by decide +kernel))
  (block_ok (b:=5) (s:=7265) (len:=78) (code:=0x10000000300000004000000a400000010000000b000000040000000c0000001151de08000000004546dae000000001000000030000000400000044000000100000005000000040000000c0000001150f240000000004000000340000001000000030000000400000014000000100000047000000040000000c000000115006c000000000453f7e200000000100000003000000040000010c000000100000007000000040000000c000000114f1b7800000000400000014000000100000003000000040000005c000000100000025000000040000000c00000010000000500000004538256000000001000000030000000400000074000000100000013000000040000000c000000100000007000000040000002c0000001000000030000000400000034000000100000005) (by decide +kernel)))
  (merge (mid:=7421)
  (block_ok (b:=5) (s:=7343) (len:=78) (code:=0x100000003000000045615ea00000000100000005000000040000000c0000001157e0d80000000040000007c000000100000003000000040000001400000010000000b000000040000000c000000100000007000000040000003400000010000000300000004559f3200000000100000013000000040000000c0000001000000530000000400000014000000100000003000000040000002c00000010000002f000000040000000c0000001000000050000000400000124000000100000003000000045528ba00000000100000035000000040000000c0000001000000250000000400000044000000100000003000000040000001c000000100000005000000040000000c0000001153403000000000454c634000000001000000030000000400000014000000100000007) (by decide +kernel))
  (block_ok (b:=5) (s:=7421) (len:=79) (code:=0x57ad7c00000000100000003000000040000001400000010000003b000000040000000c000000115dee780000000045771a600000000100000003000000040000001c000000115d4f080000000040000000c000000115cff6000000000400000014000000100000003000000040000007c000000100000007000000040000000c00000010000000500000004000000440000001000000030000000456e64c00000000115b71680000000040000000c00000010000001d0000000456be8c00000000100000003000000040000002c000000100000005000000040000000c00000010000000700000004000000ac0000001000000030000000400000014000000115994d00000000040000000c000000100000011000000040000001c0000001000000030000000400000034000000100000029) (by decide +kernel)))))))
  (merge (mid:=8750)
  (merge (mid:=8125)
  (merge (mid:=7812)
  (merge (mid:=7656)
  (merge (mid:=7578)
  (block_ok (b:=5) (s:=7500) (len:=78) (code:=0xb267e00000000020000000600000008b23fb400000000200000086000000080000001800000020000000e000000080000002800000020000000600000008b1c7400000000022c6ccc00000000080000001800000020000000a000000080000003800000020000000600000008b14eec0000000022c4eb900000000080000001800000020000002600000008b0fec80000000020000000600000008b0d6bc0000000020000000a000000080000001800000020000002200000008b086ac00000000200000006000000080000002800000022c12ab00000000080000001800000020000009200000008b00eb400000000200000006000000080000005800000020000000e000000080000001800000022beab400000000080000002800000020000000600000008000000680000002) (by decide +kernel))
  (block_ok (b:=5) (s:=7578) (len:=78) (code:=0x28000000200000006000000080000003800000022d4f5f00000000080000001800000020000000a00000008b500d80000000020000000600000008b4d8700000000020000000e0000000800000018000000200000022000000080000006800000020000000600000008000000e800000020000000a000000080000001800000022d08b1000000000800000098000000200000006000000080000002800000020000002e000000080000001800000020000000e00000008b395a80000000020000000600000008b36d6000000000200000016000000080000001800000020000008e000000080000002800000020000000600000008b2f49c0000000022cb82000000000080000001800000020000000a00000008b2a42c0000000020000000600000008000000580000002) (by decide +kernel)))
  (merge (mid:=7734)
  (block_ok (b:=5) (s:=7656) (len:=78) (code:=0x5800000020000000600000008000001d800000022e152e00000000080000001800000022e0b0100000000080000003800000020000000600000008b7eefc0000000020000000a00000008000000180000002000000160000000800000068000000200000006000000080000002800000022dd82c00000000080000001800000022dce05000000000800000158000000200000006000000080000003800000022db9b800000000080000001800000022daf9300000000080000002800000020000000600000008b681740000000020000000e000000080000001800000020000000a00000008b630600000000020000000600000008b607dc00000000200000016000000080000001800000020000009e000000080000017800000020000000600000008000000680000002) (by decide +kernel))
  (block_ok (b:=5) (s:=7734) (len:=78) (code:=0x248000000200000006000000080000012800000020000000a000000080000001800000020000003a0000000800000058000000200000006000000080000002800000022ebd9a00000000080000001800000022eb35e000000000800000068000000200000006000000080000015800000020000003e000000080000001800000020000000e00000008000000280000002000000060000000800000098000000200000022000000080000001800000020000000a000000080000003800000020000000600000008b99ae00000000022e619e00000000080000001800000022e576a0000000008000000b800000020000000600000008000001e800000020000000a000000080000001800000022e38d300000000080000023800000020000000600000008000000280000002) (by decide +kernel))))
  (merge (mid:=7968)
  (merge (mid:=7890)
  (block_ok (b:=5) (s:=7812) (len:=78) (code:=0x38000000200000006000000080000002800000022fa4cd00000000080000001800000022f9a7d0000000008be55540000000020000000600000008be2c1800000000200000022000000080000001800000022f7b92000000000800000028000000200000006000000080000003800000020000003a000000080000001800000020000000a00000008bd5e2400000000200000006000000080000017800000020000000e000000080000001800000020000001600000008bce2c000000000200000006000000080000008800000020000000a000000080000001800000020000005200000008bc677800000000200000006000000080000002800000022f0a7800000000080000001800000020000000e00000008bbec540000000020000000600000008000000680000002) (by decide +kernel))
  (block_ok (b:=5) (s:=7890) (len:=78) (code:=0xf800000020000000600000008c1cf2c000000002000000260000000800000018000000200000092000000080000002800000020000000600000008c152a0000000002304f7800000000080000001800000020000000a00000008000000680000002000000060000000800000088000000230305e000000000800000018000000230260200000000080000003800000020000000600000008c059e80000000020000000a00000008000000180000002000000b200000008c00718000000002000000060000000800000028000000200000052000000080000001800000020000001600000008bf8b0400000000200000006000000080000003800000022fd34100000000080000001800000020000006a000000080000002800000020000000600000008000000680000002) (by decide +kernel)))
  (merge (mid:=8046)
  (block_ok (b:=5) (s:=7968) (len:=78) (code:=0x28000000200000006000000080000005800000023139ba00000000080000001800000020000000a00000008000000e8000000200000006000000080000003800000020000002e000000080000001800000020000008e000000080000006800000020000000600000008c401340000000020000000a0000000800000018000000230f0a90000000008c3adc800000000200000006000000080000002800000020000006a0000000800000018000000200000026000000080000005800000020000000600000008c3071c0000000020000007a000000080000001800000020000000e000000080000002800000020000000600000008000000b800000020000009e000000080000001800000020000000a000000080000003800000020000000600000008000000680000002) (by decide +kernel))
  (block_ok (b:=5) (s:=8046) (len:=79) (code:=0x8c857d00000000020000000600000008000000b8000000232062c00000000080000001800000020000000e00000008c7d99800000000200000006000000080000005800000020000000a0000000800000018000000231dc200000000008000000380000002000000060000000800000028000000231c720000000000800000018000000231bca10000000008c6dd880000000020000000600000008000001d8000000231a7a600000000080000001800000020000005200000008000000280000002000000060000000800000038000000231883400000000080000001800000020000000a000000080000005800000020000000600000008c5b8180000000020000000e00000008000000180000002315e5300000000080000029800000020000000600000008000000680000002) (by decide +kernel)))))
  (merge (mid:=8437)
  (merge (mid:=8281)
  (merge (mid:=8203)
  (block_ok (b:=5) (s:=8125) (len:=78) (code:=0x10000003b000000040000000c0000001000000070000000400000014000000100000003000000046592b000000000100000013000000040000000c000000100000005000000040000001c0000001000000030000000465533a0000000010000000d000000040000000c00000010000000b000000046528f400000000100000003000000046513d400000000100000005000000040000000c0000001193d0a0000000004000000a4000000100000003000000040000001400000010000001f000000040000000c00000010000001d0000000464aa4e000000001000000030000000400000044000000100000007000000040000000c00000010000004f000000040000001400000010000000300000004000000bc00000010000000b000000040000000c000000100000005) (by decide +kernel))
  (block_ok (b:=5) (s:=8203) (len:=78) (code:=0x100000011000000040000000c000000100000005000000046745fc00000000100000003000000046730b000000000100000007000000040000000c000000119c43000000000040000002c000000100000003000000040000005c000000100000005000000040000000c00000010000002500000004000001240000001000000030000000400000014000000119a99980000000040000000c00000010000000700000004668686000000001000000030000000466714a0000000011999ab00000000040000000c00000010000001300000004000000140000001000000030000000466319c0000000011989c000000000040000000c00000010000000500000004000000ac0000001000000030000000465f1fe0000000010000001d000000040000000c00000010000000d) (by decide +kernel)))
  (merge (mid:=8359)
  (block_ok (b:=5) (s:=8281) (len:=78) (code:=0x10000003d000000040000000c00000011a3c5d00000000040000001c0000001000000030000000400000044000000100000005000000040000000c000000100000013000000040000007c000000100000003000000040000001400000010000000d000000040000000c00000011a1c3b00000000040000002c000000100000003000000040000001c000000100000035000000040000000c00000011a0c30800000000400000014000000100000003000000046810b200000000100000007000000040000000c000000100000005000000040000004c00000010000000300000004000000ac000000119f17c00000000040000000c000000119ec26000000000467a5ee000000001000000030000000467909800000000100000005000000040000000c000000100000007) (by decide +kernel))
  (block_ok (b:=5) (s:=8359) (len:=78) (code:=0x100000005000000040000000c00000011aa53780000000046a8a1400000000100000003000000040000001400000011a9a6f00000000040000000c00000011a950b00000000040000004c00000010000000300000004000000bc00000010000000d000000040000000c0000001000000070000000400000014000000100000003000000040000007c000000100000025000000040000000c000000100000005000000040000001c0000001000000030000000469b2b40000000011a69fd00000000040000000c00000010000005300000004000000440000001000000030000000469723a00000000100000005000000040000000c00000010000000b0000000469474600000000100000003000000040000001400000011a49c500000000040000000c00000010000000d) (by decide +kernel))))
  (merge (mid:=8593)
  (merge (mid:=8515)
  (block_ok (b:=5) (s:=8437) (len:=78) (code:=0x11b142580000000040000000c00000010000004300000004000000bc000000100000003000000040000002c00000011b03de80000000040000000c00000010000001d0000000400000014000000100000003000000040000001c00000010000000d000000040000000c000000100000005000000040000004400000010000000300000004000000f4000000100000007000000040000000c00000010000002500000004000000ac000000100000003000000046b575200000000100000005000000040000000c00000011acdb800000000040000002c000000100000003000000040000001400000010000004f000000040000000c000000100000007000000046aeb3800000000100000003000000046ad5a000000000100000017000000040000000c00000010000000b) (by decide +kernel))
  (block_ok (b:=5) (s:=8515) (len:=78) (code:=0x10000000b000000040000000c00000010000001f0000000400000014000000100000003000000046dc2b800000000100000017000000040000000c000000100000005000000046d971200000000100000003000000040000002c00000010000000d000000040000000c00000011b582380000000040000001c00000010000000300000004000000ac000000100000005000000040000000c000000100000011000000040000014c000000100000003000000040000001400000011b3ce900000000040000000c00000011b377800000000046cd30000000000100000003000000040000001c000000100000013000000040000000c00000011b2728800000000400000014000000100000003000000046c7c0800000000100000007000000040000000c000000100000005) (by decide +kernel)))
  (merge (mid:=8671)
  (block_ok (b:=5) (s:=8593) (len:=78) (code:=0x11be92800000000040000000c000000100000005000000046f83aa00000000100000003000000040000001c00000010000000b000000040000000c00000010000001100000004000000a4000000100000003000000046f2bd800000000100000005000000040000000c00000011bc2bc0000000004000000d40000001000000030000000400000014000000100000059000000040000000c00000011bb24b00000000046ebe3800000000100000003000000046ea85000000000100000025000000040000000c0000001000000070000000400000014000000100000003000000040000013c00000011b96ec80000000040000000c000000100000005000000040000001c000000100000003000000046e25060000000011b868600000000040000000c00000010000000d) (by decide +kernel))
  (block_ok (b:=5) (s:=8671) (len:=79) (code:=0x3400000011c54a000000000040000000c000000100000007000000047131580000000010000000300000004711b3e00000000100000005000000040000000c00000011c3e8700000000040000001c000000100000003000000040000001400000010000000b000000040000000c00000011c2df900000000040000005c000000100000003000000047096ce0000000010000001f000000040000000c00000011c1d6f000000000400000014000000100000003000000040000001c00000011c126a00000000040000000c0000001000000050000000470289e000000001000000030000000470129a00000000100000007000000040000000c000000100000013000000046fe69800000000100000003000000046fd09800000000100000005000000040000000c00000010000000d) (by decide +kernel))))))
  (merge (mid:=9375)
  (merge (mid:=9062)
  (merge (mid:=8906)
  (merge (mid:=8828)
  (block_ok (b:=5) (s:=8750) (len:=78) (code:=0x3800000020000000a0000000800000018000000239765a0000000008e5c32c00000000200000006000000080000002800000020000000e000000080000001800000020000002e00000008e53dd80000000020000000600000008e5116c0000000020000001a0000000800000018000000200000026000000080000002800000020000000600000008000001d8000000200000016000000080000001800000020000000a00000008e4338c0000000020000000600000008e4073400000000200000086000000080000001800000020000003e0000000800000038000000200000006000000080000005800000020000000a0000000800000018000000238cff70000000008000000980000002000000060000000800000028000000238b9d60000000008000000180000002) (by decide +kernel))
  (block_ok (b:=5) (s:=8828) (len:=78) (code:=0x2800000020000003a0000000800000018000000200000016000000080000003800000020000000600000008e8fc1000000000200000022000000080000001800000023a2e40000000000800000028000000200000006000000080000029800000020000001a000000080000001800000020000000a00000008000000980000002000000060000000800000038000000239f66d000000000800000018000000239eb460000000008e796c800000000200000006000000080000008800000020000000a000000080000001800000020000006a00000008e7110800000000200000006000000080000002800000020000004a0000000800000018000000239a86a0000000008e68b6800000000200000006000000080000005800000023992280000000008000000180000002) (by decide +kernel)))
  (merge (mid:=8984)
  (block_ok (b:=5) (s:=8906) (len:=78) (code:=0x6800000020000000e000000080000001800000020000005e000000080000002800000020000000600000008ec66800000000023b140100000000080000001800000020000000a00000008ec0c9400000000200000006000000080000008800000020000001a000000080000001800000020000000e00000008eb85cc0000000020000000600000008000000b800000020000000a000000080000001800000023ac565000000000800000038000000200000006000000080000002800000023aaef600000000080000001800000023aa3c100000000080000027800000020000000600000008ea4bc800000000200000016000000080000001800000020000004a0000000800000028000000200000006000000080000003800000020000007600000008000000180000002) (by decide +kernel))
  (block_ok (b:=5) (s:=8984) (len:=78) (code:=0x6800000023c11c900000000080000001800000020000000a000000080000005800000020000000600000008efd604000000002000000a6000000080000001800000023be48c0000000008ef7b9400000000200000006000000080000003800000020000000a000000080000001800000020000001600000008eef40400000000200000006000000080000002800000020000000e000000080000001800000020000003a000000080000023800000020000000600000008ee3f740000000023b8a3900000000080000001800000023b7ef300000000080000002800000020000000600000008edb82c0000000023b686900000000080000001800000020000000a000000080000008800000020000000600000008000002c800000020000001600000008000000180000002) (by decide +kernel))))
  (merge (mid:=9218)
  (merge (mid:=9140)
  (block_ok (b:=5) (s:=9062) (len:=78) (code:=0x6800000023cef1800000000080000001800000023ce3b70000000008000000b800000020000000600000008f34a9c0000000020000000a000000080000001800000020000000e0000000800000058000000200000006000000080000002800000020000001a000000080000001800000023c9f8100000000080000003800000020000000600000008f239e4000000002000000260000000800000018000000200000016000000080000002800000020000000600000008f1b1b40000000020000007a000000080000001800000020000000a00000008000000f8000000200000006000000080000003800000020000003a0000000800000018000000200000056000000080000017800000020000000600000008f0a1b40000000020000000a00000008000000180000002) (by decide +kernel))
  (block_ok (b:=5) (s:=9140) (len:=78) (code:=0x6800000020000000a000000080000001800000020000007a00000008f6f20400000000200000006000000080000002800000023dab5800000000080000001800000023d9fe900000000080000008800000020000000600000008000000e800000020000000e000000080000001800000023d7da000000000080000002800000020000000600000008f5b1f800000000200000086000000080000001800000020000000a00000008f556a80000000020000000600000008000001a80000002000000b2000000080000001800000020000000e00000008f4cdc80000000020000000600000008f4a02c0000000020000000a000000080000001800000023d16f4000000000800000038000000200000006000000080000002800000020000005200000008000000180000002) (by decide +kernel)))
  (merge (mid:=9296)
  (block_ok (b:=5) (s:=9218) (len:=78) (code:=0x2800000023ead8000000000080000001800000020000000e000000080000012800000020000000600000008fa42f00000000023e8afc00000000080000001800000023e7f7c000000000800000028000000200000006000000080000024800000020000001a000000080000001800000020000000a00000008000001d8000000200000006000000080000017800000023e46090000000008000000180000002000000260000000800000058000000200000006000000080000003800000020000000a000000080000001800000023e18240000000008f849a000000000200000006000000080000002800000020000000e000000080000001800000020000001600000008f7c0180000000020000000600000008000000b800000023dded70000000008000000180000002) (by decide +kernel))
  (block_ok (b:=5) (s:=9296) (len:=79) (code:=0x80000003800000023f8e970000000008000000180000002000000220000000800000028000000200000006000000080000005800000020000000e000000080000001800000020000000a000000080000017800000020000000600000008fd3be80000000020000001a000000080000001800000023f3da50000000008fcdf780000000020000000600000008fcb1480000000020000000a000000080000001800000020000000e0000000800000098000000200000006000000080000002800000023f03ed00000000080000001800000023ef864000000000800000038000000200000006000000080000021800000023ee1550000000008000000180000002000000520000000800000028000000200000006000000080000023800000020000002200000008000000180000002) (by decide +kernel)))))
  (merge (mid:=9687)
  (merge (mid:=9531)
  (merge (mid:=9453)
  (block_ok (b:=5) (s:=9375) (len:=78) (code:=0x10000000d000000040000002c0000001000000030000000400000014000000100000007000000040000000c00000012029eb8000000004809c0e00000000100000003000000048084cc000000001201e4b00000000040000000c00000010000000b000000040000001400000010000000300000004803f12000000001200cdd00000000040000000c0000001000000050000000480109e000000001000000030000000400000184000000100000017000000040000000c00000011ff5a600000000040000001c000000100000003000000047fb3cc00000000100000005000000040000000c00000011fe4408000000004000000a4000000100000003000000040000001400000010000000b000000040000000c000000100000053000000047f3fe800000000100000003) (by decide +kernel))
  (block_ok (b:=5) (s:=9453) (len:=78) (code:=0x10000000d000000040000001c0000001000000030000000400000164000000120a17c00000000040000000c00000010000001f000000040000001400000010000000300000004824b7800000000100000025000000040000000c0000001000000050000000400000034000000100000003000000040000001c0000001207e6b00000000040000000c00000010000000b0000000481d6a60000000010000000300000004000000d4000000100000005000000040000000c000000100000013000000048190a20000000010000000300000004000000140000001205b6980000000040000000c00000010000001100000004814aae00000000100000003000000048133600000000012049ee80000000040000000c0000001000000070000000400000014000000100000003) (by decide +kernel)))
  (merge (mid:=9609)
  (block_ok (b:=5) (s:=9531) (len:=78) (code:=0x10000000d000000040000001400000010000000300000004845b2e0000000010000001d000000040000000c00000010000000500000004000000d400000010000000300000004000000ac000000121023800000000040000000c000000100000007000000040000002c00000010000000300000004000000f4000000100000005000000040000000c000000100000011000000040000001c0000001000000030000000400000014000000100000049000000040000000c00000010000000b000000040000004c00000010000000300000004000000a4000000120cd6600000000040000000c000000120c78a000000000400000014000000100000003000000040000001c000000120bbd280000000040000000c0000001000000050000000482cc2800000000100000003) (by decide +kernel))
  (block_ok (b:=5) (s:=9609) (len:=78) (code:=0x100000005000000040000005c000000100000003000000048627340000000012186d880000000040000000c000000100000011000000040000004c000000100000003000000040000001c000000100000005000000040000000c0000001216f350000000004000000340000001000000030000000400000014000000100000007000000040000000c0000001215d7e80000000040000002c000000100000003000000048552940000000010000001f000000040000000c000000100000017000000040000001400000010000000300000004850bd200000000121400200000000040000000c0000001000000050000000484dcae000000001000000030000000484c51e0000000010000003b000000040000000c000000121287280000000040000001c000000100000003) (by decide +kernel))))
  (merge (mid:=9843)
  (merge (mid:=9765)
  (block_ok (b:=5) (s:=9687) (len:=78) (code:=0x10000000d00000004000000ac000000100000003000000040000002c000000100000005000000040000000c0000001000000070000000487c62a000000001000000030000000400000014000000121e8a100000000040000000c000000121e2b080000000040000001c0000001000000030000000487672400000000100000025000000040000000c000000100000047000000040000001400000010000000300000004871ff000000000121c50500000000040000000c000000100000005000000040000002c000000100000003000000040000001c000000100000011000000040000000c00000010000001f0000000400000164000000100000003000000048691b800000000100000005000000040000000c00000010000000b0000000486625e00000000100000003) (by decide +kernel))
  (block_ok (b:=5) (s:=9765) (len:=78) (code:=0x10000000d0000000489de9a0000000010000000300000004000000140000001226eaf00000000040000000c00000012268b580000000040000007c000000100000003000000040000002c000000100000007000000040000000c00000012256cb0000000004000000140000001000000030000000489375c00000000100000011000000040000000c000000100000005000000048907a20000000010000000300000004000000a4000000100000061000000040000000c0000001000000070000000488c018000000001000000030000000488a84200000000100000005000000040000000c000000122212180000000040000001c000000100000003000000040000001400000010000001d000000040000000c0000001220f45800000000488313000000000100000003) (by decide +kernel)))
  (merge (mid:=9921)
  (block_ok (b:=5) (s:=9843) (len:=78) (code:=0x10000000700000004000000bc000000100000003000000040000005c00000010000000b000000040000000c000000122dd85800000000400000014000000100000003000000048b521000000000100000013000000040000000c0000001000000050000000400000034000000100000003000000040000002c000000122bf8300000000040000000c000000122b9838000000004000000a4000000100000003000000040000001c000000100000005000000040000000c000000122a78800000000040000011c0000001000000030000000400000014000000100000007000000040000000c000000122959080000000048a4a480000000010000000300000004000000ec000000122899800000000040000000c00000010000002b0000000400000014000000100000003) (by decide +kernel))
  (block_ok (b:=5) (s:=9921) (len:=79) (code:=0xc00000010000000d00000004000000140000001000000030000000400000184000000100000007000000040000000c000000100000005000000040000010c000000100000003000000040000004400000010000000b000000040000000c00000012340d8000000000400000034000000100000003000000048cdf3000000000100000005000000040000000c000000100000007000000040000005c0000001000000030000000400000014000000100000025000000040000000c0000001231cad00000000040000001c00000010000000300000004000000f400000012310a200000000040000000c0000001000000130000000400000014000000100000003000000048c065a00000000122fe9480000000040000000c000000100000005000000048bd63e00000000100000003) (by decide +kernel)))))))))

private theorem checked6 : Covered 6 :=
  maxSafe (n:=2155) (by decide)
  (merge (mid:=1078)
  (merge (mid:=540)
  (merge (mid:=271)
  (merge (mid:=136)
  (merge (mid:=69)
  (block_ok (b:=6) (s:=2) (len:=67) (code:=0x800026c0000000020000000a0000000800000018000000200008b0000000008000214000000002000000060000000800000028000000200007500000000080000001800000020000000e00000008000198000000002000000060000000800016c000000002000056000000000800000018000000200004c000000000800000028000000200000006000000080000f800000000200003900000000080000001800000020000000a000000080000ac000000002000000060000000800008800000000200001e0000000008000000180000002000016000000000800004800000000200000006000000080000280000000020000070000000008000010000000000) (by decide +kernel))
  (block_ok (b:=6) (s:=69) (len:=67) (code:=0xc000000100000007000000040002b6000000001000000030000000400029e00000000100000005000000040000000c00000010000000b000000040000001c0000001000000030000000400000014000000100009180000000040000000c000000100008b8000000004000220000000001000000030000000400020800000000100007f00000000040000000c0000001000079000000000400000014000000100000003000000040000001c000000100006d00000000040000000c00000010000000500000004000192000000001000000030000000400017a00000000100000007000000040000000c0000001000056000000000400014e00000000100000003) (by decide +kernel)))
  (merge (mid:=203)
  (block_ok (b:=6) (s:=136) (len:=67) (code:=0x800000018000000200023e00000000080008dc00000000200000006000000080008a40000000020002220000000008000000180000002000000160000000800000028000000200000006000000080008000000000020001f900000000080000001800000020000000a0000000800079400000000200000006000000080000006800000020001d100000000080000001800000020001c3000000000800000038000000200000006000000080006c00000000020000000a0000000800000018000000200019c00000000080006540000000020000000600000008000000280000002000000160000000800000018000000200017500000000080005b8000000002) (by decide +kernel))
  (block_ok (b:=6) (s:=203) (len:=68) (code:=0x4000670000000001000000030000000400000014000000100019100000000040000000c0000001000000070000000400061800000000100000003000000040000002c000000100017b00000000040000000c00000010000000d0000000400000014000000100000003000000040005a400000000100016580000000040000000c0000001000000050000000400056a000000001000000030000000400054e00000000100015000000000040000000c0000001000149000000000400000034000000100000003000000040000001c000000100000005000000040000000c000000100013380000000040000002c0000001000000030000000400000014000000100000007) (by decide +kernel))))
  (merge (mid:=405)
  (merge (mid:=338)
  (block_ok (b:=6) (s:=271) (len:=67) (code:=0x86e00000000100000005000000040000000c000000100021000000000040000001c0000001000000030000000400000014000000100000011000000040000000c00000010000000b000000040007d600000000100000003000000040007b80000000010001ea00000000040000000c00000010001e2800000000400000014000000100000003000000040000001c00000010000000d000000040000000c00000010000000500000004000722000000001000000030000000400000044000000100000007000000040000000c00000010001b580000000040006c800000000100000003000000040006aa00000000100000005000000040000000c000000100019f80) (by decide +kernel))
  (block_ok (b:=6) (s:=338) (len:=67) (code:=0x800000068000000200053200000000080000001800000020005220000000008000000280000002000000060000000800000088000000200050200000000080000001800000020000000a000000080013a8000000002000000060000000800136c0000000020000001a000000080000001800000020004c3000000000800000038000000200000006000000080012b00000000020000000a00000008000000180000002000000260000000800123000000000200000006000000080000002800000020004750000000008000000180000002000466000000000800117800000000200000006000000080000003800000020000001600000008000000180000002) (by decide +kernel)))
  (merge (mid:=472)
  (block_ok (b:=6) (s:=405) (len:=67) (code:=0xc00000010000000700000004000c7a0000000010000000300000004000c5800000000100031200000000040000000c000000100030a000000000400000014000000100000003000000040000002c00000010002f980000000040000000c00000010000000500000004000bb60000000010000000300000004000b9400000000100000013000000040000000c00000010002d90000000004000b5400000000100000003000000040000001c000000100000005000000040000000c00000010002c10000000004000af4000000001000000030000000400000014000000100000007000000040000000c00000010002a900000000040000002c000000100000003) (by decide +kernel))
  (block_ok (b:=6) (s:=472) (len:=68) (code:=0xe000000080000001800000020000000a000000080000006800000020000000600000008000000b8000000200000022000000080000001800000020007250000000008001c7400000000200000006000000080000005800000020000000a000000080000001800000020000000e00000008001ba800000000200000006000000080000002800000020006d100000000080000001800000020006c10000000008000000380000002000000060000000800000088000000200069f000000000800000018000000200068f0000000008000000280000002000000060000000800000068000000200066e00000000080000001800000020000000a00000008000000580000002) (by decide +kernel)))))
  (merge (mid:=809)
  (merge (mid:=674)
  (merge (mid:=607)
  (block_ok (b:=6) (s:=540) (len:=67) (code:=0x800000028000000200000006000000080021c400000000200086800000000080000001800000020000000a0000000800213c00000000200000006000000080000009800000020008350000000008000000180000002000000160000000800000038000000200000006000000080020280000000020000000a000000080000001800000020007f00000000008001fa000000000200000006000000080000002800000020007ce00000000080000001800000020000001a00000008001ed40000000020000000600000008000000380000002000000260000000800000018000000200078a00000000080000002800000020000000600000008001dc4000000002) (by decide +kernel))
  (block_ok (b:=6) (s:=607) (len:=67) (code:=0x13560000000010000000b000000040000000c0000001000000170000000400000014000000100000003000000040012ec0000000010004b700000000040000000c000000100000005000000040012a600000000100000003000000040000002c000000100049c80000000040000000c0000001000493800000000400123e00000000100000003000000040000001c000000100000005000000040000000c00000010004798000000004000000440000001000000030000000400000014000000100000007000000040000000c000000100045f800000000400116c000000001000000030000000400114a0000000010000000d000000040000000c000000100044580) (by decide +kernel)))
  (merge (mid:=741)
  (block_ok (b:=6) (s:=674) (len:=67) (code:=0x8002b440000000020000001600000008000000180000002000ab600000000080000008800000020000000600000008002a6c0000000020000000a000000080000001800000020000000e000000080029e000000000200000006000000080000002800000020000002e00000008000000180000002000a4b00000000080000003800000020000000600000008000000980000002000a270000000008000000180000002000000220000000800000028000000200000006000000080027ec0000000020000001a000000080000001800000020000000a0000000800275c00000000200000006000000080000003800000020009bd0000000008000000180000002) (by decide +kernel))
  (block_ok (b:=6) (s:=741) (len:=68) (code:=0x40000000c000000100000005000000040000002c000000100000003000000040000004400000010005ec00000000040000000c00000010000000d000000040000001c0000001000000030000000400175600000000100000005000000040000000c00000010000000b000000040000004c000000100000003000000040000001400000010005b580000000040000000c00000010005ac800000000400000034000000100000003000000040000001c000000100059a80000000040000000c00000010005910000000004000000140000001000000030000000400160e00000000100000007000000040000000c000000100000005000000040015c600000000100000003) (by decide +kernel))))
  (merge (mid:=943)
  (merge (mid:=876)
  (block_ok (b:=6) (s:=809) (len:=67) (code:=0x14000000100000003000000040000003400000010000000b000000040000000c00000010000000500000004001a1000000000100000003000000040019ea00000000100067600000000040000000c000000100066d00000000040000005c000000100000003000000040000001c000000100000005000000040000000c00000010000001d00000004001932000000001000000030000000400000014000000100000007000000040000000c000000100063580000000040018c4000000001000000030000000400189e00000000100062300000000040000000c00000010000001300000004000000140000001000000030000000400183000000000100060780) (by decide +kernel))
  (block_ok (b:=6) (s:=876) (len:=67) (code:=0x80039d400000000200000006000000080039880000000020000000a000000080000001800000020000000e000000080038f000000000200000006000000080000002800000020000001a00000008000000180000002000e0d00000000080000003800000020000000600000008000000580000002000de80000000008000000180000002000dd5000000000800000028000000200000006000000080000008800000020000003a000000080000001800000020000000a000000080000009800000020000000600000008000000380000002000d780000000008000000180000002000d6500000000080035700000000020000000600000008003524000000002) (by decide +kernel)))
  (merge (mid:=1010)
  (block_ok (b:=6) (s:=943) (len:=67) (code:=0x1f7000000000100000013000000040000000c000000100000011000000040000001c00000010000000300000004001efe00000000100000005000000040000000c00000010007b100000000040000005c0000001000000030000000400000014000000100079e00000000040000000c00000010000000b00000004001e3e00000000100000003000000040000001c000000100078180000000040000000c0000001000778000000000400000014000000100000003000000040000007c000000100000007000000040000000c00000010000000500000004001d5c000000001000000030000000400000034000000100074880000000040000000c000000100000017) (by decide +kernel))
  (block_ok (b:=6) (s:=1010) (len:=68) (code:=0x6000000080000002800000020000003a000000080000001800000020010d9000000000800000058000000200000006000000080042f00000000020010b200000000080000001800000020000000e00000008000000280000002000000060000000800420800000000200107800000000080000001800000020000000a000000080000003800000020000000600000008004120000000002000000220000000800000018000000200102b000000000800408800000000200000006000000080000006800000020000000a00000008000000180000002000ff20000000008003fa00000000020000000600000008000000280000002000fcb0000000008000000180000002) (by decide +kernel))))))
  (merge (mid:=1616)
  (merge (mid:=1347)
  (merge (mid:=1212)
  (merge (mid:=1145)
  (block_ok (b:=6) (s:=1078) (len:=67) (code:=0x80000001800000020000000e00000008000000880000002000000060000000800000028000000200000016000000080000001800000020011fd0000000008000000380000002000000060000000800478000000000200000026000000080000001800000020011c20000000008000000280000002000000060000000800000058000000200119b00000000080000001800000020000000a000000080045f80000000020000000600000008000000380000002001161000000000800000018000000200114d000000000800451000000000200000006000000080044c00000000020000000a000000080000001800000020000002e00000008000000680000002) (by decide +kernel))
  (block_ok (b:=6) (s:=1145) (len:=67) (code:=0x1c0000001000000030000000400000044000000100000005000000040000000c00000010009b000000000040000002c0000001000000030000000400000014000000100099c00000000040000000c00000010000001d0000000400263400000000100000003000000040000001c000000100097e80000000040000000c00000010000000b00000004000000140000001000000030000000400259600000000100000007000000040000000c0000001000000050000000400254800000000100000003000000040000004c00000010000000d000000040000000c000000100093980000000040024d200000000100000003000000040000007c000000100000005) (by decide +kernel)))
  (merge (mid:=1279)
  (block_ok (b:=6) (s:=1212) (len:=67) (code:=0x800536c00000000200000006000000080000009800000020000003e000000080000001800000020000000e00000008000000280000002000000060000000800000068000000200148000000000080000001800000020000000a0000000800000038000000200000006000000080051380000000020000003a000000080000001800000020000001600000008000000880000002000000060000000800504c0000000020000000a000000080000001800000020013f50000000008004fac00000000200000006000000080000002800000020013cd00000000080000001800000020000002e00000008004ebc0000000020000000600000008004e6c000000002) (by decide +kernel))
  (block_ok (b:=6) (s:=1279) (len:=68) (code:=0x400000014000000100000011000000040000000c00000010000000d000000040000001c000000100000003000000040000007c00000010000000b000000040000000c0000001000aeb00000000040000001400000010000000300000004002b70000000001000ad700000000040000000c0000001000000050000000400000034000000100000003000000040000001c0000001000ab880000000040000000c0000001000aae8000000004002aa60000000010000000300000004002a7e00000000100000005000000040000000c0000001000a908000000004002a2e0000000010000000300000004000000140000001000a7c80000000040000000c0000001000a7280) (by decide +kernel))))
  (merge (mid:=1481)
  (merge (mid:=1414)
  (block_ok (b:=6) (s:=1347) (len:=67) (code:=0xc00000010000001100000004002eee000000001000000030000000400000014000000100000017000000040000000c0000001000ba200000000040000002c000000100000003000000040000001c00000010000000d000000040000000c000000100000013000000040000001400000010000000300000004002dd200000000100000007000000040000000c00000010000000500000004002d800000000010000000300000004000000940000001000b5080000000040000000c00000010000001d00000004002d0600000000100000003000000040000005c000000100000005000000040000000c000000100000007000000040000004c000000100000003) (by decide +kernel))
  (block_ok (b:=6) (s:=1414) (len:=67) (code:=0x80000001800000020000000e0000000800000028000000200000006000000080062d80000000020000001a000000080000001800000020000000a0000000800000038000000200000006000000080061e00000000020000003e00000008000000180000002001859000000000800613c00000000200000006000000080060e80000000020000000a00000008000000180000002000000160000000800604400000000200000006000000080000002800000020017f200000000080000001800000020017de0000000008005f500000000020000000600000008005efc0000000020000000e000000080000001800000020000001a00000008000000280000002) (by decide +kernel)))
  (merge (mid:=1548)
  (block_ok (b:=6) (s:=1481) (len:=67) (code:=0x1c0000001000000030000000400345600000000100000017000000040000000c00000010000001d0000000400000014000000100000003000000040033da0000000010000000b000000040000000c0000001000000050000000400338600000000100000003000000040000001c000000100000025000000040000000c0000001000000110000000400330a00000000100000003000000040000002c000000100000005000000040000000c0000001000000130000000400328e0000000010000000300000004000000140000001000c9400000000040000000c0000001000c89800000000400321200000000100000003000000040031e8000000001000c7500) (by decide +kernel))
  (block_ok (b:=6) (s:=1548) (len:=68) (code:=0xa00000008006e680000000020000000600000008006e14000000002001b7a00000000080000001800000020000000e00000008006d6c0000000020000000600000008006d180000000020000000a000000080000001800000020000004a000000080000003800000020000000600000008000000280000002001afc0000000008000000180000002001ae700000000080000009800000020000000600000008000000580000002001abe0000000008000000180000002001aa900000000080000002800000020000000600000008000000380000002001a7f00000000080000001800000020000000a00000008006980000000002000000060000000800692c000000002) (by decide +kernel)))))
  (merge (mid:=1885)
  (merge (mid:=1750)
  (merge (mid:=1683)
  (block_ok (b:=6) (s:=1616) (len:=67) (code:=0x80000014800000020000002e000000080000001800000020000000a000000080000003800000020000000600000008007304000000002001cb70000000008000000180000002001ca1000000000800000058000000200000006000000080072080000000020000000a000000080000001800000020000001a0000000800000088000000200000006000000080000002800000020000003e0000000800000018000000200000016000000080070600000000020000000600000008000000b800000020000000e00000008000000180000002001be300000000080000002800000020000000600000008006f10000000002001bb90000000008000000180000002) (by decide +kernel))
  (block_ok (b:=6) (s:=1683) (len:=67) (code:=0xc0000001000f3000000000040000001400000010000000300000004003c8000000000100000025000000040000000c00000010000000500000004003c2a00000000100000003000000040000001c00000010000000b000000040000000c0000001000ef00000000004003baa000000001000000030000000400000044000000100000005000000040000000c00000010000001d00000004003b2a00000000100000003000000040000001400000010000000d000000040000000c0000001000eb00000000004003aac0000000010000000300000004003a8000000000100000013000000040000000c0000001000000070000000400000014000000100000003) (by decide +kernel)))
  (merge (mid:=1817)
  (block_ok (b:=6) (s:=1750) (len:=67) (code:=0x80000001800000020000000e00000008007edc00000000200000006000000080000006800000020000000a00000008000000180000002001f81000000000800000038000000200000006000000080000002800000020000001600000008000000180000002001f410000000008007cd80000000020000000600000008007c840000000020000001a00000008000000180000002001f00000000000800000028000000200000006000000080000003800000020000003a000000080000001800000020000000a000000080000014800000020000000600000008007a800000000020000000e00000008000000180000002001e800000000008000000880000002) (by decide +kernel))
  (block_ok (b:=6) (s:=1817) (len:=68) (code:=0x40000001c0000001000000030000000400424c00000000100108d80000000040000000c000000100108300000000040041f600000000100000003000000040041ca00000000100000005000000040000000c000000100106280000000040000002c0000001000000030000000400000014000000100000011000000040000000c00000010000002b000000040040f200000000100000003000000040000004c000000100000007000000040000000c00000010000000b0000000400000014000000100000003000000040040460000000010000001f000000040000000c00000010000000500000004003ff0000000001000000030000000400000044000000100000017) (by decide +kernel))))
  (merge (mid:=2020)
  (merge (mid:=1952)
  (block_ok (b:=6) (s:=1885) (len:=67) (code:=0x455c00000000100115180000000040000000c0000001000000050000000400000074000000100000003000000040000001c00000010000000d000000040000000c000000100112600000000040044820000000010000000300000004000000a4000000100000005000000040000000c000000100000011000000040000004c000000100000003000000040000001400000010010ef80000000040000000c0000001000000170000000400437c00000000100000003000000040000002c00000010010cf00000000040000000c0000001000000070000000400000014000000100000003000000040000007c00000010010ae00000000040000000c000000100000005) (by decide +kernel))
  (block_ok (b:=6) (s:=1952) (len:=68) (code:=0x60000000800905c0000000020000000a000000080000001800000020023f6000000000800000038000000200000006000000080000002800000020023cb00000000080000001800000020023b50000000008008ea80000000020000000600000008008e5000000000200000016000000080000001800000020023730000000008000000280000002000000060000000800000038000000200234700000000080000001800000020000000a00000008008c9800000000200000006000000080000005800000020000000e000000080000001800000020000001a0000000800000128000000200000006000000080000009800000020000000a00000008000000180000002) (by decide +kernel)))
  (merge (mid:=2087)
  (block_ok (b:=6) (s:=2020) (len:=67) (code:=0x800000018000000200258300000000080095e00000000020000000600000008000000f800000020000000a0000000800000018000000200000026000000080094d8000000002000000060000000800000028000000200251500000000080000001800000020000003a0000000800000058000000200000006000000080093780000000020000000e000000080000001800000020000002e00000008000000280000002000000060000000800000068000000200249100000000080000001800000020000000a00000008000000980000002000000060000000800916400000000200244e00000000080000001800000020000000e00000008000001580000002) (by decide +kernel))
  (block_ok (b:=6) (s:=2087) (len:=68) (code:=0x4004e1000000000100000003000000040000001c000000100000013000000040000000c00000010013680000000004004d8a0000000010000000300000004004d5e00000000100000005000000040000000c00000010013470000000004004d0400000000100000003000000040000001400000010000000b000000040000000c00000010000000d000000040000007400000010000000300000004004c5400000000100130f80000000040000000c0000001000000070000000400000014000000100000003000000040000002c00000010012ee00000000040000000c000000100000005000000040000001c00000010000000300000004004b4a0000000010012cd00) (by decide +kernel)))))))

private theorem checked7 : Covered 7 :=
  maxSafe (n:=720) (by decide)
  (merge (mid:=361)
  (merge (mid:=181)
  (merge (mid:=91)
  (block_ok (b:=7) (s:=2) (len:=89) (code:=0x20000bc00021800000000000000080000000000001800000000000020000000000000a000000000000080002b400079800000000000000200000000000006000000000000080002900007180000000000000020000000000000e00000000000008000000000000180000000000002000095000196000000000000000800024000061c000000000000002000000000000060000000000000800021c0005a00000000000000020000000000000a0000000000000800000000000018000000000000200007900013c00000000000000080001d00004b4000000000000002000000000000060000000000000800000000000028000000000000200006700010300000000000000080000000000001800000000000020000000000000e0000000000000800016400036c000000000000002000000000000060000000000000800014000030800000000000000200004c0000b5000000000000000800000000000018000000000000200004400009d000000000000000800000000000028000000000000200000000000006000000000000080000dc0001e800000000000000200003300007000000000000000080000000000001800000000000020000000000000a0000000000000800009c000144000000000000002000000000000060000000000000800007c0000f800000000000000200001b00003500000000000000080000000000001800000000000020000140000240000000000000008000040000074000000000000002000000000000060000000000000800002800003c000000000000002000006000009000000000000000800000c000014000000000000000) (by decide +kernel))
  (block_ok (b:=7) (s:=91) (len:=90) (code:=0x10000d48002c900000000000000040000000000000c00000000000010000000000000500000000000004000330000a9e00000000000000100000000000003000000000000040000000000003400000000000010000c400028700000000000000040000000000000c00000000000010000be80027100000000000000040000000000001c000000000000100000000000003000000000000040002da00094400000000000000100000000000005000000000000040000000000000c00000000000010000ae00023180000000000000040002ae00089e00000000000000100000000000003000000000000040000000000001400000000000010000000000000b000000000000040000000000000c000000000000100009e0001f4800000000000000400026e0007a800000000000000100000000000003000000000000040000000000001c00000000000010000938001cc80000000000000040000000000000c000000000000100008e8001b9000000000000000400000000000014000000000000100000000000003000000000000040000000000002c000000000000100000000000007000000000000040000000000000c000000000000100000000000005000000000000040001f00005da00000000000000100000000000003000000000000040001dc00059000000000000000100007480015b00000000000000040000000000000c000000000000100006f80014900000000000000040001b400050000000000000000100000000000003000000000000040001a00004ba00000000000000100000000000005000000000000040000000000000c000000000000100000000000007) (by decide +kernel)))
  (merge (mid:=271)
  (block_ok (b:=7) (s:=181) (len:=90) (code:=0x10001558004ec80000000000000040000000000000c0000000000001000000000000050000000000000400053400131600000000000000100000000000003000000000000040000000000001c000000000000100014400049e80000000000000040000000000000c00000000000010000000000000b000000000000040004ec0011e0000000000000001000000000000030000000000000400000000000034000000000000100000000000005000000000000040000000000000c000000000000100012c80043900000000000000040004a60010b2000000000000001000000000000030000000000000400000000000014000000000000100012100040700000000000000040000000000000c000000000000100011b0003ee8000000000000004000462000f88000000000000001000000000000030000000000000400044a000f260000000000000010000000000000d000000000000040000000000000c000000000000100000000000007000000000000040000000000001400000000000010000000000000300000000000004000406000e060000000000000010000000000000b000000000000040000000000000c000000000000100000000000005000000000000040000000000001c000000000000100000000000003000000000000040003c2000cea0000000000000010000ed80032f00000000000000040000000000000c00000000000010000e80003180000000000000004000394000c3200000000000000100000000000003000000000000040000000000002c000000000000100000000000005000000000000040000000000000c00000000000010000d70002d400) (by decide +kernel))
  (block_ok (b:=7) (s:=271) (len:=90) (code:=0x10001de80076080000000000000040000000000000c00000000000010000000000000500000000000004000754001cd2000000000000001000000000000030000000000000400073c001c5c0000000000000010001cc00070880000000000000040000000000000c000000000000100000000000007000000000000040000000000002c000000000000100000000000003000000000000040006f2001b0200000000000000100000000000005000000000000040000000000000c00000000000010001b380069580000000000000040000000000001c0000000000001000000000000030000000000000400000000000014000000000000100000000000011000000000000040000000000000c00000000000010000000000000b000000000000040006780018ca000000000000001000000000000030000000000000400066000185a00000000000000100019500060880000000000000040000000000000c000000000000100018e8005ed000000000000000400000000000014000000000000100000000000003000000000000040000000000001c00000000000010000000000000d000000000000040000000000000c000000000000100000000000005000000000000040005e6001634000000000000001000000000000030000000000000400000000000044000000000000100000000000007000000000000040000000000000c000000000000100016a800549800000000000000400059e0014f0000000000000001000000000000030000000000000400058600148600000000000000100000000000005000000000000040000000000000c00000000000010001588004fa00) (by decide +kernel))))
  (merge (mid:=540)
  (merge (mid:=450)
  (block_ok (b:=7) (s:=361) (len:=89) (code:=0x26d000a1700000000000000040000000000000c0000000000001000000000000050000000000000400098e00279c000000000000001000000000000030000000000000400097400271c00000000000000100000000000013000000000000040000000000000c0000000000001000253800997000000000000000400094200261c00000000000000100000000000003000000000000040000000000001c000000000000100000000000005000000000000040000000000000c000000000000100024080093880000000000000040008f40024a2000000000000001000000000000030000000000000400000000000014000000000000100000000000007000000000000040000000000000c000000000000100022d0008da80000000000000040000000000002c0000000000001000000000000030000000000000400000000000034000000000000100022080089d00000000000000040000000000000c000000000000100021a00087e0000000000000004000000000000140000000000001000000000000030000000000000400000000000044000000000000100020d80084100000000000000040000000000000c0000000000001000000000000050000000000000400081000204e00000000000000100000000000003000000000000040007f8001fd60000000000000010000000000000d000000000000040000000000000c00000000000010001f48007c880000000000000040000000000001c000000000000100000000000003000000000000040007ac001e6e00000000000000100000000000005000000000000040000000000000c000000000000100000000000013) (by decide +kernel))
  (block_ok (b:=7) (s:=450) (len:=90) (code:=0x38000000000000200000000000006000000000000080000000000002800000000000020000000000001a000000000000080000000000001800000000000020000000000002e0000000000000800000000000088000000000000200000000000006000000000000080017340063f00000000000000020005c60018da00000000000000080000000000001800000000000020000000000001600000000000008000000000000280000000000002000000000000060000000000000800000000000038000000000000200059e00180e00000000000000080000000000001800000000000020000000000000a00000000000008001628005ea000000000000000200000000000006000000000000080015f4005d940000000000000020000000000000e00000000000008000000000000180000000000002000000000000220000000000000800158c005b7c0000000000000020000000000000600000000000008001558005a700000000000000020000000000000a000000000000080000000000001800000000000020000000000001a000000000000080014f000585c000000000000002000000000000060000000000000800000000000028000000000000200000000000016000000000000080000000000001800000000000020000000000000e0000000000000800145400554800000000000000200000000000006000000000000080014200054440000000000000020005010014f000000000000000080000000000001800000000000020004f40014af00000000000000080000000000002800000000000020000000000000600000000000008000000000000580000000000002) (by decide +kernel)))
  (merge (mid:=630)
  (block_ok (b:=7) (s:=540) (len:=90) (code:=0x88000000000000200000000000006000000000000080000000000002800000000000020000000000000e0000000000000800000000000018000000000000200070f001fa20000000000000008001c20007df40000000000000020000000000000600000000000008001bec007cd00000000000000020000000000001a000000000000080000000000001800000000000020006e6001ec700000000000000080000000000002800000000000020000000000000600000000000008001b480079680000000000000020006cb001e3600000000000000080000000000001800000000000020000000000000a00000000000008001adc00772800000000000000200000000000006000000000000080000000000009800000000000020006a3001d5e000000000000000800000000000018000000000000200000000000016000000000000080000000000003800000000000020000000000000600000000000008001a040072ac0000000000000020000000000000a0000000000000800000000000018000000000000200066d001c4100000000000000080019980070740000000000000020000000000000600000000000008000000000000280000000000002000652001bb300000000000000080000000000001800000000000020000000000001a000000000000080018f8006d240000000000000020000000000000600000000000008000000000000380000000000002000000000000260000000000000800000000000018000000000000200061c001a9b000000000000000800000000000028000000000000200000000000006000000000000080018200068c8000000000000002) (by decide +kernel))
  (block_ok (b:=7) (s:=630) (len:=90) (code:=0x21a0009c0c00000000000000200000000000006000000000000080000000000002800000000000020000000000002e00000000000008000000000000180000000000002000845002641000000000000000800000000000038000000000000200000000000006000000000000080000000000009800000000000020008290025a600000000000000080000000000001800000000000020000000000002200000000000008000000000000280000000000002000000000000060000000000000800201c0093980000000000000020000000000001a000000000000080000000000001800000000000020000000000000a00000000000008001fac00913800000000000000200000000000006000000000000080000000000003800000000000020007d60023dc00000000000000080000000000001800000000000020007c800239000000000000000080000000000005800000000000020000000000000600000000000008000000000000b800000000000020000000000000a0000000000000800000000000018000000000000200079f0022ad0000000000000008001e60008a20000000000000002000000000000060000000000000800000000000028000000000000200078300221700000000000000080000000000001800000000000020000000000001600000000000008001dbc00869c0000000000000020000000000000600000000000008001d8400857400000000000000200075a00213800000000000000080000000000001800000000000020000000000000e000000000000080000000000002800000000000020000000000000600000000000008001ce00081f8000000000000002) (by decide +kernel)))))

private theorem checked8 : Covered 8 :=
  maxSafe (n:=317) (by decide)
  (merge (mid:=159)
  (merge (mid:=80)
  (block_ok (b:=8) (s:=2) (len:=78) (code:=0x24c00054c0010fc0000000000000000000020000000000000000000e000000000000000000080000000000000000001800000000000000000020000870001310003be000000000000000000000800020c000498000e5000000000000000000000200000000000000000006000000000000000000080001e8000440000d0c0000000000000000000020000000000000000000a0000000000000000000800000000000000000018000000000000000000200006e0000f00002cf00000000000000000000080001a8000398000aa4000000000000000000002000000000000000000060000000000000000000800000000000000000028000000000000000000200005d0000c700023e00000000000000000000080000000000000000001800000000000000000020000000000000000000e000000000000000000080001440002a8000768000000000000000000002000000000000000000060000000000000000000800012800025c00066c00000000000000000000200004600008d00017d000000000000000000000800000000000000000018000000000000000000200003e00007b000143000000000000000000000800000000000000000028000000000000000000200000000000000000006000000000000000000080000cc0001840003cc00000000000000000000200002f0000590000db00000000000000000000080000000000000000001800000000000000000020000000000000000000a0000000000000000000800009000010400025c00000000000000000000200000000000000000006000000000000000000080000740000cc0001bc00000000000000000000200001900002c00005d000000000000000000000800000000000000000018000000000000000000200001300001f00003d000000000000000000000800003c0000600000b8000000000000000000002000000000000000000060000000000000000000800002400003400005800000000000000000000200000600000800000d000000000000000000000800000c000010000018000000000000000000000) (by decide +kernel))
  (block_ok (b:=8) (s:=80) (len:=79) (code:=0x800050c000d3c0032f80000000000000000000020000000000000000000a00000000000000000008000000000000000000180000000000000000002000135000324000bf900000000000000000000080004c4000c58002ee0000000000000000000002000000000000000000060000000000000000000800000000000000000028000000000000000000200000000000000000016000000000000000000080000000000000000001800000000000000000020001190002d0000a7c0000000000000000000008000454000b080028fc000000000000000000002000000000000000000060000000000000000000800000000000000000038000000000000000000200010700029900098900000000000000000000080000000000000000001800000000000000000020000fe00027e000913000000000000000000000800000000000000000028000000000000000000200000000000000000006000000000000000000080000000000000000005800000000000000000020000000000000000000e000000000000000000080000000000000000001800000000000000000020000000000000000000a00000000000000000008000378000888001e1c0000000000000000000020000000000000000000600000000000000000008000354000824001c6c0000000000000000000020000d10001fc0006e600000000000000000000080000000000000000001800000000000000000020000c80001e300067e000000000000000000000800030c00075800192800000000000000000000200000000000000000006000000000000000000080002e80006f80017980000000000000000000020000000000000000000a000000000000000000080000000000000000001800000000000000000020000000000000000000e000000000000000000080002a400063400148c000000000000000000002000000000000000000060000000000000000000800000000000000000028000000000000000000200009c00016a0004980000000000000000000008000000000000000000180000000000000000002) (by decide +kernel)))
  (merge (mid:=238)
  (block_ok (b:=8) (s:=159) (len:=79) (code:=0xc000000000000000000100000000000000000005000000000000000000040003f8000b34002fec00000000000000000000100000000000000000003000000000000000000040003e4000af2002e9e0000000000000000000010000f68002b4800b7e00000000000000000000040000000000000000000c00000000000000000010000f18002a4000b2b800000000000000000000400000000000000000034000000000000000000100000000000000000003000000000000000000040000000000000000001c000000000000000000100000000000000000005000000000000000000040000000000000000000c00000000000000000010000e2800274000a3900000000000000000000040000000000000000002c0000000000000000001000000000000000000030000000000000000000400000000000000000014000000000000000000100000000000000000007000000000000000000040000000000000000000c00000000000000000010000d400024500094f00000000000000000000040003460008f40024a400000000000000000000100000000000000000003000000000000000000040003320008b60023740000000000000000000010000ca0002260008b780000000000000000000040000000000000000000c00000000000000000010000000000000000000b0000000000000000000400000000000000000014000000000000000000100000000000000000003000000000000000000040002f8000800001ffe0000000000000000000010000bc0001f88007db80000000000000000000040000000000000000000c000000000000000000100000000000000000005000000000000000000040002d2000788001dc400000000000000000000100000000000000000003000000000000000000040000000000000000003400000000000000000010000ad8001cc00070800000000000000000000040000000000000000000c00000000000000000010000a88001bd0006c380000000000000000000040000000000000000001c000000000000000000100000000000000000003) (by decide +kernel))
  (block_ok (b:=8) (s:=238) (len:=79) (code:=0x80000000000000000001800000000000000000020002c700084d00266d0000000000000000000008000b080020ec0098240000000000000000000020000000000000000000600000000000000000008000ae000205c0095040000000000000000000020000000000000000000a000000000000000000080000000000000000001800000000000000000020000000000000000000e00000000000000000008000000000000000000680000000000000000002000000000000000000060000000000000000000800000000000000000028000000000000000000200029400079a0022930000000000000000000008000000000000000000180000000000000000002000000000000000000220000000000000000000800000000000000000038000000000000000000200000000000000000006000000000000000000080009e8001d080082d4000000000000000000002000275000731002056000000000000000000000800000000000000000018000000000000000000200026b00070e001f9a0000000000000000000008000000000000000000280000000000000000002000000000000000000060000000000000000000800096c001b68007a100000000000000000000020002560006c8001e2800000000000000000000080000000000000000001800000000000000000020000000000000000000a0000000000000000000800091c001a540074580000000000000000000020000000000000000000600000000000000000008000000000000000000380000000000000000002000238000662001c08000000000000000000000800000000000000000018000000000000000000200000000000000000016000000000000000000080008a40018bc006bf800000000000000000000200000000000000000006000000000000000000080000000000000000006800000000000000000020000000000000000000a000000000000000000080000000000000000001800000000000000000020002100005dc00194b000000000000000000000800082c00172c0063d4000000000000000000002) (by decide +kernel))))

private theorem checked9 : Covered 9 :=
  maxSafe (n:=167) (by decide)
  (merge (mid:=84)
  (block_ok (b:=9) (s:=2) (len:=82) (code:=0x240000494000bd0002c7c000000000000000000000000002000000000000000000000000060000000000000000000000000800022000044c000af80028b40000000000000000000000000020000000000000000000000000e0000000000000000000000000800000000000000000000000018000000000000000000000000200007d0000f90002700008d300000000000000000000000000080001e40003c000095800219400000000000000000000000000200000000000000000000000006000000000000000000000000080001c400037c000890001e400000000000000000000000000020000000000000000000000000a000000000000000000000000080000000000000000000000001800000000000000000000000020000660000c50001dc00066300000000000000000000000000080001880002f400071400181000000000000000000000000000200000000000000000000000006000000000000000000000000080000000000000000000000002800000000000000000000000020000570000a50001820004f600000000000000000000000000080000000000000000000000001800000000000000000000000020000000000000000000000000e00000000000000000000000008000130000234000508000ffc00000000000000000000000000200000000000000000000000006000000000000000000000000080001140001f8000468000d9c000000000000000000000000002000041000076000107000320000000000000000000000000000800000000000000000000000018000000000000000000000000200003a0000680000e1000299000000000000000000000000000800000000000000000000000028000000000000000000000000200000000000000000000000006000000000000000000000000080000c000014c0002b400079000000000000000000000000000200002c00004c00009c0001ad00000000000000000000000000080000000000000000000000001800000000000000000000000020000000000000000000000000a000000000000000000000000080000880000e00001b800046c000000000000000000000000002000000000000000000000000060000000000000000000000000800006c0000b000014c0003200000000000000000000000000020000180000260000460000a4000000000000000000000000000800000000000000000000000018000000000000000000000000200001200001b00002f000065000000000000000000000000000800003c00005800009000012c000000000000000000000000002000000000000000000000000060000000000000000000000000800002400003000004800008400000000000000000000000000200000600000800000b000012000000000000000000000000000800000c00001000001400001c000000100000100000180000180) (by decide +kernel))
  (block_ok (b:=9) (s:=84) (len:=83) (code:=0x80000000000000000000000001800000000000000000000000020001340002bb0008210025790000000000000000000000000008000000000000000000000000380000000000000000000000002000000000000000000000000060000000000000000000000000800049c000a68001ebc008c180000000000000000000000000020000000000000000000000000a0000000000000000000000000800000000000000000000000018000000000000000000000000200011b0002790007400020a7000000000000000000000000000800045c0009b8001c6c007f8400000000000000000000000000200000000000000000000000006000000000000000000000000080000000000000000000000002800000000000000000000000020000000000000000000000001600000000000000000000000008000000000000000000000000180000000000000000000000002000102000239000667001c2200000000000000000000000000080003f40008bc001910006da000000000000000000000000000200000000000000000000000006000000000000000000000000080000000000000000000000003800000000000000000000000020000f100020f0005db00194900000000000000000000000000080000000000000000000000001800000000000000000000000020000e90001fb0005970017e9000000000000000000000000000800000000000000000000000028000000000000000000000000200000000000000000000000006000000000000000000000000080000000000000000000000005800000000000000000000000020000000000000000000000000e000000000000000000000000080000000000000000000000001800000000000000000000000020000000000000000000000000a000000000000000000000000080003300006d00012c4004d8400000000000000000000000000200000000000000000000000006000000000000000000000000080003100006800011c80048a40000000000000000000000000020000c000019700045300119100000000000000000000000000080000000000000000000000001800000000000000000000000020000b800018300041500106700000000000000000000000000080002d00005e8000fdc003f5400000000000000000000000000200000000000000000000000006000000000000000000000000080002b0000598000eec003ae40000000000000000000000000020000000000000000000000000a000000000000000000000000080000000000000000000000001800000000000000000000000020000000000000000000000000e00000000000000000000000008000270000504000d200032700000000000000000000000000020000000000000000000000000600000000000000000000000008000000000000000000000000280000000000000000000000002) (by decide +kernel)))

private theorem checked10 : Covered 10 :=
  maxSafe (n:=100) (by decide)
  (merge (mid:=51)
  (block_ok (b:=10) (s:=2) (len:=49) (code:=0x20000000000000000000000000000000e000000000000000000000000000000080001200001ec0003d400099000228400000000000000000000000000000000200000000000000000000000000000006000000000000000000000000000000080001040001b8000360000840001ce400000000000000000000000000000000200003e0000680000c90001e7000691000000000000000000000000000000000800000000000000000000000000000018000000000000000000000000000000200003700005b0000ae00019b000559000000000000000000000000000000000800000000000000000000000000000028000000000000000000000000000000200000000000000000000000000000006000000000000000000000000000000080000b400012400021c0004c8000f0400000000000000000000000000000000200002a00004300007b00011200034900000000000000000000000000000000080000000000000000000000000000001800000000000000000000000000000020000000000000000000000000000000a000000000000000000000000000000080000840000c80001600002e800084400000000000000000000000000000000200000000000000000000000000000006000000000000000000000000000000080000680000a000010c00021c0005a400000000000000000000000000000000200001700002200003900007000012100000000000000000000000000000000080000000000000000000000000000001800000000000000000000000000000020000110000190000270000480000a9000000000000000000000000000000000800003800005000007c0000d80001e4000000000000000000000000000000002000000000000000000000000000000060000000000000000000000000000000800002400002c0000400000680000c400000000000000000000000000000000200000600000700000a00000f000019000000000000000000000000000000000800000c000010000014000018000024000000100000100000100000180000200) (by decide +kernel))
  (block_ok (b:=10) (s:=51) (len:=49) (code:=0x30000000000000000000000000000000400014200026000056200100000498200000000000000000000000000000000100000000000000000000000000000005000000000000000000000000000000040000000000000000000000000000000c000000000000000000000000000000100000000000000000000000000000007000000000000000000000000000000040001260002220004c2000ddc003de2000000000000000000000000000000001000000000000000000000000000000030000000000000000000000000000000400000000000000000000000000000014000000000000000000000000000000100004400007d800113800315800d7480000000000000000000000000000000040000000000000000000000000000000c00000000000000000000000000000010000400000760001010002d7000c3080000000000000000000000000000000040000000000000000000000000000001c000000000000000000000000000000100000000000000000000000000000003000000000000000000000000000000040000ec0001aa0003960009f60029a20000000000000000000000000000000010000390000670000dc8002608009d880000000000000000000000000000000040000000000000000000000000000000c00000000000000000000000000000010000358000600000cb0002288008c4800000000000000000000000000000000400000000000000000000000000000014000000000000000000000000000000100000000000000000000000000000003000000000000000000000000000000040000c00001540002c6000762001d1200000000000000000000000000000000100002e8000520000a98001bf0006cc80000000000000000000000000000000040000000000000000000000000000000c000000000000000000000000000000100000000000000000000000000000005000000000000000000000000000000040000a400011e0002460005d80015f200000000000000000000000000000000100000000000000000000000000000003) (by decide +kernel)))

private theorem checked11 : Covered 11 :=
  maxSafe (n:=66) (by decide)
  (block_ok (b:=11) (s:=2) (len:=64) (code:=0xa0000000000000000000000000000000000000800000000000000000000000000000000000018000000000000000000000000000000000000200005c00009800011d00027f0007530021130000000000000000000000000000000000000008000164000248000440000978001b90007af0000000000000000000000000000000000000002000000000000000000000000000000000000060000000000000000000000000000000000000800000000000000000000000000000000000028000000000000000000000000000000000000200004f0000800000eb0002000005a900184700000000000000000000000000000000000000080000000000000000000000000000000000001800000000000000000000000000000000000020000000000000000000000000000000000000e000000000000000000000000000000000000080001140001bc00031c0006a000122c004a8c00000000000000000000000000000000000000200000000000000000000000000000000000006000000000000000000000000000000000000080000fc00018c0002c00005c4000f70003d4c00000000000000000000000000000000000000200003b00005e0000a5000156000389000dcd000000000000000000000000000000000000000800000000000000000000000000000000000018000000000000000000000000000000000000200003500005300008f0001230002ee000b03000000000000000000000000000000000000000800000000000000000000000000000000000028000000000000000000000000000000000000200000000000000000000000000000000000006000000000000000000000000000000000000080000b00001080001c0000374000878001dd800000000000000000000000000000000000000200002900003d0000670000c70001e000067100000000000000000000000000000000000000080000000000000000000000000000000000001800000000000000000000000000000000000020000000000000000000000000000000000000a0000000000000000000000000000000000000800007c0000b800012c0002280004e8000f7800000000000000000000000000000000000000200000000000000000000000000000000000006000000000000000000000000000000000000080000640000940000e4000198000374000a2c0000000000000000000000000000000000000020000170000200000310000560000b40001fd000000000000000000000000000000000000000800000000000000000000000000000000000018000000000000000000000000000000000000200001100001700002200003800006e00011a000000000000000000000000000000000000000800003800004c00006c0000ac00014400030c000000000000000000000000000000000000002000000000000000000000000000000000000060000000000000000000000000000000000000800002000002c00003800005400008c00012000000000000000000000000000000000000000200000600000700000900000c000013000022000000000000000000000000000000000000000800000c00001000001000001400001c00002c000000100000100000100000180000180000200) (by decide +kernel))

private theorem checked12 : Covered 12 :=
  maxSafe (n:=47) (by decide)
  (block_ok (b:=12) (s:=2) (len:=45) (code:=0x200000000000000000000000000000000000000000006000000000000000000000000000000000000000000080000f400016c00025c0004680009dc001ce400821000000000000000000000000000000000000000000000200003900005600008d000107000246000691001d01000000000000000000000000000000000000000000000800000000000000000000000000000000000000000018000000000000000000000000000000000000000000200003300004c00007b0000e10001e80005590016ab000000000000000000000000000000000000000000000800000000000000000000000000000000000000000028000000000000000000000000000000000000000000200000000000000000000000000000000000000000006000000000000000000000000000000000000000000080000a80000f80001840002b40005a0000f04003b4c00000000000000000000000000000000000000000000200002700003900005900009c000141000349000ca200000000000000000000000000000000000000000000080000000000000000000000000000000000000000001800000000000000000000000000000000000000000020000000000000000000000000000000000000000000a0000000000000000000000000000000000000000000800007c0000ac0001040001b8000360000844001cf800000000000000000000000000000000000000000000200000000000000000000000000000000000000000006000000000000000000000000000000000000000000080000640000880000cc00014c0002700005a400125000000000000000000000000000000000000000000000200001600001e00002c000046000081000121000382000000000000000000000000000000000000000000000800000000000000000000000000000000000000000018000000000000000000000000000000000000000000200001000001600001f00002f0000510000a90001d700000000000000000000000000000000000000000000080000380000480000600000900000f40001e40004f000000000000000000000000000000000000000000000200000000000000000000000000000000000000000006000000000000000000000000000000000000000000080000200000280000340000480000700000c40001ac00000000000000000000000000000000000000000000200000600000700000800000b000010000019000030000000000000000000000000000000000000000000000800000c00000c000010000014000018000024000038000000100000100000100000180000180000200000280) (by decide +kernel))

private theorem checked13 : Covered 13 :=
  maxSafe (n:=35) (by decide)
  (block_ok (b:=13) (s:=2) (len:=33) (code:=0x200000000000000000000000000000000000000000000000006000000000000000000000000000000000000000000000000080000a40000e800015c00023c000424000930001a9c0075dc0000000000000000000000000000000000000000000000000020000260000350000500000820000ee0002080005c20018c600000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000001800000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000a000000000000000000000000000000000000000000000000080000780000a40000ec00017400028c000548000df000363c00000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000006000000000000000000000000000000000000000000000000080000600000800000b80001180001e00003b400093800210000000000000000000000000000000000000000000000000000200001500001c00002800003c0000640000c10001cf00062e000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000018000000000000000000000000000000000000000000000000200001000001500001c000029000041000075000103000314000000000000000000000000000000000000000000000000000800003400004400005c0000800000c40001580002d00007f8000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000060000000000000000000000000000000000000000000000000800002000002800003000004400006000009400011000027400000000000000000000000000000000000000000000000000200000600000700000800000a00000e000014000021000042000000000000000000000000000000000000000000000000000800000c00000c00001000001400001800002000002c000044000000100000100000100000100000180000180000200000300) (by decide +kernel))

private theorem checked14 : Covered 14 :=
  maxSafe (n:=27) (by decide)
  (block_ok (b:=14) (s:=2) (len:=25) (code:=0x20000000000000000000000000000000000000000000000000000000a0000000000000000000000000000000000000000000000000000000800007400009c0000d800014400020c0003c800084400178000658c000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000060000000000000000000000000000000000000000000000000000000800006000007c0000a80000f80001880002b40005a4000f0c003b7800000000000000000000000000000000000000000000000000000000200001500001b00002500003500005200008e0001210002e7000ae4000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000018000000000000000000000000000000000000000000000000000000200001000001400001a0000240000360000590000a900018d00052300000000000000000000000000000000000000000000000000000000080000340000400000540000740000a80001080001e4000434000ce0000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000060000000000000000000000000000000000000000000000000000000800002000002800003000003c0000540000780000c40001780003a000000000000000000000000000000000000000000000000000000000200000500000600000800000900000c00001100001900002b00005b000000000000000000000000000000000000000000000000000000000800000c00000c00001000001000001400001c000024000034000058000000100000100000100000100000180000180000200000280000380) (by decide +kernel))

private theorem checked15 : Covered 15 :=
  maxSafe (n:=22) (by decide)
  (block_ok (b:=15) (s:=2) (len:=20) (code:=0x60000000000000000000000000000000000000000000000000000000000000800005c0000780000a00000dc00014c00021c0003e8000898001898006b2c00000000000000000000000000000000000000000000000000000000000000200001500001a0000220000300000460000700000cb0001b10004a8001331000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000018000000000000000000000000000000000000000000000000000000000000200001000001300001900002100002f00004800007b0000f400026100089500000000000000000000000000000000000000000000000000000000000000080000340000400000500000680000900000d80001680002a80006440014cc000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000060000000000000000000000000000000000000000000000000000000000000800002000002400002c00003800004800006800009800010400020800055c00000000000000000000000000000000000000000000000000000000000000200000500000600000700000900000b00000f00001400001f00003800007d000000000000000000000000000000000000000000000000000000000000000800000c00000c00001000001000001400001800002000002800004000006c000000100000100000100000100000180000180000180000200000300000400) (by decide +kernel))

private theorem checked16 : Covered 16 :=
  maxSafe (n:=18) (by decide)
  (block_ok (b:=16) (s:=2) (len:=16) (code:=0x1400001900002100002c00003e00005d00009a0001210002890007770021d2000000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000018000000000000000000000000000000000000000000000000000000000000000000200000f00001300001700001f00002a00003d0000600000a90001600003a6000e56000000000000000000000000000000000000000000000000000000000000000000000800003400003c00004c0000600000840000b800011c0001e40003c0000958002198000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000060000000000000000000000000000000000000000000000000000000000000000000800002000002400002c0000340000440000580000800000c40001540002cc0007e800000000000000000000000000000000000000000000000000000000000000000000200000500000600000700000800000a00000d0000110000190000280000490000ac000000000000000000000000000000000000000000000000000000000000000000000800000c00000c00001000001000001400001800001c00002400003000004c000088000000100000100000100000100000100000180000180000200000280000300000480) (by decide +kernel))

private theorem checked17 : Covered 17 :=
  maxSafe (n:=16) (by decide)
  (block_ok (b:=17) (s:=2) (len:=14) (code:=0x18000000000000000000000000000000000000000000000000000000000000000000000000200000f00001200001600001d00002600003500004e00007f0000e90001fb0005990017f1000000000000000000000000000000000000000000000000000000000000000000000000000800003400003c00004800005c0000780000a40000ec00017400028c000548000df4003644000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000060000000000000000000000000000000000000000000000000000000000000000000000000800002000002400002800003400004000005000006c00009c0000f80001c40003e0000bac00000000000000000000000000000000000000000000000000000000000000000000000000200000500000600000700000800000a00000c00000f00001500001f0000320000600000ee000000000000000000000000000000000000000000000000000000000000000000000000000800000c00000c00000c0000100000100000140000180000200000280000380000580000a8000000100000100000100000100000100000180000180000180000200000280000380000580) (by decide +kernel))

private theorem checked18 : Covered 18 :=
  maxSafe (n:=13) (by decide)
  (block_ok (b:=18) (s:=2) (len:=11) (code:=0x800003400003c0000480000580000700000900000cc00012c0001e40003700007700014cc0057ac000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000060000000000000000000000000000000000000000000000000000000000000000000000000000000800002000002400002800003000003c0000480000600000840000c400014000025400055c00113800000000000000000000000000000000000000000000000000000000000000000000000000000000200000500000600000700000800000900000b00000e00001200001900002500003f00007d000148000000000000000000000000000000000000000000000000000000000000000000000000000000000800000c00000c00000c00001000001000001400001800001c00002400003000004400006c0000d0000000100000100000100000100000100000100000180000180000200000280000300000400000600) (by decide +kernel))

private theorem checked19 : Covered 19 :=
  maxSafe (n:=12) (by decide)
  (block_ok (b:=19) (s:=2) (len:=10) (code:=0x300000380000440000540000680000840000b40000fc00017c0002780004a4000a7c001f04008d9c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000006000000000000000000000000000000000000000000000000000000000000000000000000000000000000080000200000240000280000300000380000440000580000740000a00000f400019800031400076800196c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000500000600000700000700000900000a00000d00001000001500001e00002e00004f0000a30001c5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000800000c00000c00000c000010000010000014000014000018000020000028000038000050000080000104000000100000100000100000100000100000100000180000180000180000200000280000300000480000700) (by decide +kernel))

private theorem checked20 : Covered 20 :=
  maxSafe (n:=10) (by decide)
  (block_ok (b:=20) (s:=2) (len:=8) (code:=0x60000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000800002000002000002800002c0000340000400000500000680000880000c400012c000208000410000a4000258400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000500000600000600000700000800000a00000c00000f0000130000190000240000380000630000d6000271000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000800000c00000c00000c00001000001000001400001400001800001c00002400002c00004000005c00009c000144000000100000100000100000100000100000100000180000180000180000200000200000300000380000500000800) (by decide +kernel))

private theorem checked21 : Covered 21 :=
  maxSafe (n:=9) (by decide)
  (block_ok (b:=21) (s:=2) (len:=7) (code:=0x800001c00002000002400002c00003400003c00004800005c0000780000a40000f000017800029400055c000e2c00375c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000500000600000600000700000800000900000b00000d00001100001600001d00002b00004400007d00011800035e000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000800000c00000c00000c00001000001000001000001400001800001c00002000002800003400004800006c0000bc000194000000100000100000100000100000100000100000100000180000180000180000200000280000300000400000580000900) (by decide +kernel))

private theorem checked22 : Covered 22 :=
  maxSafe (n:=9) (by decide)
  (block_ok (b:=22) (s:=2) (len:=7) (code:=0x800001c00002000002400002c00003000003800004400005400006c00008c0000c40001200001d000034c00071400139c0051b400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000500000600000600000700000800000900000a00000c00000f00001300001900002200003300005400009d00016e0004a6000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000800000c00000c00000c00000c00001000001000001400001400001800001c00002400002c00003c0000500000800000e00001f8000000100000100000100000100000100000100000100000180000180000180000200000200000280000380000480000680000a80) (by decide +kernel))

private theorem checked23 : Covered 23 :=
  maxSafe (n:=8) (by decide)
  (block_ok (b:=23) (s:=2) (len:=6) (code:=0x1c00002000002400002800003000003800004000005000006000007c0000a80000e8000160000240000434000958001b2000789400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000500000600000600000700000800000900000a00000c00000e00001100001600001d00002800003d0000660000c60001de00066a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000800000c00000c00000c00000c00001000001000001400001400001800001c00002000002800003000004400005c00009400010c000274000000100000100000100000100000100000100000100000180000180000180000180000200000280000300000380000500000700000c00) (by decide +kernel))

private theorem checked24 : Covered 24 :=
  maxSafe (n:=7) (by decide)
  (block_ok (b:=24) (s:=2) (len:=5) (code:=0x200000500000500000600000700000700000800000a00000b00000d00001000001300001900002100003000004900007d0000f90002710008d9000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000800000c00000c00000c00000c00001000001000001000001400001800001800001c00002400002c00003800004c00006c0000ac00014400030c000000100000100000100000100000100000100000100000100000180000180000180000200000200000280000300000400000580000800000e00) (by decide +kernel))

private theorem checked25 : Covered 25 :=
  maxSafe (n:=7) (by decide)
  (block_ok (b:=25) (s:=2) (len:=5) (code:=0x200000500000500000600000700000700000800000900000a00000c00000f00001200001600001d00002700003800005700009900013a000331000c35000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000800000c00000c00000c00000c00001000001000001000001400001400001800001c00002000002800003000004000005400007c0000cc0001840003cc000000100000100000100000100000100000100000100000100000180000180000180000180000200000280000280000380000480000600000900001000) (by decide +kernel))

private theorem checked26 : Covered 26 :=
  maxSafe (n:=6) (by decide)
  (block_ok (b:=26) (s:=2) (len:=4) (code:=0x500000500000600000600000700000800000900000a00000c00000e00001000001400001900002100002d0000420000690000bb00018b00042d0010d8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000800000c00000c00000c00000c00001000001000001000001400001400001800001800002000002400002c0000340000440000600000900000ec0001d40004bc000000100000100000100000100000100000100000100000100000180000180000180000180000200000200000280000300000380000480000680000a00001280) (by decide +kernel))

private theorem checked27 : Covered 27 :=
  maxSafe (n:=6) (by decide)
  (block_ok (b:=27) (s:=2) (len:=4) (code:=0x500000500000600000600000700000800000900000a00000b00000d00000f00001200001600001c00002500003400004d00007d0000e50001f100057600173d000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000800000c00000c00000c00000c00000c00001000001000001000001400001400001800001c00002000002800003000003c00004c00006c0000a40001140002300005e4000000100000100000100000100000100000100000100000100000100000180000180000180000180000200000280000280000300000400000500000700000b80001500) (by decide +kernel))

private theorem checked28 : Covered 28 :=
  maxSafe (n:=6) (by decide)
  (block_ok (b:=28) (s:=2) (len:=4) (code:=0x500000500000600000600000700000700000800000900000b00000c00000e00001100001400001900002000002b00003c00005b000095000118000271000724002010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000800000c00000c00000c00000c00000c00001000001000001000001400001400001800001c00002000002400002c0000340000400000580000780000bc0001440002a0000758000000100000100000100000100000100000100000100000100000100000180000180000180000180000200000200000280000300000380000480000580000800000c80001800) (by decide +kernel))

private theorem checked29 : Covered 29 :=
  maxSafe (n:=5) (by decide)
  (block_ok (b:=29) (s:=2) (len:=3) (code:=0x800000c00000c00000c00000c00000c00001000001000001000001400001400001800001800001c00002000002800002c0000380000480000600000880000d800017c000328000924000000100000100000100000100000100000100000100000100000100000100000180000180000180000180000200000200000280000300000380000480000600000900000e00001c00) (by decide +kernel))

private theorem checked30 : Covered 30 :=
  maxSafe (n:=5) (by decide)
  (block_ok (b:=30) (s:=2) (len:=3) (code:=0x800000c00000c00000c00000c00000c00001000001000001000001000001400001400001800001c00002000002400002800003400004000005000006c00009c0000f80001bc0003cc000b64000000100000100000100000100000100000100000100000100000100000100000180000180000180000180000200000200000280000280000300000400000500000680000980001000002000) (by decide +kernel))

private theorem checked31 : Covered 31 :=
  maxSafe (n:=5) (by decide)
  (block_ok (b:=31) (s:=2) (len:=3) (code:=0x800000c00000c00000c00000c00000c00001000001000001000001000001400001400001800001800001c00002000002800002c0000380000440000580000780000b000011c000208000490000e30000000100000100000100000100000100000100000100000100000100000100000180000180000180000180000180000200000200000280000300000380000400000580000780000a80001200002500) (by decide +kernel))

private theorem checked32 : Covered 32 :=
  maxSafe (n:=5) (by decide)
  (block_ok (b:=32) (s:=2) (len:=3) (code:=0x800000c00000c00000c00000c00000c00000c00001000001000001000001400001400001400001800001c00002000002400002800003000003c00004c0000600000880000c80001440002600005780011ac000000100000100000100000100000100000100000100000100000100000100000100000180000180000180000180000200000200000280000280000300000380000480000600000800000c00001400002a00) (by decide +kernel))

private theorem checked33 : Covered 33 :=
  maxSafe (n:=5) (by decide)
  (block_ok (b:=33) (s:=2) (len:=3) (code:=0x800000c00000c00000c00000c00000c00000c00001000001000001000001000001400001400001800001800001c00002000002400002c00003400004000005000006c0000980000e00001740002c8000694001604000000100000100000100000100000100000100000100000100000100000100000100000180000180000180000180000180000200000200000280000300000380000400000500000680000880000d00001680003080) (by decide +kernel))

private theorem checked34 : Covered 34 :=
  maxSafe (n:=4) (by decide)
  (block_ok (b:=34) (s:=2) (len:=2) (code:=0xc00000c00000c00000c00000c00000c00001000001000001000001000001400001400001800001800001c0000200000240000280000300000380000480000580000780000a80000fc0001ac0003400007e4001b70000000100000100000100000100000100000100000100000100000100000100000100000180000180000180000180000180000200000200000280000280000300000380000400000500000700000980000e80001980003780) (by decide +kernel))

private theorem checked35 : Covered 35 :=
  maxSafe (n:=4) (by decide)
  (block_ok (b:=35) (s:=2) (len:=2) (code:=0xc00000c00000c00000c00000c00000c00001000001000001000001000001400001400001400001800001c00001c00002000002400002c00003400003c00004c0000640000840000bc0001200001e80003cc00097c00222c000000100000100000100000100000100000100000100000100000100000100000100000100000180000180000180000180000180000200000200000280000280000300000380000480000580000780000a80001000001c80004000) (by decide +kernel))

private theorem checked36 : Covered 36 :=
  maxSafe (n:=4) (by decide)
  (block_ok (b:=36) (s:=2) (len:=2) (code:=0xc00000c00000c00000c00000c00000c00001000001000001000001000001400001400001400001800001800001c00002000002400002800003000003800004400005400006c0000900000d0000144000230000470000b64002a90000000100000100000100000100000100000100000100000100000100000100000100000100000180000180000180000180000180000200000200000200000280000300000380000400000500000600000800000b80001180002000004980) (by decide +kernel))

private theorem checked37 : Covered 37 :=
  maxSafe (n:=4) (by decide)
  (block_ok (b:=37) (s:=2) (len:=2) (code:=0xc00000c00000c00000c00000c00000c00000c00001000001000001000001000001400001400001800001800001c00001c00002000002400002c00003400003c00004800005c0000780000a00000e8000170000284000534000dac003508000000100000100000100000100000100000100000100000100000100000100000100000100000100000180000180000180000180000180000200000200000280000280000300000380000400000500000680000880000c80001380002400005480) (by decide +kernel))

private theorem checked38 : Covered 38 :=
  maxSafe (n:=4) (by decide)
  (block_ok (b:=38) (s:=2) (len:=2) (code:=0xc00000c00000c00000c00000c00000c00000c00001000001000001000001000001400001400001400001800001800001c00002000002400002800002c0000340000400000500000640000800000b000010400019c0002e400061400106c004210000000100000100000100000100000100000100000100000100000100000100000100000100000100000180000180000180000180000180000200000200000200000280000300000300000380000480000580000700000980000d80001580002880006100) (by decide +kernel))

private theorem checked39 : Covered 39 :=
  maxSafe (n:=4) (by decide)
  (block_ok (b:=39) (s:=2) (len:=2) (code:=0xc00000c00000c00000c00000c00000c00000c00001000001000001000001000001400001400001400001800001800001c00001c00002000002400002c00003000003800004400005400006c00008c0000c40001240001d400035000071c0013bc00524c000000100000100000100000100000100000100000100000100000100000100000100000100000100000180000180000180000180000180000180000200000200000280000280000300000380000400000480000600000780000a00000e80001800002d80006f80) (by decide +kernel))

private theorem checked40 : Covered 40 :=
  maxSafe (n:=4) (by decide)
  (block_ok (b:=40) (s:=2) (len:=2) (code:=0xc00000c00000c00000c00000c00000c00000c00001000001000001000001000001000001400001400001400001800001800001c00002000002400002800002c00003400003c00004c00005c00007400009c0000d80001440002100003cc0008540017b0006684000000100000100000100000100000100000100000100000100000100000100000100000100000100000100000180000180000180000180000180000200000200000200000280000280000300000380000400000500000600000800000b00001000001a00003300008000) (by decide +kernel))

private theorem checked41 : Covered 41 :=
  maxSafe (n:=4) (by decide)
  (block_ok (b:=41) (s:=2) (len:=2) (code:=0xc00000c00000c00000c00000c00000c00000c00000c00001000001000001000001000001400001400001400001800001800001c00001c00002000002400002c0000300000380000440000500000640000800000ac0000f000016800025400045c0009bc001c74007fb4000000100000100000100000100000100000100000100000100000100000100000100000100000100000100000180000180000180000180000180000180000200000200000280000280000300000300000380000480000580000680000880000b80001180001d00003900009300) (by decide +kernel))

private theorem checked42 : Covered 42 :=
  maxSafe (n:=3) (by decide)
  (block_ok (b:=42) (s:=2) (len:=1) (code:=0x100000100000100000100000100000100000100000100000100000100000100000100000100000100000180000180000180000180000180000180000200000200000200000280000280000300000380000400000480000580000700000900000c8000130000200000400000a900) (by decide +kernel))

private theorem checked43 : Covered 43 :=
  maxSafe (n:=3) (by decide)
  (block_ok (b:=43) (s:=2) (len:=1) (code:=0x100000100000100000100000100000100000100000100000100000100000100000100000100000100000100000180000180000180000180000180000180000200000200000200000280000280000300000380000400000500000600000780000a00000d8000148000238000480000c200) (by decide +kernel))

private theorem checked44 : Covered 44 :=
  maxSafe (n:=3) (by decide)
  (block_ok (b:=44) (s:=2) (len:=1) (code:=0x100000100000100000100000100000100000100000100000100000100000100000100000100000100000100000180000180000180000180000180000180000200000200000200000280000280000300000300000380000480000500000680000800000a80000f0000168000270000508000df00) (by decide +kernel))

private theorem checked45 : Covered 45 :=
  maxSafe (n:=3) (by decide)
  (block_ok (b:=45) (s:=2) (len:=1) (code:=0x100000100000100000100000100000100000100000100000100000100000100000100000100000100000100000180000180000180000180000180000180000180000200000200000200000280000280000300000380000400000480000580000680000880000b80001000001880002b00005a80010000) (by decide +kernel))

private theorem checked46 : Covered 46 :=
  maxSafe (n:=3) (by decide)
  (block_ok (b:=46) (s:=2) (len:=1) (code:=0x100000100000100000100000100000100000100000100000100000100000100000100000100000100000100000100000180000180000180000180000180000180000200000200000200000280000280000300000300000380000400000500000580000700000900000c00001180001b00002f80006580012600) (by decide +kernel))

private theorem checked47 : Covered 47 :=
  maxSafe (n:=3) (by decide)
  (block_ok (b:=47) (s:=2) (len:=1) (code:=0x100000100000100000100000100000100000100000100000100000100000100000100000100000100000100000100000180000180000180000180000180000180000180000200000200000200000280000280000300000380000380000480000500000600000780000980000d00001280001d80003480007200015200) (by decide +kernel))

private theorem checked48 : Covered 48 :=
  maxSafe (n:=3) (by decide)
  (block_ok (b:=48) (s:=2) (len:=1) (code:=0x100000100000100000100000100000100000100000100000100000100000100000100000100000100000100000100000100000180000180000180000180000180000180000200000200000200000280000280000280000300000380000400000480000580000680000800000a80000e00001400002000003a00008000018400) (by decide +kernel))

private theorem checked49 : Covered 49 :=
  maxSafe (n:=3) (by decide)
  (block_ok (b:=49) (s:=2) (len:=1) (code:=0x100000100000100000100000100000100000100000100000100000100000100000100000100000100000100000100000100000180000180000180000180000180000180000180000200000200000200000280000280000300000300000380000400000480000580000700000880000b00000f00001600002300004000008f8001bd80) (by decide +kernel))

private theorem checked50 : Covered 50 :=
  maxSafe (n:=3) (by decide)
  (block_ok (b:=50) (s:=2) (len:=1) (code:=0x100000100000100000100000100000100000100000100000100000100000100000100000100000100000100000100000100000180000180000180000180000180000180000180000200000200000200000200000280000280000300000380000380000480000500000600000700000900000b8000100000178000260000468000a180020000) (by decide +kernel))

private theorem checked51 : Covered 51 :=
  maxSafe (n:=3) (by decide)
  (block_ok (b:=51) (s:=2) (len:=1) (code:=0x100000100000100000100000100000100000100000100000100000100000100000100000100000100000100000100000100000100000180000180000180000180000180000180000180000200000200000200000280000280000300000300000380000400000480000500000600000780000980000c80001100001980002980004e0000b500024c00) (by decide +kernel))

private theorem checked52 : Covered 52 :=
  maxSafe (n:=3) (by decide)
  (block_ok (b:=52) (s:=2) (len:=1) (code:=0x100000100000100000100000100000100000100000100000100000100000100000100000100000100000100000100000100000100000180000180000180000180000180000180000180000200000200000200000200000280000280000300000300000380000400000480000580000680000800000a00000d00001280001b80002d8000560000cb0002a380) (by decide +kernel))

private theorem checked53 : Covered 53 :=
  maxSafe (n:=3) (by decide)
  (block_ok (b:=53) (s:=2) (len:=1) (code:=0x100000100000100000100000100000100000100000100000100000100000100000100000100000100000100000100000100000100000180000180000180000180000180000180000180000180000200000200000200000280000280000280000300000380000380000400000500000580000700000880000a80000e00001380001d80003180005f0000e400030800) (by decide +kernel))

private theorem checked54 : Covered 54 :=
  maxSafe (n:=3) (by decide)
  (block_ok (b:=54) (s:=2) (len:=1) (code:=0x100000100000100000100000100000100000100000100000100000100000100000100000100000100000100000100000100000100000100000180000180000180000180000180000180000180000200000200000200000200000280000280000300000300000380000400000480000500000600000700000900000b80000f00001500002000003600006900010000037b80) (by decide +kernel))

private theorem checked55 : Covered 55 :=
  maxSafe (n:=3) (by decide)
  (block_ok (b:=55) (s:=2) (len:=1) (code:=0x100000100000100000100000100000100000100000100000100000100000100000100000100000100000100000100000100000100000100000180000180000180000180000180000180000180000180000200000200000200000280000280000280000300000300000380000400000480000580000680000780000980000c00001000001680002280003a80007400011f80040000) (by decide +kernel))

private theorem checked56 : Covered 56 :=
  maxSafe (n:=3) (by decide)
  (block_ok (b:=56) (s:=2) (len:=1) (code:=0x100000100000100000100000100000100000100000100000100000100000100000100000100000100000100000100000100000100000100000100000180000180000180000180000180000180000180000200000200000200000200000280000280000300000300000380000380000400000500000580000680000800000a00000c80001100001800002580004000008000014280049880) (by decide +kernel))

private theorem checked57 : Covered 57 :=
  maxSafe (n:=3) (by decide)
  (block_ok (b:=57) (s:=2) (len:=1) (code:=0x100000100000100000100000100000100000100000100000100000100000100000100000100000100000100000100000100000100000100000100000180000180000180000180000180000180000180000180000200000200000200000200000280000280000300000300000380000400000480000500000600000700000880000a80000d80001200001a00002880004600008d80016a00054700) (by decide +kernel))

private theorem checked58 : Covered 58 :=
  maxSafe (n:=3) (by decide)
  (block_ok (b:=58) (s:=2) (len:=1) (code:=0x100000100000100000100000100000100000100000100000100000100000100000100000100000100000100000100000100000100000100000100000180000180000180000180000180000180000180000180000200000200000200000200000280000280000280000300000300000380000400000480000500000600000700000900000b00000e00001380001c00002b80004c00009c00019680061000) (by decide +kernel))

private theorem checked59 : Covered 59 :=
  maxSafe (n:=3) (by decide)
  (block_ok (b:=59) (s:=2) (len:=1) (code:=0x100000100000100000100000100000100000100000100000100000100000100000100000100000100000100000100000100000100000100000100000100000180000180000180000180000180000180000180000180000200000200000200000200000280000280000300000300000380000380000400000500000580000680000780000900000b80000f00001480001e00002f0000530000ac8001c80006f700) (by decide +kernel))

private theorem checked60 : Covered 60 :=
  maxSafe (n:=3) (by decide)
  (block_ok (b:=60) (s:=2) (len:=1) (code:=0x100000100000100000100000100000100000100000100000100000100000100000100000100000100000100000100000100000100000100000100000100000180000180000180000180000180000180000180000180000200000200000200000200000280000280000280000300000300000380000400000480000500000580000680000800000980000c00001000001600002000003300005a8000be00020000080000) (by decide +kernel))

private theorem checked61 : Covered 61 :=
  maxSafe (n:=3) (by decide)
  (block_ok (b:=61) (s:=2) (len:=1) (code:=0x100000100000100000100000100000100000100000100000100000100000100000100000100000100000100000100000100000100000100000100000100000180000180000180000180000180000180000180000180000180000200000200000200000200000280000280000280000300000380000380000400000480000500000600000700000880000a00000d0000110000178000228000370000628000d200023e80093080) (by decide +kernel))

private theorem checked62 : Covered 62 :=
  maxSafe (n:=3) (by decide)
  (block_ok (b:=62) (s:=2) (len:=1) (code:=0x100000100000100000100000100000100000100000100000100000100000100000100000100000100000100000100000100000100000100000100000100000100000180000180000180000180000180000180000180000180000200000200000200000200000280000280000280000300000300000380000380000400000480000580000600000780000880000a80000d80001200001900002500003b80006b8000e8000285000a8e80) (by decide +kernel))

private theorem checked63 : Covered 63 :=
  maxSafe (n:=3) (by decide)
  (block_ok (b:=63) (s:=2) (len:=1) (code:=0x100000100000100000100000100000100000100000100000100000100000100000100000100000100000100000100000100000100000100000100000100000100000180000180000180000180000180000180000180000180000180000200000200000200000200000280000280000280000300000300000380000400000480000500000580000680000780000900000b80000e80001300001a8000278000400000758001000002d4000c2000) (by decide +kernel))

private theorem checked64 : Covered 64 :=
  maxSafe (n:=3) (by decide)
  (block_ok (b:=64) (s:=2) (len:=1) (code:=0x100000100000100000100000100000100000100000100000100000100000100000100000100000100000100000100000100000100000100000100000100000100000180000180000180000180000180000180000180000180000180000200000200000200000200000200000280000280000300000300000380000380000400000480000500000600000680000800000980000c00000f00001400001c00002a00004500008000011a80032c800dee00) (by decide +kernel))

private theorem checked65 : Covered 65 :=
  maxSafe (n:=3) (by decide)
  (block_ok (b:=65) (s:=2) (len:=1) (code:=0x100000100000100000100000100000100000100000100000100000100000100000100000100000100000100000100000100000100000100000100000100000100000100000180000180000180000180000180000180000180000180000180000200000200000200000200000280000280000280000300000300000380000380000400000480000580000600000700000880000a00000c80001000001580001e00002d00004a80008b80013800039080100000) (by decide +kernel))

private theorem checked66 : Covered 66 :=
  maxSafe (n:=3) (by decide)
  (block_ok (b:=66) (s:=2) (len:=1) (code:=0x100000100000100000100000100000100000100000100000100000100000100000100000100000100000100000100000100000100000100000100000100000100000100000180000180000180000180000180000180000180000180000180000200000200000200000200000200000280000280000280000300000300000380000400000480000500000580000680000780000880000a80000d00001100001680002000003080005080009800015880040000126100) (by decide +kernel))

private theorem table : ∀ n, 5≤n → n<67 → Covered n :=
  peel (b:=5) checked5 <|
  peel (b:=6) checked6 <|
  peel (b:=7) checked7 <|
  peel (b:=8) checked8 <|
  peel (b:=9) checked9 <|
  peel (b:=10) checked10 <|
  peel (b:=11) checked11 <|
  peel (b:=12) checked12 <|
  peel (b:=13) checked13 <|
  peel (b:=14) checked14 <|
  peel (b:=15) checked15 <|
  peel (b:=16) checked16 <|
  peel (b:=17) checked17 <|
  peel (b:=18) checked18 <|
  peel (b:=19) checked19 <|
  peel (b:=20) checked20 <|
  peel (b:=21) checked21 <|
  peel (b:=22) checked22 <|
  peel (b:=23) checked23 <|
  peel (b:=24) checked24 <|
  peel (b:=25) checked25 <|
  peel (b:=26) checked26 <|
  peel (b:=27) checked27 <|
  peel (b:=28) checked28 <|
  peel (b:=29) checked29 <|
  peel (b:=30) checked30 <|
  peel (b:=31) checked31 <|
  peel (b:=32) checked32 <|
  peel (b:=33) checked33 <|
  peel (b:=34) checked34 <|
  peel (b:=35) checked35 <|
  peel (b:=36) checked36 <|
  peel (b:=37) checked37 <|
  peel (b:=38) checked38 <|
  peel (b:=39) checked39 <|
  peel (b:=40) checked40 <|
  peel (b:=41) checked41 <|
  peel (b:=42) checked42 <|
  peel (b:=43) checked43 <|
  peel (b:=44) checked44 <|
  peel (b:=45) checked45 <|
  peel (b:=46) checked46 <|
  peel (b:=47) checked47 <|
  peel (b:=48) checked48 <|
  peel (b:=49) checked49 <|
  peel (b:=50) checked50 <|
  peel (b:=51) checked51 <|
  peel (b:=52) checked52 <|
  peel (b:=53) checked53 <|
  peel (b:=54) checked54 <|
  peel (b:=55) checked55 <|
  peel (b:=56) checked56 <|
  peel (b:=57) checked57 <|
  peel (b:=58) checked58 <|
  peel (b:=59) checked59 <|
  peel (b:=60) checked60 <|
  peel (b:=61) checked61 <|
  peel (b:=62) checked62 <|
  peel (b:=63) checked63 <|
  peel (b:=64) checked64 <|
  peel (b:=65) checked65 <|
  peel (b:=66) checked66 <|
  (by intro n hl hu; omega)

private theorem certificate {b x : Nat} (hb : 5≤b) (hx : 2≤x) (hi : x^b<10^20) : Safe b x := by
  have hlt : b<67 := by
    apply Nat.lt_of_not_ge
    intro hn
    exact Nat.not_le_of_gt hi (Nat.le_trans (by decide : 10^20≤2^67)
      (Nat.le_trans (Nat.pow_le_pow_right (by decide : 0<2) hn) (Nat.pow_le_pow_left hx b)))
  exact table b hb hlt x hx hi

theorem high_separation {p q x y a b : Nat} (hp : 256≤p) (hq : q≤10^20)
    (hs : Short p q) (hx : Event p q x a) (hy : Event p q y b) (hn : x≠y)
    (ha : 5≤a) (hb : 5≤b) : False := by
  have he := different hs hx hy hn
  by_cases h : a<b
  · exact certificate hb hy.1.1 (Nat.lt_of_lt_of_le hy.2.2.2 hq)
      p q x a hp hs hy hx hn.symm (Or.inr ⟨ha,h⟩)
  · exact certificate ha hx.1.1 (Nat.lt_of_lt_of_le hx.2.2.2 hq)
      p q y b hp hs hx hy hn (Or.inr ⟨hb,by omega⟩)

private def group (a : Nat) : Nat := if 5≤a then 2 else if a=3 then 1 else 0

private theorem disjoint {p q x y a b : Nat} (hp : 256≤p) (hq : q≤10^20)
    (hs : Short p q) (hx : Event p q x a) (hy : Event p q y b) (hn : x≠y) :
    group a ≠ group b := by
  have he := different hs hx hy hn
  have heven := no_common_degree hs hx hy hn (by decide : 2≤2)
  have hhigh := high_separation hp hq hs hx hy hn
  have ha := hx.2.1
  have hb := hy.2.1
  have h1 : ¬ (2∣a ∧ 2∣b) := fun h => heven h.1 h.2
  have h2 : ¬ (5≤a ∧ 5≤b) := fun h => hhigh h.1 h.2
  unfold group
  split <;> split <;> (try split) <;> (try split) <;> omega

theorem no_four {p q : Nat} (hp : 256≤p) (hq : q≤10^20) (hs : Short p q) : ¬ Four p q := by
  rintro ⟨x,y,z,w,⟨a,hx⟩,⟨b,hy⟩,⟨c,hz⟩,⟨d,hw⟩,hxy,hxz,hyz,hxw,hyw,hzw⟩
  have h1 := disjoint hp hq hs hx hy hxy
  have h2 := disjoint hp hq hs hx hz hxz
  have h3 := disjoint hp hq hs hy hz hyz
  have h4 := disjoint hp hq hs hx hw hxw
  have h5 := disjoint hp hq hs hy hw hyw
  have h6 := disjoint hp hq hs hz hw hzw
  have ht : ∀ n, group n<3 := by intro n; unfold group; split <;> (try split) <;> decide
  have := ht a
  have := ht b
  have := ht c
  have := ht d
  omega

theorem large_short {p q : Nat} (hp : 256≤p) (hpq : p<q) (hq : q≤10^20)
    (hs : Short p q) (hc : Clear p q) : L (q-1)<p*L p := by
  apply Nat.lt_of_not_ge
  intro hf
  obtain ⟨_,⟨y,hy⟩,⟨z,hz⟩⟩ := (short_gap_iff hp hpq hs hc (no_four hp hq hs)).mp hf
  have hd : q≤2*p := by have := short_ratio hp hs; omega
  have hn : z≠y := by intro h; subst z; exact distinct_base hd hy hz (by decide)
  exact certificate (by decide : 5≤5) hz.1.1 (Nat.lt_of_lt_of_le hz.2.2.2 hq)
    p q y 3 hp hs hz hy hn (Or.inl ⟨rfl,rfl⟩)

/- Small endpoints are covered by overlapping LCM comparisons at prime cutoffs.
No assertion about completeness of this list is needed. -/
private def testPrime (n : Nat) : Bool :=
  decide (1<n) && (List.range n).all fun d => decide (d≤1 ∨ ¬ d∣n)

private theorem prime_sound {n : Nat} (h : testPrime n=true) : Prime n := by
  unfold testPrime at h
  simp only [Bool.and_eq_true,decide_eq_true_eq] at h
  refine ⟨h.1,?_⟩
  intro d hd
  have hp : 0<n := by omega
  have hl := Nat.le_of_dvd hp hd
  have hd' := Nat.pos_of_dvd_of_pos hd hp
  by_cases he : d=n
  · exact Or.inr he
  have h1 := List.all_eq_true.mp h.2 d (List.mem_range.mpr (by omega))
  have h2 := of_decide_eq_true h1
  exact Or.inl (by omega)

private def CoversFrom (m : Nat) : Prop :=
  ∀ p q, m≤p → p<256 → Clear p q → L (q-1)<p*L p

private theorem step {m n : Nat} (h : testPrime n=true)
    (hlt : L (n-1)<m*L m) (tail : CoversFrom n) : CoversFrom m := by
  intro p q hl hu hc
  by_cases hnp : n≤p
  · exact tail p q hnp hu hc
  have hq : q≤n := Nat.le_of_not_lt fun hq => hc n (by omega) hq (prime_sound h)
  exact Nat.lt_of_le_of_lt
    (Nat.le_of_dvd (pos _) (monotone (Nat.sub_le_sub_right hq 1)))
    (Nat.lt_of_lt_of_le hlt (Nat.mul_le_mul hl (Nat.le_of_dvd (pos _) (monotone hl))))

private theorem small : CoversFrom 2 :=
  step (n:=3) (by decide +kernel) (by decide +kernel) <|
  step (n:=5) (by decide +kernel) (by decide +kernel) <|
  step (n:=7) (by decide +kernel) (by decide +kernel) <|
  step (n:=11) (by decide +kernel) (by decide +kernel) <|
  step (n:=13) (by decide +kernel) (by decide +kernel) <|
  step (n:=17) (by decide +kernel) (by decide +kernel) <|
  step (n:=19) (by decide +kernel) (by decide +kernel) <|
  step (n:=23) (by decide +kernel) (by decide +kernel) <|
  step (n:=29) (by decide +kernel) (by decide +kernel) <|
  step (n:=31) (by decide +kernel) (by decide +kernel) <|
  step (n:=37) (by decide +kernel) (by decide +kernel) <|
  step (n:=41) (by decide +kernel) (by decide +kernel) <|
  step (n:=43) (by decide +kernel) (by decide +kernel) <|
  step (n:=47) (by decide +kernel) (by decide +kernel) <|
  step (n:=53) (by decide +kernel) (by decide +kernel) <|
  step (n:=59) (by decide +kernel) (by decide +kernel) <|
  step (n:=61) (by decide +kernel) (by decide +kernel) <|
  step (n:=67) (by decide +kernel) (by decide +kernel) <|
  step (n:=71) (by decide +kernel) (by decide +kernel) <|
  step (n:=73) (by decide +kernel) (by decide +kernel) <|
  step (n:=79) (by decide +kernel) (by decide +kernel) <|
  step (n:=83) (by decide +kernel) (by decide +kernel) <|
  step (n:=89) (by decide +kernel) (by decide +kernel) <|
  step (n:=97) (by decide +kernel) (by decide +kernel) <|
  step (n:=101) (by decide +kernel) (by decide +kernel) <|
  step (n:=103) (by decide +kernel) (by decide +kernel) <|
  step (n:=107) (by decide +kernel) (by decide +kernel) <|
  step (n:=109) (by decide +kernel) (by decide +kernel) <|
  step (n:=113) (by decide +kernel) (by decide +kernel) <|
  step (n:=127) (by decide +kernel) (by decide +kernel) <|
  step (n:=131) (by decide +kernel) (by decide +kernel) <|
  step (n:=137) (by decide +kernel) (by decide +kernel) <|
  step (n:=139) (by decide +kernel) (by decide +kernel) <|
  step (n:=149) (by decide +kernel) (by decide +kernel) <|
  step (n:=151) (by decide +kernel) (by decide +kernel) <|
  step (n:=157) (by decide +kernel) (by decide +kernel) <|
  step (n:=163) (by decide +kernel) (by decide +kernel) <|
  step (n:=167) (by decide +kernel) (by decide +kernel) <|
  step (n:=173) (by decide +kernel) (by decide +kernel) <|
  step (n:=179) (by decide +kernel) (by decide +kernel) <|
  step (n:=181) (by decide +kernel) (by decide +kernel) <|
  step (n:=191) (by decide +kernel) (by decide +kernel) <|
  step (n:=193) (by decide +kernel) (by decide +kernel) <|
  step (n:=197) (by decide +kernel) (by decide +kernel) <|
  step (n:=199) (by decide +kernel) (by decide +kernel) <|
  step (n:=211) (by decide +kernel) (by decide +kernel) <|
  step (n:=223) (by decide +kernel) (by decide +kernel) <|
  step (n:=227) (by decide +kernel) (by decide +kernel) <|
  step (n:=229) (by decide +kernel) (by decide +kernel) <|
  step (n:=233) (by decide +kernel) (by decide +kernel) <|
  step (n:=239) (by decide +kernel) (by decide +kernel) <|
  step (n:=241) (by decide +kernel) (by decide +kernel) <|
  step (n:=251) (by decide +kernel) (by decide +kernel) <|
  step (n:=257) (by decide +kernel) (by decide +kernel) <|
  (by intro p q hl hu; omega)

/-- For consecutive primes below the cutoff it suffices to prove the gap bound.
In fact neither endpoint needs to be prime. -/
theorem bounded_short {p q : Nat} (hp : 2≤p) (hpq : p<q) (hq : q≤10^20)
    (hs : Short p q) (hc : Clear p q) : L (q-1)<p*L p := by
  by_cases h : 256≤p
  · exact large_short h hpq hq hs hc
  · exact small p q hp (by omega) hc

#print axioms universal
#print axioms quotient_test
#print axioms fails_iff
#print axioms triple_forces
#print axioms no_common_degree
#print axioms dichotomy
#print axioms short_gap_iff
#print axioms high_separation
#print axioms no_four
#print axioms bounded_short

end Contribution.GapProduct
