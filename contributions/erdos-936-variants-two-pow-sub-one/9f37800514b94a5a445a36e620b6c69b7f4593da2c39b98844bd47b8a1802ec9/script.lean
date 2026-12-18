import Init

/-!
# Descent for powerful Mersenne numbers

If m has no small nonunit divisor below p, every nonunit divisor of
2^m - 1 exceeds p. This permits cancellation when peeling the factor p
off the exponent p*m. The arithmetic core uses no external library.
-/
namespace Contribution.MersenneDescent

def IsPrime (q : Nat) := 2 ≤ q ∧ ∀ d : Nat, d ∣ q → d = 1 ∨ d = q
def Full (x : Nat) := ∀ q : Nat, IsPrime q → q ∣ x → q^2 ∣ x
def Rough (p m : Nat) := ∀ a : Nat, 1 < a → a ∣ m → p ≤ a
def M (m : Nat) := 2^m-1

theorem return_of_dvd {q m : Nat} (hq : 1 < q) (hd : q ∣ M m) : 2^m % q = 1 := by
  have hp := Nat.pow_pos (n:=m) (by decide : 0 < 2)
  have e : 2^m = M m + 1 := by unfold M; omega
  rw [e,Nat.add_mod,Nat.mod_eq_zero_of_dvd hd,Nat.zero_add,Nat.mod_mod,Nat.mod_eq_of_lt hq]

theorem period_mod {q a b : Nat} (ha : 2^a % q = 1) :
    2^b % q = 2^(b%a) % q := by
  calc
    2^b % q = 2^(a*(b/a)+b%a) % q := by rw [Nat.div_add_mod]
    _ = ((2^a)^(b/a)*2^(b%a)) % q := by rw [Nat.pow_add,Nat.pow_mul]
    _ = (((2^a%q)^(b/a))*2^(b%a)) % q := by
      rw [Nat.mul_mod,Nat.pow_mod (2^a),← Nat.mul_mod]
    _ = _ := by rw [ha,Nat.one_pow,Nat.one_mul]

theorem period_gcd {q a b : Nat} (ha : 2^a % q = 1) (hb : 2^b % q = 1) :
    2^(Nat.gcd a b) % q = 1 := by
  induction a using Nat.strongRecOn generalizing b with
  | ind a ih =>
    cases a with
    | zero => simpa using hb
    | succ a =>
      rw [Nat.gcd_rec]
      exact ih (b%(a+1)) (Nat.mod_lt _ (by omega)) ((period_mod ha).symm.trans hb) ha

theorem no_short {p m q d : Nat} (hq : 1 < q) (hm : Rough p m)
    (he : 2^m % q = 1) (hd : 0 < d) (hlt : d < p) : 2^d % q ≠ 1 := by
  intro h
  have hg := period_gcd h he
  have hl := Nat.gcd_dvd_left d m
  have hup := Nat.le_of_dvd hd hl
  have hp : 0 < Nat.gcd d m := by
    have := Nat.gcd_pos_of_pos_left m hd
    omega
  have hone : Nat.gcd d m = 1 := by
    by_cases hb : 1 < Nat.gcd d m
    · have := hm _ hb (Nat.gcd_dvd_right d m)
      omega
    · omega
  rw [hone,Nat.pow_one] at hg
  by_cases h2 : q=2
  · subst q; contradiction
  · rw [Nat.mod_eq_of_lt (by omega : 2 < q)] at hg; contradiction

/-- All nontrivial divisors are large, including composite ones. -/
theorem divisor_growth {p m q : Nat} (hpm : p ≤ m) (hm : Rough p m)
    (hq : 1 < q) (hd : q ∣ M m) : p < q := by
  have he := return_of_dvd hq hd
  let f := fun i : Nat => (2^i % q)-1
  have nz : ∀ i : Nat, i < p → 0 < 2^i%q := by
    intro i hi
    cases hz : 2^i%q with
    | zero =>
      have ht : 2^(i+(m-i))%q = 1 := by rw [Nat.add_sub_of_le (by omega)]; exact he
      rw [Nat.pow_add,Nat.mul_mod,hz,Nat.zero_mul,Nat.zero_mod] at ht
      contradiction
    | succ => omega
  have hlist : ((List.range p).map f).Nodup := by
    unfold List.Nodup
    rw [List.pairwise_map]
    apply List.Pairwise.imp_of_mem _ List.pairwise_lt_range
    intro i j hi hj hij heq
    have hi' := List.mem_range.mp hi
    have hj' := List.mem_range.mp hj
    have hi0 := nz i hi'
    have hj0 := nz j hj'
    change (2^i%q)-1 = (2^j%q)-1 at heq
    have hs : 2^i%q = 2^j%q := by omega
    let d := j-i
    have hs' : 2^(i+d)%q = 2^i%q := by rw [show i+d=j by unfold d; omega,hs]
    have hreturn : 2^(m+d)%q = 1 := by
      calc
        _ = 2^((i+d)+(m-i))%q := by rw [show i+d+(m-i)=m+d by omega]
        _ = 2^(i+(m-i))%q := by rw [Nat.pow_add (2 : Nat) (i+d),Nat.mul_mod,hs',← Nat.mul_mod,← Nat.pow_add]
        _ = 1 := by rw [Nat.add_sub_of_le (by omega)]; exact he
    rw [Nat.pow_add,Nat.mul_mod,he,Nat.one_mul,Nat.mod_mod] at hreturn
    exact no_short hq hm he (by unfold d; omega : 0 < d) (by unfold d; omega) hreturn
  have sub : (List.range p).map f ⊆ List.range (q-1) := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
    have := Nat.mod_lt (2^i) (by omega : 0 < q)
    apply List.mem_range.mpr
    unfold f
    omega
  have := hlist.length_le_of_subset sub
  rw [List.length_map,List.length_range,List.length_range] at this
  omega

/-- Truncate the binomial expansion modulo q². -/
theorem expansion {q u : Nat} (h : q ∣ u) (k : Nat) :
    ∃ t : Nat, (u+1)^k = 1 + u*k + q^2*t := by
  induction k with
  | zero => exact ⟨0, by simp⟩
  | succ k ih =>
    obtain ⟨t,ht⟩ := ih
    obtain ⟨r,hr⟩ := h
    refine ⟨r*r*k + t*u + t,?_⟩
    rw [Nat.pow_succ, ht, Nat.mul_add, Nat.mul_one, Nat.add_mul, Nat.add_mul, Nat.one_mul,
      Nat.mul_succ, Nat.mul_add (q^2), Nat.mul_add (q^2)]
    have h1 : u*k*u = q^2*(r*r*k) := by rw [hr,Nat.pow_two]; ac_rfl
    rw [h1,Nat.mul_assoc (q^2) t u]
    omega

/-- For any base u+1 and any q dividing u, the exact lifting test. -/
theorem lift_iff {q u : Nat} (h : q ∣ u) (k : Nat) :
    q^2 ∣ (u+1)^k-1 ↔ q^2 ∣ u*k := by
  obtain ⟨t,ht⟩ := expansion h k
  rw [ht,show 1+u*k+q^2*t-1=u*k+q^2*t by omega]
  exact Nat.dvd_add_left (Nat.dvd_mul_right _ _)

theorem mul_formula (m k : Nat) : M (m*k) = (M m+1)^k-1 := by
  have hp := Nat.pow_pos (n:=m) (by decide : 0 < 2)
  unfold M
  rw [Nat.pow_mul,Nat.sub_add_cancel hp]

theorem divisor_lifts {q m : Nat} (hd : q ∣ M m) (k : Nat) : q ∣ M (m*k) := by
  obtain ⟨t,ht⟩ := expansion hd k
  rw [mul_formula,ht,show 1+M m*k+q^2*t-1=M m*k+q^2*t by omega]
  apply Nat.dvd_add
  · exact Nat.dvd_trans hd (Nat.dvd_mul_right _ _)
  · rw [Nat.pow_two,Nat.mul_assoc]; exact Nat.dvd_mul_right _ _

theorem coprime_small {q k : Nat} (hq : IsPrime q) (hk : 0 < k) (hlt : k < q) :
    q.Coprime k := by
  apply Nat.coprime_iff_gcd_eq_one.mpr
  rcases hq.2 _ (Nat.gcd_dvd_left q k) with h | h
  · exact h
  · have := Nat.le_of_dvd hk (Nat.gcd_dvd_right q k)
    omega

/-- Delete an entire multiplier as long as it has no common prime divisor
with the smaller Mersenne number. -/
theorem descend {m k : Nat} (hf : Full (M (m*k)))
    (hc : ∀ q, IsPrime q → q ∣ M m → q.Coprime k) : Full (M m) := by
  intro q hq hd
  have hs := hf q hq (divisor_lifts hd k)
  rw [mul_formula] at hs
  exact ((hc q hq hd).pow_left 2).dvd_of_dvd_mul_right ((lift_iff hd k).mp hs)

/-- This drops the least prime from the exponent, and more generally any
factor bounded by every nontrivial divisor of the remaining exponent. -/
theorem peel {p m : Nat} (hp : 0 < p) (hpm : p ≤ m) (hr : Rough p m)
    (hf : Full (M (m*p))) : Full (M m) := by
  apply descend hf
  intro q hq hd
  exact coprime_small hq hp (divisor_growth hpm hr hq.1 hd)

theorem least_divisor (n : Nat) (hn : 1 < n) :
    ∃ p, 1 < p ∧ p ∣ n ∧ Rough p n := by
  have aux : ∀ x : Nat, 1 < x → x ∣ n → ∃ p, 1 < p ∧ p ∣ n ∧ Rough p n := by
    intro x
    induction x using Nat.strongRecOn with
    | ind x ih =>
      intro h hx
      by_cases hsmall : ∃ y, 1 < y ∧ y ∣ n ∧ y < x
      · obtain ⟨y,hy,hd,hl⟩ := hsmall
        exact ih y hl hy hd
      · refine ⟨x,h,hx,?_⟩
        intro y hy hd
        exact Nat.le_of_not_lt (fun hl => hsmall ⟨y,hy,hd,hl⟩)
  exact aux n hn (Nat.dvd_refl n)

/-- Every exception at exponent n > 1 forces an exception at the
largest prime factor of n. -/
theorem largest_prime {n : Nat} (hn : 1 < n) (hf : Full (M n)) :
    ∃ r, IsPrime r ∧ r ∣ n ∧ Full (M r) ∧ ∀ a, IsPrime a → a ∣ n → a ≤ r := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    obtain ⟨p,hp,hd,hr⟩ := least_divisor n hn
    obtain ⟨m,hm⟩ := hd
    have hmp : n = m*p := hm.trans (Nat.mul_comm _ _)
    have hmn : m ∣ n := ⟨p,hmp⟩
    have hpos : 0 < m := by
      cases m with
      | zero => simp at hm; omega
      | succ => omega
    by_cases h1 : m=1
    · have he : n=p := by rw [hm,h1,Nat.mul_one]
      refine ⟨n,⟨hn,?_⟩,Nat.dvd_refl _,hf,fun a _ ha => Nat.le_of_dvd (by omega) ha⟩
      intro a ha
      have hlow : 0 < a := by
        cases a with
        | zero => simp at ha; omega
        | succ => omega
      by_cases h2 : 1 < a
      · have := hr a h2 ha
        have := Nat.le_of_dvd (by omega : 0 < n) ha
        omega
      · omega
    · have hpm := hr _ (by omega : 1 < m) hmn
      have hrough : Rough p m := fun a ha hd => hr a ha (Nat.dvd_trans hd hmn)
      have hlt : m < n := by
        have := Nat.mul_lt_mul_of_pos_left hp hpos
        rw [Nat.mul_one,← hmp] at this
        exact this
      have hfm : Full (M m) := peel (by omega) hpm hrough (by rw [← hmp]; exact hf)
      obtain ⟨r,hpr,hdr,hfr,hmax⟩ := ih m hlt (by omega) hfm
      refine ⟨r,hpr,Nat.dvd_trans hdr hmn,hfr,?_⟩
      intro a ha hda
      by_cases h : a ≤ p
      · exact Nat.le_trans h (hrough r hpr.1 hdr)
      · rw [hmp] at hda
        exact hmax a ha ((coprime_small ha (by omega) (by omega : p < a)).dvd_of_dvd_mul_right hda)

def BoundedAt (p : Nat) : Prop :=
  ∃ B, ∀ n, 0 < n → Rough p n → Full (M n) → n ≤ B

def PrimeBound : Prop :=
  ∃ B, ∀ r, IsPrime r → Full (M r) → r ≤ B

/-- At least one term must fail on each indicated geometric progression.
Only prime ratios and initial terms with strictly larger prime factors are needed. -/
def Breaks : Prop :=
  ∀ p, IsPrime p → ∀ m, 0 < m → Rough (p+1) m → ∃ j : Nat, ¬ Full (M (m*p^j))

theorem minimal_prime {p n : Nat} (hp : 1 < p) (hr : Rough p n) (hd : p ∣ n) :
    IsPrime p := by
  refine ⟨hp,?_⟩
  intro d h
  have h1 : 0 < d := by
    cases d with
    | zero => simp at h; omega
    | succ => omega
  have hu := Nat.le_of_dvd (by omega : 0<p) h
  by_cases h2 : 1 < d
  · have := hr d h2 (Nat.dvd_trans h hd)
    omega
  · omega

theorem one_full : Full (M 1) := by
  intro q hq hd
  change q ∣ 1 at hd
  have := Nat.le_of_dvd (by decide : 0 < 1) hd
  have := hq.1
  omega

/-- Strip off all copies of p, retaining the full sequence of intermediate facts. -/
theorem strip {n p : Nat} (hp : 1 < p) (hn : 0 < n) (hr : Rough p n)
    (hf : Full (M n)) :
    ∃ m k : Nat, 0 < m ∧ Rough (p+1) m ∧ n = m*p^k ∧
      ∀ j, j ≤ k → Full (M (m*p^j)) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hd : p ∣ n
    · obtain ⟨a,ha⟩ := hd
      rw [Nat.mul_comm] at ha
      have hap : 0 < a := by
        cases a with
        | zero => simp at ha; omega
        | succ => omega
      have ha' : a ∣ n := ⟨p,ha⟩
      have hrough : Rough p a := fun d h hd => hr d h (Nat.dvd_trans hd ha')
      have hfa : Full (M a) := by
        by_cases he : a = 1
        · rw [he]; exact one_full
        · exact peel (by omega) (hr a (by omega) ha') hrough (by rw [← ha]; exact hf)
      have ha_lt : a < n := by
        have := Nat.mul_lt_mul_of_pos_left hp hap
        rw [Nat.mul_one,← ha] at this
        exact this
      obtain ⟨m,k,hpos,hrough',he,hchain⟩ := ih a ha_lt hap hrough hfa
      have en : n = m*p^(k+1) := by rw [Nat.pow_succ,← Nat.mul_assoc,← he,← ha]
      refine ⟨m,k+1,hpos,hrough',en,?_⟩
      intro j hj
      by_cases hl : j ≤ k
      · exact hchain j hl
      · rw [show j=k+1 by omega,← en]
        exact hf
    · refine ⟨n,0,hn,?_,by simp,?_⟩
      · intro a h1 ha
        have := hr a h1 ha
        by_cases h : p=a
        · exact False.elim (hd (h ▸ ha))
        · omega
      · intro j hj
        rw [show j=0 by omega,Nat.pow_zero,Nat.mul_one]
        exact hf

private theorem bounded_breaks (h : Breaks) {p : Nat} (hp : IsPrime p) (B : Nat) :
    ∃ C : Nat, ∀ m, m ≤ B → 0 < m → Rough (p+1) m →
      ∃ j : Nat, m*p^j ≤ C ∧ ¬ Full (M (m*p^j)) := by
  induction B with
  | zero => exact ⟨0,fun m hl hn => by omega⟩
  | succ B ih =>
    obtain ⟨C,hc⟩ := ih
    by_cases hr : Rough (p+1) (B+1)
    · obtain ⟨j,hj⟩ := h p hp (B+1) (by omega) hr
      refine ⟨C + (B+1)*p^j,?_⟩
      intro m hl hm hr'
      by_cases he : m = B+1
      · subst m
        exact ⟨j,by omega,hj⟩
      obtain ⟨i,hi,hh⟩ := hc m (by omega) hm hr'
      exact ⟨i,by omega,hh⟩
    · refine ⟨C,?_⟩
      intro m hl hm hr'
      have hne : m ≠ B+1 := fun he => hr (he ▸ hr')
      exact hc m (by omega) hm hr'

theorem lower_bound_step {p : Nat} (hp : 1 < p) (h : Breaks)
    (hb : BoundedAt (p+1)) : BoundedAt p := by
  obtain ⟨B,hB⟩ := hb
  by_cases hpr : IsPrime p
  · obtain ⟨C,hC⟩ := bounded_breaks h hpr B
    refine ⟨C,?_⟩
    intro n hn hr hf
    obtain ⟨m,k,hm,hr',he,hseq⟩ := strip hp hn hr hf
    have h0 := hseq 0 (Nat.zero_le k)
    rw [Nat.pow_zero,Nat.mul_one] at h0
    obtain ⟨j,hj,fail⟩ := hC m (hB m hm hr' h0) hm hr'
    have hnle : ¬ j ≤ k := fun hle => fail (hseq j hle)
    rw [he]
    exact Nat.le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega : 0<p)
        (by omega : k ≤ j))) hj
  · refine ⟨B,?_⟩
    intro n hn hr hf
    apply hB n hn _ hf
    intro a ha hd
    have := hr a ha hd
    have hne : p ≠ a := fun he => hpr (minimal_prime hp hr (he ▸ hd))
    omega

/-- Prime exponents and single-ratio progressions suffice for the full target. -/
theorem finiteness_iff :
    (∃ B : Nat, ∀ n : Nat, B < n → ¬ Full (M n)) ↔ PrimeBound ∧ Breaks := by
  constructor
  · rintro ⟨B,hB⟩
    constructor
    · refine ⟨B,?_⟩
      intro r _ hf
      exact Nat.le_of_not_lt (fun hl => hB r hl hf)
    · intro p hp m hm _
      have h2 := hp.1
      have hpow : B < p^B := by
        clear hB
        induction B with
        | zero => simp
        | succ B ih =>
          have := Nat.mul_le_mul_left (p^B) h2
          rw [Nat.pow_succ]
          omega
      exact ⟨B,hB _ (Nat.lt_of_lt_of_le hpow (Nat.le_mul_of_pos_left _ hm))⟩
  · rintro ⟨⟨B,hB⟩,h⟩
    have start : BoundedAt (2+B) := by
      refine ⟨1,?_⟩
      intro n hn hr hf
      apply Nat.le_of_not_lt
      intro hlt
      obtain ⟨r,hrp,hd,hf',_⟩ := largest_prime hlt hf
      have := hr r hrp.1 hd
      have := hB r hrp hf'
      omega
    have down : ∀ k : Nat, BoundedAt (2+k) → BoundedAt 2 := by
      intro k
      induction k with
      | zero => exact fun h => h
      | succ k ih =>
        intro hb
        exact ih (lower_bound_step (by omega : 1 < 2+k) h hb)
    obtain ⟨C,hC⟩ := down B start
    refine ⟨C,?_⟩
    intro n hn hf
    exact Nat.not_lt_of_ge (hC n (by omega) (fun _ h _ => h) hf) hn

/-- A simple prime factor at any divisor of the exponent must divide
the complementary factor if the Mersenne number is powerful. -/
theorem forced_factor {m k q : Nat} (hf : Full (M (m*k))) (hq : IsPrime q)
    (hd : q ∣ M m) (hs : ¬ q^2 ∣ M m) : q ∣ k := by
  by_cases h : q ∣ k
  · exact h
  exfalso
  have hc : q.Coprime k := by
    apply Nat.coprime_iff_gcd_eq_one.mpr
    rcases hq.2 _ (Nat.gcd_dvd_left q k) with he | he
    · exact he
    · exact False.elim (h (he ▸ Nat.gcd_dvd_right q k))
  have hsq := hf q hq (divisor_lifts hd k)
  rw [mul_formula] at hsq
  exact hs ((hc.pow_left 2).dvd_of_dvd_mul_right ((lift_iff hd k).mp hsq))

def AtMost (B : Nat) : Prop := ∀ r, IsPrime r → Full (M r) → r ≤ B

theorem factor_bound {B n p : Nat} (hb : AtMost B) (hn : 0 < n) (hf : Full (M n))
    (hp : IsPrime p) (hd : p ∣ n) : p ≤ B := by
  have := Nat.le_of_dvd hn hd
  have := hp.1
  obtain ⟨r,hr,_,he,hmax⟩ := largest_prime (by omega : 1 < n) hf
  exact Nat.le_trans (hmax p hp hd) (hb r hr he)

/-- One witness excludes every multiple of the indicated index. -/
theorem exclude_multiples {B d q : Nat} (hb : AtMost B)
    (hq : IsPrime q) (hB : B < q) (hd : q ∣ M d) (hs : ¬ q^2 ∣ M d)
    {n : Nat} (hn : 0 < n) (h : d ∣ n) : ¬ Full (M n) := by
  intro hf
  obtain ⟨k,rfl⟩ := h
  have ht := forced_factor hf hq hd hs
  exact Nat.not_lt_of_ge (factor_bound hb hn hf hq
    (Nat.dvd_trans ht (Nat.dvd_mul_left k d))) hB

/-- After bounding exceptional prime indices by B, a finite family of
witnesses, one per prime at most B, suffices for the full finiteness goal. -/
theorem prime_power_test {B : Nat} (hb : AtMost B)
    (hw : ∀ p, IsPrime p → p ≤ B → ∃ j q : Nat,
      IsPrime q ∧ B < q ∧ q ∣ M (p^j) ∧ ¬ q^2 ∣ M (p^j)) :
    ∃ C : Nat, ∀ n : Nat, C < n → ¬ Full (M n) := by
  apply finiteness_iff.mpr
  refine ⟨⟨B,hb⟩,?_⟩
  intro p hp m hm _
  have hpos : 0 < p := Nat.lt_trans (by decide : 0 < 1) hp.1
  by_cases hl : p ≤ B
  · obtain ⟨j,q,hq,hB,hd,hs⟩ := hw p hp hl
    exact ⟨j,exclude_multiples hb hq hB hd hs
      (Nat.mul_pos hm (Nat.pow_pos hpos)) (Nat.dvd_mul_left _ _)⟩
  · refine ⟨1,?_⟩
    rw [Nat.pow_one]
    intro hf
    exact hl (factor_bound hb (Nat.mul_pos hm hpos) hf hp (Nat.dvd_mul_left _ _))

/- Explicit witnesses at small prime exponents. -/
theorem prime_test (q w : Nat) (h2 : 2 ≤ q) (hw : q < (w+1)*(w+1))
    (ht : ∀ i : Fin w, ¬ (i.val + 2) ∣ q) : IsPrime q := by
  refine ⟨h2,?_⟩
  intro d hd
  obtain ⟨t,he⟩ := hd
  by_cases h : d=1
  · exact Or.inl h
  by_cases h' : t=1
  · rw [h',Nat.mul_one] at he
    exact Or.inr he.symm
  have hd : 1 < d := by
    cases d with
    | zero => simp at he; omega
    | succ => omega
  have ht' : 1 < t := by
    cases t with
    | zero => simp at he; omega
    | succ => omega
  have aux : ∀ x, 1 < x → x ∣ q → w+1 ≤ x := by
    intro x hx hq
    apply Nat.le_of_not_lt
    intro hlt
    have hz := ht ⟨x-2,by omega⟩
    change ¬ (x-2+2) ∣ q at hz
    rw [Nat.sub_add_cancel (by omega : 2 ≤ x)] at hz
    exact hz hq
  have hlow := aux d hd ⟨t,he⟩
  have hlow' := aux t ht' ⟨d,he.trans (Nat.mul_comm _ _)⟩
  have := Nat.mul_le_mul hlow hlow'
  rw [← he] at this
  omega

set_option maxHeartbeats 900000
set_option Elab.async false

private theorem prime31check :
    ∀ i : Fin 216, ∀ j : Fin 216, ¬ (216*i.val+j.val+2) ∣ 2147483647 := by
  decide +kernel

private theorem prime31 : IsPrime 2147483647 := by
  apply prime_test _ 46340 (by decide) (by decide)
  intro a
  have := prime31check ⟨a.val/216,by omega⟩ ⟨a.val%216,by omega⟩
  change ¬ (216*(a.val/216)+a.val%216+2) ∣ 2147483647 at this
  rw [Nat.div_add_mod] at this
  exact this

set_option maxRecDepth 4096

private theorem small_cases : ∀ i : Fin 61, 2 ≤ i.val →
    (2 ∣ i.val → i.val = 2) →
    (3 ∣ i.val → i.val = 3) →
    (5 ∣ i.val → i.val = 5) →
    (7 ∣ i.val → i.val = 7) →
    i.val = 2 ∨ i.val = 3 ∨ i.val = 5 ∨ i.val = 7 ∨ i.val = 11 ∨ i.val = 13 ∨ i.val = 17 ∨ i.val = 19 ∨ i.val = 23 ∨ i.val = 29 ∨ i.val = 31 ∨ i.val = 37 ∨ i.val = 41 ∨ i.val = 43 ∨ i.val = 47 ∨ i.val = 53 ∨ i.val = 59 := by
  decide +kernel

theorem small_prime {p : Nat} (h : IsPrime p) (hlt : p < 61) : ¬ Full (M p) := by
  have hd := small_cases ⟨p,hlt⟩ h.1
    (fun hd => ((h.2 2 hd).resolve_left (by decide)).symm)
    (fun hd => ((h.2 3 hd).resolve_left (by decide)).symm)
    (fun hd => ((h.2 5 hd).resolve_left (by decide)).symm)
    (fun hd => ((h.2 7 hd).resolve_left (by decide)).symm)
  change p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 11 ∨ p = 13 ∨ p = 17 ∨ p = 19 ∨ p = 23 ∨ p = 29 ∨ p = 31 ∨ p = 37 ∨ p = 41 ∨ p = 43 ∨ p = 47 ∨ p = 53 ∨ p = 59 at hd
  intro hf
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (by decide +kernel : ¬ 3^2 ∣ M 2)
      (hf 3 (prime_test 3 1 (by decide) (by decide) (by decide +kernel)) (by decide +kernel))
  · exact (by decide +kernel : ¬ 7^2 ∣ M 3)
      (hf 7 (prime_test 7 2 (by decide) (by decide) (by decide +kernel)) (by decide +kernel))
  · exact (by decide +kernel : ¬ 31^2 ∣ M 5)
      (hf 31 (prime_test 31 5 (by decide) (by decide) (by decide +kernel)) (by decide +kernel))
  · exact (by decide +kernel : ¬ 127^2 ∣ M 7)
      (hf 127 (prime_test 127 11 (by decide) (by decide) (by decide +kernel)) (by decide +kernel))
  · exact (by decide +kernel : ¬ 23^2 ∣ M 11)
      (hf 23 (prime_test 23 4 (by decide) (by decide) (by decide +kernel)) (by decide +kernel))
  · exact (by decide +kernel : ¬ 8191^2 ∣ M 13)
      (hf 8191 (prime_test 8191 90 (by decide) (by decide) (by decide +kernel)) (by decide +kernel))
  · exact (by decide +kernel : ¬ 131071^2 ∣ M 17)
      (hf 131071 (prime_test 131071 362 (by decide) (by decide) (by decide +kernel)) (by decide +kernel))
  · exact (by decide +kernel : ¬ 524287^2 ∣ M 19)
      (hf 524287 (prime_test 524287 724 (by decide) (by decide) (by decide +kernel)) (by decide +kernel))
  · exact (by decide +kernel : ¬ 47^2 ∣ M 23)
      (hf 47 (prime_test 47 6 (by decide) (by decide) (by decide +kernel)) (by decide +kernel))
  · exact (by decide +kernel : ¬ 233^2 ∣ M 29)
      (hf 233 (prime_test 233 15 (by decide) (by decide) (by decide +kernel)) (by decide +kernel))
  · exact (by decide +kernel : ¬ 2147483647^2 ∣ M 31)
      (hf 2147483647 prime31 (by decide +kernel))
  · exact (by decide +kernel : ¬ 223^2 ∣ M 37)
      (hf 223 (prime_test 223 14 (by decide) (by decide) (by decide +kernel)) (by decide +kernel))
  · exact (by decide +kernel : ¬ 13367^2 ∣ M 41)
      (hf 13367 (prime_test 13367 115 (by decide) (by decide) (by decide +kernel)) (by decide +kernel))
  · exact (by decide +kernel : ¬ 431^2 ∣ M 43)
      (hf 431 (prime_test 431 20 (by decide) (by decide) (by decide +kernel)) (by decide +kernel))
  · exact (by decide +kernel : ¬ 2351^2 ∣ M 47)
      (hf 2351 (prime_test 2351 48 (by decide) (by decide) (by decide +kernel)) (by decide +kernel))
  · exact (by decide +kernel : ¬ 6361^2 ∣ M 53)
      (hf 6361 (prime_test 6361 79 (by decide) (by decide) (by decide +kernel)) (by decide +kernel))
  · exact (by decide +kernel : ¬ 179951^2 ∣ M 59)
      (hf 179951 (prime_test 179951 424 (by decide) (by decide) (by decide +kernel)) (by decide +kernel))

/-- In particular, all exponents greater than one supported on primes
at most 59 are excluded, with no restriction on their multiplicities. -/
theorem large_prime_required {n : Nat} (hn : 1 < n) (hf : Full (M n)) :
    ∃ r, IsPrime r ∧ r ∣ n ∧ 61 ≤ r ∧ Full (M r) := by
  obtain ⟨r,hr,hd,he,_⟩ := largest_prime hn hf
  exact ⟨r,hr,hd,Nat.le_of_not_lt (fun hl => small_prime hr hl he),he⟩

end Contribution.MersenneDescent

#print axioms Contribution.MersenneDescent.largest_prime
#print axioms Contribution.MersenneDescent.finiteness_iff
#print axioms Contribution.MersenneDescent.prime_power_test
#print axioms Contribution.MersenneDescent.large_prime_required
