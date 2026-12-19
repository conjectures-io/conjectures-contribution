import Init

/-!
# Erdős 936, plus sign. Forced odd extensions of an exponent

We work with divisors of 2^n+1. The primality certificates in the
finite application check Lucas' criterion by modular exponentiation.
-/
namespace Contribution.PlusClosure

def Prime (p : Nat) := 1 < p ∧ ∀ d, d ∣ p → d=1 ∨ d=p
def Full (x : Nat) := ∀ p, Prime p → p ∣ x → p^2 ∣ x
def A (n : Nat) := 2^n+1
def Simple (d p : Nat) := Prime p ∧ p ∣ A d ∧ ¬p^2 ∣ A d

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

private def pm (x m : Nat) (k : Nat) : Nat :=
  if k=0 then 1%m else
  let v := pm x m (k/2)
  (v*v*(x^(k%2)))%m
termination_by k
decreasing_by omega

private theorem pm_spec (x m k : Nat) : pm x m k = x^k%m := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    rw [pm]
    split
    · subst k; simp
    · rw [ih _ (by omega)]
      simp only
      rw [← Nat.mod_mul_mod (x^(k/2)%m*(x^(k/2)%m)),Nat.mul_mod_mod,
        Nat.mod_mul_mod (x^(k/2)),Nat.mod_mul_mod,← Nat.pow_add,← Nat.pow_add,
        show k/2+k/2+k%2=k by omega]

private theorem period_mod {a n x : Nat} (ha : x^a%n=1) (b : Nat) :
    x^b%n = x^(b%a)%n := by
  calc
    _ = x^(a*(b/a)+b%a)%n := by rw [Nat.div_add_mod]
    _ = ((x^a)^(b/a)*x^(b%a))%n := by rw [Nat.pow_add,Nat.pow_mul]
    _ = ((x^a%n)^(b/a)*x^(b%a))%n := by rw [Nat.mul_mod,Nat.pow_mod (x^a),← Nat.mul_mod]
    _ = _ := by rw [ha,Nat.one_pow,Nat.one_mul]

private theorem period_gcd {x n a b : Nat} (ha : x^a%n=1) (hb : x^b%n=1) :
    x^(Nat.gcd a b)%n = 1 := by
  induction a using Nat.strongRecOn generalizing b with
  | ind a ih =>
    cases a with
    | zero => simpa using hb
    | succ a =>
      rw [Nat.gcd_rec]
      exact ih (b%(a+1)) (Nat.mod_lt _ (by omega)) ((period_mod ha _).symm.trans hb) ha

private def Tests (n x m : Nat) :=
  ∀ p, Prime p → p∣m → pm x n ((n-1)/p) ≠ 1

private theorem unitTests (n x : Nat) : Tests n x 1 := by
  intro p hp hd
  rw [Nat.dvd_one] at hd
  have := hp.1
  omega

private theorem joinTests {n x p e m : Nat} (hp : Prime p)
    (ht : pm x n ((n-1)/p) ≠ 1) (h : Tests n x m) : Tests n x (p^e*m) := by
  intro r hr hd
  by_cases he : r∣p
  · have := hr.1
    rcases hp.2 r he with he|he
    · omega
    · exact he.symm ▸ ht
  · exact h r hr (((cop hr he).pow_right e).dvd_of_dvd_mul_left hd)

private theorem order {n x : Nat} (hn : 1<n) (he : x^(n-1)%n=1)
    (ht : Tests n x (n-1)) (d : Nat) (hd : 0<d) (hu : d<n-1) : x^d%n≠1 := by
  intro h
  let g := Nat.gcd d (n-1)
  have hg : x^g%n=1 := period_gcd h he
  have hp : 0<g := Nat.gcd_pos_of_pos_left _ hd
  have hl : g≤d := Nat.le_of_dvd hd (Nat.gcd_dvd_left _ _)
  obtain ⟨k,hk⟩ : g∣n-1 := Nat.gcd_dvd_right _ _
  have h1 : 1<k := by
    by_cases h2 : k=0
    · simp [h2] at hk; omega
    by_cases h2 : k=1
    · simp [h2] at hk; omega
    omega
  obtain ⟨p,hr,hpk⟩ := prime_divisor h1
  have hdv : p∣n-1 := by rw [hk]; exact Nat.dvd_trans hpk (Nat.dvd_mul_left _ _)
  have hq : g ∣ (n-1)/p := by
    rw [hk,Nat.mul_div_assoc g hpk]
    exact Nat.dvd_mul_right _ _
  apply ht p hr hdv
  rw [pm_spec,period_mod hg,Nat.mod_eq_zero_of_dvd hq,Nat.pow_zero,Nat.mod_eq_of_lt hn]

private theorem lucas {n x : Nat} (hn : 1<n) (h : pm x n (n-1)=1)
    (ht : Tests n x (n-1)) : Prime n := by
  rw [pm_spec] at h
  let f := fun i : Nat => x^i%n-1
  have recover : ∀ i, i<n-1 → (x^i%n*x^(n-1-i))%n=1 := by
    intro i hi
    rw [Nat.mod_mul_mod,← Nat.pow_add,Nat.add_sub_of_le (by omega)]
    exact h
  have nz : ∀ i, i<n-1 → 0<x^i%n := by
    intro i hi
    have hx := recover i hi
    by_cases he : x^i%n=0
    · simp [he] at hx
    · omega
  have nodup : ((List.range (n-1)).map f).Nodup := by
    apply List.nodup_iff_pairwise_ne.mpr
    apply List.pairwise_map.mpr
    apply (List.pairwise_lt_range (n:=n-1)).imp_of_mem
    intro i j hi hj hij he
    have hi := List.mem_range.mp hi
    have hj := List.mem_range.mp hj
    have h1 := nz i hi
    have h2 := nz j hj
    unfold f at he
    have hx := recover i hi
    rw [show x^i%n=x^j%n by omega,Nat.mod_mul_mod,← Nat.pow_add,
      show j+(n-1-i)=(n-1)+(j-i) by omega,Nat.pow_add,Nat.mul_mod,h,
      Nat.one_mul,Nat.mod_mod] at hx
    exact order hn h ht (j-i) (by omega) (by omega) hx
  refine ⟨hn,?_⟩
  intro d hd
  by_cases hd1 : d=1
  · exact Or.inl hd1
  right
  have hpos := Nat.pos_of_dvd_of_pos hd (show 0<n by omega)
  have hle := Nat.le_of_dvd (show 0<n by omega) hd
  by_cases he : d=n
  · exact he
  have sub : (List.range (n-1)).map f ⊆ (List.range (n-1)).erase (d-1) := by
    intro z hz
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hz
    have hi := List.mem_range.mp hi
    have hi' := nz i hi
    have hr := Nat.mod_lt (x^i) (show 0<n by omega)
    have hne : f i≠d-1 := by
      intro he'
      unfold f at he'
      have hx := recover i hi
      rw [show x^i%n=d by omega] at hx
      have hh := congrArg (fun t => t%d) hx
      rw [Nat.mod_mod_of_dvd _ hd,Nat.mod_eq_zero_of_dvd (Nat.dvd_mul_right _ _),
        Nat.mod_eq_of_lt (by omega : 1<d)] at hh
      contradiction
    rw [List.mem_erase_of_ne hne,List.mem_range]
    unfold f
    omega
  have ht := nodup.length_le_of_subset sub
  rw [List.length_map,List.length_erase,if_pos (List.mem_range.mpr (by omega)),List.length_range] at ht
  omega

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

private theorem simple_test {d p : Nat} (hp : Prime p)
    (h : (pm 2 p d + 1)%p=0 ∧ (pm 2 (p^2) d+1)%(p^2) ≠ 0) : Simple d p := by
  rw [pm_spec,pm_spec,Nat.mod_add_mod,Nat.mod_add_mod] at h
  exact ⟨hp,Nat.dvd_of_mod_eq_zero h.1,fun he => h.2 (Nat.mod_eq_zero_of_dvd he)⟩

private theorem primes0 :
    Prime 5 ∧ Prime 41 ∧ Prime 2 ∧ Prime 31 ∧ Prime 10169 := by
  have p5 : Prime 5 :=
    prime_sound (by decide +kernel)
  have p41 : Prime 41 :=
    prime_sound (by decide +kernel)
  have p2 : Prime 2 :=
    prime_sound (by decide +kernel)
  have p31 : Prime 31 :=
    prime_sound (by decide +kernel)
  have p10169 : Prime 10169 :=
    lucas (x:=3) (by decide) (by decide +kernel) <|
    joinTests (n:=10169) (x:=3) (e:=3) (m:=1271) (show Prime 2 from p2) (by decide +kernel) <|
    joinTests (n:=10169) (x:=3) (e:=1) (m:=41) (show Prime 31 from p31) (by decide +kernel) <|
    joinTests (n:=10169) (x:=3) (e:=1) (m:=1) (show Prime 41 from p41) (by decide +kernel) <|
    unitTests 10169 3
  exact ⟨p5,p41,p2,p31,p10169⟩

private theorem primes1 :
    Prime 17 ∧ Prime 163 ∧ Prime 354689 ∧ Prime 257 ∧ Prime 3 := by
  have p17 : Prime 17 :=
    prime_sound (by decide +kernel)
  have p163 : Prime 163 :=
    prime_sound (by decide +kernel)
  have p354689 : Prime 354689 :=
    lucas (x:=3) (by decide) (by decide +kernel) <|
    joinTests (n:=354689) (x:=3) (e:=7) (m:=2771) (show Prime 2 from primes0.2.2.1) (by decide +kernel) <|
    joinTests (n:=354689) (x:=3) (e:=1) (m:=163) (show Prime 17 from p17) (by decide +kernel) <|
    joinTests (n:=354689) (x:=3) (e:=1) (m:=1) (show Prime 163 from p163) (by decide +kernel) <|
    unitTests 354689 3
  have p257 : Prime 257 :=
    prime_sound (by decide +kernel)
  have p3 : Prime 3 :=
    prime_sound (by decide +kernel)
  exact ⟨p17,p163,p354689,p257,p3⟩

private theorem primes2 :
    Prime 7 ∧ Prime 107 ∧ Prime 73 ∧ Prime 277 ∧ Prime 121327 := by
  have p7 : Prime 7 :=
    prime_sound (by decide +kernel)
  have p107 : Prime 107 :=
    prime_sound (by decide +kernel)
  have p73 : Prime 73 :=
    prime_sound (by decide +kernel)
  have p277 : Prime 277 :=
    prime_sound (by decide +kernel)
  have p121327 : Prime 121327 :=
    lucas (x:=3) (by decide) (by decide +kernel) <|
    joinTests (n:=121327) (x:=3) (e:=1) (m:=60663) (show Prime 2 from primes0.2.2.1) (by decide +kernel) <|
    joinTests (n:=121327) (x:=3) (e:=1) (m:=20221) (show Prime 3 from primes1.2.2.2.2) (by decide +kernel) <|
    joinTests (n:=121327) (x:=3) (e:=1) (m:=277) (show Prime 73 from p73) (by decide +kernel) <|
    joinTests (n:=121327) (x:=3) (e:=1) (m:=1) (show Prime 277 from p277) (by decide +kernel) <|
    unitTests 121327 3
  exact ⟨p7,p107,p73,p277,p121327⟩

private theorem primes3 :
    Prime 3221 ∧ Prime 346637541139803649 ∧ Prime 65537 ∧ Prime 727 ∧ Prime 17449 := by
  have p3221 : Prime 3221 :=
    prime_sound (by decide +kernel)
  have p346637541139803649 : Prime 346637541139803649 :=
    lucas (x:=17) (by decide) (by decide +kernel) <|
    joinTests (n:=346637541139803649) (x:=17) (e:=9) (m:=677026447538679) (show Prime 2 from primes0.2.2.1) (by decide +kernel) <|
    joinTests (n:=346637541139803649) (x:=17) (e:=2) (m:=75225160837631) (show Prime 3 from primes1.2.2.2.2) (by decide +kernel) <|
    joinTests (n:=346637541139803649) (x:=17) (e:=1) (m:=10746451548233) (show Prime 7 from primes2.1) (by decide +kernel) <|
    joinTests (n:=346637541139803649) (x:=17) (e:=1) (m:=100434126619) (show Prime 107 from primes2.2.1) (by decide +kernel) <|
    joinTests (n:=346637541139803649) (x:=17) (e:=1) (m:=390794267) (show Prime 257 from primes1.2.2.2.1) (by decide +kernel) <|
    joinTests (n:=346637541139803649) (x:=17) (e:=1) (m:=121327) (show Prime 3221 from p3221) (by decide +kernel) <|
    joinTests (n:=346637541139803649) (x:=17) (e:=1) (m:=1) (show Prime 121327 from primes2.2.2.2.2) (by decide +kernel) <|
    unitTests 346637541139803649 17
  have p65537 : Prime 65537 :=
    lucas (x:=3) (by decide) (by decide +kernel) <|
    joinTests (n:=65537) (x:=3) (e:=16) (m:=1) (show Prime 2 from primes0.2.2.1) (by decide +kernel) <|
    unitTests 65537 3
  have p727 : Prime 727 :=
    prime_sound (by decide +kernel)
  have p17449 : Prime 17449 :=
    lucas (x:=14) (by decide) (by decide +kernel) <|
    joinTests (n:=17449) (x:=14) (e:=3) (m:=2181) (show Prime 2 from primes0.2.2.1) (by decide +kernel) <|
    joinTests (n:=17449) (x:=14) (e:=1) (m:=727) (show Prime 3 from primes1.2.2.2.2) (by decide +kernel) <|
    joinTests (n:=17449) (x:=14) (e:=1) (m:=1) (show Prime 727 from p727) (by decide +kernel) <|
    unitTests 17449 14
  exact ⟨p3221,p346637541139803649,p65537,p727,p17449⟩

private theorem primes4 :
    Prime 6700417 ∧ Prime 274177 ∧ Prime 449 ∧ Prime 823 ∧ Prime 52673 := by
  have p6700417 : Prime 6700417 :=
    lucas (x:=5) (by decide) (by decide +kernel) <|
    joinTests (n:=6700417) (x:=5) (e:=7) (m:=52347) (show Prime 2 from primes0.2.2.1) (by decide +kernel) <|
    joinTests (n:=6700417) (x:=5) (e:=1) (m:=17449) (show Prime 3 from primes1.2.2.2.2) (by decide +kernel) <|
    joinTests (n:=6700417) (x:=5) (e:=1) (m:=1) (show Prime 17449 from primes3.2.2.2.2) (by decide +kernel) <|
    unitTests 6700417 5
  have p274177 : Prime 274177 :=
    lucas (x:=5) (by decide) (by decide +kernel) <|
    joinTests (n:=274177) (x:=5) (e:=8) (m:=1071) (show Prime 2 from primes0.2.2.1) (by decide +kernel) <|
    joinTests (n:=274177) (x:=5) (e:=2) (m:=119) (show Prime 3 from primes1.2.2.2.2) (by decide +kernel) <|
    joinTests (n:=274177) (x:=5) (e:=1) (m:=17) (show Prime 7 from primes2.1) (by decide +kernel) <|
    joinTests (n:=274177) (x:=5) (e:=1) (m:=1) (show Prime 17 from primes1.1) (by decide +kernel) <|
    unitTests 274177 5
  have p449 : Prime 449 :=
    prime_sound (by decide +kernel)
  have p823 : Prime 823 :=
    prime_sound (by decide +kernel)
  have p52673 : Prime 52673 :=
    lucas (x:=3) (by decide) (by decide +kernel) <|
    joinTests (n:=52673) (x:=3) (e:=6) (m:=823) (show Prime 2 from primes0.2.2.1) (by decide +kernel) <|
    joinTests (n:=52673) (x:=3) (e:=1) (m:=1) (show Prime 823 from p823) (by decide +kernel) <|
    unitTests 52673 3
  exact ⟨p6700417,p274177,p449,p823,p52673⟩

private theorem primes5 :
    Prime 1896229 ∧ Prime 181 ∧ Prime 18533742247 ∧ Prime 116503103764643 ∧ Prime 59649589127497217 := by
  have p1896229 : Prime 1896229 :=
    lucas (x:=2) (by decide) (by decide +kernel) <|
    joinTests (n:=1896229) (x:=2) (e:=2) (m:=474057) (show Prime 2 from primes0.2.2.1) (by decide +kernel) <|
    joinTests (n:=1896229) (x:=2) (e:=2) (m:=52673) (show Prime 3 from primes1.2.2.2.2) (by decide +kernel) <|
    joinTests (n:=1896229) (x:=2) (e:=1) (m:=1) (show Prime 52673 from primes4.2.2.2.2) (by decide +kernel) <|
    unitTests 1896229 2
  have p181 : Prime 181 :=
    prime_sound (by decide +kernel)
  have p18533742247 : Prime 18533742247 :=
    lucas (x:=6) (by decide) (by decide +kernel) <|
    joinTests (n:=18533742247) (x:=6) (e:=1) (m:=9266871123) (show Prime 2 from primes0.2.2.1) (by decide +kernel) <|
    joinTests (n:=18533742247) (x:=6) (e:=3) (m:=343217449) (show Prime 3 from primes1.2.2.2.2) (by decide +kernel) <|
    joinTests (n:=18533742247) (x:=6) (e:=1) (m:=1896229) (show Prime 181 from p181) (by decide +kernel) <|
    joinTests (n:=18533742247) (x:=6) (e:=1) (m:=1) (show Prime 1896229 from p1896229) (by decide +kernel) <|
    unitTests 18533742247 6
  have p116503103764643 : Prime 116503103764643 :=
    lucas (x:=2) (by decide) (by decide +kernel) <|
    joinTests (n:=116503103764643) (x:=2) (e:=1) (m:=58251551882321) (show Prime 2 from primes0.2.2.1) (by decide +kernel) <|
    joinTests (n:=116503103764643) (x:=2) (e:=1) (m:=8321650268903) (show Prime 7 from primes2.1) (by decide +kernel) <|
    joinTests (n:=116503103764643) (x:=2) (e:=1) (m:=18533742247) (show Prime 449 from primes4.2.2.1) (by decide +kernel) <|
    joinTests (n:=116503103764643) (x:=2) (e:=1) (m:=1) (show Prime 18533742247 from p18533742247) (by decide +kernel) <|
    unitTests 116503103764643 2
  have p59649589127497217 : Prime 59649589127497217 :=
    lucas (x:=3) (by decide) (by decide +kernel) <|
    joinTests (n:=59649589127497217) (x:=3) (e:=9) (m:=116503103764643) (show Prime 2 from primes0.2.2.1) (by decide +kernel) <|
    joinTests (n:=59649589127497217) (x:=3) (e:=1) (m:=1) (show Prime 116503103764643 from p116503103764643) (by decide +kernel) <|
    unitTests 59649589127497217 3
  exact ⟨p1896229,p181,p18533742247,p116503103764643,p59649589127497217⟩

private theorem primes6 :
    Prime 2791 ∧ Prime 16747 ∧ Prime 719 ∧ Prime 3853149761 ∧ Prime 157 := by
  have p2791 : Prime 2791 :=
    prime_sound (by decide +kernel)
  have p16747 : Prime 16747 :=
    lucas (x:=2) (by decide) (by decide +kernel) <|
    joinTests (n:=16747) (x:=2) (e:=1) (m:=8373) (show Prime 2 from primes0.2.2.1) (by decide +kernel) <|
    joinTests (n:=16747) (x:=2) (e:=1) (m:=2791) (show Prime 3 from primes1.2.2.2.2) (by decide +kernel) <|
    joinTests (n:=16747) (x:=2) (e:=1) (m:=1) (show Prime 2791 from p2791) (by decide +kernel) <|
    unitTests 16747 2
  have p719 : Prime 719 :=
    prime_sound (by decide +kernel)
  have p3853149761 : Prime 3853149761 :=
    lucas (x:=6) (by decide) (by decide +kernel) <|
    joinTests (n:=3853149761) (x:=6) (e:=6) (m:=60205465) (show Prime 2 from primes0.2.2.1) (by decide +kernel) <|
    joinTests (n:=3853149761) (x:=6) (e:=1) (m:=12041093) (show Prime 5 from primes0.1) (by decide +kernel) <|
    joinTests (n:=3853149761) (x:=6) (e:=1) (m:=16747) (show Prime 719 from p719) (by decide +kernel) <|
    joinTests (n:=3853149761) (x:=6) (e:=1) (m:=1) (show Prime 16747 from p16747) (by decide +kernel) <|
    unitTests 3853149761 6
  have p157 : Prime 157 :=
    prime_sound (by decide +kernel)
  exact ⟨p2791,p16747,p719,p3853149761,p157⟩

private theorem primes7 :
    Prime 1238926361552897 ∧ Prime 37 ∧ Prime 2424833 ∧ Prime 53 ∧ Prime 11131 := by
  have p1238926361552897 : Prime 1238926361552897 :=
    lucas (x:=3) (by decide) (by decide +kernel) <|
    joinTests (n:=1238926361552897) (x:=3) (e:=11) (m:=604944512477) (show Prime 2 from primes0.2.2.1) (by decide +kernel) <|
    joinTests (n:=1238926361552897) (x:=3) (e:=1) (m:=3853149761) (show Prime 157 from primes6.2.2.2.2) (by decide +kernel) <|
    joinTests (n:=1238926361552897) (x:=3) (e:=1) (m:=1) (show Prime 3853149761 from primes6.2.2.2.1) (by decide +kernel) <|
    unitTests 1238926361552897 3
  have p37 : Prime 37 :=
    prime_sound (by decide +kernel)
  have p2424833 : Prime 2424833 :=
    lucas (x:=3) (by decide) (by decide +kernel) <|
    joinTests (n:=2424833) (x:=3) (e:=16) (m:=37) (show Prime 2 from primes0.2.2.1) (by decide +kernel) <|
    joinTests (n:=2424833) (x:=3) (e:=1) (m:=1) (show Prime 37 from p37) (by decide +kernel) <|
    unitTests 2424833 3
  have p53 : Prime 53 :=
    prime_sound (by decide +kernel)
  have p11131 : Prime 11131 :=
    lucas (x:=2) (by decide) (by decide +kernel) <|
    joinTests (n:=11131) (x:=2) (e:=1) (m:=5565) (show Prime 2 from primes0.2.2.1) (by decide +kernel) <|
    joinTests (n:=11131) (x:=2) (e:=1) (m:=1855) (show Prime 3 from primes1.2.2.2.2) (by decide +kernel) <|
    joinTests (n:=11131) (x:=2) (e:=1) (m:=371) (show Prime 5 from primes0.1) (by decide +kernel) <|
    joinTests (n:=11131) (x:=2) (e:=1) (m:=53) (show Prime 7 from primes2.1) (by decide +kernel) <|
    joinTests (n:=11131) (x:=2) (e:=1) (m:=1) (show Prime 53 from p53) (by decide +kernel) <|
    unitTests 11131 2
  exact ⟨p1238926361552897,p37,p2424833,p53,p11131⟩

private theorem primes8 :
    Prime 45592577 ∧ Prime 13 ∧ Prime 319489 ∧ Prime 114689 ∧ Prime 11 := by
  have p45592577 : Prime 45592577 :=
    lucas (x:=3) (by decide) (by decide +kernel) <|
    joinTests (n:=45592577) (x:=3) (e:=12) (m:=11131) (show Prime 2 from primes0.2.2.1) (by decide +kernel) <|
    joinTests (n:=45592577) (x:=3) (e:=1) (m:=1) (show Prime 11131 from primes7.2.2.2.2) (by decide +kernel) <|
    unitTests 45592577 3
  have p13 : Prime 13 :=
    prime_sound (by decide +kernel)
  have p319489 : Prime 319489 :=
    lucas (x:=23) (by decide) (by decide +kernel) <|
    joinTests (n:=319489) (x:=23) (e:=13) (m:=39) (show Prime 2 from primes0.2.2.1) (by decide +kernel) <|
    joinTests (n:=319489) (x:=23) (e:=1) (m:=13) (show Prime 3 from primes1.2.2.2.2) (by decide +kernel) <|
    joinTests (n:=319489) (x:=23) (e:=1) (m:=1) (show Prime 13 from p13) (by decide +kernel) <|
    unitTests 319489 23
  have p114689 : Prime 114689 :=
    lucas (x:=3) (by decide) (by decide +kernel) <|
    joinTests (n:=114689) (x:=3) (e:=14) (m:=7) (show Prime 2 from primes0.2.2.1) (by decide +kernel) <|
    joinTests (n:=114689) (x:=3) (e:=1) (m:=1) (show Prime 7 from primes2.1) (by decide +kernel) <|
    unitTests 114689 3
  have p11 : Prime 11 :=
    prime_sound (by decide +kernel)
  exact ⟨p45592577,p13,p319489,p114689,p11⟩

private theorem primes9 :
    Prime 1217 ∧ Prime 103 ∧ Prime 752107 ∧ Prime 2710954639361 ∧ Prime 941 := by
  have p1217 : Prime 1217 :=
    prime_sound (by decide +kernel)
  have p103 : Prime 103 :=
    prime_sound (by decide +kernel)
  have p752107 : Prime 752107 :=
    lucas (x:=2) (by decide) (by decide +kernel) <|
    joinTests (n:=752107) (x:=2) (e:=1) (m:=376053) (show Prime 2 from primes0.2.2.1) (by decide +kernel) <|
    joinTests (n:=752107) (x:=2) (e:=1) (m:=125351) (show Prime 3 from primes1.2.2.2.2) (by decide +kernel) <|
    joinTests (n:=752107) (x:=2) (e:=1) (m:=1217) (show Prime 103 from p103) (by decide +kernel) <|
    joinTests (n:=752107) (x:=2) (e:=1) (m:=1) (show Prime 1217 from p1217) (by decide +kernel) <|
    unitTests 752107 2
  have p2710954639361 : Prime 2710954639361 :=
    lucas (x:=3) (by decide) (by decide +kernel) <|
    joinTests (n:=2710954639361) (x:=3) (e:=16) (m:=41365885) (show Prime 2 from primes0.2.2.1) (by decide +kernel) <|
    joinTests (n:=2710954639361) (x:=3) (e:=1) (m:=8273177) (show Prime 5 from primes0.1) (by decide +kernel) <|
    joinTests (n:=2710954639361) (x:=3) (e:=1) (m:=752107) (show Prime 11 from primes8.2.2.2.2) (by decide +kernel) <|
    joinTests (n:=2710954639361) (x:=3) (e:=1) (m:=1) (show Prime 752107 from p752107) (by decide +kernel) <|
    unitTests 2710954639361 3
  have p941 : Prime 941 :=
    prime_sound (by decide +kernel)
  exact ⟨p1217,p103,p752107,p2710954639361,p941⟩

private theorem primes10 :
    Prime 553309 ∧ Prime 9959563 ∧ Prime 3463 ∧ Prime 2833 ∧ Prime 1103 := by
  have p553309 : Prime 553309 :=
    lucas (x:=6) (by decide) (by decide +kernel) <|
    joinTests (n:=553309) (x:=6) (e:=2) (m:=138327) (show Prime 2 from primes0.2.2.1) (by decide +kernel) <|
    joinTests (n:=553309) (x:=6) (e:=1) (m:=46109) (show Prime 3 from primes1.2.2.2.2) (by decide +kernel) <|
    joinTests (n:=553309) (x:=6) (e:=2) (m:=941) (show Prime 7 from primes2.1) (by decide +kernel) <|
    joinTests (n:=553309) (x:=6) (e:=1) (m:=1) (show Prime 941 from primes9.2.2.2.2) (by decide +kernel) <|
    unitTests 553309 6
  have p9959563 : Prime 9959563 :=
    lucas (x:=2) (by decide) (by decide +kernel) <|
    joinTests (n:=9959563) (x:=2) (e:=1) (m:=4979781) (show Prime 2 from primes0.2.2.1) (by decide +kernel) <|
    joinTests (n:=9959563) (x:=2) (e:=2) (m:=553309) (show Prime 3 from primes1.2.2.2.2) (by decide +kernel) <|
    joinTests (n:=9959563) (x:=2) (e:=1) (m:=1) (show Prime 553309 from p553309) (by decide +kernel) <|
    unitTests 9959563 2
  have p3463 : Prime 3463 :=
    prime_sound (by decide +kernel)
  have p2833 : Prime 2833 :=
    prime_sound (by decide +kernel)
  have p1103 : Prime 1103 :=
    prime_sound (by decide +kernel)
  exact ⟨p553309,p9959563,p3463,p2833,p1103⟩

private theorem primes11 :
    Prime 47 ∧ Prime 518411 ∧ Prime 2937316727 ∧ Prime 1439 ∧ Prime 761145015334071629 := by
  have p47 : Prime 47 :=
    prime_sound (by decide +kernel)
  have p518411 : Prime 518411 :=
    lucas (x:=2) (by decide) (by decide +kernel) <|
    joinTests (n:=518411) (x:=2) (e:=1) (m:=259205) (show Prime 2 from primes0.2.2.1) (by decide +kernel) <|
    joinTests (n:=518411) (x:=2) (e:=1) (m:=51841) (show Prime 5 from primes0.1) (by decide +kernel) <|
    joinTests (n:=518411) (x:=2) (e:=1) (m:=1103) (show Prime 47 from p47) (by decide +kernel) <|
    joinTests (n:=518411) (x:=2) (e:=1) (m:=1) (show Prime 1103 from primes10.2.2.2.2) (by decide +kernel) <|
    unitTests 518411 2
  have p2937316727 : Prime 2937316727 :=
    lucas (x:=5) (by decide) (by decide +kernel) <|
    joinTests (n:=2937316727) (x:=5) (e:=1) (m:=1468658363) (show Prime 2 from primes0.2.2.1) (by decide +kernel) <|
    joinTests (n:=2937316727) (x:=5) (e:=1) (m:=518411) (show Prime 2833 from primes10.2.2.2.1) (by decide +kernel) <|
    joinTests (n:=2937316727) (x:=5) (e:=1) (m:=1) (show Prime 518411 from p518411) (by decide +kernel) <|
    unitTests 2937316727 5
  have p1439 : Prime 1439 :=
    prime_sound (by decide +kernel)
  have p761145015334071629 : Prime 761145015334071629 :=
    lucas (x:=2) (by decide) (by decide +kernel) <|
    joinTests (n:=761145015334071629) (x:=2) (e:=2) (m:=190286253833517907) (show Prime 2 from primes0.2.2.1) (by decide +kernel) <|
    joinTests (n:=761145015334071629) (x:=2) (e:=1) (m:=14637404141039839) (show Prime 13 from primes8.2.1) (by decide +kernel) <|
    joinTests (n:=761145015334071629) (x:=2) (e:=1) (m:=10171927825601) (show Prime 1439 from p1439) (by decide +kernel) <|
    joinTests (n:=761145015334071629) (x:=2) (e:=1) (m:=2937316727) (show Prime 3463 from primes10.2.2.1) (by decide +kernel) <|
    joinTests (n:=761145015334071629) (x:=2) (e:=1) (m:=1) (show Prime 2937316727 from p2937316727) (by decide +kernel) <|
    unitTests 761145015334071629 2
  exact ⟨p47,p518411,p2937316727,p1439,p761145015334071629⟩

private theorem primes12 :
    Prime 67 ∧ Prime 5227 ∧ Prime 179 ∧ Prime 5613799 ∧ Prime 1567 := by
  have p67 : Prime 67 :=
    prime_sound (by decide +kernel)
  have p5227 : Prime 5227 :=
    lucas (x:=2) (by decide) (by decide +kernel) <|
    joinTests (n:=5227) (x:=2) (e:=1) (m:=2613) (show Prime 2 from primes0.2.2.1) (by decide +kernel) <|
    joinTests (n:=5227) (x:=2) (e:=1) (m:=871) (show Prime 3 from primes1.2.2.2.2) (by decide +kernel) <|
    joinTests (n:=5227) (x:=2) (e:=1) (m:=67) (show Prime 13 from primes8.2.1) (by decide +kernel) <|
    joinTests (n:=5227) (x:=2) (e:=1) (m:=1) (show Prime 67 from p67) (by decide +kernel) <|
    unitTests 5227 2
  have p179 : Prime 179 :=
    prime_sound (by decide +kernel)
  have p5613799 : Prime 5613799 :=
    lucas (x:=15) (by decide) (by decide +kernel) <|
    joinTests (n:=5613799) (x:=15) (e:=1) (m:=2806899) (show Prime 2 from primes0.2.2.1) (by decide +kernel) <|
    joinTests (n:=5613799) (x:=15) (e:=1) (m:=935633) (show Prime 3 from primes1.2.2.2.2) (by decide +kernel) <|
    joinTests (n:=5613799) (x:=15) (e:=1) (m:=5227) (show Prime 179 from p179) (by decide +kernel) <|
    joinTests (n:=5613799) (x:=15) (e:=1) (m:=1) (show Prime 5227 from p5227) (by decide +kernel) <|
    unitTests 5613799 15
  have p1567 : Prime 1567 :=
    prime_sound (by decide +kernel)
  exact ⟨p67,p5227,p179,p5613799,p1567⟩

private theorem primes13 :
    Prime 6269 ∧ Prime 50153 ∧ Prime 127 ∧ Prime 643620696810643 ∧ Prime 293 := by
  have p6269 : Prime 6269 :=
    lucas (x:=2) (by decide) (by decide +kernel) <|
    joinTests (n:=6269) (x:=2) (e:=2) (m:=1567) (show Prime 2 from primes0.2.2.1) (by decide +kernel) <|
    joinTests (n:=6269) (x:=2) (e:=1) (m:=1) (show Prime 1567 from primes12.2.2.2.2) (by decide +kernel) <|
    unitTests 6269 2
  have p50153 : Prime 50153 :=
    lucas (x:=3) (by decide) (by decide +kernel) <|
    joinTests (n:=50153) (x:=3) (e:=3) (m:=6269) (show Prime 2 from primes0.2.2.1) (by decide +kernel) <|
    joinTests (n:=50153) (x:=3) (e:=1) (m:=1) (show Prime 6269 from p6269) (by decide +kernel) <|
    unitTests 50153 3
  have p127 : Prime 127 :=
    prime_sound (by decide +kernel)
  have p643620696810643 : Prime 643620696810643 :=
    lucas (x:=2) (by decide) (by decide +kernel) <|
    joinTests (n:=643620696810643) (x:=2) (e:=1) (m:=321810348405321) (show Prime 2 from primes0.2.2.1) (by decide +kernel) <|
    joinTests (n:=643620696810643) (x:=2) (e:=2) (m:=35756705378369) (show Prime 3 from primes1.2.2.2.2) (by decide +kernel) <|
    joinTests (n:=643620696810643) (x:=2) (e:=1) (m:=281548861247) (show Prime 127 from p127) (by decide +kernel) <|
    joinTests (n:=643620696810643) (x:=2) (e:=1) (m:=5613799) (show Prime 50153 from p50153) (by decide +kernel) <|
    joinTests (n:=643620696810643) (x:=2) (e:=1) (m:=1) (show Prime 5613799 from primes12.2.2.2.1) (by decide +kernel) <|
    unitTests 643620696810643 2
  have p293 : Prime 293 :=
    prime_sound (by decide +kernel)
  exact ⟨p6269,p50153,p127,p643620696810643,p293⟩

private theorem primes14 :
    Prime 188107 ∧ Prime 8717008205877092841673 ∧ Prime 116928085873074369829035993834596371340386703423373313 ∧ Prime 193 ∧ Prime 1214251009 := by
  have p188107 : Prime 188107 :=
    lucas (x:=3) (by decide) (by decide +kernel) <|
    joinTests (n:=188107) (x:=3) (e:=1) (m:=94053) (show Prime 2 from primes0.2.2.1) (by decide +kernel) <|
    joinTests (n:=188107) (x:=3) (e:=1) (m:=31351) (show Prime 3 from primes1.2.2.2.2) (by decide +kernel) <|
    joinTests (n:=188107) (x:=3) (e:=1) (m:=293) (show Prime 107 from primes2.2.1) (by decide +kernel) <|
    joinTests (n:=188107) (x:=3) (e:=1) (m:=1) (show Prime 293 from primes13.2.2.2.2) (by decide +kernel) <|
    unitTests 188107 3
  have p8717008205877092841673 : Prime 8717008205877092841673 :=
    lucas (x:=10) (by decide) (by decide +kernel) <|
    joinTests (n:=8717008205877092841673) (x:=10) (e:=3) (m:=1089626025734636605209) (show Prime 2 from primes0.2.2.1) (by decide +kernel) <|
    joinTests (n:=8717008205877092841673) (x:=10) (e:=2) (m:=121069558414959622801) (show Prime 3 from primes1.2.2.2.2) (by decide +kernel) <|
    joinTests (n:=8717008205877092841673) (x:=10) (e:=1) (m:=643620696810643) (show Prime 188107 from p188107) (by decide +kernel) <|
    joinTests (n:=8717008205877092841673) (x:=10) (e:=1) (m:=1) (show Prime 643620696810643 from primes13.2.2.2.1) (by decide +kernel) <|
    unitTests 8717008205877092841673 10
  have p116928085873074369829035993834596371340386703423373313 : Prime 116928085873074369829035993834596371340386703423373313 :=
    lucas (x:=5) (by decide) (by decide +kernel) <|
    joinTests (n:=116928085873074369829035993834596371340386703423373313) (x:=5) (e:=16) (m:=1784180997819127957596374417642156545110881094717) (show Prime 2 from primes0.2.2.1) (by decide +kernel) <|
    joinTests (n:=116928085873074369829035993834596371340386703423373313) (x:=5) (e:=3) (m:=66080777697004739170236089542302094263365966471) (show Prime 3 from primes1.2.2.2.2) (by decide +kernel) <|
    joinTests (n:=116928085873074369829035993834596371340386703423373313) (x:=5) (e:=1) (m:=6634907344529548050475315989496938195317) (show Prime 9959563 from primes10.2.1) (by decide +kernel) <|
    joinTests (n:=116928085873074369829035993834596371340386703423373313) (x:=5) (e:=1) (m:=8717008205877092841673) (show Prime 761145015334071629 from primes11.2.2.2.2) (by decide +kernel) <|
    joinTests (n:=116928085873074369829035993834596371340386703423373313) (x:=5) (e:=1) (m:=1) (show Prime 8717008205877092841673 from p8717008205877092841673) (by decide +kernel) <|
    unitTests 116928085873074369829035993834596371340386703423373313 5
  have p193 : Prime 193 :=
    prime_sound (by decide +kernel)
  have p1214251009 : Prime 1214251009 :=
    lucas (x:=7) (by decide) (by decide +kernel) <|
    joinTests (n:=1214251009) (x:=7) (e:=21) (m:=579) (show Prime 2 from primes0.2.2.1) (by decide +kernel) <|
    joinTests (n:=1214251009) (x:=7) (e:=1) (m:=193) (show Prime 3 from primes1.2.2.2.2) (by decide +kernel) <|
    joinTests (n:=1214251009) (x:=7) (e:=1) (m:=1) (show Prime 193 from p193) (by decide +kernel) <|
    unitTests 1214251009 7
  exact ⟨p188107,p8717008205877092841673,p116928085873074369829035993834596371340386703423373313,p193,p1214251009⟩

private theorem primes15 :
    Prime 825753601 ∧ Prime 1571 ∧ Prime 2821517 ∧ Prime 31065037602817 ∧ Prime 13631489 := by
  have p825753601 : Prime 825753601 :=
    lucas (x:=23) (by decide) (by decide +kernel) <|
    joinTests (n:=825753601) (x:=23) (e:=19) (m:=1575) (show Prime 2 from primes0.2.2.1) (by decide +kernel) <|
    joinTests (n:=825753601) (x:=23) (e:=2) (m:=175) (show Prime 3 from primes1.2.2.2.2) (by decide +kernel) <|
    joinTests (n:=825753601) (x:=23) (e:=2) (m:=7) (show Prime 5 from primes0.1) (by decide +kernel) <|
    joinTests (n:=825753601) (x:=23) (e:=1) (m:=1) (show Prime 7 from primes2.1) (by decide +kernel) <|
    unitTests 825753601 23
  have p1571 : Prime 1571 :=
    prime_sound (by decide +kernel)
  have p2821517 : Prime 2821517 :=
    lucas (x:=2) (by decide) (by decide +kernel) <|
    joinTests (n:=2821517) (x:=2) (e:=2) (m:=705379) (show Prime 2 from primes0.2.2.1) (by decide +kernel) <|
    joinTests (n:=2821517) (x:=2) (e:=1) (m:=1571) (show Prime 449 from primes4.2.2.1) (by decide +kernel) <|
    joinTests (n:=2821517) (x:=2) (e:=1) (m:=1) (show Prime 1571 from p1571) (by decide +kernel) <|
    unitTests 2821517 2
  have p31065037602817 : Prime 31065037602817 :=
    lucas (x:=5) (by decide) (by decide +kernel) <|
    joinTests (n:=31065037602817) (x:=5) (e:=19) (m:=59251857) (show Prime 2 from primes0.2.2.1) (by decide +kernel) <|
    joinTests (n:=31065037602817) (x:=5) (e:=1) (m:=19750619) (show Prime 3 from primes1.2.2.2.2) (by decide +kernel) <|
    joinTests (n:=31065037602817) (x:=5) (e:=1) (m:=2821517) (show Prime 7 from primes2.1) (by decide +kernel) <|
    joinTests (n:=31065037602817) (x:=5) (e:=1) (m:=1) (show Prime 2821517 from p2821517) (by decide +kernel) <|
    unitTests 31065037602817 5
  have p13631489 : Prime 13631489 :=
    lucas (x:=15) (by decide) (by decide +kernel) <|
    joinTests (n:=13631489) (x:=15) (e:=20) (m:=13) (show Prime 2 from primes0.2.2.1) (by decide +kernel) <|
    joinTests (n:=13631489) (x:=15) (e:=1) (m:=1) (show Prime 13 from primes8.2.1) (by decide +kernel) <|
    unitTests 13631489 15
  exact ⟨p825753601,p1571,p2821517,p31065037602817,p13631489⟩

private theorem primes16 :
    Prime 1201 ∧ Prime 33629 ∧ Prime 70525124609 ∧ Prime 19 ∧ Prime 43 := by
  have p1201 : Prime 1201 :=
    prime_sound (by decide +kernel)
  have p33629 : Prime 33629 :=
    lucas (x:=2) (by decide) (by decide +kernel) <|
    joinTests (n:=33629) (x:=2) (e:=2) (m:=8407) (show Prime 2 from primes0.2.2.1) (by decide +kernel) <|
    joinTests (n:=33629) (x:=2) (e:=1) (m:=1201) (show Prime 7 from primes2.1) (by decide +kernel) <|
    joinTests (n:=33629) (x:=2) (e:=1) (m:=1) (show Prime 1201 from p1201) (by decide +kernel) <|
    unitTests 33629 2
  have p70525124609 : Prime 70525124609 :=
    lucas (x:=3) (by decide) (by decide +kernel) <|
    joinTests (n:=70525124609) (x:=3) (e:=21) (m:=33629) (show Prime 2 from primes0.2.2.1) (by decide +kernel) <|
    joinTests (n:=70525124609) (x:=3) (e:=1) (m:=1) (show Prime 33629 from p33629) (by decide +kernel) <|
    unitTests 70525124609 3
  have p19 : Prime 19 :=
    prime_sound (by decide +kernel)
  have p43 : Prime 43 :=
    prime_sound (by decide +kernel)
  exact ⟨p1201,p33629,p70525124609,p19,p43⟩

private theorem primes17 :
    Prime 2731 ∧ Prime 307 ∧ Prime 571 ∧ Prime 139 ∧ Prime 59 := by
  have p2731 : Prime 2731 :=
    prime_sound (by decide +kernel)
  have p307 : Prime 307 :=
    prime_sound (by decide +kernel)
  have p571 : Prime 571 :=
    prime_sound (by decide +kernel)
  have p139 : Prime 139 :=
    prime_sound (by decide +kernel)
  have p59 : Prime 59 :=
    prime_sound (by decide +kernel)
  exact ⟨p2731,p307,p571,p139,p59⟩

private theorem primes18 :
    Prime 647 ∧ Prime 129401 ∧ Prime 258803 ∧ Prime 529510939 ∧ Prime 1777 := by
  have p647 : Prime 647 :=
    prime_sound (by decide +kernel)
  have p129401 : Prime 129401 :=
    lucas (x:=3) (by decide) (by decide +kernel) <|
    joinTests (n:=129401) (x:=3) (e:=3) (m:=16175) (show Prime 2 from primes0.2.2.1) (by decide +kernel) <|
    joinTests (n:=129401) (x:=3) (e:=2) (m:=647) (show Prime 5 from primes0.1) (by decide +kernel) <|
    joinTests (n:=129401) (x:=3) (e:=1) (m:=1) (show Prime 647 from p647) (by decide +kernel) <|
    unitTests 129401 3
  have p258803 : Prime 258803 :=
    lucas (x:=2) (by decide) (by decide +kernel) <|
    joinTests (n:=258803) (x:=2) (e:=1) (m:=129401) (show Prime 2 from primes0.2.2.1) (by decide +kernel) <|
    joinTests (n:=258803) (x:=2) (e:=1) (m:=1) (show Prime 129401 from p129401) (by decide +kernel) <|
    unitTests 258803 2
  have p529510939 : Prime 529510939 :=
    lucas (x:=3) (by decide) (by decide +kernel) <|
    joinTests (n:=529510939) (x:=3) (e:=1) (m:=264755469) (show Prime 2 from primes0.2.2.1) (by decide +kernel) <|
    joinTests (n:=529510939) (x:=3) (e:=1) (m:=88251823) (show Prime 3 from primes1.2.2.2.2) (by decide +kernel) <|
    joinTests (n:=529510939) (x:=3) (e:=1) (m:=8022893) (show Prime 11 from primes8.2.2.2.2) (by decide +kernel) <|
    joinTests (n:=529510939) (x:=3) (e:=1) (m:=258803) (show Prime 31 from primes0.2.2.2.1) (by decide +kernel) <|
    joinTests (n:=529510939) (x:=3) (e:=1) (m:=1) (show Prime 258803 from p258803) (by decide +kernel) <|
    unitTests 529510939 3
  have p1777 : Prime 1777 :=
    prime_sound (by decide +kernel)
  exact ⟨p647,p129401,p258803,p529510939,p1777⟩

private theorem primes19 :
    Prime 83 ∧ Prime 1033 ∧ Prime 283 ∧ Prime 1321 ∧ Prime 331 := by
  have p83 : Prime 83 :=
    prime_sound (by decide +kernel)
  have p1033 : Prime 1033 :=
    prime_sound (by decide +kernel)
  have p283 : Prime 283 :=
    prime_sound (by decide +kernel)
  have p1321 : Prime 1321 :=
    prime_sound (by decide +kernel)
  have p331 : Prime 331 :=
    prime_sound (by decide +kernel)
  exact ⟨p83,p1033,p283,p1321,p331⟩

private theorem primes20 :
    Prime 151 ∧ Prime 61 ∧ Prime 768614336404564651 ∧ Prime 2011 ∧ Prime 71 := by
  have p151 : Prime 151 :=
    prime_sound (by decide +kernel)
  have p61 : Prime 61 :=
    prime_sound (by decide +kernel)
  have p768614336404564651 : Prime 768614336404564651 :=
    lucas (x:=3) (by decide) (by decide +kernel) <|
    joinTests (n:=768614336404564651) (x:=3) (e:=1) (m:=384307168202282325) (show Prime 2 from primes0.2.2.1) (by decide +kernel) <|
    joinTests (n:=768614336404564651) (x:=3) (e:=1) (m:=128102389400760775) (show Prime 3 from primes1.2.2.2.2) (by decide +kernel) <|
    joinTests (n:=768614336404564651) (x:=3) (e:=2) (m:=5124095576030431) (show Prime 5 from primes0.1) (by decide +kernel) <|
    joinTests (n:=768614336404564651) (x:=3) (e:=1) (m:=732013653718633) (show Prime 7 from primes2.1) (by decide +kernel) <|
    joinTests (n:=768614336404564651) (x:=3) (e:=1) (m:=66546695792603) (show Prime 11 from primes8.2.2.2.2) (by decide +kernel) <|
    joinTests (n:=768614336404564651) (x:=3) (e:=1) (m:=5118976599431) (show Prime 13 from primes8.2.1) (by decide +kernel) <|
    joinTests (n:=768614336404564651) (x:=3) (e:=1) (m:=165128277401) (show Prime 31 from primes0.2.2.2.1) (by decide +kernel) <|
    joinTests (n:=768614336404564651) (x:=3) (e:=1) (m:=4027518961) (show Prime 41 from primes0.2.1) (by decide +kernel) <|
    joinTests (n:=768614336404564651) (x:=3) (e:=1) (m:=66024901) (show Prime 61 from p61) (by decide +kernel) <|
    joinTests (n:=768614336404564651) (x:=3) (e:=1) (m:=437251) (show Prime 151 from p151) (by decide +kernel) <|
    joinTests (n:=768614336404564651) (x:=3) (e:=1) (m:=1321) (show Prime 331 from primes19.2.2.2.2) (by decide +kernel) <|
    joinTests (n:=768614336404564651) (x:=3) (e:=1) (m:=1) (show Prime 1321 from primes19.2.2.2.1) (by decide +kernel) <|
    unitTests 768614336404564651 3
  have p2011 : Prime 2011 :=
    prime_sound (by decide +kernel)
  have p71 : Prime 71 :=
    prime_sound (by decide +kernel)
  exact ⟨p151,p61,p768614336404564651,p2011,p71⟩

private theorem primes21 :
    Prime 5113 ∧ Prime 1753 ∧ Prime 79 ∧ Prime 647011 ∧ Prime 499 := by
  have p5113 : Prime 5113 :=
    lucas (x:=19) (by decide) (by decide +kernel) <|
    joinTests (n:=5113) (x:=19) (e:=3) (m:=639) (show Prime 2 from primes0.2.2.1) (by decide +kernel) <|
    joinTests (n:=5113) (x:=19) (e:=2) (m:=71) (show Prime 3 from primes1.2.2.2.2) (by decide +kernel) <|
    joinTests (n:=5113) (x:=19) (e:=1) (m:=1) (show Prime 71 from primes20.2.2.2.2) (by decide +kernel) <|
    unitTests 5113 19
  have p1753 : Prime 1753 :=
    prime_sound (by decide +kernel)
  have p79 : Prime 79 :=
    prime_sound (by decide +kernel)
  have p647011 : Prime 647011 :=
    lucas (x:=7) (by decide) (by decide +kernel) <|
    joinTests (n:=647011) (x:=7) (e:=1) (m:=323505) (show Prime 2 from primes0.2.2.1) (by decide +kernel) <|
    joinTests (n:=647011) (x:=7) (e:=2) (m:=35945) (show Prime 3 from primes1.2.2.2.2) (by decide +kernel) <|
    joinTests (n:=647011) (x:=7) (e:=1) (m:=7189) (show Prime 5 from primes0.1) (by decide +kernel) <|
    joinTests (n:=647011) (x:=7) (e:=1) (m:=1027) (show Prime 7 from primes2.1) (by decide +kernel) <|
    joinTests (n:=647011) (x:=7) (e:=1) (m:=79) (show Prime 13 from primes8.2.1) (by decide +kernel) <|
    joinTests (n:=647011) (x:=7) (e:=1) (m:=1) (show Prime 79 from p79) (by decide +kernel) <|
    unitTests 647011 7
  have p499 : Prime 499 :=
    prime_sound (by decide +kernel)
  exact ⟨p5113,p1753,p79,p647011,p499⟩

private theorem primes22 :
    Prime 971 ∧ Prime 101 ∧ Prime 112102729 ∧ Prime 619 ∧ Prime 643 := by
  have p971 : Prime 971 :=
    prime_sound (by decide +kernel)
  have p101 : Prime 101 :=
    prime_sound (by decide +kernel)
  have p112102729 : Prime 112102729 :=
    lucas (x:=11) (by decide) (by decide +kernel) <|
    joinTests (n:=112102729) (x:=11) (e:=3) (m:=14012841) (show Prime 2 from primes0.2.2.1) (by decide +kernel) <|
    joinTests (n:=112102729) (x:=11) (e:=1) (m:=4670947) (show Prime 3 from primes1.2.2.2.2) (by decide +kernel) <|
    joinTests (n:=112102729) (x:=11) (e:=1) (m:=46247) (show Prime 101 from p101) (by decide +kernel) <|
    joinTests (n:=112102729) (x:=11) (e:=1) (m:=449) (show Prime 103 from primes9.2.1) (by decide +kernel) <|
    joinTests (n:=112102729) (x:=11) (e:=1) (m:=1) (show Prime 449 from primes4.2.2.1) (by decide +kernel) <|
    unitTests 112102729 11
  have p619 : Prime 619 :=
    prime_sound (by decide +kernel)
  have p643 : Prime 643 :=
    prime_sound (by decide +kernel)
  exact ⟨p971,p101,p112102729,p619,p643⟩

private theorem primes23 :
    Prime 109 ∧ Prime 1019 ∧ Prime 666427 ∧ Prime 227 ∧ Prime 3049 := by
  have p109 : Prime 109 :=
    prime_sound (by decide +kernel)
  have p1019 : Prime 1019 :=
    prime_sound (by decide +kernel)
  have p666427 : Prime 666427 :=
    lucas (x:=5) (by decide) (by decide +kernel) <|
    joinTests (n:=666427) (x:=5) (e:=1) (m:=333213) (show Prime 2 from primes0.2.2.1) (by decide +kernel) <|
    joinTests (n:=666427) (x:=5) (e:=1) (m:=111071) (show Prime 3 from primes1.2.2.2.2) (by decide +kernel) <|
    joinTests (n:=666427) (x:=5) (e:=1) (m:=1019) (show Prime 109 from p109) (by decide +kernel) <|
    joinTests (n:=666427) (x:=5) (e:=1) (m:=1) (show Prime 1019 from p1019) (by decide +kernel) <|
    unitTests 666427 5
  have p227 : Prime 227 :=
    prime_sound (by decide +kernel)
  have p3049 : Prime 3049 :=
    prime_sound (by decide +kernel)
  exact ⟨p109,p1019,p666427,p227,p3049⟩

private theorem primes24 :
    Prime 787 ∧ Prime 1097 ∧ Prime 23 ∧ Prime 441187 ∧ Prime 1193 := by
  have p787 : Prime 787 :=
    prime_sound (by decide +kernel)
  have p1097 : Prime 1097 :=
    prime_sound (by decide +kernel)
  have p23 : Prime 23 :=
    prime_sound (by decide +kernel)
  have p441187 : Prime 441187 :=
    lucas (x:=12) (by decide) (by decide +kernel) <|
    joinTests (n:=441187) (x:=12) (e:=1) (m:=220593) (show Prime 2 from primes0.2.2.1) (by decide +kernel) <|
    joinTests (n:=441187) (x:=12) (e:=1) (m:=73531) (show Prime 3 from primes1.2.2.2.2) (by decide +kernel) <|
    joinTests (n:=441187) (x:=12) (e:=2) (m:=139) (show Prime 23 from p23) (by decide +kernel) <|
    joinTests (n:=441187) (x:=12) (e:=1) (m:=1) (show Prime 139 from primes17.2.2.2.1) (by decide +kernel) <|
    unitTests 441187 12
  have p1193 : Prime 1193 :=
    prime_sound (by decide +kernel)
  exact ⟨p787,p1097,p23,p441187,p1193⟩

private theorem primes25 :
    Prime 907 ∧ Prime 15073 ∧ Prime 2840113 ∧ Prime 167 ∧ Prime 304609 := by
  have p907 : Prime 907 :=
    prime_sound (by decide +kernel)
  have p15073 : Prime 15073 :=
    lucas (x:=5) (by decide) (by decide +kernel) <|
    joinTests (n:=15073) (x:=5) (e:=5) (m:=471) (show Prime 2 from primes0.2.2.1) (by decide +kernel) <|
    joinTests (n:=15073) (x:=5) (e:=1) (m:=157) (show Prime 3 from primes1.2.2.2.2) (by decide +kernel) <|
    joinTests (n:=15073) (x:=5) (e:=1) (m:=1) (show Prime 157 from primes6.2.2.2.2) (by decide +kernel) <|
    unitTests 15073 5
  have p2840113 : Prime 2840113 :=
    lucas (x:=7) (by decide) (by decide +kernel) <|
    joinTests (n:=2840113) (x:=7) (e:=4) (m:=177507) (show Prime 2 from primes0.2.2.1) (by decide +kernel) <|
    joinTests (n:=2840113) (x:=7) (e:=2) (m:=19723) (show Prime 3 from primes1.2.2.2.2) (by decide +kernel) <|
    joinTests (n:=2840113) (x:=7) (e:=2) (m:=163) (show Prime 11 from primes8.2.2.2.2) (by decide +kernel) <|
    joinTests (n:=2840113) (x:=7) (e:=1) (m:=1) (show Prime 163 from primes1.2.1) (by decide +kernel) <|
    unitTests 2840113 7
  have p167 : Prime 167 :=
    prime_sound (by decide +kernel)
  have p304609 : Prime 304609 :=
    lucas (x:=11) (by decide) (by decide +kernel) <|
    joinTests (n:=304609) (x:=11) (e:=5) (m:=9519) (show Prime 2 from primes0.2.2.1) (by decide +kernel) <|
    joinTests (n:=304609) (x:=11) (e:=1) (m:=3173) (show Prime 3 from primes1.2.2.2.2) (by decide +kernel) <|
    joinTests (n:=304609) (x:=11) (e:=1) (m:=167) (show Prime 19 from primes16.2.2.2.1) (by decide +kernel) <|
    joinTests (n:=304609) (x:=11) (e:=1) (m:=1) (show Prime 167 from p167) (by decide +kernel) <|
    unitTests 304609 11
  exact ⟨p907,p15073,p2840113,p167,p304609⟩

private theorem primes26 :
    Prime 347 ∧ Prime 13963 ∧ Prime 1811 ∧ Prime 2789 ∧ Prime 191 := by
  have p347 : Prime 347 :=
    prime_sound (by decide +kernel)
  have p13963 : Prime 13963 :=
    lucas (x:=3) (by decide) (by decide +kernel) <|
    joinTests (n:=13963) (x:=3) (e:=1) (m:=6981) (show Prime 2 from primes0.2.2.1) (by decide +kernel) <|
    joinTests (n:=13963) (x:=3) (e:=1) (m:=2327) (show Prime 3 from primes1.2.2.2.2) (by decide +kernel) <|
    joinTests (n:=13963) (x:=3) (e:=1) (m:=179) (show Prime 13 from primes8.2.1) (by decide +kernel) <|
    joinTests (n:=13963) (x:=3) (e:=1) (m:=1) (show Prime 179 from primes12.2.2.1) (by decide +kernel) <|
    unitTests 13963 3
  have p1811 : Prime 1811 :=
    prime_sound (by decide +kernel)
  have p2789 : Prime 2789 :=
    prime_sound (by decide +kernel)
  have p191 : Prime 191 :=
    prime_sound (by decide +kernel)
  exact ⟨p347,p13963,p1811,p2789,p191⟩

private theorem primes27 :
    Prime 8437952161 ∧ Prime 6563 ∧ Prime 197 ∧ Prime 613 ∧ Prime 14713 := by
  have p8437952161 : Prime 8437952161 :=
    lucas (x:=31) (by decide) (by decide +kernel) <|
    joinTests (n:=8437952161) (x:=31) (e:=5) (m:=263686005) (show Prime 2 from primes0.2.2.1) (by decide +kernel) <|
    joinTests (n:=8437952161) (x:=31) (e:=2) (m:=29298445) (show Prime 3 from primes1.2.2.2.2) (by decide +kernel) <|
    joinTests (n:=8437952161) (x:=31) (e:=1) (m:=5859689) (show Prime 5 from primes0.1) (by decide +kernel) <|
    joinTests (n:=8437952161) (x:=31) (e:=1) (m:=532699) (show Prime 11 from primes8.2.2.2.2) (by decide +kernel) <|
    joinTests (n:=8437952161) (x:=31) (e:=1) (m:=2789) (show Prime 191 from primes26.2.2.2.2) (by decide +kernel) <|
    joinTests (n:=8437952161) (x:=31) (e:=1) (m:=1) (show Prime 2789 from primes26.2.2.2.1) (by decide +kernel) <|
    unitTests 8437952161 31
  have p6563 : Prime 6563 :=
    lucas (x:=5) (by decide) (by decide +kernel) <|
    joinTests (n:=6563) (x:=5) (e:=1) (m:=3281) (show Prime 2 from primes0.2.2.1) (by decide +kernel) <|
    joinTests (n:=6563) (x:=5) (e:=1) (m:=193) (show Prime 17 from primes1.1) (by decide +kernel) <|
    joinTests (n:=6563) (x:=5) (e:=1) (m:=1) (show Prime 193 from primes14.2.2.2.1) (by decide +kernel) <|
    unitTests 6563 5
  have p197 : Prime 197 :=
    prime_sound (by decide +kernel)
  have p613 : Prime 613 :=
    prime_sound (by decide +kernel)
  have p14713 : Prime 14713 :=
    lucas (x:=5) (by decide) (by decide +kernel) <|
    joinTests (n:=14713) (x:=5) (e:=3) (m:=1839) (show Prime 2 from primes0.2.2.1) (by decide +kernel) <|
    joinTests (n:=14713) (x:=5) (e:=1) (m:=613) (show Prime 3 from primes1.2.2.2.2) (by decide +kernel) <|
    joinTests (n:=14713) (x:=5) (e:=1) (m:=1) (show Prime 613 from p613) (by decide +kernel) <|
    unitTests 14713 5
  exact ⟨p8437952161,p6563,p197,p613,p14713⟩

private theorem primes28 :
    Prime 197002597249 ∧ Prime 11719 ∧ Prime 199 ∧ Prime 241 ∧ Prime 1721 := by
  have p197002597249 : Prime 197002597249 :=
    lucas (x:=7) (by decide) (by decide +kernel) <|
    joinTests (n:=197002597249) (x:=7) (e:=7) (m:=1539082791) (show Prime 2 from primes0.2.2.1) (by decide +kernel) <|
    joinTests (n:=197002597249) (x:=7) (e:=2) (m:=171009199) (show Prime 3 from primes1.2.2.2.2) (by decide +kernel) <|
    joinTests (n:=197002597249) (x:=7) (e:=1) (m:=2898461) (show Prime 59 from primes17.2.2.2.2) (by decide +kernel) <|
    joinTests (n:=197002597249) (x:=7) (e:=1) (m:=14713) (show Prime 197 from primes27.2.2.1) (by decide +kernel) <|
    joinTests (n:=197002597249) (x:=7) (e:=1) (m:=1) (show Prime 14713 from primes27.2.2.2.2) (by decide +kernel) <|
    unitTests 197002597249 7
  have p11719 : Prime 11719 :=
    lucas (x:=6) (by decide) (by decide +kernel) <|
    joinTests (n:=11719) (x:=6) (e:=1) (m:=5859) (show Prime 2 from primes0.2.2.1) (by decide +kernel) <|
    joinTests (n:=11719) (x:=6) (e:=3) (m:=217) (show Prime 3 from primes1.2.2.2.2) (by decide +kernel) <|
    joinTests (n:=11719) (x:=6) (e:=1) (m:=31) (show Prime 7 from primes2.1) (by decide +kernel) <|
    joinTests (n:=11719) (x:=6) (e:=1) (m:=1) (show Prime 31 from primes0.2.2.2.1) (by decide +kernel) <|
    unitTests 11719 6
  have p199 : Prime 199 :=
    prime_sound (by decide +kernel)
  have p241 : Prime 241 :=
    prime_sound (by decide +kernel)
  have p1721 : Prime 1721 :=
    prime_sound (by decide +kernel)
  exact ⟨p197002597249,p11719,p199,p241,p1721⟩

private theorem primes29 :
    Prime 2488567 ∧ Prime 5153543358319177 ∧ Prime 211 ∧ Prime 4643 ∧ Prime 223 := by
  have p2488567 : Prime 2488567 :=
    lucas (x:=6) (by decide) (by decide +kernel) <|
    joinTests (n:=2488567) (x:=6) (e:=1) (m:=1244283) (show Prime 2 from primes0.2.2.1) (by decide +kernel) <|
    joinTests (n:=2488567) (x:=6) (e:=1) (m:=414761) (show Prime 3 from primes1.2.2.2.2) (by decide +kernel) <|
    joinTests (n:=2488567) (x:=6) (e:=1) (m:=1721) (show Prime 241 from primes28.2.2.2.1) (by decide +kernel) <|
    joinTests (n:=2488567) (x:=6) (e:=1) (m:=1) (show Prime 1721 from primes28.2.2.2.2) (by decide +kernel) <|
    unitTests 2488567 6
  have p5153543358319177 : Prime 5153543358319177 :=
    lucas (x:=5) (by decide) (by decide +kernel) <|
    joinTests (n:=5153543358319177) (x:=5) (e:=3) (m:=644192919789897) (show Prime 2 from primes0.2.2.1) (by decide +kernel) <|
    joinTests (n:=5153543358319177) (x:=5) (e:=1) (m:=214730973263299) (show Prime 3 from primes1.2.2.2.2) (by decide +kernel) <|
    joinTests (n:=5153543358319177) (x:=5) (e:=1) (m:=5803539817927) (show Prime 37 from primes7.2.1) (by decide +kernel) <|
    joinTests (n:=5153543358319177) (x:=5) (e:=1) (m:=29163516673) (show Prime 199 from primes28.2.2.1) (by decide +kernel) <|
    joinTests (n:=5153543358319177) (x:=5) (e:=1) (m:=2488567) (show Prime 11719 from primes28.2.1) (by decide +kernel) <|
    joinTests (n:=5153543358319177) (x:=5) (e:=1) (m:=1) (show Prime 2488567 from p2488567) (by decide +kernel) <|
    unitTests 5153543358319177 5
  have p211 : Prime 211 :=
    prime_sound (by decide +kernel)
  have p4643 : Prime 4643 :=
    lucas (x:=5) (by decide) (by decide +kernel) <|
    joinTests (n:=4643) (x:=5) (e:=1) (m:=2321) (show Prime 2 from primes0.2.2.1) (by decide +kernel) <|
    joinTests (n:=4643) (x:=5) (e:=1) (m:=211) (show Prime 11 from primes8.2.2.2.2) (by decide +kernel) <|
    joinTests (n:=4643) (x:=5) (e:=1) (m:=1) (show Prime 211 from p211) (by decide +kernel) <|
    unitTests 4643 5
  have p223 : Prime 223 :=
    prime_sound (by decide +kernel)
  exact ⟨p2488567,p5153543358319177,p211,p4643,p223⟩

private theorem primes30 :
    Prime 247531 ∧ Prime 131 ∧ Prime 297371 ∧ Prime 353 ∧ Prime 29 := by
  have p247531 : Prime 247531 :=
    lucas (x:=3) (by decide) (by decide +kernel) <|
    joinTests (n:=247531) (x:=3) (e:=1) (m:=123765) (show Prime 2 from primes0.2.2.1) (by decide +kernel) <|
    joinTests (n:=247531) (x:=3) (e:=1) (m:=41255) (show Prime 3 from primes1.2.2.2.2) (by decide +kernel) <|
    joinTests (n:=247531) (x:=3) (e:=1) (m:=8251) (show Prime 5 from primes0.1) (by decide +kernel) <|
    joinTests (n:=247531) (x:=3) (e:=1) (m:=223) (show Prime 37 from primes7.2.1) (by decide +kernel) <|
    joinTests (n:=247531) (x:=3) (e:=1) (m:=1) (show Prime 223 from primes29.2.2.2.2) (by decide +kernel) <|
    unitTests 247531 3
  have p131 : Prime 131 :=
    prime_sound (by decide +kernel)
  have p297371 : Prime 297371 :=
    lucas (x:=6) (by decide) (by decide +kernel) <|
    joinTests (n:=297371) (x:=6) (e:=1) (m:=148685) (show Prime 2 from primes0.2.2.1) (by decide +kernel) <|
    joinTests (n:=297371) (x:=6) (e:=1) (m:=29737) (show Prime 5 from primes0.1) (by decide +kernel) <|
    joinTests (n:=297371) (x:=6) (e:=1) (m:=227) (show Prime 131 from p131) (by decide +kernel) <|
    joinTests (n:=297371) (x:=6) (e:=1) (m:=1) (show Prime 227 from primes23.2.2.2.1) (by decide +kernel) <|
    unitTests 297371 6
  have p353 : Prime 353 :=
    prime_sound (by decide +kernel)
  have p29 : Prime 29 :=
    prime_sound (by decide +kernel)
  exact ⟨p247531,p131,p297371,p353,p29⟩

private theorem primes31 :
    Prime 40949 ∧ Prime 229 ∧ Prime 18754643 ∧ Prime 467 ∧ Prime 89 := by
  have p40949 : Prime 40949 :=
    lucas (x:=2) (by decide) (by decide +kernel) <|
    joinTests (n:=40949) (x:=2) (e:=2) (m:=10237) (show Prime 2 from primes0.2.2.1) (by decide +kernel) <|
    joinTests (n:=40949) (x:=2) (e:=1) (m:=353) (show Prime 29 from primes30.2.2.2.2) (by decide +kernel) <|
    joinTests (n:=40949) (x:=2) (e:=1) (m:=1) (show Prime 353 from primes30.2.2.2.1) (by decide +kernel) <|
    unitTests 40949 2
  have p229 : Prime 229 :=
    prime_sound (by decide +kernel)
  have p18754643 : Prime 18754643 :=
    lucas (x:=5) (by decide) (by decide +kernel) <|
    joinTests (n:=18754643) (x:=5) (e:=1) (m:=9377321) (show Prime 2 from primes0.2.2.1) (by decide +kernel) <|
    joinTests (n:=18754643) (x:=5) (e:=1) (m:=40949) (show Prime 229 from p229) (by decide +kernel) <|
    joinTests (n:=18754643) (x:=5) (e:=1) (m:=1) (show Prime 40949 from p40949) (by decide +kernel) <|
    unitTests 18754643 5
  have p467 : Prime 467 :=
    prime_sound (by decide +kernel)
  have p89 : Prime 89 :=
    prime_sound (by decide +kernel)
  exact ⟨p40949,p229,p18754643,p467,p89⟩

private theorem primes32 :
    Prime 239 ∧ Prime 340337 ∧ Prime 2411 ∧ Prime 251 ∧ Prime 238451 := by
  have p239 : Prime 239 :=
    prime_sound (by decide +kernel)
  have p340337 : Prime 340337 :=
    lucas (x:=3) (by decide) (by decide +kernel) <|
    joinTests (n:=340337) (x:=3) (e:=4) (m:=21271) (show Prime 2 from primes0.2.2.1) (by decide +kernel) <|
    joinTests (n:=340337) (x:=3) (e:=1) (m:=239) (show Prime 89 from primes31.2.2.2.2) (by decide +kernel) <|
    joinTests (n:=340337) (x:=3) (e:=1) (m:=1) (show Prime 239 from p239) (by decide +kernel) <|
    unitTests 340337 3
  have p2411 : Prime 2411 :=
    prime_sound (by decide +kernel)
  have p251 : Prime 251 :=
    prime_sound (by decide +kernel)
  have p238451 : Prime 238451 :=
    lucas (x:=6) (by decide) (by decide +kernel) <|
    joinTests (n:=238451) (x:=6) (e:=1) (m:=119225) (show Prime 2 from primes0.2.2.1) (by decide +kernel) <|
    joinTests (n:=238451) (x:=6) (e:=2) (m:=4769) (show Prime 5 from primes0.1) (by decide +kernel) <|
    joinTests (n:=238451) (x:=6) (e:=1) (m:=251) (show Prime 19 from primes16.2.2.2.1) (by decide +kernel) <|
    joinTests (n:=238451) (x:=6) (e:=1) (m:=1) (show Prime 251 from p251) (by decide +kernel) <|
    unitTests 238451 6
  exact ⟨p239,p340337,p2411,p251,p238451⟩

private theorem primes33 :
    Prime 831139 ∧ Prime 1579 ∧ Prime 269 ∧ Prime 11299 ∧ Prime 1627 := by
  have p831139 : Prime 831139 :=
    lucas (x:=7) (by decide) (by decide +kernel) <|
    joinTests (n:=831139) (x:=7) (e:=1) (m:=415569) (show Prime 2 from primes0.2.2.1) (by decide +kernel) <|
    joinTests (n:=831139) (x:=7) (e:=1) (m:=138523) (show Prime 3 from primes1.2.2.2.2) (by decide +kernel) <|
    joinTests (n:=831139) (x:=7) (e:=2) (m:=2827) (show Prime 7 from primes2.1) (by decide +kernel) <|
    joinTests (n:=831139) (x:=7) (e:=1) (m:=257) (show Prime 11 from primes8.2.2.2.2) (by decide +kernel) <|
    joinTests (n:=831139) (x:=7) (e:=1) (m:=1) (show Prime 257 from primes1.2.2.2.1) (by decide +kernel) <|
    unitTests 831139 7
  have p1579 : Prime 1579 :=
    prime_sound (by decide +kernel)
  have p269 : Prime 269 :=
    prime_sound (by decide +kernel)
  have p11299 : Prime 11299 :=
    lucas (x:=3) (by decide) (by decide +kernel) <|
    joinTests (n:=11299) (x:=3) (e:=1) (m:=5649) (show Prime 2 from primes0.2.2.1) (by decide +kernel) <|
    joinTests (n:=11299) (x:=3) (e:=1) (m:=1883) (show Prime 3 from primes1.2.2.2.2) (by decide +kernel) <|
    joinTests (n:=11299) (x:=3) (e:=1) (m:=269) (show Prime 7 from primes2.1) (by decide +kernel) <|
    joinTests (n:=11299) (x:=3) (e:=1) (m:=1) (show Prime 269 from p269) (by decide +kernel) <|
    unitTests 11299 3
  have p1627 : Prime 1627 :=
    prime_sound (by decide +kernel)
  exact ⟨p831139,p1579,p269,p11299,p1627⟩

private theorem primes34 :
    Prime 16417 ∧ Prime 2351 ∧ Prime 4703 ∧ Prime 25792643401363 ∧ Prime 563 := by
  have p16417 : Prime 16417 :=
    lucas (x:=10) (by decide) (by decide +kernel) <|
    joinTests (n:=16417) (x:=10) (e:=5) (m:=513) (show Prime 2 from primes0.2.2.1) (by decide +kernel) <|
    joinTests (n:=16417) (x:=10) (e:=3) (m:=19) (show Prime 3 from primes1.2.2.2.2) (by decide +kernel) <|
    joinTests (n:=16417) (x:=10) (e:=1) (m:=1) (show Prime 19 from primes16.2.2.2.1) (by decide +kernel) <|
    unitTests 16417 10
  have p2351 : Prime 2351 :=
    prime_sound (by decide +kernel)
  have p4703 : Prime 4703 :=
    lucas (x:=5) (by decide) (by decide +kernel) <|
    joinTests (n:=4703) (x:=5) (e:=1) (m:=2351) (show Prime 2 from primes0.2.2.1) (by decide +kernel) <|
    joinTests (n:=4703) (x:=5) (e:=1) (m:=1) (show Prime 2351 from p2351) (by decide +kernel) <|
    unitTests 4703 5
  have p25792643401363 : Prime 25792643401363 :=
    lucas (x:=3) (by decide) (by decide +kernel) <|
    joinTests (n:=25792643401363) (x:=3) (e:=1) (m:=12896321700681) (show Prime 2 from primes0.2.2.1) (by decide +kernel) <|
    joinTests (n:=25792643401363) (x:=3) (e:=2) (m:=1432924633409) (show Prime 3 from primes1.2.2.2.2) (by decide +kernel) <|
    joinTests (n:=25792643401363) (x:=3) (e:=1) (m:=21386934827) (show Prime 67 from primes12.1) (by decide +kernel) <|
    joinTests (n:=25792643401363) (x:=3) (e:=1) (m:=77209151) (show Prime 277 from primes2.2.2.2.1) (by decide +kernel) <|
    joinTests (n:=25792643401363) (x:=3) (e:=1) (m:=16417) (show Prime 4703 from p4703) (by decide +kernel) <|
    joinTests (n:=25792643401363) (x:=3) (e:=1) (m:=1) (show Prime 16417 from p16417) (by decide +kernel) <|
    unitTests 25792643401363 3
  have p563 : Prime 563 :=
    prime_sound (by decide +kernel)
  exact ⟨p16417,p2351,p4703,p25792643401363,p563⟩

private theorem primes35 :
    Prime 1699 ∧ Prime 587 ∧ Prime 3307 ∧ Prime 24365977 ∧ Prime 1867 := by
  have p1699 : Prime 1699 :=
    prime_sound (by decide +kernel)
  have p587 : Prime 587 :=
    prime_sound (by decide +kernel)
  have p3307 : Prime 3307 :=
    prime_sound (by decide +kernel)
  have p24365977 : Prime 24365977 :=
    lucas (x:=10) (by decide) (by decide +kernel) <|
    joinTests (n:=24365977) (x:=10) (e:=3) (m:=3045747) (show Prime 2 from primes0.2.2.1) (by decide +kernel) <|
    joinTests (n:=24365977) (x:=10) (e:=1) (m:=1015249) (show Prime 3 from primes1.2.2.2.2) (by decide +kernel) <|
    joinTests (n:=24365977) (x:=10) (e:=1) (m:=3307) (show Prime 307 from primes17.2.1) (by decide +kernel) <|
    joinTests (n:=24365977) (x:=10) (e:=1) (m:=1) (show Prime 3307 from p3307) (by decide +kernel) <|
    unitTests 24365977 10
  have p1867 : Prime 1867 :=
    prime_sound (by decide +kernel)
  exact ⟨p1699,p587,p3307,p24365977,p1867⟩

private theorem primes36 :
    Prime 461 ∧ Prime 9221 ∧ Prime 313 ∧ Prime 35534561977 ∧ Prime 317 := by
  have p461 : Prime 461 :=
    prime_sound (by decide +kernel)
  have p9221 : Prime 9221 :=
    lucas (x:=2) (by decide) (by decide +kernel) <|
    joinTests (n:=9221) (x:=2) (e:=2) (m:=2305) (show Prime 2 from primes0.2.2.1) (by decide +kernel) <|
    joinTests (n:=9221) (x:=2) (e:=1) (m:=461) (show Prime 5 from primes0.1) (by decide +kernel) <|
    joinTests (n:=9221) (x:=2) (e:=1) (m:=1) (show Prime 461 from p461) (by decide +kernel) <|
    unitTests 9221 2
  have p313 : Prime 313 :=
    prime_sound (by decide +kernel)
  have p35534561977 : Prime 35534561977 :=
    lucas (x:=5) (by decide) (by decide +kernel) <|
    joinTests (n:=35534561977) (x:=5) (e:=3) (m:=4441820247) (show Prime 2 from primes0.2.2.1) (by decide +kernel) <|
    joinTests (n:=35534561977) (x:=5) (e:=4) (m:=54837287) (show Prime 3 from primes1.2.2.2.2) (by decide +kernel) <|
    joinTests (n:=35534561977) (x:=5) (e:=1) (m:=2886173) (show Prime 19 from primes16.2.2.2.1) (by decide +kernel) <|
    joinTests (n:=35534561977) (x:=5) (e:=1) (m:=9221) (show Prime 313 from p313) (by decide +kernel) <|
    joinTests (n:=35534561977) (x:=5) (e:=1) (m:=1) (show Prime 9221 from p9221) (by decide +kernel) <|
    unitTests 35534561977 5
  have p317 : Prime 317 :=
    prime_sound (by decide +kernel)
  exact ⟨p461,p9221,p313,p35534561977,p317⟩

private theorem primes37 :
    Prime 326330579 ∧ Prime 1987 ∧ Prime 337 ∧ Prime 21569 ∧ Prime 2083 := by
  have p326330579 : Prime 326330579 :=
    lucas (x:=7) (by decide) (by decide +kernel) <|
    joinTests (n:=326330579) (x:=7) (e:=1) (m:=163165289) (show Prime 2 from primes0.2.2.1) (by decide +kernel) <|
    joinTests (n:=326330579) (x:=7) (e:=1) (m:=23309327) (show Prime 7 from primes2.1) (by decide +kernel) <|
    joinTests (n:=326330579) (x:=7) (e:=2) (m:=44063) (show Prime 23 from primes24.2.2.1) (by decide +kernel) <|
    joinTests (n:=326330579) (x:=7) (e:=1) (m:=317) (show Prime 139 from primes17.2.2.2.1) (by decide +kernel) <|
    joinTests (n:=326330579) (x:=7) (e:=1) (m:=1) (show Prime 317 from primes36.2.2.2.2) (by decide +kernel) <|
    unitTests 326330579 7
  have p1987 : Prime 1987 :=
    prime_sound (by decide +kernel)
  have p337 : Prime 337 :=
    prime_sound (by decide +kernel)
  have p21569 : Prime 21569 :=
    lucas (x:=3) (by decide) (by decide +kernel) <|
    joinTests (n:=21569) (x:=3) (e:=6) (m:=337) (show Prime 2 from primes0.2.2.1) (by decide +kernel) <|
    joinTests (n:=21569) (x:=3) (e:=1) (m:=1) (show Prime 337 from p337) (by decide +kernel) <|
    unitTests 21569 3
  have p2083 : Prime 2083 :=
    prime_sound (by decide +kernel)
  exact ⟨p326330579,p1987,p337,p21569,p2083⟩

private theorem primes38 :
    Prime 3617 ∧ Prime 349 ∧ Prime 131282633 ∧ Prime 431 ∧ Prime 86201 := by
  have p3617 : Prime 3617 :=
    prime_sound (by decide +kernel)
  have p349 : Prime 349 :=
    prime_sound (by decide +kernel)
  have p131282633 : Prime 131282633 :=
    lucas (x:=3) (by decide) (by decide +kernel) <|
    joinTests (n:=131282633) (x:=3) (e:=3) (m:=16410329) (show Prime 2 from primes0.2.2.1) (by decide +kernel) <|
    joinTests (n:=131282633) (x:=3) (e:=1) (m:=1262333) (show Prime 13 from primes8.2.1) (by decide +kernel) <|
    joinTests (n:=131282633) (x:=3) (e:=1) (m:=3617) (show Prime 349 from p349) (by decide +kernel) <|
    joinTests (n:=131282633) (x:=3) (e:=1) (m:=1) (show Prime 3617 from p3617) (by decide +kernel) <|
    unitTests 131282633 3
  have p431 : Prime 431 :=
    prime_sound (by decide +kernel)
  have p86201 : Prime 86201 :=
    lucas (x:=3) (by decide) (by decide +kernel) <|
    joinTests (n:=86201) (x:=3) (e:=3) (m:=10775) (show Prime 2 from primes0.2.2.1) (by decide +kernel) <|
    joinTests (n:=86201) (x:=3) (e:=2) (m:=431) (show Prime 5 from primes0.1) (by decide +kernel) <|
    joinTests (n:=86201) (x:=3) (e:=1) (m:=1) (show Prime 431 from p431) (by decide +kernel) <|
    unitTests 86201 3
  exact ⟨p3617,p349,p131282633,p431,p86201⟩

private theorem primes39 :
    Prime 1551619 ∧ Prime 3286329043 ∧ Prime 14153 ∧ Prime 28307 ∧ Prime 4925419 := by
  have p1551619 : Prime 1551619 :=
    lucas (x:=3) (by decide) (by decide +kernel) <|
    joinTests (n:=1551619) (x:=3) (e:=1) (m:=775809) (show Prime 2 from primes0.2.2.1) (by decide +kernel) <|
    joinTests (n:=1551619) (x:=3) (e:=2) (m:=86201) (show Prime 3 from primes1.2.2.2.2) (by decide +kernel) <|
    joinTests (n:=1551619) (x:=3) (e:=1) (m:=1) (show Prime 86201 from primes38.2.2.2.2) (by decide +kernel) <|
    unitTests 1551619 3
  have p3286329043 : Prime 3286329043 :=
    lucas (x:=5) (by decide) (by decide +kernel) <|
    joinTests (n:=3286329043) (x:=5) (e:=1) (m:=1643164521) (show Prime 2 from primes0.2.2.1) (by decide +kernel) <|
    joinTests (n:=3286329043) (x:=5) (e:=1) (m:=547721507) (show Prime 3 from primes1.2.2.2.2) (by decide +kernel) <|
    joinTests (n:=3286329043) (x:=5) (e:=1) (m:=1551619) (show Prime 353 from primes30.2.2.2.1) (by decide +kernel) <|
    joinTests (n:=3286329043) (x:=5) (e:=1) (m:=1) (show Prime 1551619 from p1551619) (by decide +kernel) <|
    unitTests 3286329043 5
  have p14153 : Prime 14153 :=
    lucas (x:=3) (by decide) (by decide +kernel) <|
    joinTests (n:=14153) (x:=3) (e:=3) (m:=1769) (show Prime 2 from primes0.2.2.1) (by decide +kernel) <|
    joinTests (n:=14153) (x:=3) (e:=1) (m:=61) (show Prime 29 from primes30.2.2.2.2) (by decide +kernel) <|
    joinTests (n:=14153) (x:=3) (e:=1) (m:=1) (show Prime 61 from primes20.2.1) (by decide +kernel) <|
    unitTests 14153 3
  have p28307 : Prime 28307 :=
    lucas (x:=2) (by decide) (by decide +kernel) <|
    joinTests (n:=28307) (x:=2) (e:=1) (m:=14153) (show Prime 2 from primes0.2.2.1) (by decide +kernel) <|
    joinTests (n:=28307) (x:=2) (e:=1) (m:=1) (show Prime 14153 from p14153) (by decide +kernel) <|
    unitTests 28307 2
  have p4925419 : Prime 4925419 :=
    lucas (x:=2) (by decide) (by decide +kernel) <|
    joinTests (n:=4925419) (x:=2) (e:=1) (m:=2462709) (show Prime 2 from primes0.2.2.1) (by decide +kernel) <|
    joinTests (n:=4925419) (x:=2) (e:=1) (m:=820903) (show Prime 3 from primes1.2.2.2.2) (by decide +kernel) <|
    joinTests (n:=4925419) (x:=2) (e:=1) (m:=28307) (show Prime 29 from primes30.2.2.2.2) (by decide +kernel) <|
    joinTests (n:=4925419) (x:=2) (e:=1) (m:=1) (show Prime 28307 from p28307) (by decide +kernel) <|
    unitTests 4925419 2
  exact ⟨p1551619,p3286329043,p14153,p28307,p4925419⟩

private theorem primes40 :
    Prime 359 ∧ Prime 3536450843 ∧ Prime 2203 ∧ Prime 373 ∧ Prime 60427 := by
  have p359 : Prime 359 :=
    prime_sound (by decide +kernel)
  have p3536450843 : Prime 3536450843 :=
    lucas (x:=5) (by decide) (by decide +kernel) <|
    joinTests (n:=3536450843) (x:=5) (e:=1) (m:=1768225421) (show Prime 2 from primes0.2.2.1) (by decide +kernel) <|
    joinTests (n:=3536450843) (x:=5) (e:=1) (m:=4925419) (show Prime 359 from p359) (by decide +kernel) <|
    joinTests (n:=3536450843) (x:=5) (e:=1) (m:=1) (show Prime 4925419 from primes39.2.2.2.2) (by decide +kernel) <|
    unitTests 3536450843 5
  have p2203 : Prime 2203 :=
    prime_sound (by decide +kernel)
  have p373 : Prime 373 :=
    prime_sound (by decide +kernel)
  have p60427 : Prime 60427 :=
    lucas (x:=3) (by decide) (by decide +kernel) <|
    joinTests (n:=60427) (x:=3) (e:=1) (m:=30213) (show Prime 2 from primes0.2.2.1) (by decide +kernel) <|
    joinTests (n:=60427) (x:=3) (e:=4) (m:=373) (show Prime 3 from primes1.2.2.2.2) (by decide +kernel) <|
    joinTests (n:=60427) (x:=3) (e:=1) (m:=1) (show Prime 373 from p373) (by decide +kernel) <|
    unitTests 60427 3
  exact ⟨p359,p3536450843,p2203,p373,p60427⟩

private theorem primes41 :
    Prime 60457 ∧ Prime 9068551 ∧ Prime 379 ∧ Prime 15012732261073 ∧ Prime 97 := by
  have p60457 : Prime 60457 :=
    lucas (x:=13) (by decide) (by decide +kernel) <|
    joinTests (n:=60457) (x:=13) (e:=3) (m:=7557) (show Prime 2 from primes0.2.2.1) (by decide +kernel) <|
    joinTests (n:=60457) (x:=13) (e:=1) (m:=2519) (show Prime 3 from primes1.2.2.2.2) (by decide +kernel) <|
    joinTests (n:=60457) (x:=13) (e:=1) (m:=229) (show Prime 11 from primes8.2.2.2.2) (by decide +kernel) <|
    joinTests (n:=60457) (x:=13) (e:=1) (m:=1) (show Prime 229 from primes31.2.1) (by decide +kernel) <|
    unitTests 60457 13
  have p9068551 : Prime 9068551 :=
    lucas (x:=6) (by decide) (by decide +kernel) <|
    joinTests (n:=9068551) (x:=6) (e:=1) (m:=4534275) (show Prime 2 from primes0.2.2.1) (by decide +kernel) <|
    joinTests (n:=9068551) (x:=6) (e:=1) (m:=1511425) (show Prime 3 from primes1.2.2.2.2) (by decide +kernel) <|
    joinTests (n:=9068551) (x:=6) (e:=2) (m:=60457) (show Prime 5 from primes0.1) (by decide +kernel) <|
    joinTests (n:=9068551) (x:=6) (e:=1) (m:=1) (show Prime 60457 from p60457) (by decide +kernel) <|
    unitTests 9068551 6
  have p379 : Prime 379 :=
    prime_sound (by decide +kernel)
  have p15012732261073 : Prime 15012732261073 :=
    lucas (x:=5) (by decide) (by decide +kernel) <|
    joinTests (n:=15012732261073) (x:=5) (e:=4) (m:=938295766317) (show Prime 2 from primes0.2.2.1) (by decide +kernel) <|
    joinTests (n:=15012732261073) (x:=5) (e:=1) (m:=312765255439) (show Prime 3 from primes1.2.2.2.2) (by decide +kernel) <|
    joinTests (n:=15012732261073) (x:=5) (e:=1) (m:=44680750777) (show Prime 7 from primes2.1) (by decide +kernel) <|
    joinTests (n:=15012732261073) (x:=5) (e:=1) (m:=3436980829) (show Prime 13 from primes8.2.1) (by decide +kernel) <|
    joinTests (n:=15012732261073) (x:=5) (e:=1) (m:=9068551) (show Prime 379 from p379) (by decide +kernel) <|
    joinTests (n:=15012732261073) (x:=5) (e:=1) (m:=1) (show Prime 9068551 from p9068551) (by decide +kernel) <|
    unitTests 15012732261073 5
  have p97 : Prime 97 :=
    prime_sound (by decide +kernel)
  exact ⟨p60457,p9068551,p379,p15012732261073,p97⟩

private theorem primes42 :
    Prime 397 ∧ Prime 382709 ∧ Prime 15791 ∧ Prime 94747 ∧ Prime 169046589102427 := by
  have p397 : Prime 397 :=
    prime_sound (by decide +kernel)
  have p382709 : Prime 382709 :=
    lucas (x:=2) (by decide) (by decide +kernel) <|
    joinTests (n:=382709) (x:=2) (e:=2) (m:=95677) (show Prime 2 from primes0.2.2.1) (by decide +kernel) <|
    joinTests (n:=382709) (x:=2) (e:=1) (m:=397) (show Prime 241 from primes28.2.2.2.1) (by decide +kernel) <|
    joinTests (n:=382709) (x:=2) (e:=1) (m:=1) (show Prime 397 from p397) (by decide +kernel) <|
    unitTests 382709 2
  have p15791 : Prime 15791 :=
    lucas (x:=29) (by decide) (by decide +kernel) <|
    joinTests (n:=15791) (x:=29) (e:=1) (m:=7895) (show Prime 2 from primes0.2.2.1) (by decide +kernel) <|
    joinTests (n:=15791) (x:=29) (e:=1) (m:=1579) (show Prime 5 from primes0.1) (by decide +kernel) <|
    joinTests (n:=15791) (x:=29) (e:=1) (m:=1) (show Prime 1579 from primes33.2.1) (by decide +kernel) <|
    unitTests 15791 29
  have p94747 : Prime 94747 :=
    lucas (x:=2) (by decide) (by decide +kernel) <|
    joinTests (n:=94747) (x:=2) (e:=1) (m:=47373) (show Prime 2 from primes0.2.2.1) (by decide +kernel) <|
    joinTests (n:=94747) (x:=2) (e:=1) (m:=15791) (show Prime 3 from primes1.2.2.2.2) (by decide +kernel) <|
    joinTests (n:=94747) (x:=2) (e:=1) (m:=1) (show Prime 15791 from p15791) (by decide +kernel) <|
    unitTests 94747 2
  have p169046589102427 : Prime 169046589102427 :=
    lucas (x:=5) (by decide) (by decide +kernel) <|
    joinTests (n:=169046589102427) (x:=5) (e:=1) (m:=84523294551213) (show Prime 2 from primes0.2.2.1) (by decide +kernel) <|
    joinTests (n:=169046589102427) (x:=5) (e:=2) (m:=9391477172357) (show Prime 3 from primes1.2.2.2.2) (by decide +kernel) <|
    joinTests (n:=169046589102427) (x:=5) (e:=1) (m:=1341639596051) (show Prime 7 from primes2.1) (by decide +kernel) <|
    joinTests (n:=169046589102427) (x:=5) (e:=1) (m:=36260529623) (show Prime 37 from primes7.2.1) (by decide +kernel) <|
    joinTests (n:=169046589102427) (x:=5) (e:=1) (m:=382709) (show Prime 94747 from p94747) (by decide +kernel) <|
    joinTests (n:=169046589102427) (x:=5) (e:=1) (m:=1) (show Prime 382709 from p382709) (by decide +kernel) <|
    unitTests 169046589102427 5
  exact ⟨p397,p382709,p15791,p94747,p169046589102427⟩

private theorem primes43 :
    Prime 239369970169036633 ∧ Prime 383 ∧ Prime 1351710731785981752792617 ∧ Prime 389 ∧ Prime 9337 := by
  have p239369970169036633 : Prime 239369970169036633 :=
    lucas (x:=7) (by decide) (by decide +kernel) <|
    joinTests (n:=239369970169036633) (x:=7) (e:=3) (m:=29921246271129579) (show Prime 2 from primes0.2.2.1) (by decide +kernel) <|
    joinTests (n:=239369970169036633) (x:=7) (e:=1) (m:=9973748757043193) (show Prime 3 from primes1.2.2.2.2) (by decide +kernel) <|
    joinTests (n:=239369970169036633) (x:=7) (e:=1) (m:=169046589102427) (show Prime 59 from primes17.2.2.2.2) (by decide +kernel) <|
    joinTests (n:=239369970169036633) (x:=7) (e:=1) (m:=1) (show Prime 169046589102427 from primes42.2.2.2.2) (by decide +kernel) <|
    unitTests 239369970169036633 7
  have p383 : Prime 383 :=
    prime_sound (by decide +kernel)
  have p1351710731785981752792617 : Prime 1351710731785981752792617 :=
    lucas (x:=3) (by decide) (by decide +kernel) <|
    joinTests (n:=1351710731785981752792617) (x:=3) (e:=3) (m:=168963841473247719099077) (show Prime 2 from primes0.2.2.1) (by decide +kernel) <|
    joinTests (n:=1351710731785981752792617) (x:=3) (e:=1) (m:=8892833761749879952583) (show Prime 19 from primes16.2.2.2.1) (by decide +kernel) <|
    joinTests (n:=1351710731785981752792617) (x:=3) (e:=1) (m:=91678698574741030439) (show Prime 97 from primes41.2.2.2.2) (by decide +kernel) <|
    joinTests (n:=1351710731785981752792617) (x:=3) (e:=1) (m:=239369970169036633) (show Prime 383 from p383) (by decide +kernel) <|
    joinTests (n:=1351710731785981752792617) (x:=3) (e:=1) (m:=1) (show Prime 239369970169036633 from p239369970169036633) (by decide +kernel) <|
    unitTests 1351710731785981752792617 3
  have p389 : Prime 389 :=
    prime_sound (by decide +kernel)
  have p9337 : Prime 9337 :=
    lucas (x:=5) (by decide) (by decide +kernel) <|
    joinTests (n:=9337) (x:=5) (e:=3) (m:=1167) (show Prime 2 from primes0.2.2.1) (by decide +kernel) <|
    joinTests (n:=9337) (x:=5) (e:=1) (m:=389) (show Prime 3 from primes1.2.2.2.2) (by decide +kernel) <|
    joinTests (n:=9337) (x:=5) (e:=1) (m:=1) (show Prime 389 from p389) (by decide +kernel) <|
    unitTests 9337 5
  exact ⟨p239369970169036633,p383,p1351710731785981752792617,p389,p9337⟩

private theorem primes44 :
    Prime 13499 ∧ Prime 401 ∧ Prime 20441 ∧ Prime 40883 ∧ Prime 18885983617 := by
  have p13499 : Prime 13499 :=
    lucas (x:=6) (by decide) (by decide +kernel) <|
    joinTests (n:=13499) (x:=6) (e:=1) (m:=6749) (show Prime 2 from primes0.2.2.1) (by decide +kernel) <|
    joinTests (n:=13499) (x:=6) (e:=1) (m:=397) (show Prime 17 from primes1.1) (by decide +kernel) <|
    joinTests (n:=13499) (x:=6) (e:=1) (m:=1) (show Prime 397 from primes42.1) (by decide +kernel) <|
    unitTests 13499 6
  have p401 : Prime 401 :=
    prime_sound (by decide +kernel)
  have p20441 : Prime 20441 :=
    lucas (x:=3) (by decide) (by decide +kernel) <|
    joinTests (n:=20441) (x:=3) (e:=3) (m:=2555) (show Prime 2 from primes0.2.2.1) (by decide +kernel) <|
    joinTests (n:=20441) (x:=3) (e:=1) (m:=511) (show Prime 5 from primes0.1) (by decide +kernel) <|
    joinTests (n:=20441) (x:=3) (e:=1) (m:=73) (show Prime 7 from primes2.1) (by decide +kernel) <|
    joinTests (n:=20441) (x:=3) (e:=1) (m:=1) (show Prime 73 from primes2.2.2.1) (by decide +kernel) <|
    unitTests 20441 3
  have p40883 : Prime 40883 :=
    lucas (x:=2) (by decide) (by decide +kernel) <|
    joinTests (n:=40883) (x:=2) (e:=1) (m:=20441) (show Prime 2 from primes0.2.2.1) (by decide +kernel) <|
    joinTests (n:=40883) (x:=2) (e:=1) (m:=1) (show Prime 20441 from p20441) (by decide +kernel) <|
    unitTests 40883 2
  have p18885983617 : Prime 18885983617 :=
    lucas (x:=15) (by decide) (by decide +kernel) <|
    joinTests (n:=18885983617) (x:=15) (e:=7) (m:=147546747) (show Prime 2 from primes0.2.2.1) (by decide +kernel) <|
    joinTests (n:=18885983617) (x:=15) (e:=2) (m:=16394083) (show Prime 3 from primes1.2.2.2.2) (by decide +kernel) <|
    joinTests (n:=18885983617) (x:=15) (e:=1) (m:=40883) (show Prime 401 from p401) (by decide +kernel) <|
    joinTests (n:=18885983617) (x:=15) (e:=1) (m:=1) (show Prime 40883 from p40883) (by decide +kernel) <|
    unitTests 18885983617 15
  exact ⟨p13499,p401,p20441,p40883,p18885983617⟩

private theorem primes45 :
    Prime 409 ∧ Prime 2422099 ∧ Prime 419 ∧ Prime 5867 ∧ Prime 421 := by
  have p409 : Prime 409 :=
    prime_sound (by decide +kernel)
  have p2422099 : Prime 2422099 :=
    lucas (x:=3) (by decide) (by decide +kernel) <|
    joinTests (n:=2422099) (x:=3) (e:=1) (m:=1211049) (show Prime 2 from primes0.2.2.1) (by decide +kernel) <|
    joinTests (n:=2422099) (x:=3) (e:=2) (m:=134561) (show Prime 3 from primes1.2.2.2.2) (by decide +kernel) <|
    joinTests (n:=2422099) (x:=3) (e:=1) (m:=19223) (show Prime 7 from primes2.1) (by decide +kernel) <|
    joinTests (n:=2422099) (x:=3) (e:=1) (m:=409) (show Prime 47 from primes11.1) (by decide +kernel) <|
    joinTests (n:=2422099) (x:=3) (e:=1) (m:=1) (show Prime 409 from p409) (by decide +kernel) <|
    unitTests 2422099 3
  have p419 : Prime 419 :=
    prime_sound (by decide +kernel)
  have p5867 : Prime 5867 :=
    lucas (x:=5) (by decide) (by decide +kernel) <|
    joinTests (n:=5867) (x:=5) (e:=1) (m:=2933) (show Prime 2 from primes0.2.2.1) (by decide +kernel) <|
    joinTests (n:=5867) (x:=5) (e:=1) (m:=419) (show Prime 7 from primes2.1) (by decide +kernel) <|
    joinTests (n:=5867) (x:=5) (e:=1) (m:=1) (show Prime 419 from p419) (by decide +kernel) <|
    unitTests 5867 5
  have p421 : Prime 421 :=
    prime_sound (by decide +kernel)
  exact ⟨p409,p2422099,p419,p5867,p421⟩

private theorem primes46 :
    Prime 4211 ∧ Prime 43963 ∧ Prime 433 ∧ Prime 2837017 ∧ Prime 439 := by
  have p4211 : Prime 4211 :=
    lucas (x:=6) (by decide) (by decide +kernel) <|
    joinTests (n:=4211) (x:=6) (e:=1) (m:=2105) (show Prime 2 from primes0.2.2.1) (by decide +kernel) <|
    joinTests (n:=4211) (x:=6) (e:=1) (m:=421) (show Prime 5 from primes0.1) (by decide +kernel) <|
    joinTests (n:=4211) (x:=6) (e:=1) (m:=1) (show Prime 421 from primes45.2.2.2.2) (by decide +kernel) <|
    unitTests 4211 6
  have p43963 : Prime 43963 :=
    lucas (x:=12) (by decide) (by decide +kernel) <|
    joinTests (n:=43963) (x:=12) (e:=1) (m:=21981) (show Prime 2 from primes0.2.2.1) (by decide +kernel) <|
    joinTests (n:=43963) (x:=12) (e:=1) (m:=7327) (show Prime 3 from primes1.2.2.2.2) (by decide +kernel) <|
    joinTests (n:=43963) (x:=12) (e:=1) (m:=431) (show Prime 17 from primes1.1) (by decide +kernel) <|
    joinTests (n:=43963) (x:=12) (e:=1) (m:=1) (show Prime 431 from primes38.2.2.2.1) (by decide +kernel) <|
    unitTests 43963 12
  have p433 : Prime 433 :=
    prime_sound (by decide +kernel)
  have p2837017 : Prime 2837017 :=
    lucas (x:=15) (by decide) (by decide +kernel) <|
    joinTests (n:=2837017) (x:=15) (e:=3) (m:=354627) (show Prime 2 from primes0.2.2.1) (by decide +kernel) <|
    joinTests (n:=2837017) (x:=15) (e:=2) (m:=39403) (show Prime 3 from primes1.2.2.2.2) (by decide +kernel) <|
    joinTests (n:=2837017) (x:=15) (e:=1) (m:=5629) (show Prime 7 from primes2.1) (by decide +kernel) <|
    joinTests (n:=2837017) (x:=15) (e:=1) (m:=433) (show Prime 13 from primes8.2.1) (by decide +kernel) <|
    joinTests (n:=2837017) (x:=15) (e:=1) (m:=1) (show Prime 433 from p433) (by decide +kernel) <|
    unitTests 2837017 15
  have p439 : Prime 439 :=
    prime_sound (by decide +kernel)
  exact ⟨p4211,p43963,p433,p2837017,p439⟩

private theorem primes47 :
    Prime 13171 ∧ Prime 2659 ∧ Prime 194867 ∧ Prime 457 ∧ Prime 1163 := by
  have p13171 : Prime 13171 :=
    lucas (x:=11) (by decide) (by decide +kernel) <|
    joinTests (n:=13171) (x:=11) (e:=1) (m:=6585) (show Prime 2 from primes0.2.2.1) (by decide +kernel) <|
    joinTests (n:=13171) (x:=11) (e:=1) (m:=2195) (show Prime 3 from primes1.2.2.2.2) (by decide +kernel) <|
    joinTests (n:=13171) (x:=11) (e:=1) (m:=439) (show Prime 5 from primes0.1) (by decide +kernel) <|
    joinTests (n:=13171) (x:=11) (e:=1) (m:=1) (show Prime 439 from primes46.2.2.2.2) (by decide +kernel) <|
    unitTests 13171 11
  have p2659 : Prime 2659 :=
    prime_sound (by decide +kernel)
  have p194867 : Prime 194867 :=
    lucas (x:=5) (by decide) (by decide +kernel) <|
    joinTests (n:=194867) (x:=5) (e:=1) (m:=97433) (show Prime 2 from primes0.2.2.1) (by decide +kernel) <|
    joinTests (n:=194867) (x:=5) (e:=1) (m:=13919) (show Prime 7 from primes2.1) (by decide +kernel) <|
    joinTests (n:=194867) (x:=5) (e:=1) (m:=449) (show Prime 31 from primes0.2.2.2.1) (by decide +kernel) <|
    joinTests (n:=194867) (x:=5) (e:=1) (m:=1) (show Prime 449 from primes4.2.2.1) (by decide +kernel) <|
    unitTests 194867 5
  have p457 : Prime 457 :=
    prime_sound (by decide +kernel)
  have p1163 : Prime 1163 :=
    prime_sound (by decide +kernel)
  exact ⟨p13171,p2659,p194867,p457,p1163⟩

private theorem primes48 :
    Prime 7951 ∧ Prime 95413 ∧ Prime 5992127227 ∧ Prime 65721651425737 ∧ Prime 99577 := by
  have p7951 : Prime 7951 :=
    lucas (x:=6) (by decide) (by decide +kernel) <|
    joinTests (n:=7951) (x:=6) (e:=1) (m:=3975) (show Prime 2 from primes0.2.2.1) (by decide +kernel) <|
    joinTests (n:=7951) (x:=6) (e:=1) (m:=1325) (show Prime 3 from primes1.2.2.2.2) (by decide +kernel) <|
    joinTests (n:=7951) (x:=6) (e:=2) (m:=53) (show Prime 5 from primes0.1) (by decide +kernel) <|
    joinTests (n:=7951) (x:=6) (e:=1) (m:=1) (show Prime 53 from primes7.2.2.2.1) (by decide +kernel) <|
    unitTests 7951 6
  have p95413 : Prime 95413 :=
    lucas (x:=2) (by decide) (by decide +kernel) <|
    joinTests (n:=95413) (x:=2) (e:=2) (m:=23853) (show Prime 2 from primes0.2.2.1) (by decide +kernel) <|
    joinTests (n:=95413) (x:=2) (e:=1) (m:=7951) (show Prime 3 from primes1.2.2.2.2) (by decide +kernel) <|
    joinTests (n:=95413) (x:=2) (e:=1) (m:=1) (show Prime 7951 from p7951) (by decide +kernel) <|
    unitTests 95413 2
  have p5992127227 : Prime 5992127227 :=
    lucas (x:=3) (by decide) (by decide +kernel) <|
    joinTests (n:=5992127227) (x:=3) (e:=1) (m:=2996063613) (show Prime 2 from primes0.2.2.1) (by decide +kernel) <|
    joinTests (n:=5992127227) (x:=3) (e:=3) (m:=110965319) (show Prime 3 from primes1.2.2.2.2) (by decide +kernel) <|
    joinTests (n:=5992127227) (x:=3) (e:=1) (m:=95413) (show Prime 1163 from primes47.2.2.2.2) (by decide +kernel) <|
    joinTests (n:=5992127227) (x:=3) (e:=1) (m:=1) (show Prime 95413 from p95413) (by decide +kernel) <|
    unitTests 5992127227 3
  have p65721651425737 : Prime 65721651425737 :=
    lucas (x:=10) (by decide) (by decide +kernel) <|
    joinTests (n:=65721651425737) (x:=10) (e:=3) (m:=8215206428217) (show Prime 2 from primes0.2.2.1) (by decide +kernel) <|
    joinTests (n:=65721651425737) (x:=10) (e:=1) (m:=2738402142739) (show Prime 3 from primes1.2.2.2.2) (by decide +kernel) <|
    joinTests (n:=65721651425737) (x:=10) (e:=1) (m:=5992127227) (show Prime 457 from primes47.2.2.2.1) (by decide +kernel) <|
    joinTests (n:=65721651425737) (x:=10) (e:=1) (m:=1) (show Prime 5992127227 from p5992127227) (by decide +kernel) <|
    unitTests 65721651425737 10
  have p99577 : Prime 99577 :=
    lucas (x:=5) (by decide) (by decide +kernel) <|
    joinTests (n:=99577) (x:=5) (e:=3) (m:=12447) (show Prime 2 from primes0.2.2.1) (by decide +kernel) <|
    joinTests (n:=99577) (x:=5) (e:=3) (m:=461) (show Prime 3 from primes1.2.2.2.2) (by decide +kernel) <|
    joinTests (n:=99577) (x:=5) (e:=1) (m:=1) (show Prime 461 from primes36.1) (by decide +kernel) <|
    unitTests 99577 5
  exact ⟨p7951,p95413,p5992127227,p65721651425737,p99577⟩

private theorem primes49 :
    Prime 463 ∧ Prime 487719571 ∧ Prime 2803 ∧ Prime 3833 ∧ Prime 487 := by
  have p463 : Prime 463 :=
    prime_sound (by decide +kernel)
  have p487719571 : Prime 487719571 :=
    lucas (x:=11) (by decide) (by decide +kernel) <|
    joinTests (n:=487719571) (x:=11) (e:=1) (m:=243859785) (show Prime 2 from primes0.2.2.1) (by decide +kernel) <|
    joinTests (n:=487719571) (x:=11) (e:=1) (m:=81286595) (show Prime 3 from primes1.2.2.2.2) (by decide +kernel) <|
    joinTests (n:=487719571) (x:=11) (e:=1) (m:=16257319) (show Prime 5 from primes0.1) (by decide +kernel) <|
    joinTests (n:=487719571) (x:=11) (e:=1) (m:=1250563) (show Prime 13 from primes8.2.1) (by decide +kernel) <|
    joinTests (n:=487719571) (x:=11) (e:=1) (m:=33799) (show Prime 37 from primes7.2.1) (by decide +kernel) <|
    joinTests (n:=487719571) (x:=11) (e:=1) (m:=463) (show Prime 73 from primes2.2.2.1) (by decide +kernel) <|
    joinTests (n:=487719571) (x:=11) (e:=1) (m:=1) (show Prime 463 from p463) (by decide +kernel) <|
    unitTests 487719571 11
  have p2803 : Prime 2803 :=
    prime_sound (by decide +kernel)
  have p3833 : Prime 3833 :=
    prime_sound (by decide +kernel)
  have p487 : Prime 487 :=
    prime_sound (by decide +kernel)
  exact ⟨p463,p487719571,p2803,p3833,p487⟩

private theorem primes50 :
    Prime 1054843 ∧ Prime 491 ∧ Prime 583676251 ∧ Prime 163673 := by
  have p1054843 : Prime 1054843 :=
    lucas (x:=3) (by decide) (by decide +kernel) <|
    joinTests (n:=1054843) (x:=3) (e:=1) (m:=527421) (show Prime 2 from primes0.2.2.1) (by decide +kernel) <|
    joinTests (n:=1054843) (x:=3) (e:=1) (m:=175807) (show Prime 3 from primes1.2.2.2.2) (by decide +kernel) <|
    joinTests (n:=1054843) (x:=3) (e:=2) (m:=487) (show Prime 19 from primes16.2.2.2.1) (by decide +kernel) <|
    joinTests (n:=1054843) (x:=3) (e:=1) (m:=1) (show Prime 487 from primes49.2.2.2.2) (by decide +kernel) <|
    unitTests 1054843 3
  have p491 : Prime 491 :=
    prime_sound (by decide +kernel)
  have p583676251 : Prime 583676251 :=
    lucas (x:=10) (by decide) (by decide +kernel) <|
    joinTests (n:=583676251) (x:=10) (e:=1) (m:=291838125) (show Prime 2 from primes0.2.2.1) (by decide +kernel) <|
    joinTests (n:=583676251) (x:=10) (e:=1) (m:=97279375) (show Prime 3 from primes1.2.2.2.2) (by decide +kernel) <|
    joinTests (n:=583676251) (x:=10) (e:=4) (m:=155647) (show Prime 5 from primes0.1) (by decide +kernel) <|
    joinTests (n:=583676251) (x:=10) (e:=1) (m:=491) (show Prime 317 from primes36.2.2.2.2) (by decide +kernel) <|
    joinTests (n:=583676251) (x:=10) (e:=1) (m:=1) (show Prime 491 from p491) (by decide +kernel) <|
    unitTests 583676251 10
  have p163673 : Prime 163673 :=
    lucas (x:=3) (by decide) (by decide +kernel) <|
    joinTests (n:=163673) (x:=3) (e:=3) (m:=20459) (show Prime 2 from primes0.2.2.1) (by decide +kernel) <|
    joinTests (n:=163673) (x:=3) (e:=1) (m:=499) (show Prime 41 from primes0.2.1) (by decide +kernel) <|
    joinTests (n:=163673) (x:=3) (e:=1) (m:=1) (show Prime 499 from primes21.2.2.2.2) (by decide +kernel) <|
    unitTests 163673 3
  exact ⟨p1054843,p491,p583676251,p163673⟩

private theorem witnesses0 :
    Simple 2 5 ∧ Simple 10 41 ∧ Simple 410 10169 ∧ Simple 4 17 ∧ Simple 68 354689 := by
  have w2 : Simple 2 5 :=
    simple_test primes0.1 (by decide +kernel)
  have w10 : Simple 10 41 :=
    simple_test primes0.2.1 (by decide +kernel)
  have w410 : Simple 410 10169 :=
    simple_test primes0.2.2.2.2 (by decide +kernel)
  have w4 : Simple 4 17 :=
    simple_test primes1.1 (by decide +kernel)
  have w68 : Simple 68 354689 :=
    simple_test primes1.2.2.1 (by decide +kernel)
  exact ⟨w2,w10,w410,w4,w68⟩

private theorem witnesses1 :
    Simple 8 257 ∧ Simple 2056 346637541139803649 ∧ Simple 16 65537 ∧ Simple 32 6700417 ∧ Simple 64 274177 := by
  have w8 : Simple 8 257 :=
    simple_test primes1.2.2.2.1 (by decide +kernel)
  have w2056 : Simple 2056 346637541139803649 :=
    simple_test primes3.2.1 (by decide +kernel)
  have w16 : Simple 16 65537 :=
    simple_test primes3.2.2.1 (by decide +kernel)
  have w32 : Simple 32 6700417 :=
    simple_test primes4.1 (by decide +kernel)
  have w64 : Simple 64 274177 :=
    simple_test primes4.2.1 (by decide +kernel)
  exact ⟨w8,w2056,w16,w32,w64⟩

private theorem witnesses2 :
    Simple 128 59649589127497217 ∧ Simple 256 1238926361552897 ∧ Simple 512 2424833 ∧ Simple 1024 45592577 ∧ Simple 2048 319489 := by
  have w128 : Simple 128 59649589127497217 :=
    simple_test primes5.2.2.2.2 (by decide +kernel)
  have w256 : Simple 256 1238926361552897 :=
    simple_test primes7.1 (by decide +kernel)
  have w512 : Simple 512 2424833 :=
    simple_test primes7.2.2.1 (by decide +kernel)
  have w1024 : Simple 1024 45592577 :=
    simple_test primes8.1 (by decide +kernel)
  have w2048 : Simple 2048 319489 :=
    simple_test primes8.2.2.1 (by decide +kernel)
  exact ⟨w128,w256,w512,w1024,w2048⟩

private theorem witnesses3 :
    Simple 4096 114689 ∧ Simple 8192 2710954639361 ∧ Simple 16384 116928085873074369829035993834596371340386703423373313 ∧ Simple 32768 1214251009 ∧ Simple 65536 825753601 := by
  have w4096 : Simple 4096 114689 :=
    simple_test primes8.2.2.2.1 (by decide +kernel)
  have w8192 : Simple 8192 2710954639361 :=
    simple_test primes9.2.2.2.1 (by decide +kernel)
  have w16384 : Simple 16384 116928085873074369829035993834596371340386703423373313 :=
    simple_test primes14.2.2.1 (by decide +kernel)
  have w32768 : Simple 32768 1214251009 :=
    simple_test primes14.2.2.2.2 (by decide +kernel)
  have w65536 : Simple 65536 825753601 :=
    simple_test primes15.1 (by decide +kernel)
  exact ⟨w4096,w8192,w16384,w32768,w65536⟩

private theorem witnesses4 :
    Simple 131072 31065037602817 ∧ Simple 262144 13631489 ∧ Simple 524288 70525124609 ∧ Simple 1 3 ∧ Simple 9 19 := by
  have w131072 : Simple 131072 31065037602817 :=
    simple_test primes15.2.2.2.1 (by decide +kernel)
  have w262144 : Simple 262144 13631489 :=
    simple_test primes15.2.2.2.2 (by decide +kernel)
  have w524288 : Simple 524288 70525124609 :=
    simple_test primes16.2.2.1 (by decide +kernel)
  have w1 : Simple 1 3 :=
    simple_test primes1.2.2.2.2 (by decide +kernel)
  have w9 : Simple 9 19 :=
    simple_test primes16.2.2.2.1 (by decide +kernel)
  exact ⟨w131072,w262144,w524288,w1,w9⟩

private theorem witnesses5 :
    Simple 15 11 ∧ Simple 21 43 ∧ Simple 33 67 ∧ Simple 39 2731 ∧ Simple 51 307 := by
  have w15 : Simple 15 11 :=
    simple_test primes8.2.2.2.2 (by decide +kernel)
  have w21 : Simple 21 43 :=
    simple_test primes16.2.2.2.2 (by decide +kernel)
  have w33 : Simple 33 67 :=
    simple_test primes12.1 (by decide +kernel)
  have w39 : Simple 39 2731 :=
    simple_test primes17.1 (by decide +kernel)
  have w51 : Simple 51 307 :=
    simple_test primes17.2.1 (by decide +kernel)
  exact ⟨w15,w21,w33,w39,w51⟩

private theorem witnesses6 :
    Simple 57 571 ∧ Simple 69 139 ∧ Simple 87 59 ∧ Simple 93 529510939 ∧ Simple 111 1777 := by
  have w57 : Simple 57 571 :=
    simple_test primes17.2.2.1 (by decide +kernel)
  have w69 : Simple 69 139 :=
    simple_test primes17.2.2.2.1 (by decide +kernel)
  have w87 : Simple 87 59 :=
    simple_test primes17.2.2.2.2 (by decide +kernel)
  have w93 : Simple 93 529510939 :=
    simple_test primes18.2.2.2.1 (by decide +kernel)
  have w111 : Simple 111 1777 :=
    simple_test primes18.2.2.2.2 (by decide +kernel)
  exact ⟨w57,w69,w87,w93,w111⟩

private theorem witnesses7 :
    Simple 123 83 ∧ Simple 129 1033 ∧ Simple 141 283 ∧ Simple 159 107 ∧ Simple 177 2833 := by
  have w123 : Simple 123 83 :=
    simple_test primes19.1 (by decide +kernel)
  have w129 : Simple 129 1033 :=
    simple_test primes19.2.1 (by decide +kernel)
  have w141 : Simple 141 283 :=
    simple_test primes19.2.2.1 (by decide +kernel)
  have w159 : Simple 159 107 :=
    simple_test primes2.2.1 (by decide +kernel)
  have w177 : Simple 177 2833 :=
    simple_test primes10.2.2.2.1 (by decide +kernel)
  exact ⟨w123,w129,w141,w159,w177⟩

private theorem witnesses8 :
    Simple 183 768614336404564651 ∧ Simple 201 2011 ∧ Simple 213 5113 ∧ Simple 219 1753 ∧ Simple 237 647011 := by
  have w183 : Simple 183 768614336404564651 :=
    simple_test primes20.2.2.1 (by decide +kernel)
  have w201 : Simple 201 2011 :=
    simple_test primes20.2.2.2.1 (by decide +kernel)
  have w213 : Simple 213 5113 :=
    simple_test primes21.1 (by decide +kernel)
  have w219 : Simple 219 1753 :=
    simple_test primes21.2.1 (by decide +kernel)
  have w237 : Simple 237 647011 :=
    simple_test primes21.2.2.2.1 (by decide +kernel)
  exact ⟨w183,w201,w213,w219,w237⟩

private theorem witnesses9 :
    Simple 249 499 ∧ Simple 267 179 ∧ Simple 291 971 ∧ Simple 303 112102729 ∧ Simple 309 619 := by
  have w249 : Simple 249 499 :=
    simple_test primes21.2.2.2.2 (by decide +kernel)
  have w267 : Simple 267 179 :=
    simple_test primes12.2.2.1 (by decide +kernel)
  have w291 : Simple 291 971 :=
    simple_test primes22.1 (by decide +kernel)
  have w303 : Simple 303 112102729 :=
    simple_test primes22.2.2.1 (by decide +kernel)
  have w309 : Simple 309 619 :=
    simple_test primes22.2.2.2.1 (by decide +kernel)
  exact ⟨w249,w267,w291,w303,w309⟩

private theorem witnesses10 :
    Simple 321 643 ∧ Simple 327 666427 ∧ Simple 339 227 ∧ Simple 381 3049 ∧ Simple 393 787 := by
  have w321 : Simple 321 643 :=
    simple_test primes22.2.2.2.2 (by decide +kernel)
  have w327 : Simple 327 666427 :=
    simple_test primes23.2.2.1 (by decide +kernel)
  have w339 : Simple 339 227 :=
    simple_test primes23.2.2.2.1 (by decide +kernel)
  have w381 : Simple 381 3049 :=
    simple_test primes23.2.2.2.2 (by decide +kernel)
  have w393 : Simple 393 787 :=
    simple_test primes24.1 (by decide +kernel)
  exact ⟨w321,w327,w339,w381,w393⟩

private theorem witnesses11 :
    Simple 411 1097 ∧ Simple 417 441187 ∧ Simple 447 1193 ∧ Simple 453 907 ∧ Simple 471 15073 := by
  have w411 : Simple 411 1097 :=
    simple_test primes24.2.1 (by decide +kernel)
  have w417 : Simple 417 441187 :=
    simple_test primes24.2.2.2.1 (by decide +kernel)
  have w447 : Simple 447 1193 :=
    simple_test primes24.2.2.2.2 (by decide +kernel)
  have w453 : Simple 453 907 :=
    simple_test primes25.1 (by decide +kernel)
  have w471 : Simple 471 15073 :=
    simple_test primes25.2.1 (by decide +kernel)
  exact ⟨w411,w417,w447,w453,w471⟩

private theorem witnesses12 :
    Simple 489 2840113 ∧ Simple 501 304609 ∧ Simple 519 347 ∧ Simple 537 13963 ∧ Simple 543 1811 := by
  have w489 : Simple 489 2840113 :=
    simple_test primes25.2.2.1 (by decide +kernel)
  have w501 : Simple 501 304609 :=
    simple_test primes25.2.2.2.2 (by decide +kernel)
  have w519 : Simple 519 347 :=
    simple_test primes26.1 (by decide +kernel)
  have w537 : Simple 537 13963 :=
    simple_test primes26.2.1 (by decide +kernel)
  have w543 : Simple 543 1811 :=
    simple_test primes26.2.2.1 (by decide +kernel)
  exact ⟨w489,w501,w519,w537,w543⟩

private theorem witnesses13 :
    Simple 573 8437952161 ∧ Simple 579 6563 ∧ Simple 591 197002597249 ∧ Simple 597 5153543358319177 ∧ Simple 633 4643 := by
  have w573 : Simple 573 8437952161 :=
    simple_test primes27.1 (by decide +kernel)
  have w579 : Simple 579 6563 :=
    simple_test primes27.2.1 (by decide +kernel)
  have w591 : Simple 591 197002597249 :=
    simple_test primes28.1 (by decide +kernel)
  have w597 : Simple 597 5153543358319177 :=
    simple_test primes29.2.1 (by decide +kernel)
  have w633 : Simple 633 4643 :=
    simple_test primes29.2.2.2.1 (by decide +kernel)
  exact ⟨w573,w579,w591,w597,w633⟩

private theorem witnesses14 :
    Simple 669 247531 ∧ Simple 681 297371 ∧ Simple 687 18754643 ∧ Simple 699 467 ∧ Simple 717 340337 := by
  have w669 : Simple 669 247531 :=
    simple_test primes30.1 (by decide +kernel)
  have w681 : Simple 681 297371 :=
    simple_test primes30.2.2.1 (by decide +kernel)
  have w687 : Simple 687 18754643 :=
    simple_test primes31.2.2.1 (by decide +kernel)
  have w699 : Simple 699 467 :=
    simple_test primes31.2.2.2.1 (by decide +kernel)
  have w717 : Simple 717 340337 :=
    simple_test primes32.2.1 (by decide +kernel)
  exact ⟨w669,w681,w687,w699,w717⟩

private theorem witnesses15 :
    Simple 723 2411 ∧ Simple 753 238451 ∧ Simple 771 831139 ∧ Simple 789 1579 ∧ Simple 807 11299 := by
  have w723 : Simple 723 2411 :=
    simple_test primes32.2.2.1 (by decide +kernel)
  have w753 : Simple 753 238451 :=
    simple_test primes32.2.2.2.2 (by decide +kernel)
  have w771 : Simple 771 831139 :=
    simple_test primes33.1 (by decide +kernel)
  have w789 : Simple 789 1579 :=
    simple_test primes33.2.1 (by decide +kernel)
  have w807 : Simple 807 11299 :=
    simple_test primes33.2.2.2.1 (by decide +kernel)
  exact ⟨w723,w753,w771,w789,w807⟩

private theorem witnesses16 :
    Simple 813 1627 ∧ Simple 831 25792643401363 ∧ Simple 843 563 ∧ Simple 849 1699 ∧ Simple 879 587 := by
  have w813 : Simple 813 1627 :=
    simple_test primes33.2.2.2.2 (by decide +kernel)
  have w831 : Simple 831 25792643401363 :=
    simple_test primes34.2.2.2.1 (by decide +kernel)
  have w843 : Simple 843 563 :=
    simple_test primes34.2.2.2.2 (by decide +kernel)
  have w849 : Simple 849 1699 :=
    simple_test primes35.1 (by decide +kernel)
  have w879 : Simple 879 587 :=
    simple_test primes35.2.1 (by decide +kernel)
  exact ⟨w813,w831,w843,w849,w879⟩

private theorem witnesses17 :
    Simple 921 24365977 ∧ Simple 933 1867 ∧ Simple 939 35534561977 ∧ Simple 951 326330579 ∧ Simple 993 1987 := by
  have w921 : Simple 921 24365977 :=
    simple_test primes35.2.2.2.1 (by decide +kernel)
  have w933 : Simple 933 1867 :=
    simple_test primes35.2.2.2.2 (by decide +kernel)
  have w939 : Simple 939 35534561977 :=
    simple_test primes36.2.2.2.1 (by decide +kernel)
  have w951 : Simple 951 326330579 :=
    simple_test primes37.1 (by decide +kernel)
  have w993 : Simple 993 1987 :=
    simple_test primes37.2.1 (by decide +kernel)
  exact ⟨w921,w933,w939,w951,w993⟩

private theorem witnesses18 :
    Simple 1011 21569 ∧ Simple 1041 2083 ∧ Simple 1047 131282633 ∧ Simple 1059 3286329043 ∧ Simple 1077 3536450843 := by
  have w1011 : Simple 1011 21569 :=
    simple_test primes37.2.2.2.1 (by decide +kernel)
  have w1041 : Simple 1041 2083 :=
    simple_test primes37.2.2.2.2 (by decide +kernel)
  have w1047 : Simple 1047 131282633 :=
    simple_test primes38.2.2.1 (by decide +kernel)
  have w1059 : Simple 1059 3286329043 :=
    simple_test primes39.2.1 (by decide +kernel)
  have w1077 : Simple 1077 3536450843 :=
    simple_test primes40.2.1 (by decide +kernel)
  exact ⟨w1011,w1041,w1047,w1059,w1077⟩

private theorem witnesses19 :
    Simple 1101 2203 ∧ Simple 1119 60427 ∧ Simple 1137 15012732261073 ∧ Simple 1149 1351710731785981752792617 ∧ Simple 1167 9337 := by
  have w1101 : Simple 1101 2203 :=
    simple_test primes40.2.2.1 (by decide +kernel)
  have w1119 : Simple 1119 60427 :=
    simple_test primes40.2.2.2.2 (by decide +kernel)
  have w1137 : Simple 1137 15012732261073 :=
    simple_test primes41.2.2.2.1 (by decide +kernel)
  have w1149 : Simple 1149 1351710731785981752792617 :=
    simple_test primes43.2.2.1 (by decide +kernel)
  have w1167 : Simple 1167 9337 :=
    simple_test primes43.2.2.2.2 (by decide +kernel)
  exact ⟨w1101,w1119,w1137,w1149,w1167⟩

private theorem witnesses20 :
    Simple 1191 13499 ∧ Simple 1203 18885983617 ∧ Simple 1227 2422099 ∧ Simple 1257 5867 ∧ Simple 1263 4211 := by
  have w1191 : Simple 1191 13499 :=
    simple_test primes44.1 (by decide +kernel)
  have w1203 : Simple 1203 18885983617 :=
    simple_test primes44.2.2.2.2 (by decide +kernel)
  have w1227 : Simple 1227 2422099 :=
    simple_test primes45.2.1 (by decide +kernel)
  have w1257 : Simple 1257 5867 :=
    simple_test primes45.2.2.2.1 (by decide +kernel)
  have w1263 : Simple 1263 4211 :=
    simple_test primes46.1 (by decide +kernel)
  exact ⟨w1191,w1203,w1227,w1257,w1263⟩

private theorem witnesses21 :
    Simple 1293 43963 ∧ Simple 1299 2837017 ∧ Simple 1317 13171 ∧ Simple 1329 2659 ∧ Simple 1347 194867 := by
  have w1293 : Simple 1293 43963 :=
    simple_test primes46.2.1 (by decide +kernel)
  have w1299 : Simple 1299 2837017 :=
    simple_test primes46.2.2.2.1 (by decide +kernel)
  have w1317 : Simple 1317 13171 :=
    simple_test primes47.1 (by decide +kernel)
  have w1329 : Simple 1329 2659 :=
    simple_test primes47.2.1 (by decide +kernel)
  have w1347 : Simple 1347 194867 :=
    simple_test primes47.2.2.1 (by decide +kernel)
  exact ⟨w1293,w1299,w1317,w1329,w1347⟩

private theorem witnesses22 :
    Simple 1371 65721651425737 ∧ Simple 1383 99577 ∧ Simple 1389 487719571 ∧ Simple 1401 2803 ∧ Simple 1437 3833 := by
  have w1371 : Simple 1371 65721651425737 :=
    simple_test primes48.2.2.2.1 (by decide +kernel)
  have w1383 : Simple 1383 99577 :=
    simple_test primes48.2.2.2.2 (by decide +kernel)
  have w1389 : Simple 1389 487719571 :=
    simple_test primes49.2.1 (by decide +kernel)
  have w1401 : Simple 1401 2803 :=
    simple_test primes49.2.2.1 (by decide +kernel)
  have w1437 : Simple 1437 3833 :=
    simple_test primes49.2.2.2.1 (by decide +kernel)
  exact ⟨w1371,w1383,w1389,w1401,w1437⟩

private theorem witnesses23 :
    Simple 1461 1054843 ∧ Simple 1473 583676251 ∧ Simple 1497 163673 := by
  have w1461 : Simple 1461 1054843 :=
    simple_test primes50.1 (by decide +kernel)
  have w1473 : Simple 1473 583676251 :=
    simple_test primes50.2.2.1 (by decide +kernel)
  have w1497 : Simple 1497 163673 :=
    simple_test primes50.2.2.2 (by decide +kernel)
  exact ⟨w1461,w1473,w1497⟩

/-- First-order expansion at -1 for odd exponents, with a natural remainder. -/
private theorem odd_expansion (x : Nat) (hx : 2≤x) (k : Nat) :
    ∃ t, x^(2*k+1)+1=(x+1)*(2*k+1)+(x+1)^2*t := by
  induction k with
  | zero => exact ⟨0,by simp⟩
  | succ k ih =>
    obtain ⟨t,ht⟩ := ih
    let u := (x-1)*(2*k+1)-1
    have hu : u+1=(x-1)*(2*k+1) := Nat.sub_add_cancel (Nat.mul_pos (by omega) (by omega))
    have hu' : u+1+(2*k+1)=x*(2*k+1) := by
      rw [hu,Nat.sub_mul,Nat.one_mul,Nat.sub_add_cancel (Nat.le_mul_of_pos_left _ (by omega))]
    refine ⟨x^2*t+u,?_⟩
    rw [show 2*(k+1)+1=2*k+1+2 by omega,Nat.pow_add]
    have he : (x+1)^2 * (u+1+(2*k+1)) = (x+1)^2 * (x*(2*k+1)) := by rw [hu']
    have hh := congrArg (fun z => z*x^2) ht
    grind

/-- A simple divisor p of the base term recurs in every odd extension,
and becomes repeated exactly at the multipliers divisible by p. -/
theorem lifting {d p k : Nat} (hd : 0<d) (hs : Simple d p) (hk : k%2=1) :
    p ∣ A (d*k) ∧ (p^2 ∣ A (d*k) ↔ p ∣ k) := by
  have hx : 2≤2^d := Nat.pow_le_pow_right (by decide : 0<2) (show 1≤d by omega)
  obtain ⟨t,ht⟩ := odd_expansion (2^d) hx (k/2)
  rw [show 2*(k/2)+1=k by omega,←Nat.pow_mul] at ht
  change A (d*k) = A d*k + A d^2*t at ht
  have hs2 : p^2 ∣ A d^2*t := Nat.dvd_trans
    ((Nat.pow_dvd_pow_iff (by decide : 2≠0)).mpr hs.2.1) (Nat.dvd_mul_right _ _)
  rw [ht, Nat.dvd_add_left hs2]
  constructor
  · exact Nat.dvd_add (Nat.dvd_trans hs.2.1 (Nat.dvd_mul_right _ _))
      (Nat.dvd_trans (by rw [Nat.pow_two]; exact Nat.dvd_mul_right _ _) hs2)
  · obtain ⟨r,hr⟩ := hs.2.1
    have hn : ¬p∣r := by
      intro h
      apply hs.2.2
      rw [hr,Nat.pow_two]
      exact Nat.mul_dvd_mul (Nat.dvd_refl _) h
    rw [hr,Nat.pow_two,Nat.mul_assoc]
    have := hs.1.1
    exact ⟨fun h => (cop hs.1 hn).dvd_of_dvd_mul_left
      (Nat.dvd_of_mul_dvd_mul_left (by omega) h),
      fun h => Nat.mul_dvd_mul (Nat.dvd_refl _) (Nat.dvd_trans h (Nat.dvd_mul_left _ _))⟩

def Extends (d n : Nat) := ∃ k, k%2=1 ∧ n=d*k

theorem force {d p n : Nat} (hd : 0<d) (hs : Simple d p) (he : Extends d n)
    (hf : Full (A n)) : Extends (d*p) n := by
  obtain ⟨k,hk,rfl⟩ := he
  obtain ⟨h1,h2⟩ := lifting hd hs hk
  obtain ⟨t,ht⟩ := h2.mp (hf p hs.1 h1)
  have ho : t%2=1 := by
    by_cases he : 2∣t
    · have h : 2∣k := ht.symm ▸ Nat.dvd_trans he (Nat.dvd_mul_left _ _)
      omega
    · omega
  exact ⟨t,ho,by rw [ht,Nat.mul_assoc]⟩

private theorem odd_mult {i j : Nat} (hi : i%2=1) (hj : j%2=1) : (i*j)%2=1 := by
  rw [Nat.mul_mod,hi,hj]

private theorem odd_factor {i j : Nat} (hi : i%2=1) (hj : j∣i) : j%2=1 := by
  by_cases h : 2∣j
  · have := Nat.dvd_trans h hj
    omega
  · omega

private theorem term_odd {d : Nat} (hd : 0<d) : A d%2=1 := by
  have h : 2∣2^d := by
    simpa using Nat.pow_dvd_pow 2 (show 1≤d by omega)
  unfold A
  omega

theorem Extends.refl (d : Nat) : Extends d d := ⟨1,rfl,by simp⟩

theorem Extends.trans {d x n : Nat} (hx : Extends d x) (hn : Extends x n) :
    Extends d n := by
  obtain ⟨j,hj,rfl⟩ := hx
  obtain ⟨k,hk,rfl⟩ := hn
  exact ⟨j*k,odd_mult hj hk, Nat.mul_assoc _ _ _⟩

theorem Extends.le {d n : Nat} (h : Extends d n) : d≤n := by
  obtain ⟨j,hj,rfl⟩ := h
  exact Nat.le_mul_of_pos_right _ (by omega)

inductive Reach (d : Nat) : Nat → Prop where
  | start : Reach d d
  | step {m p : Nat} : Reach d m → Simple m p → Reach d (m*p)

theorem path_extends {d m : Nat} (hd : 0<d) (h : Reach d m) : Extends d m := by
  induction h with
  | start => exact Extends.refl _
  | @step y p _ hs ih =>
    exact ih.trans ⟨p,odd_factor (term_odd (Nat.lt_of_lt_of_le hd ih.le)) hs.2.1,rfl⟩

/-- Every intermediate exponent divides every powerful odd extension. -/
theorem path_forces {d m n : Nat} (hd : 0<d) (h : Reach d m)
    (he : Extends d n) (hf : Full (A n)) : Extends m n := by
  induction h with
  | start => exact he
  | step h hs ih =>
    exact force (Nat.lt_of_lt_of_le hd (path_extends hd h).le) hs ih hf

private theorem next_or_stop {m : Nat} (hm : 0<m) (hf : ¬Full (A m)) :
    ∃ p, Simple m p ∧ m<m*p := by
  apply Classical.byContradiction
  intro h
  apply hf
  intro p hp hd
  apply Classical.byContradiction
  intro hn
  exact h ⟨p,⟨hp,hd,hn⟩,by simpa using Nat.mul_lt_mul_of_pos_left hp.1 hm⟩

/-- Starting from any path, any powerful extension bounds all further steps.
Thus the path can always be completed, and the endpoint is independent of choices. -/
theorem completion {d n : Nat} (hd : 0<d) (he : Extends d n) (hf : Full (A n))
    {m : Nat} (hm : Reach d m) :
    ∃ t, Reach m t ∧ Full (A t) ∧ ∀ v, Extends d v → Full (A v) → Extends t v := by
  have aux : ∀ b y, Reach d y → n-y≤b →
      ∃ t, Reach y t ∧ Full (A t) ∧ ∀ v, Extends d v → Full (A v) → Extends t v := by
    intro b
    induction b using Nat.strongRecOn with
    | ind b ih =>
      intro y hy hb
      by_cases h : Full (A y)
      · exact ⟨y,.start,h,fun _ => path_forces hd hy⟩
      obtain ⟨p,hp,hl⟩ := next_or_stop (Nat.lt_of_lt_of_le hd (path_extends hd hy).le) h
      have hz := hy.step hp
      have hu := (path_forces hd hz he hf).le
      obtain ⟨t,ht,htf,htv⟩ := ih (n-y*p) (by omega) (y*p) hz (by omega)
      have hpath : ∀ v, Reach (y*p) v → Reach y v := by
        intro v hv
        induction hv with
        | start => exact Reach.step Reach.start hp
        | step _ ha ih' => exact ih'.step ha
      exact ⟨t,hpath _ ht,htf,htv⟩
  exact aux _ m hm (Nat.le_refl _)

theorem unique_stop {d x y : Nat} (hd : 0<d) (hx : Reach d x) (hy : Reach d y)
    (hfx : Full (A x)) (hfy : Full (A y)) : x=y :=
  Nat.le_antisymm (path_forces hd hx (path_extends hd hy) hfy).le
    (path_forces hd hy (path_extends hd hx) hfx).le

def Escapes (d : Nat) := ∀ B, ∃ y, Reach d y ∧ B<y

theorem escapes_iff {d : Nat} (hd : 0<d) :
    Escapes d ↔ ∀ n, Extends d n → ¬Full (A n) := by
  constructor
  · intro he n hn hf
    obtain ⟨y,hy,hgt⟩ := he n
    exact Nat.not_lt_of_ge (path_forces hd hy hn hf).le hgt
  · intro hn B
    induction B with
    | zero => exact ⟨d,.start,hd⟩
    | succ B ih =>
      obtain ⟨y,hy,hgt⟩ := ih
      have he := path_extends hd hy
      obtain ⟨p,hp,hlt⟩ := next_or_stop (Nat.lt_of_lt_of_le hd he.le) (hn y he)
      exact ⟨y*p,hy.step hp,by omega⟩

private theorem split_two (k : Nat) (hk : 0<k) :
    ∃ a, Extends (2^a) k := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    by_cases h : k%2=1
    · exact ⟨0,k,h,by simp⟩
    obtain ⟨a,t,ht,he⟩ := ih (k/2) (by omega) (by omega)
    exact ⟨a+1,t,ht,by rw [Nat.pow_succ,Nat.mul_comm (2^a),Nat.mul_assoc,←he]; omega⟩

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

private def upper : Nat → Nat
  | 0 => 1
  | b+1 => upper b * (b+1)

private theorem upper_pos (b : Nat) : 0<upper b := by
  induction b with
  | zero => decide
  | succ b ih => exact Nat.mul_pos ih (Nat.succ_pos _)

private theorem divides_upper {m b : Nat} (hm : 0<m) (hb : m≤b) : m ∣ upper b := by
  induction b with
  | zero => omega
  | succ b ih =>
    rw [upper]
    by_cases h : m=b+1
    · rw [h]; exact Nat.dvd_mul_left _ _
    · exact Nat.dvd_trans (ih (by omega)) (Nat.dvd_mul_right _ _)

def Seed (d : Nat) := ∃ p j a : Nat, Prime p ∧ d=p^(j+1)*2^a
def EventuallyFails := ∃ N, ∀ n, N<n → ¬Full (A n)

/-- It suffices to force unbounded growth starting at numbers supported
on two and at most one odd prime. Each step uses any simple prime. -/
theorem seed_criterion :
    EventuallyFails ↔ ∃ B, ∀ d, Seed d → B<d → Escapes d := by
  constructor
  · rintro ⟨N,h⟩
    refine ⟨N,?_⟩
    intro d _ hd
    apply (escapes_iff (by omega : 0<d)).mpr
    intro n he
    exact h n (Nat.lt_of_lt_of_le hd he.le)
  · rintro ⟨B,h⟩
    refine ⟨upper B,?_⟩
    intro n hn hf
    have hpos := Nat.lt_trans (upper_pos B) hn
    apply Nat.not_le_of_gt hn
    apply Nat.le_of_dvd (upper_pos _)
    apply assemble hpos
    intro p j hp hd
    have hp' := hp.1
    have hpow := Nat.pow_pos (by omega : 0<p) (n:=j+1)
    apply divides_upper hpow
    apply Nat.le_of_not_lt
    intro hgt
    obtain ⟨k,hk⟩ := hd
    have hk' : 0<k := by
      by_cases h0 : k=0
      · simp [h0] at hk; omega
      · omega
    obtain ⟨a,t,ht,he⟩ := split_two k hk'
    have hl := Nat.le_mul_of_pos_right (p^(j+1)) (Nat.pow_pos (n:=a) (by decide : 0<2))
    have hei : Extends (p^(j+1)*2^a) n := ⟨t,ht,by rw [hk,he,Nat.mul_assoc]⟩
    exact (escapes_iff (Nat.lt_of_lt_of_le hpow hl)).mp
      (h _ ⟨p,j,a,hp,rfl⟩ (Nat.lt_of_lt_of_le hgt hl)) n hei hf

/-- Two powerful extensions in one layer have a powerful gcd. -/
theorem gcd_closed {d u v : Nat} (hd : 0<d) (hu : Extends d u) (hv : Extends d v)
    (hfu : Full (A u)) (hfv : Full (A v)) : Full (A (Nat.gcd u v)) := by
  let g := Nat.gcd u v
  have hpos : 0<g := Nat.gcd_pos_of_pos_left _ (Nat.lt_of_lt_of_le hd hu.le)
  have de : d∣g := by
    obtain ⟨i,_,hi⟩ := hu
    obtain ⟨j,_,hj⟩ := hv
    exact Nat.dvd_gcd ⟨i,hi⟩ ⟨j,hj⟩
  have aux : ∀ x, Extends d x → g∣x → Extends g x := by
    rintro x ⟨i,hi,he⟩ ⟨k,hk⟩
    obtain ⟨a,ha⟩ := de
    have hx : d*i=d*(a*k) := by rw [←he,hk,ha,Nat.mul_assoc]
    exact ⟨k,odd_factor hi ⟨a,(Nat.eq_of_mul_eq_mul_left hd hx).trans (Nat.mul_comm a k)⟩,hk⟩
  intro p hp hpd
  apply Classical.byContradiction
  intro hh
  have hs : Simple g p := ⟨hp,hpd,hh⟩
  obtain ⟨i,_,hi⟩ := force hpos hs (aux u hu (Nat.gcd_dvd_left _ _)) hfu
  obtain ⟨j,_,hj⟩ := force hpos hs (aux v hv (Nat.gcd_dvd_right _ _)) hfv
  have hl := Nat.le_of_dvd hpos (show g*p∣g from Nat.dvd_gcd ⟨i,hi⟩ ⟨j,hj⟩)
  have hx := Nat.mul_lt_mul_of_pos_left hp.1 hpos
  rw [Nat.mul_one] at hx
  omega

private theorem advance {d n : Nat} (hd : d ∣ n) (h : Extends d n → False) :
    d*2 ∣ n := by
  obtain ⟨k,rfl⟩ := hd
  have he : k%2≠1 := fun h1 => h ⟨k,h1,rfl⟩
  exact Nat.mul_dvd_mul (Nat.dvd_refl _) (by omega)

private theorem exclude {d q n : Nat} (hd : 0<d) (hs : Simple d q) (hu : n<d*q)
    (hf : Full (A n)) (he : Extends d n) : False :=
  Nat.not_le_of_gt hu (force hd hs he hf).le

/-- Every even powerful index has at least twenty factors of two or is
at least 16 * 65537. No upper bound on the input n is required. -/
theorem even_layers {n : Nat} (heven : 2∣n) (hf : Full (A n)) :
    2^20 ∣ n ∨ 1048592≤n := by
  by_cases hl : 1048592≤n
  · exact Or.inr hl
  left
  have hu : n<1048592 := Nat.lt_of_not_ge hl
  have bySize {d q : Nat} (hs : Simple d q) (hd : 0<d) (hsz : 1048592≤d*q) :
      Extends d n → False := exclude hd hs (Nat.lt_of_lt_of_le hu hsz) hf
  have h4 : 4∣n := advance heven (by
    intro h
    have h10 := force (by decide) witnesses0.1 h hf
    have h410 := force (by decide) witnesses0.2.1 h10 hf
    exact bySize witnesses0.2.2.1 (by decide) (by decide) h410)
  have h8 : 8∣n := advance h4 (by
    intro h
    exact bySize witnesses0.2.2.2.2 (by decide) (by decide) (force (by decide) witnesses0.2.2.2.1 h hf))
  have h16 : 16∣n := advance h8 (by
    intro h
    exact bySize witnesses1.2.1 (by decide) (by decide) (force (by decide) witnesses1.1 h hf))
  have h32 : 32∣n := advance h16 (bySize witnesses1.2.2.1 (by decide) (by decide))
  have h64 : 64∣n := advance h32 (bySize witnesses1.2.2.2.1 (by decide) (by decide))
  have h128 : 128∣n := advance h64 (bySize witnesses1.2.2.2.2 (by decide) (by decide))
  have h256 : 256∣n := advance h128 (bySize witnesses2.1 (by decide) (by decide))
  have h512 : 512∣n := advance h256 (bySize witnesses2.2.1 (by decide) (by decide))
  have h1024 : 1024∣n := advance h512 (bySize witnesses2.2.2.1 (by decide) (by decide))
  have h2048 : 2048∣n := advance h1024 (bySize witnesses2.2.2.2.1 (by decide) (by decide))
  have h4096 : 4096∣n := advance h2048 (bySize witnesses2.2.2.2.2 (by decide) (by decide))
  have h8192 : 8192∣n := advance h4096 (bySize witnesses3.1 (by decide) (by decide))
  have h16384 : 16384∣n := advance h8192 (bySize witnesses3.2.1 (by decide) (by decide))
  have h32768 : 32768∣n := advance h16384 (bySize witnesses3.2.2.1 (by decide) (by decide))
  have h65536 : 65536∣n := advance h32768 (bySize witnesses3.2.2.2.1 (by decide) (by decide))
  have h131072 : 131072∣n := advance h65536 (bySize witnesses3.2.2.2.2 (by decide) (by decide))
  have h262144 : 262144∣n := advance h131072 (bySize witnesses4.1 (by decide) (by decide))
  have h524288 : 524288∣n := advance h262144 (bySize witnesses4.2.1 (by decide) (by decide))
  have h1048576 : 1048576∣n := advance h524288 (bySize witnesses4.2.2.1 (by decide) (by decide))
  exact h1048576

theorem even_exclusion {n : Nat} (hn : 0<n) (heven : 2∣n) (hf : Full (A n)) :
    1048576≤n := by
  rcases even_layers heven hf with h|h
  · exact Nat.le_of_dvd hn h
  · omega

private def Tested (r : Nat) := Prime r → ∃ q, r<q ∧ 3<q ∧ Simple (3*r) q

private theorem dividesTest {r q : Nat} (hs : Simple (3*r) q) (ha : r<q) (hb : 3<q) :
    Tested r := fun _ => ⟨q,ha,hb,hs⟩

private theorem compTest {r x : Nat} (h : 1<x ∧ x<r ∧ x∣r) : Tested r := by
  intro hp
  rcases hp.2 x h.2.2 with h|h <;> omega

private theorem combine {a b c : Nat}
    (h : ∀ r, a≤r → r<b → Tested r) (k : ∀ r, b≤r → r<c → Tested r) :
    ∀ r, a≤r → r<c → Tested r := by
  intro r hl hu
  by_cases he : r<b
  · exact h r hl he
  · exact k r (by omega) hu

private theorem single {a : Nat} (h : Tested a) :
    ∀ r, a≤r → r<a+1 → Tested r := by
  intro r hl hu
  exact (show a=r by omega) ▸ h

private theorem block3 : ∀ r, 3≤r → r<53 → Tested r :=
  (combine (a:=3) (b:=28) (c:=53)
  (combine (a:=3) (b:=15) (c:=28)
  (combine (a:=3) (b:=9) (c:=15)
  (combine (a:=3) (b:=6) (c:=9)
  (combine (a:=3) (b:=4) (c:=6)
  (single (a:=3) (dividesTest (r:=3) witnesses4.2.2.2.2 (by decide) (by decide)))
  (combine (a:=4) (b:=5) (c:=6)
  (single (a:=4) (compTest (x:=2) (by decide)))
  (single (a:=5) (dividesTest (r:=5) witnesses5.1 (by decide) (by decide)))))
  (combine (a:=6) (b:=7) (c:=9)
  (single (a:=6) (compTest (x:=2) (by decide)))
  (combine (a:=7) (b:=8) (c:=9)
  (single (a:=7) (dividesTest (r:=7) witnesses5.2.1 (by decide) (by decide)))
  (single (a:=8) (compTest (x:=2) (by decide))))))
  (combine (a:=9) (b:=12) (c:=15)
  (combine (a:=9) (b:=10) (c:=12)
  (single (a:=9) (compTest (x:=3) (by decide)))
  (combine (a:=10) (b:=11) (c:=12)
  (single (a:=10) (compTest (x:=2) (by decide)))
  (single (a:=11) (dividesTest (r:=11) witnesses5.2.2.1 (by decide) (by decide)))))
  (combine (a:=12) (b:=13) (c:=15)
  (single (a:=12) (compTest (x:=2) (by decide)))
  (combine (a:=13) (b:=14) (c:=15)
  (single (a:=13) (dividesTest (r:=13) witnesses5.2.2.2.1 (by decide) (by decide)))
  (single (a:=14) (compTest (x:=2) (by decide)))))))
  (combine (a:=15) (b:=21) (c:=28)
  (combine (a:=15) (b:=18) (c:=21)
  (combine (a:=15) (b:=16) (c:=18)
  (single (a:=15) (compTest (x:=3) (by decide)))
  (combine (a:=16) (b:=17) (c:=18)
  (single (a:=16) (compTest (x:=2) (by decide)))
  (single (a:=17) (dividesTest (r:=17) witnesses5.2.2.2.2 (by decide) (by decide)))))
  (combine (a:=18) (b:=19) (c:=21)
  (single (a:=18) (compTest (x:=2) (by decide)))
  (combine (a:=19) (b:=20) (c:=21)
  (single (a:=19) (dividesTest (r:=19) witnesses6.1 (by decide) (by decide)))
  (single (a:=20) (compTest (x:=2) (by decide))))))
  (combine (a:=21) (b:=24) (c:=28)
  (combine (a:=21) (b:=22) (c:=24)
  (single (a:=21) (compTest (x:=3) (by decide)))
  (combine (a:=22) (b:=23) (c:=24)
  (single (a:=22) (compTest (x:=2) (by decide)))
  (single (a:=23) (dividesTest (r:=23) witnesses6.2.1 (by decide) (by decide)))))
  (combine (a:=24) (b:=26) (c:=28)
  (combine (a:=24) (b:=25) (c:=26)
  (single (a:=24) (compTest (x:=2) (by decide)))
  (single (a:=25) (compTest (x:=5) (by decide))))
  (combine (a:=26) (b:=27) (c:=28)
  (single (a:=26) (compTest (x:=2) (by decide)))
  (single (a:=27) (compTest (x:=3) (by decide))))))))
  (combine (a:=28) (b:=40) (c:=53)
  (combine (a:=28) (b:=34) (c:=40)
  (combine (a:=28) (b:=31) (c:=34)
  (combine (a:=28) (b:=29) (c:=31)
  (single (a:=28) (compTest (x:=2) (by decide)))
  (combine (a:=29) (b:=30) (c:=31)
  (single (a:=29) (dividesTest (r:=29) witnesses6.2.2.1 (by decide) (by decide)))
  (single (a:=30) (compTest (x:=2) (by decide)))))
  (combine (a:=31) (b:=32) (c:=34)
  (single (a:=31) (dividesTest (r:=31) witnesses6.2.2.2.1 (by decide) (by decide)))
  (combine (a:=32) (b:=33) (c:=34)
  (single (a:=32) (compTest (x:=2) (by decide)))
  (single (a:=33) (compTest (x:=3) (by decide))))))
  (combine (a:=34) (b:=37) (c:=40)
  (combine (a:=34) (b:=35) (c:=37)
  (single (a:=34) (compTest (x:=2) (by decide)))
  (combine (a:=35) (b:=36) (c:=37)
  (single (a:=35) (compTest (x:=5) (by decide)))
  (single (a:=36) (compTest (x:=2) (by decide)))))
  (combine (a:=37) (b:=38) (c:=40)
  (single (a:=37) (dividesTest (r:=37) witnesses6.2.2.2.2 (by decide) (by decide)))
  (combine (a:=38) (b:=39) (c:=40)
  (single (a:=38) (compTest (x:=2) (by decide)))
  (single (a:=39) (compTest (x:=3) (by decide)))))))
  (combine (a:=40) (b:=46) (c:=53)
  (combine (a:=40) (b:=43) (c:=46)
  (combine (a:=40) (b:=41) (c:=43)
  (single (a:=40) (compTest (x:=2) (by decide)))
  (combine (a:=41) (b:=42) (c:=43)
  (single (a:=41) (dividesTest (r:=41) witnesses7.1 (by decide) (by decide)))
  (single (a:=42) (compTest (x:=2) (by decide)))))
  (combine (a:=43) (b:=44) (c:=46)
  (single (a:=43) (dividesTest (r:=43) witnesses7.2.1 (by decide) (by decide)))
  (combine (a:=44) (b:=45) (c:=46)
  (single (a:=44) (compTest (x:=2) (by decide)))
  (single (a:=45) (compTest (x:=3) (by decide))))))
  (combine (a:=46) (b:=49) (c:=53)
  (combine (a:=46) (b:=47) (c:=49)
  (single (a:=46) (compTest (x:=2) (by decide)))
  (combine (a:=47) (b:=48) (c:=49)
  (single (a:=47) (dividesTest (r:=47) witnesses7.2.2.1 (by decide) (by decide)))
  (single (a:=48) (compTest (x:=2) (by decide)))))
  (combine (a:=49) (b:=51) (c:=53)
  (combine (a:=49) (b:=50) (c:=51)
  (single (a:=49) (compTest (x:=7) (by decide)))
  (single (a:=50) (compTest (x:=2) (by decide))))
  (combine (a:=51) (b:=52) (c:=53)
  (single (a:=51) (compTest (x:=3) (by decide)))
  (single (a:=52) (compTest (x:=2) (by decide)))))))))

private theorem block53 : ∀ r, 53≤r → r<103 → Tested r :=
  (combine (a:=53) (b:=78) (c:=103)
  (combine (a:=53) (b:=65) (c:=78)
  (combine (a:=53) (b:=59) (c:=65)
  (combine (a:=53) (b:=56) (c:=59)
  (combine (a:=53) (b:=54) (c:=56)
  (single (a:=53) (dividesTest (r:=53) witnesses7.2.2.2.1 (by decide) (by decide)))
  (combine (a:=54) (b:=55) (c:=56)
  (single (a:=54) (compTest (x:=2) (by decide)))
  (single (a:=55) (compTest (x:=5) (by decide)))))
  (combine (a:=56) (b:=57) (c:=59)
  (single (a:=56) (compTest (x:=2) (by decide)))
  (combine (a:=57) (b:=58) (c:=59)
  (single (a:=57) (compTest (x:=3) (by decide)))
  (single (a:=58) (compTest (x:=2) (by decide))))))
  (combine (a:=59) (b:=62) (c:=65)
  (combine (a:=59) (b:=60) (c:=62)
  (single (a:=59) (dividesTest (r:=59) witnesses7.2.2.2.2 (by decide) (by decide)))
  (combine (a:=60) (b:=61) (c:=62)
  (single (a:=60) (compTest (x:=2) (by decide)))
  (single (a:=61) (dividesTest (r:=61) witnesses8.1 (by decide) (by decide)))))
  (combine (a:=62) (b:=63) (c:=65)
  (single (a:=62) (compTest (x:=2) (by decide)))
  (combine (a:=63) (b:=64) (c:=65)
  (single (a:=63) (compTest (x:=3) (by decide)))
  (single (a:=64) (compTest (x:=2) (by decide)))))))
  (combine (a:=65) (b:=71) (c:=78)
  (combine (a:=65) (b:=68) (c:=71)
  (combine (a:=65) (b:=66) (c:=68)
  (single (a:=65) (compTest (x:=5) (by decide)))
  (combine (a:=66) (b:=67) (c:=68)
  (single (a:=66) (compTest (x:=2) (by decide)))
  (single (a:=67) (dividesTest (r:=67) witnesses8.2.1 (by decide) (by decide)))))
  (combine (a:=68) (b:=69) (c:=71)
  (single (a:=68) (compTest (x:=2) (by decide)))
  (combine (a:=69) (b:=70) (c:=71)
  (single (a:=69) (compTest (x:=3) (by decide)))
  (single (a:=70) (compTest (x:=2) (by decide))))))
  (combine (a:=71) (b:=74) (c:=78)
  (combine (a:=71) (b:=72) (c:=74)
  (single (a:=71) (dividesTest (r:=71) witnesses8.2.2.1 (by decide) (by decide)))
  (combine (a:=72) (b:=73) (c:=74)
  (single (a:=72) (compTest (x:=2) (by decide)))
  (single (a:=73) (dividesTest (r:=73) witnesses8.2.2.2.1 (by decide) (by decide)))))
  (combine (a:=74) (b:=76) (c:=78)
  (combine (a:=74) (b:=75) (c:=76)
  (single (a:=74) (compTest (x:=2) (by decide)))
  (single (a:=75) (compTest (x:=3) (by decide))))
  (combine (a:=76) (b:=77) (c:=78)
  (single (a:=76) (compTest (x:=2) (by decide)))
  (single (a:=77) (compTest (x:=7) (by decide))))))))
  (combine (a:=78) (b:=90) (c:=103)
  (combine (a:=78) (b:=84) (c:=90)
  (combine (a:=78) (b:=81) (c:=84)
  (combine (a:=78) (b:=79) (c:=81)
  (single (a:=78) (compTest (x:=2) (by decide)))
  (combine (a:=79) (b:=80) (c:=81)
  (single (a:=79) (dividesTest (r:=79) witnesses8.2.2.2.2 (by decide) (by decide)))
  (single (a:=80) (compTest (x:=2) (by decide)))))
  (combine (a:=81) (b:=82) (c:=84)
  (single (a:=81) (compTest (x:=3) (by decide)))
  (combine (a:=82) (b:=83) (c:=84)
  (single (a:=82) (compTest (x:=2) (by decide)))
  (single (a:=83) (dividesTest (r:=83) witnesses9.1 (by decide) (by decide))))))
  (combine (a:=84) (b:=87) (c:=90)
  (combine (a:=84) (b:=85) (c:=87)
  (single (a:=84) (compTest (x:=2) (by decide)))
  (combine (a:=85) (b:=86) (c:=87)
  (single (a:=85) (compTest (x:=5) (by decide)))
  (single (a:=86) (compTest (x:=2) (by decide)))))
  (combine (a:=87) (b:=88) (c:=90)
  (single (a:=87) (compTest (x:=3) (by decide)))
  (combine (a:=88) (b:=89) (c:=90)
  (single (a:=88) (compTest (x:=2) (by decide)))
  (single (a:=89) (dividesTest (r:=89) witnesses9.2.1 (by decide) (by decide)))))))
  (combine (a:=90) (b:=96) (c:=103)
  (combine (a:=90) (b:=93) (c:=96)
  (combine (a:=90) (b:=91) (c:=93)
  (single (a:=90) (compTest (x:=2) (by decide)))
  (combine (a:=91) (b:=92) (c:=93)
  (single (a:=91) (compTest (x:=7) (by decide)))
  (single (a:=92) (compTest (x:=2) (by decide)))))
  (combine (a:=93) (b:=94) (c:=96)
  (single (a:=93) (compTest (x:=3) (by decide)))
  (combine (a:=94) (b:=95) (c:=96)
  (single (a:=94) (compTest (x:=2) (by decide)))
  (single (a:=95) (compTest (x:=5) (by decide))))))
  (combine (a:=96) (b:=99) (c:=103)
  (combine (a:=96) (b:=97) (c:=99)
  (single (a:=96) (compTest (x:=2) (by decide)))
  (combine (a:=97) (b:=98) (c:=99)
  (single (a:=97) (dividesTest (r:=97) witnesses9.2.2.1 (by decide) (by decide)))
  (single (a:=98) (compTest (x:=2) (by decide)))))
  (combine (a:=99) (b:=101) (c:=103)
  (combine (a:=99) (b:=100) (c:=101)
  (single (a:=99) (compTest (x:=3) (by decide)))
  (single (a:=100) (compTest (x:=2) (by decide))))
  (combine (a:=101) (b:=102) (c:=103)
  (single (a:=101) (dividesTest (r:=101) witnesses9.2.2.2.1 (by decide) (by decide)))
  (single (a:=102) (compTest (x:=2) (by decide)))))))))

private theorem block103 : ∀ r, 103≤r → r<153 → Tested r :=
  (combine (a:=103) (b:=128) (c:=153)
  (combine (a:=103) (b:=115) (c:=128)
  (combine (a:=103) (b:=109) (c:=115)
  (combine (a:=103) (b:=106) (c:=109)
  (combine (a:=103) (b:=104) (c:=106)
  (single (a:=103) (dividesTest (r:=103) witnesses9.2.2.2.2 (by decide) (by decide)))
  (combine (a:=104) (b:=105) (c:=106)
  (single (a:=104) (compTest (x:=2) (by decide)))
  (single (a:=105) (compTest (x:=3) (by decide)))))
  (combine (a:=106) (b:=107) (c:=109)
  (single (a:=106) (compTest (x:=2) (by decide)))
  (combine (a:=107) (b:=108) (c:=109)
  (single (a:=107) (dividesTest (r:=107) witnesses10.1 (by decide) (by decide)))
  (single (a:=108) (compTest (x:=2) (by decide))))))
  (combine (a:=109) (b:=112) (c:=115)
  (combine (a:=109) (b:=110) (c:=112)
  (single (a:=109) (dividesTest (r:=109) witnesses10.2.1 (by decide) (by decide)))
  (combine (a:=110) (b:=111) (c:=112)
  (single (a:=110) (compTest (x:=2) (by decide)))
  (single (a:=111) (compTest (x:=3) (by decide)))))
  (combine (a:=112) (b:=113) (c:=115)
  (single (a:=112) (compTest (x:=2) (by decide)))
  (combine (a:=113) (b:=114) (c:=115)
  (single (a:=113) (dividesTest (r:=113) witnesses10.2.2.1 (by decide) (by decide)))
  (single (a:=114) (compTest (x:=2) (by decide)))))))
  (combine (a:=115) (b:=121) (c:=128)
  (combine (a:=115) (b:=118) (c:=121)
  (combine (a:=115) (b:=116) (c:=118)
  (single (a:=115) (compTest (x:=5) (by decide)))
  (combine (a:=116) (b:=117) (c:=118)
  (single (a:=116) (compTest (x:=2) (by decide)))
  (single (a:=117) (compTest (x:=3) (by decide)))))
  (combine (a:=118) (b:=119) (c:=121)
  (single (a:=118) (compTest (x:=2) (by decide)))
  (combine (a:=119) (b:=120) (c:=121)
  (single (a:=119) (compTest (x:=7) (by decide)))
  (single (a:=120) (compTest (x:=2) (by decide))))))
  (combine (a:=121) (b:=124) (c:=128)
  (combine (a:=121) (b:=122) (c:=124)
  (single (a:=121) (compTest (x:=11) (by decide)))
  (combine (a:=122) (b:=123) (c:=124)
  (single (a:=122) (compTest (x:=2) (by decide)))
  (single (a:=123) (compTest (x:=3) (by decide)))))
  (combine (a:=124) (b:=126) (c:=128)
  (combine (a:=124) (b:=125) (c:=126)
  (single (a:=124) (compTest (x:=2) (by decide)))
  (single (a:=125) (compTest (x:=5) (by decide))))
  (combine (a:=126) (b:=127) (c:=128)
  (single (a:=126) (compTest (x:=2) (by decide)))
  (single (a:=127) (dividesTest (r:=127) witnesses10.2.2.2.1 (by decide) (by decide))))))))
  (combine (a:=128) (b:=140) (c:=153)
  (combine (a:=128) (b:=134) (c:=140)
  (combine (a:=128) (b:=131) (c:=134)
  (combine (a:=128) (b:=129) (c:=131)
  (single (a:=128) (compTest (x:=2) (by decide)))
  (combine (a:=129) (b:=130) (c:=131)
  (single (a:=129) (compTest (x:=3) (by decide)))
  (single (a:=130) (compTest (x:=2) (by decide)))))
  (combine (a:=131) (b:=132) (c:=134)
  (single (a:=131) (dividesTest (r:=131) witnesses10.2.2.2.2 (by decide) (by decide)))
  (combine (a:=132) (b:=133) (c:=134)
  (single (a:=132) (compTest (x:=2) (by decide)))
  (single (a:=133) (compTest (x:=7) (by decide))))))
  (combine (a:=134) (b:=137) (c:=140)
  (combine (a:=134) (b:=135) (c:=137)
  (single (a:=134) (compTest (x:=2) (by decide)))
  (combine (a:=135) (b:=136) (c:=137)
  (single (a:=135) (compTest (x:=3) (by decide)))
  (single (a:=136) (compTest (x:=2) (by decide)))))
  (combine (a:=137) (b:=138) (c:=140)
  (single (a:=137) (dividesTest (r:=137) witnesses11.1 (by decide) (by decide)))
  (combine (a:=138) (b:=139) (c:=140)
  (single (a:=138) (compTest (x:=2) (by decide)))
  (single (a:=139) (dividesTest (r:=139) witnesses11.2.1 (by decide) (by decide)))))))
  (combine (a:=140) (b:=146) (c:=153)
  (combine (a:=140) (b:=143) (c:=146)
  (combine (a:=140) (b:=141) (c:=143)
  (single (a:=140) (compTest (x:=2) (by decide)))
  (combine (a:=141) (b:=142) (c:=143)
  (single (a:=141) (compTest (x:=3) (by decide)))
  (single (a:=142) (compTest (x:=2) (by decide)))))
  (combine (a:=143) (b:=144) (c:=146)
  (single (a:=143) (compTest (x:=11) (by decide)))
  (combine (a:=144) (b:=145) (c:=146)
  (single (a:=144) (compTest (x:=2) (by decide)))
  (single (a:=145) (compTest (x:=5) (by decide))))))
  (combine (a:=146) (b:=149) (c:=153)
  (combine (a:=146) (b:=147) (c:=149)
  (single (a:=146) (compTest (x:=2) (by decide)))
  (combine (a:=147) (b:=148) (c:=149)
  (single (a:=147) (compTest (x:=3) (by decide)))
  (single (a:=148) (compTest (x:=2) (by decide)))))
  (combine (a:=149) (b:=151) (c:=153)
  (combine (a:=149) (b:=150) (c:=151)
  (single (a:=149) (dividesTest (r:=149) witnesses11.2.2.1 (by decide) (by decide)))
  (single (a:=150) (compTest (x:=2) (by decide))))
  (combine (a:=151) (b:=152) (c:=153)
  (single (a:=151) (dividesTest (r:=151) witnesses11.2.2.2.1 (by decide) (by decide)))
  (single (a:=152) (compTest (x:=2) (by decide)))))))))

private theorem block153 : ∀ r, 153≤r → r<203 → Tested r :=
  (combine (a:=153) (b:=178) (c:=203)
  (combine (a:=153) (b:=165) (c:=178)
  (combine (a:=153) (b:=159) (c:=165)
  (combine (a:=153) (b:=156) (c:=159)
  (combine (a:=153) (b:=154) (c:=156)
  (single (a:=153) (compTest (x:=3) (by decide)))
  (combine (a:=154) (b:=155) (c:=156)
  (single (a:=154) (compTest (x:=2) (by decide)))
  (single (a:=155) (compTest (x:=5) (by decide)))))
  (combine (a:=156) (b:=157) (c:=159)
  (single (a:=156) (compTest (x:=2) (by decide)))
  (combine (a:=157) (b:=158) (c:=159)
  (single (a:=157) (dividesTest (r:=157) witnesses11.2.2.2.2 (by decide) (by decide)))
  (single (a:=158) (compTest (x:=2) (by decide))))))
  (combine (a:=159) (b:=162) (c:=165)
  (combine (a:=159) (b:=160) (c:=162)
  (single (a:=159) (compTest (x:=3) (by decide)))
  (combine (a:=160) (b:=161) (c:=162)
  (single (a:=160) (compTest (x:=2) (by decide)))
  (single (a:=161) (compTest (x:=7) (by decide)))))
  (combine (a:=162) (b:=163) (c:=165)
  (single (a:=162) (compTest (x:=2) (by decide)))
  (combine (a:=163) (b:=164) (c:=165)
  (single (a:=163) (dividesTest (r:=163) witnesses12.1 (by decide) (by decide)))
  (single (a:=164) (compTest (x:=2) (by decide)))))))
  (combine (a:=165) (b:=171) (c:=178)
  (combine (a:=165) (b:=168) (c:=171)
  (combine (a:=165) (b:=166) (c:=168)
  (single (a:=165) (compTest (x:=3) (by decide)))
  (combine (a:=166) (b:=167) (c:=168)
  (single (a:=166) (compTest (x:=2) (by decide)))
  (single (a:=167) (dividesTest (r:=167) witnesses12.2.1 (by decide) (by decide)))))
  (combine (a:=168) (b:=169) (c:=171)
  (single (a:=168) (compTest (x:=2) (by decide)))
  (combine (a:=169) (b:=170) (c:=171)
  (single (a:=169) (compTest (x:=13) (by decide)))
  (single (a:=170) (compTest (x:=2) (by decide))))))
  (combine (a:=171) (b:=174) (c:=178)
  (combine (a:=171) (b:=172) (c:=174)
  (single (a:=171) (compTest (x:=3) (by decide)))
  (combine (a:=172) (b:=173) (c:=174)
  (single (a:=172) (compTest (x:=2) (by decide)))
  (single (a:=173) (dividesTest (r:=173) witnesses12.2.2.1 (by decide) (by decide)))))
  (combine (a:=174) (b:=176) (c:=178)
  (combine (a:=174) (b:=175) (c:=176)
  (single (a:=174) (compTest (x:=2) (by decide)))
  (single (a:=175) (compTest (x:=5) (by decide))))
  (combine (a:=176) (b:=177) (c:=178)
  (single (a:=176) (compTest (x:=2) (by decide)))
  (single (a:=177) (compTest (x:=3) (by decide))))))))
  (combine (a:=178) (b:=190) (c:=203)
  (combine (a:=178) (b:=184) (c:=190)
  (combine (a:=178) (b:=181) (c:=184)
  (combine (a:=178) (b:=179) (c:=181)
  (single (a:=178) (compTest (x:=2) (by decide)))
  (combine (a:=179) (b:=180) (c:=181)
  (single (a:=179) (dividesTest (r:=179) witnesses12.2.2.2.1 (by decide) (by decide)))
  (single (a:=180) (compTest (x:=2) (by decide)))))
  (combine (a:=181) (b:=182) (c:=184)
  (single (a:=181) (dividesTest (r:=181) witnesses12.2.2.2.2 (by decide) (by decide)))
  (combine (a:=182) (b:=183) (c:=184)
  (single (a:=182) (compTest (x:=2) (by decide)))
  (single (a:=183) (compTest (x:=3) (by decide))))))
  (combine (a:=184) (b:=187) (c:=190)
  (combine (a:=184) (b:=185) (c:=187)
  (single (a:=184) (compTest (x:=2) (by decide)))
  (combine (a:=185) (b:=186) (c:=187)
  (single (a:=185) (compTest (x:=5) (by decide)))
  (single (a:=186) (compTest (x:=2) (by decide)))))
  (combine (a:=187) (b:=188) (c:=190)
  (single (a:=187) (compTest (x:=11) (by decide)))
  (combine (a:=188) (b:=189) (c:=190)
  (single (a:=188) (compTest (x:=2) (by decide)))
  (single (a:=189) (compTest (x:=3) (by decide)))))))
  (combine (a:=190) (b:=196) (c:=203)
  (combine (a:=190) (b:=193) (c:=196)
  (combine (a:=190) (b:=191) (c:=193)
  (single (a:=190) (compTest (x:=2) (by decide)))
  (combine (a:=191) (b:=192) (c:=193)
  (single (a:=191) (dividesTest (r:=191) witnesses13.1 (by decide) (by decide)))
  (single (a:=192) (compTest (x:=2) (by decide)))))
  (combine (a:=193) (b:=194) (c:=196)
  (single (a:=193) (dividesTest (r:=193) witnesses13.2.1 (by decide) (by decide)))
  (combine (a:=194) (b:=195) (c:=196)
  (single (a:=194) (compTest (x:=2) (by decide)))
  (single (a:=195) (compTest (x:=3) (by decide))))))
  (combine (a:=196) (b:=199) (c:=203)
  (combine (a:=196) (b:=197) (c:=199)
  (single (a:=196) (compTest (x:=2) (by decide)))
  (combine (a:=197) (b:=198) (c:=199)
  (single (a:=197) (dividesTest (r:=197) witnesses13.2.2.1 (by decide) (by decide)))
  (single (a:=198) (compTest (x:=2) (by decide)))))
  (combine (a:=199) (b:=201) (c:=203)
  (combine (a:=199) (b:=200) (c:=201)
  (single (a:=199) (dividesTest (r:=199) witnesses13.2.2.2.1 (by decide) (by decide)))
  (single (a:=200) (compTest (x:=2) (by decide))))
  (combine (a:=201) (b:=202) (c:=203)
  (single (a:=201) (compTest (x:=3) (by decide)))
  (single (a:=202) (compTest (x:=2) (by decide)))))))))

private theorem block203 : ∀ r, 203≤r → r<253 → Tested r :=
  (combine (a:=203) (b:=228) (c:=253)
  (combine (a:=203) (b:=215) (c:=228)
  (combine (a:=203) (b:=209) (c:=215)
  (combine (a:=203) (b:=206) (c:=209)
  (combine (a:=203) (b:=204) (c:=206)
  (single (a:=203) (compTest (x:=7) (by decide)))
  (combine (a:=204) (b:=205) (c:=206)
  (single (a:=204) (compTest (x:=2) (by decide)))
  (single (a:=205) (compTest (x:=5) (by decide)))))
  (combine (a:=206) (b:=207) (c:=209)
  (single (a:=206) (compTest (x:=2) (by decide)))
  (combine (a:=207) (b:=208) (c:=209)
  (single (a:=207) (compTest (x:=3) (by decide)))
  (single (a:=208) (compTest (x:=2) (by decide))))))
  (combine (a:=209) (b:=212) (c:=215)
  (combine (a:=209) (b:=210) (c:=212)
  (single (a:=209) (compTest (x:=11) (by decide)))
  (combine (a:=210) (b:=211) (c:=212)
  (single (a:=210) (compTest (x:=2) (by decide)))
  (single (a:=211) (dividesTest (r:=211) witnesses13.2.2.2.2 (by decide) (by decide)))))
  (combine (a:=212) (b:=213) (c:=215)
  (single (a:=212) (compTest (x:=2) (by decide)))
  (combine (a:=213) (b:=214) (c:=215)
  (single (a:=213) (compTest (x:=3) (by decide)))
  (single (a:=214) (compTest (x:=2) (by decide)))))))
  (combine (a:=215) (b:=221) (c:=228)
  (combine (a:=215) (b:=218) (c:=221)
  (combine (a:=215) (b:=216) (c:=218)
  (single (a:=215) (compTest (x:=5) (by decide)))
  (combine (a:=216) (b:=217) (c:=218)
  (single (a:=216) (compTest (x:=2) (by decide)))
  (single (a:=217) (compTest (x:=7) (by decide)))))
  (combine (a:=218) (b:=219) (c:=221)
  (single (a:=218) (compTest (x:=2) (by decide)))
  (combine (a:=219) (b:=220) (c:=221)
  (single (a:=219) (compTest (x:=3) (by decide)))
  (single (a:=220) (compTest (x:=2) (by decide))))))
  (combine (a:=221) (b:=224) (c:=228)
  (combine (a:=221) (b:=222) (c:=224)
  (single (a:=221) (compTest (x:=13) (by decide)))
  (combine (a:=222) (b:=223) (c:=224)
  (single (a:=222) (compTest (x:=2) (by decide)))
  (single (a:=223) (dividesTest (r:=223) witnesses14.1 (by decide) (by decide)))))
  (combine (a:=224) (b:=226) (c:=228)
  (combine (a:=224) (b:=225) (c:=226)
  (single (a:=224) (compTest (x:=2) (by decide)))
  (single (a:=225) (compTest (x:=3) (by decide))))
  (combine (a:=226) (b:=227) (c:=228)
  (single (a:=226) (compTest (x:=2) (by decide)))
  (single (a:=227) (dividesTest (r:=227) witnesses14.2.1 (by decide) (by decide))))))))
  (combine (a:=228) (b:=240) (c:=253)
  (combine (a:=228) (b:=234) (c:=240)
  (combine (a:=228) (b:=231) (c:=234)
  (combine (a:=228) (b:=229) (c:=231)
  (single (a:=228) (compTest (x:=2) (by decide)))
  (combine (a:=229) (b:=230) (c:=231)
  (single (a:=229) (dividesTest (r:=229) witnesses14.2.2.1 (by decide) (by decide)))
  (single (a:=230) (compTest (x:=2) (by decide)))))
  (combine (a:=231) (b:=232) (c:=234)
  (single (a:=231) (compTest (x:=3) (by decide)))
  (combine (a:=232) (b:=233) (c:=234)
  (single (a:=232) (compTest (x:=2) (by decide)))
  (single (a:=233) (dividesTest (r:=233) witnesses14.2.2.2.1 (by decide) (by decide))))))
  (combine (a:=234) (b:=237) (c:=240)
  (combine (a:=234) (b:=235) (c:=237)
  (single (a:=234) (compTest (x:=2) (by decide)))
  (combine (a:=235) (b:=236) (c:=237)
  (single (a:=235) (compTest (x:=5) (by decide)))
  (single (a:=236) (compTest (x:=2) (by decide)))))
  (combine (a:=237) (b:=238) (c:=240)
  (single (a:=237) (compTest (x:=3) (by decide)))
  (combine (a:=238) (b:=239) (c:=240)
  (single (a:=238) (compTest (x:=2) (by decide)))
  (single (a:=239) (dividesTest (r:=239) witnesses14.2.2.2.2 (by decide) (by decide)))))))
  (combine (a:=240) (b:=246) (c:=253)
  (combine (a:=240) (b:=243) (c:=246)
  (combine (a:=240) (b:=241) (c:=243)
  (single (a:=240) (compTest (x:=2) (by decide)))
  (combine (a:=241) (b:=242) (c:=243)
  (single (a:=241) (dividesTest (r:=241) witnesses15.1 (by decide) (by decide)))
  (single (a:=242) (compTest (x:=2) (by decide)))))
  (combine (a:=243) (b:=244) (c:=246)
  (single (a:=243) (compTest (x:=3) (by decide)))
  (combine (a:=244) (b:=245) (c:=246)
  (single (a:=244) (compTest (x:=2) (by decide)))
  (single (a:=245) (compTest (x:=5) (by decide))))))
  (combine (a:=246) (b:=249) (c:=253)
  (combine (a:=246) (b:=247) (c:=249)
  (single (a:=246) (compTest (x:=2) (by decide)))
  (combine (a:=247) (b:=248) (c:=249)
  (single (a:=247) (compTest (x:=13) (by decide)))
  (single (a:=248) (compTest (x:=2) (by decide)))))
  (combine (a:=249) (b:=251) (c:=253)
  (combine (a:=249) (b:=250) (c:=251)
  (single (a:=249) (compTest (x:=3) (by decide)))
  (single (a:=250) (compTest (x:=2) (by decide))))
  (combine (a:=251) (b:=252) (c:=253)
  (single (a:=251) (dividesTest (r:=251) witnesses15.2.1 (by decide) (by decide)))
  (single (a:=252) (compTest (x:=2) (by decide)))))))))

private theorem block253 : ∀ r, 253≤r → r<303 → Tested r :=
  (combine (a:=253) (b:=278) (c:=303)
  (combine (a:=253) (b:=265) (c:=278)
  (combine (a:=253) (b:=259) (c:=265)
  (combine (a:=253) (b:=256) (c:=259)
  (combine (a:=253) (b:=254) (c:=256)
  (single (a:=253) (compTest (x:=11) (by decide)))
  (combine (a:=254) (b:=255) (c:=256)
  (single (a:=254) (compTest (x:=2) (by decide)))
  (single (a:=255) (compTest (x:=3) (by decide)))))
  (combine (a:=256) (b:=257) (c:=259)
  (single (a:=256) (compTest (x:=2) (by decide)))
  (combine (a:=257) (b:=258) (c:=259)
  (single (a:=257) (dividesTest (r:=257) witnesses15.2.2.1 (by decide) (by decide)))
  (single (a:=258) (compTest (x:=2) (by decide))))))
  (combine (a:=259) (b:=262) (c:=265)
  (combine (a:=259) (b:=260) (c:=262)
  (single (a:=259) (compTest (x:=7) (by decide)))
  (combine (a:=260) (b:=261) (c:=262)
  (single (a:=260) (compTest (x:=2) (by decide)))
  (single (a:=261) (compTest (x:=3) (by decide)))))
  (combine (a:=262) (b:=263) (c:=265)
  (single (a:=262) (compTest (x:=2) (by decide)))
  (combine (a:=263) (b:=264) (c:=265)
  (single (a:=263) (dividesTest (r:=263) witnesses15.2.2.2.1 (by decide) (by decide)))
  (single (a:=264) (compTest (x:=2) (by decide)))))))
  (combine (a:=265) (b:=271) (c:=278)
  (combine (a:=265) (b:=268) (c:=271)
  (combine (a:=265) (b:=266) (c:=268)
  (single (a:=265) (compTest (x:=5) (by decide)))
  (combine (a:=266) (b:=267) (c:=268)
  (single (a:=266) (compTest (x:=2) (by decide)))
  (single (a:=267) (compTest (x:=3) (by decide)))))
  (combine (a:=268) (b:=269) (c:=271)
  (single (a:=268) (compTest (x:=2) (by decide)))
  (combine (a:=269) (b:=270) (c:=271)
  (single (a:=269) (dividesTest (r:=269) witnesses15.2.2.2.2 (by decide) (by decide)))
  (single (a:=270) (compTest (x:=2) (by decide))))))
  (combine (a:=271) (b:=274) (c:=278)
  (combine (a:=271) (b:=272) (c:=274)
  (single (a:=271) (dividesTest (r:=271) witnesses16.1 (by decide) (by decide)))
  (combine (a:=272) (b:=273) (c:=274)
  (single (a:=272) (compTest (x:=2) (by decide)))
  (single (a:=273) (compTest (x:=3) (by decide)))))
  (combine (a:=274) (b:=276) (c:=278)
  (combine (a:=274) (b:=275) (c:=276)
  (single (a:=274) (compTest (x:=2) (by decide)))
  (single (a:=275) (compTest (x:=5) (by decide))))
  (combine (a:=276) (b:=277) (c:=278)
  (single (a:=276) (compTest (x:=2) (by decide)))
  (single (a:=277) (dividesTest (r:=277) witnesses16.2.1 (by decide) (by decide))))))))
  (combine (a:=278) (b:=290) (c:=303)
  (combine (a:=278) (b:=284) (c:=290)
  (combine (a:=278) (b:=281) (c:=284)
  (combine (a:=278) (b:=279) (c:=281)
  (single (a:=278) (compTest (x:=2) (by decide)))
  (combine (a:=279) (b:=280) (c:=281)
  (single (a:=279) (compTest (x:=3) (by decide)))
  (single (a:=280) (compTest (x:=2) (by decide)))))
  (combine (a:=281) (b:=282) (c:=284)
  (single (a:=281) (dividesTest (r:=281) witnesses16.2.2.1 (by decide) (by decide)))
  (combine (a:=282) (b:=283) (c:=284)
  (single (a:=282) (compTest (x:=2) (by decide)))
  (single (a:=283) (dividesTest (r:=283) witnesses16.2.2.2.1 (by decide) (by decide))))))
  (combine (a:=284) (b:=287) (c:=290)
  (combine (a:=284) (b:=285) (c:=287)
  (single (a:=284) (compTest (x:=2) (by decide)))
  (combine (a:=285) (b:=286) (c:=287)
  (single (a:=285) (compTest (x:=3) (by decide)))
  (single (a:=286) (compTest (x:=2) (by decide)))))
  (combine (a:=287) (b:=288) (c:=290)
  (single (a:=287) (compTest (x:=7) (by decide)))
  (combine (a:=288) (b:=289) (c:=290)
  (single (a:=288) (compTest (x:=2) (by decide)))
  (single (a:=289) (compTest (x:=17) (by decide)))))))
  (combine (a:=290) (b:=296) (c:=303)
  (combine (a:=290) (b:=293) (c:=296)
  (combine (a:=290) (b:=291) (c:=293)
  (single (a:=290) (compTest (x:=2) (by decide)))
  (combine (a:=291) (b:=292) (c:=293)
  (single (a:=291) (compTest (x:=3) (by decide)))
  (single (a:=292) (compTest (x:=2) (by decide)))))
  (combine (a:=293) (b:=294) (c:=296)
  (single (a:=293) (dividesTest (r:=293) witnesses16.2.2.2.2 (by decide) (by decide)))
  (combine (a:=294) (b:=295) (c:=296)
  (single (a:=294) (compTest (x:=2) (by decide)))
  (single (a:=295) (compTest (x:=5) (by decide))))))
  (combine (a:=296) (b:=299) (c:=303)
  (combine (a:=296) (b:=297) (c:=299)
  (single (a:=296) (compTest (x:=2) (by decide)))
  (combine (a:=297) (b:=298) (c:=299)
  (single (a:=297) (compTest (x:=3) (by decide)))
  (single (a:=298) (compTest (x:=2) (by decide)))))
  (combine (a:=299) (b:=301) (c:=303)
  (combine (a:=299) (b:=300) (c:=301)
  (single (a:=299) (compTest (x:=13) (by decide)))
  (single (a:=300) (compTest (x:=2) (by decide))))
  (combine (a:=301) (b:=302) (c:=303)
  (single (a:=301) (compTest (x:=7) (by decide)))
  (single (a:=302) (compTest (x:=2) (by decide)))))))))

private theorem block303 : ∀ r, 303≤r → r<353 → Tested r :=
  (combine (a:=303) (b:=328) (c:=353)
  (combine (a:=303) (b:=315) (c:=328)
  (combine (a:=303) (b:=309) (c:=315)
  (combine (a:=303) (b:=306) (c:=309)
  (combine (a:=303) (b:=304) (c:=306)
  (single (a:=303) (compTest (x:=3) (by decide)))
  (combine (a:=304) (b:=305) (c:=306)
  (single (a:=304) (compTest (x:=2) (by decide)))
  (single (a:=305) (compTest (x:=5) (by decide)))))
  (combine (a:=306) (b:=307) (c:=309)
  (single (a:=306) (compTest (x:=2) (by decide)))
  (combine (a:=307) (b:=308) (c:=309)
  (single (a:=307) (dividesTest (r:=307) witnesses17.1 (by decide) (by decide)))
  (single (a:=308) (compTest (x:=2) (by decide))))))
  (combine (a:=309) (b:=312) (c:=315)
  (combine (a:=309) (b:=310) (c:=312)
  (single (a:=309) (compTest (x:=3) (by decide)))
  (combine (a:=310) (b:=311) (c:=312)
  (single (a:=310) (compTest (x:=2) (by decide)))
  (single (a:=311) (dividesTest (r:=311) witnesses17.2.1 (by decide) (by decide)))))
  (combine (a:=312) (b:=313) (c:=315)
  (single (a:=312) (compTest (x:=2) (by decide)))
  (combine (a:=313) (b:=314) (c:=315)
  (single (a:=313) (dividesTest (r:=313) witnesses17.2.2.1 (by decide) (by decide)))
  (single (a:=314) (compTest (x:=2) (by decide)))))))
  (combine (a:=315) (b:=321) (c:=328)
  (combine (a:=315) (b:=318) (c:=321)
  (combine (a:=315) (b:=316) (c:=318)
  (single (a:=315) (compTest (x:=3) (by decide)))
  (combine (a:=316) (b:=317) (c:=318)
  (single (a:=316) (compTest (x:=2) (by decide)))
  (single (a:=317) (dividesTest (r:=317) witnesses17.2.2.2.1 (by decide) (by decide)))))
  (combine (a:=318) (b:=319) (c:=321)
  (single (a:=318) (compTest (x:=2) (by decide)))
  (combine (a:=319) (b:=320) (c:=321)
  (single (a:=319) (compTest (x:=11) (by decide)))
  (single (a:=320) (compTest (x:=2) (by decide))))))
  (combine (a:=321) (b:=324) (c:=328)
  (combine (a:=321) (b:=322) (c:=324)
  (single (a:=321) (compTest (x:=3) (by decide)))
  (combine (a:=322) (b:=323) (c:=324)
  (single (a:=322) (compTest (x:=2) (by decide)))
  (single (a:=323) (compTest (x:=17) (by decide)))))
  (combine (a:=324) (b:=326) (c:=328)
  (combine (a:=324) (b:=325) (c:=326)
  (single (a:=324) (compTest (x:=2) (by decide)))
  (single (a:=325) (compTest (x:=5) (by decide))))
  (combine (a:=326) (b:=327) (c:=328)
  (single (a:=326) (compTest (x:=2) (by decide)))
  (single (a:=327) (compTest (x:=3) (by decide))))))))
  (combine (a:=328) (b:=340) (c:=353)
  (combine (a:=328) (b:=334) (c:=340)
  (combine (a:=328) (b:=331) (c:=334)
  (combine (a:=328) (b:=329) (c:=331)
  (single (a:=328) (compTest (x:=2) (by decide)))
  (combine (a:=329) (b:=330) (c:=331)
  (single (a:=329) (compTest (x:=7) (by decide)))
  (single (a:=330) (compTest (x:=2) (by decide)))))
  (combine (a:=331) (b:=332) (c:=334)
  (single (a:=331) (dividesTest (r:=331) witnesses17.2.2.2.2 (by decide) (by decide)))
  (combine (a:=332) (b:=333) (c:=334)
  (single (a:=332) (compTest (x:=2) (by decide)))
  (single (a:=333) (compTest (x:=3) (by decide))))))
  (combine (a:=334) (b:=337) (c:=340)
  (combine (a:=334) (b:=335) (c:=337)
  (single (a:=334) (compTest (x:=2) (by decide)))
  (combine (a:=335) (b:=336) (c:=337)
  (single (a:=335) (compTest (x:=5) (by decide)))
  (single (a:=336) (compTest (x:=2) (by decide)))))
  (combine (a:=337) (b:=338) (c:=340)
  (single (a:=337) (dividesTest (r:=337) witnesses18.1 (by decide) (by decide)))
  (combine (a:=338) (b:=339) (c:=340)
  (single (a:=338) (compTest (x:=2) (by decide)))
  (single (a:=339) (compTest (x:=3) (by decide)))))))
  (combine (a:=340) (b:=346) (c:=353)
  (combine (a:=340) (b:=343) (c:=346)
  (combine (a:=340) (b:=341) (c:=343)
  (single (a:=340) (compTest (x:=2) (by decide)))
  (combine (a:=341) (b:=342) (c:=343)
  (single (a:=341) (compTest (x:=11) (by decide)))
  (single (a:=342) (compTest (x:=2) (by decide)))))
  (combine (a:=343) (b:=344) (c:=346)
  (single (a:=343) (compTest (x:=7) (by decide)))
  (combine (a:=344) (b:=345) (c:=346)
  (single (a:=344) (compTest (x:=2) (by decide)))
  (single (a:=345) (compTest (x:=3) (by decide))))))
  (combine (a:=346) (b:=349) (c:=353)
  (combine (a:=346) (b:=347) (c:=349)
  (single (a:=346) (compTest (x:=2) (by decide)))
  (combine (a:=347) (b:=348) (c:=349)
  (single (a:=347) (dividesTest (r:=347) witnesses18.2.1 (by decide) (by decide)))
  (single (a:=348) (compTest (x:=2) (by decide)))))
  (combine (a:=349) (b:=351) (c:=353)
  (combine (a:=349) (b:=350) (c:=351)
  (single (a:=349) (dividesTest (r:=349) witnesses18.2.2.1 (by decide) (by decide)))
  (single (a:=350) (compTest (x:=2) (by decide))))
  (combine (a:=351) (b:=352) (c:=353)
  (single (a:=351) (compTest (x:=3) (by decide)))
  (single (a:=352) (compTest (x:=2) (by decide)))))))))

private theorem block353 : ∀ r, 353≤r → r<403 → Tested r :=
  (combine (a:=353) (b:=378) (c:=403)
  (combine (a:=353) (b:=365) (c:=378)
  (combine (a:=353) (b:=359) (c:=365)
  (combine (a:=353) (b:=356) (c:=359)
  (combine (a:=353) (b:=354) (c:=356)
  (single (a:=353) (dividesTest (r:=353) witnesses18.2.2.2.1 (by decide) (by decide)))
  (combine (a:=354) (b:=355) (c:=356)
  (single (a:=354) (compTest (x:=2) (by decide)))
  (single (a:=355) (compTest (x:=5) (by decide)))))
  (combine (a:=356) (b:=357) (c:=359)
  (single (a:=356) (compTest (x:=2) (by decide)))
  (combine (a:=357) (b:=358) (c:=359)
  (single (a:=357) (compTest (x:=3) (by decide)))
  (single (a:=358) (compTest (x:=2) (by decide))))))
  (combine (a:=359) (b:=362) (c:=365)
  (combine (a:=359) (b:=360) (c:=362)
  (single (a:=359) (dividesTest (r:=359) witnesses18.2.2.2.2 (by decide) (by decide)))
  (combine (a:=360) (b:=361) (c:=362)
  (single (a:=360) (compTest (x:=2) (by decide)))
  (single (a:=361) (compTest (x:=19) (by decide)))))
  (combine (a:=362) (b:=363) (c:=365)
  (single (a:=362) (compTest (x:=2) (by decide)))
  (combine (a:=363) (b:=364) (c:=365)
  (single (a:=363) (compTest (x:=3) (by decide)))
  (single (a:=364) (compTest (x:=2) (by decide)))))))
  (combine (a:=365) (b:=371) (c:=378)
  (combine (a:=365) (b:=368) (c:=371)
  (combine (a:=365) (b:=366) (c:=368)
  (single (a:=365) (compTest (x:=5) (by decide)))
  (combine (a:=366) (b:=367) (c:=368)
  (single (a:=366) (compTest (x:=2) (by decide)))
  (single (a:=367) (dividesTest (r:=367) witnesses19.1 (by decide) (by decide)))))
  (combine (a:=368) (b:=369) (c:=371)
  (single (a:=368) (compTest (x:=2) (by decide)))
  (combine (a:=369) (b:=370) (c:=371)
  (single (a:=369) (compTest (x:=3) (by decide)))
  (single (a:=370) (compTest (x:=2) (by decide))))))
  (combine (a:=371) (b:=374) (c:=378)
  (combine (a:=371) (b:=372) (c:=374)
  (single (a:=371) (compTest (x:=7) (by decide)))
  (combine (a:=372) (b:=373) (c:=374)
  (single (a:=372) (compTest (x:=2) (by decide)))
  (single (a:=373) (dividesTest (r:=373) witnesses19.2.1 (by decide) (by decide)))))
  (combine (a:=374) (b:=376) (c:=378)
  (combine (a:=374) (b:=375) (c:=376)
  (single (a:=374) (compTest (x:=2) (by decide)))
  (single (a:=375) (compTest (x:=3) (by decide))))
  (combine (a:=376) (b:=377) (c:=378)
  (single (a:=376) (compTest (x:=2) (by decide)))
  (single (a:=377) (compTest (x:=13) (by decide))))))))
  (combine (a:=378) (b:=390) (c:=403)
  (combine (a:=378) (b:=384) (c:=390)
  (combine (a:=378) (b:=381) (c:=384)
  (combine (a:=378) (b:=379) (c:=381)
  (single (a:=378) (compTest (x:=2) (by decide)))
  (combine (a:=379) (b:=380) (c:=381)
  (single (a:=379) (dividesTest (r:=379) witnesses19.2.2.1 (by decide) (by decide)))
  (single (a:=380) (compTest (x:=2) (by decide)))))
  (combine (a:=381) (b:=382) (c:=384)
  (single (a:=381) (compTest (x:=3) (by decide)))
  (combine (a:=382) (b:=383) (c:=384)
  (single (a:=382) (compTest (x:=2) (by decide)))
  (single (a:=383) (dividesTest (r:=383) witnesses19.2.2.2.1 (by decide) (by decide))))))
  (combine (a:=384) (b:=387) (c:=390)
  (combine (a:=384) (b:=385) (c:=387)
  (single (a:=384) (compTest (x:=2) (by decide)))
  (combine (a:=385) (b:=386) (c:=387)
  (single (a:=385) (compTest (x:=5) (by decide)))
  (single (a:=386) (compTest (x:=2) (by decide)))))
  (combine (a:=387) (b:=388) (c:=390)
  (single (a:=387) (compTest (x:=3) (by decide)))
  (combine (a:=388) (b:=389) (c:=390)
  (single (a:=388) (compTest (x:=2) (by decide)))
  (single (a:=389) (dividesTest (r:=389) witnesses19.2.2.2.2 (by decide) (by decide)))))))
  (combine (a:=390) (b:=396) (c:=403)
  (combine (a:=390) (b:=393) (c:=396)
  (combine (a:=390) (b:=391) (c:=393)
  (single (a:=390) (compTest (x:=2) (by decide)))
  (combine (a:=391) (b:=392) (c:=393)
  (single (a:=391) (compTest (x:=17) (by decide)))
  (single (a:=392) (compTest (x:=2) (by decide)))))
  (combine (a:=393) (b:=394) (c:=396)
  (single (a:=393) (compTest (x:=3) (by decide)))
  (combine (a:=394) (b:=395) (c:=396)
  (single (a:=394) (compTest (x:=2) (by decide)))
  (single (a:=395) (compTest (x:=5) (by decide))))))
  (combine (a:=396) (b:=399) (c:=403)
  (combine (a:=396) (b:=397) (c:=399)
  (single (a:=396) (compTest (x:=2) (by decide)))
  (combine (a:=397) (b:=398) (c:=399)
  (single (a:=397) (dividesTest (r:=397) witnesses20.1 (by decide) (by decide)))
  (single (a:=398) (compTest (x:=2) (by decide)))))
  (combine (a:=399) (b:=401) (c:=403)
  (combine (a:=399) (b:=400) (c:=401)
  (single (a:=399) (compTest (x:=3) (by decide)))
  (single (a:=400) (compTest (x:=2) (by decide))))
  (combine (a:=401) (b:=402) (c:=403)
  (single (a:=401) (dividesTest (r:=401) witnesses20.2.1 (by decide) (by decide)))
  (single (a:=402) (compTest (x:=2) (by decide)))))))))

private theorem block403 : ∀ r, 403≤r → r<453 → Tested r :=
  (combine (a:=403) (b:=428) (c:=453)
  (combine (a:=403) (b:=415) (c:=428)
  (combine (a:=403) (b:=409) (c:=415)
  (combine (a:=403) (b:=406) (c:=409)
  (combine (a:=403) (b:=404) (c:=406)
  (single (a:=403) (compTest (x:=13) (by decide)))
  (combine (a:=404) (b:=405) (c:=406)
  (single (a:=404) (compTest (x:=2) (by decide)))
  (single (a:=405) (compTest (x:=3) (by decide)))))
  (combine (a:=406) (b:=407) (c:=409)
  (single (a:=406) (compTest (x:=2) (by decide)))
  (combine (a:=407) (b:=408) (c:=409)
  (single (a:=407) (compTest (x:=11) (by decide)))
  (single (a:=408) (compTest (x:=2) (by decide))))))
  (combine (a:=409) (b:=412) (c:=415)
  (combine (a:=409) (b:=410) (c:=412)
  (single (a:=409) (dividesTest (r:=409) witnesses20.2.2.1 (by decide) (by decide)))
  (combine (a:=410) (b:=411) (c:=412)
  (single (a:=410) (compTest (x:=2) (by decide)))
  (single (a:=411) (compTest (x:=3) (by decide)))))
  (combine (a:=412) (b:=413) (c:=415)
  (single (a:=412) (compTest (x:=2) (by decide)))
  (combine (a:=413) (b:=414) (c:=415)
  (single (a:=413) (compTest (x:=7) (by decide)))
  (single (a:=414) (compTest (x:=2) (by decide)))))))
  (combine (a:=415) (b:=421) (c:=428)
  (combine (a:=415) (b:=418) (c:=421)
  (combine (a:=415) (b:=416) (c:=418)
  (single (a:=415) (compTest (x:=5) (by decide)))
  (combine (a:=416) (b:=417) (c:=418)
  (single (a:=416) (compTest (x:=2) (by decide)))
  (single (a:=417) (compTest (x:=3) (by decide)))))
  (combine (a:=418) (b:=419) (c:=421)
  (single (a:=418) (compTest (x:=2) (by decide)))
  (combine (a:=419) (b:=420) (c:=421)
  (single (a:=419) (dividesTest (r:=419) witnesses20.2.2.2.1 (by decide) (by decide)))
  (single (a:=420) (compTest (x:=2) (by decide))))))
  (combine (a:=421) (b:=424) (c:=428)
  (combine (a:=421) (b:=422) (c:=424)
  (single (a:=421) (dividesTest (r:=421) witnesses20.2.2.2.2 (by decide) (by decide)))
  (combine (a:=422) (b:=423) (c:=424)
  (single (a:=422) (compTest (x:=2) (by decide)))
  (single (a:=423) (compTest (x:=3) (by decide)))))
  (combine (a:=424) (b:=426) (c:=428)
  (combine (a:=424) (b:=425) (c:=426)
  (single (a:=424) (compTest (x:=2) (by decide)))
  (single (a:=425) (compTest (x:=5) (by decide))))
  (combine (a:=426) (b:=427) (c:=428)
  (single (a:=426) (compTest (x:=2) (by decide)))
  (single (a:=427) (compTest (x:=7) (by decide))))))))
  (combine (a:=428) (b:=440) (c:=453)
  (combine (a:=428) (b:=434) (c:=440)
  (combine (a:=428) (b:=431) (c:=434)
  (combine (a:=428) (b:=429) (c:=431)
  (single (a:=428) (compTest (x:=2) (by decide)))
  (combine (a:=429) (b:=430) (c:=431)
  (single (a:=429) (compTest (x:=3) (by decide)))
  (single (a:=430) (compTest (x:=2) (by decide)))))
  (combine (a:=431) (b:=432) (c:=434)
  (single (a:=431) (dividesTest (r:=431) witnesses21.1 (by decide) (by decide)))
  (combine (a:=432) (b:=433) (c:=434)
  (single (a:=432) (compTest (x:=2) (by decide)))
  (single (a:=433) (dividesTest (r:=433) witnesses21.2.1 (by decide) (by decide))))))
  (combine (a:=434) (b:=437) (c:=440)
  (combine (a:=434) (b:=435) (c:=437)
  (single (a:=434) (compTest (x:=2) (by decide)))
  (combine (a:=435) (b:=436) (c:=437)
  (single (a:=435) (compTest (x:=3) (by decide)))
  (single (a:=436) (compTest (x:=2) (by decide)))))
  (combine (a:=437) (b:=438) (c:=440)
  (single (a:=437) (compTest (x:=19) (by decide)))
  (combine (a:=438) (b:=439) (c:=440)
  (single (a:=438) (compTest (x:=2) (by decide)))
  (single (a:=439) (dividesTest (r:=439) witnesses21.2.2.1 (by decide) (by decide)))))))
  (combine (a:=440) (b:=446) (c:=453)
  (combine (a:=440) (b:=443) (c:=446)
  (combine (a:=440) (b:=441) (c:=443)
  (single (a:=440) (compTest (x:=2) (by decide)))
  (combine (a:=441) (b:=442) (c:=443)
  (single (a:=441) (compTest (x:=3) (by decide)))
  (single (a:=442) (compTest (x:=2) (by decide)))))
  (combine (a:=443) (b:=444) (c:=446)
  (single (a:=443) (dividesTest (r:=443) witnesses21.2.2.2.1 (by decide) (by decide)))
  (combine (a:=444) (b:=445) (c:=446)
  (single (a:=444) (compTest (x:=2) (by decide)))
  (single (a:=445) (compTest (x:=5) (by decide))))))
  (combine (a:=446) (b:=449) (c:=453)
  (combine (a:=446) (b:=447) (c:=449)
  (single (a:=446) (compTest (x:=2) (by decide)))
  (combine (a:=447) (b:=448) (c:=449)
  (single (a:=447) (compTest (x:=3) (by decide)))
  (single (a:=448) (compTest (x:=2) (by decide)))))
  (combine (a:=449) (b:=451) (c:=453)
  (combine (a:=449) (b:=450) (c:=451)
  (single (a:=449) (dividesTest (r:=449) witnesses21.2.2.2.2 (by decide) (by decide)))
  (single (a:=450) (compTest (x:=2) (by decide))))
  (combine (a:=451) (b:=452) (c:=453)
  (single (a:=451) (compTest (x:=11) (by decide)))
  (single (a:=452) (compTest (x:=2) (by decide)))))))))

private theorem block453 : ∀ r, 453≤r → r<501 → Tested r :=
  (combine (a:=453) (b:=477) (c:=501)
  (combine (a:=453) (b:=465) (c:=477)
  (combine (a:=453) (b:=459) (c:=465)
  (combine (a:=453) (b:=456) (c:=459)
  (combine (a:=453) (b:=454) (c:=456)
  (single (a:=453) (compTest (x:=3) (by decide)))
  (combine (a:=454) (b:=455) (c:=456)
  (single (a:=454) (compTest (x:=2) (by decide)))
  (single (a:=455) (compTest (x:=5) (by decide)))))
  (combine (a:=456) (b:=457) (c:=459)
  (single (a:=456) (compTest (x:=2) (by decide)))
  (combine (a:=457) (b:=458) (c:=459)
  (single (a:=457) (dividesTest (r:=457) witnesses22.1 (by decide) (by decide)))
  (single (a:=458) (compTest (x:=2) (by decide))))))
  (combine (a:=459) (b:=462) (c:=465)
  (combine (a:=459) (b:=460) (c:=462)
  (single (a:=459) (compTest (x:=3) (by decide)))
  (combine (a:=460) (b:=461) (c:=462)
  (single (a:=460) (compTest (x:=2) (by decide)))
  (single (a:=461) (dividesTest (r:=461) witnesses22.2.1 (by decide) (by decide)))))
  (combine (a:=462) (b:=463) (c:=465)
  (single (a:=462) (compTest (x:=2) (by decide)))
  (combine (a:=463) (b:=464) (c:=465)
  (single (a:=463) (dividesTest (r:=463) witnesses22.2.2.1 (by decide) (by decide)))
  (single (a:=464) (compTest (x:=2) (by decide)))))))
  (combine (a:=465) (b:=471) (c:=477)
  (combine (a:=465) (b:=468) (c:=471)
  (combine (a:=465) (b:=466) (c:=468)
  (single (a:=465) (compTest (x:=3) (by decide)))
  (combine (a:=466) (b:=467) (c:=468)
  (single (a:=466) (compTest (x:=2) (by decide)))
  (single (a:=467) (dividesTest (r:=467) witnesses22.2.2.2.1 (by decide) (by decide)))))
  (combine (a:=468) (b:=469) (c:=471)
  (single (a:=468) (compTest (x:=2) (by decide)))
  (combine (a:=469) (b:=470) (c:=471)
  (single (a:=469) (compTest (x:=7) (by decide)))
  (single (a:=470) (compTest (x:=2) (by decide))))))
  (combine (a:=471) (b:=474) (c:=477)
  (combine (a:=471) (b:=472) (c:=474)
  (single (a:=471) (compTest (x:=3) (by decide)))
  (combine (a:=472) (b:=473) (c:=474)
  (single (a:=472) (compTest (x:=2) (by decide)))
  (single (a:=473) (compTest (x:=11) (by decide)))))
  (combine (a:=474) (b:=475) (c:=477)
  (single (a:=474) (compTest (x:=2) (by decide)))
  (combine (a:=475) (b:=476) (c:=477)
  (single (a:=475) (compTest (x:=5) (by decide)))
  (single (a:=476) (compTest (x:=2) (by decide))))))))
  (combine (a:=477) (b:=489) (c:=501)
  (combine (a:=477) (b:=483) (c:=489)
  (combine (a:=477) (b:=480) (c:=483)
  (combine (a:=477) (b:=478) (c:=480)
  (single (a:=477) (compTest (x:=3) (by decide)))
  (combine (a:=478) (b:=479) (c:=480)
  (single (a:=478) (compTest (x:=2) (by decide)))
  (single (a:=479) (dividesTest (r:=479) witnesses22.2.2.2.2 (by decide) (by decide)))))
  (combine (a:=480) (b:=481) (c:=483)
  (single (a:=480) (compTest (x:=2) (by decide)))
  (combine (a:=481) (b:=482) (c:=483)
  (single (a:=481) (compTest (x:=13) (by decide)))
  (single (a:=482) (compTest (x:=2) (by decide))))))
  (combine (a:=483) (b:=486) (c:=489)
  (combine (a:=483) (b:=484) (c:=486)
  (single (a:=483) (compTest (x:=3) (by decide)))
  (combine (a:=484) (b:=485) (c:=486)
  (single (a:=484) (compTest (x:=2) (by decide)))
  (single (a:=485) (compTest (x:=5) (by decide)))))
  (combine (a:=486) (b:=487) (c:=489)
  (single (a:=486) (compTest (x:=2) (by decide)))
  (combine (a:=487) (b:=488) (c:=489)
  (single (a:=487) (dividesTest (r:=487) witnesses23.1 (by decide) (by decide)))
  (single (a:=488) (compTest (x:=2) (by decide)))))))
  (combine (a:=489) (b:=495) (c:=501)
  (combine (a:=489) (b:=492) (c:=495)
  (combine (a:=489) (b:=490) (c:=492)
  (single (a:=489) (compTest (x:=3) (by decide)))
  (combine (a:=490) (b:=491) (c:=492)
  (single (a:=490) (compTest (x:=2) (by decide)))
  (single (a:=491) (dividesTest (r:=491) witnesses23.2.1 (by decide) (by decide)))))
  (combine (a:=492) (b:=493) (c:=495)
  (single (a:=492) (compTest (x:=2) (by decide)))
  (combine (a:=493) (b:=494) (c:=495)
  (single (a:=493) (compTest (x:=17) (by decide)))
  (single (a:=494) (compTest (x:=2) (by decide))))))
  (combine (a:=495) (b:=498) (c:=501)
  (combine (a:=495) (b:=496) (c:=498)
  (single (a:=495) (compTest (x:=3) (by decide)))
  (combine (a:=496) (b:=497) (c:=498)
  (single (a:=496) (compTest (x:=2) (by decide)))
  (single (a:=497) (compTest (x:=7) (by decide)))))
  (combine (a:=498) (b:=499) (c:=501)
  (single (a:=498) (compTest (x:=2) (by decide)))
  (combine (a:=499) (b:=500) (c:=501)
  (single (a:=499) (dividesTest (r:=499) witnesses23.2.2 (by decide) (by decide)))
  (single (a:=500) (compTest (x:=2) (by decide)))))))))

private theorem table : ∀ r, 3≤r → r<501 → Tested r :=
  combine block3 <| combine block53 <| combine block103 <| combine block153 <| combine block203 <| combine block253 <| combine block303 <| combine block353 <| combine block403 <| block453

/-- Every nontrivial odd powerful index is a multiple of three. Each
prime divisor r of n/3 below 501 forces a strictly larger one. -/
theorem odd_chain {n : Nat} (ho : n%2=1) (hf : Full (A n)) :
    ∃ m, n=3*m ∧ m%2=1 ∧
      ∀ r, Prime r → r∣m → r<501 → ∃ q, Prime q ∧ q∣m ∧ r<q := by
  have he : Extends 1 n := ⟨n,ho,by simp⟩
  obtain ⟨m,hm,h⟩ := force (by decide) witnesses4.2.2.2.1 he hf
  change n=3*m at h
  refine ⟨m,h,hm,?_⟩
  intro r hr hd hu
  have hro := odd_factor hm hd
  have hr1 := hr.1
  obtain ⟨q,hq,hq3,hs⟩ := table r (by omega) hu hr
  obtain ⟨k,hk⟩ := hd
  have hke : Extends (3*r) n :=
    ⟨k,odd_factor hm (by rw [hk]; exact Nat.dvd_mul_left _ _),by rw [h,hk,Nat.mul_assoc]⟩
  obtain ⟨t,_,ht⟩ := force (by omega) hs hke hf
  have heq : m=r*q*t := by
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0<3)
    rw [←h,ht]
    ac_rfl
  exact ⟨q,hs.1,by rw [heq]; exact Nat.dvd_trans (Nat.dvd_mul_left _ _) (Nat.dvd_mul_right _ _),hq⟩

theorem odd_large_prime {n : Nat} (ho : n%2=1) (hf : Full (A n)) (h3 : n≠3) :
    ∃ p, Prime p ∧ 503≤p ∧ 3*p∣n := by
  obtain ⟨m,h,hm,hchain⟩ := odd_chain ho hf
  have hmp : 1<m := by omega
  obtain ⟨r,hr,hd⟩ := prime_divisor hmp
  have aux : ∀ b p, Prime p → p∣m → m-p≤b → ∃ q, Prime q ∧ 503≤q ∧ q∣m := by
    intro b
    induction b using Nat.strongRecOn with
    | ind b ih =>
      intro p hp hpm hb
      by_cases hu : p<501
      · obtain ⟨q,hq,hqm,hgt⟩ := hchain p hp hpm hu
        have := Nat.le_of_dvd (show 0<m by omega) hqm
        exact ih (m-q) (by omega) q hq hqm (by omega)
      · have hodd := odd_factor hm hpm
        have hx : p≠501 := by
          intro he
          subst p
          rcases hp.2 3 (by decide) with h|h <;> omega
        exact ⟨p,hp,by omega,hpm⟩
  obtain ⟨p,hp,hlo,hpm⟩ := aux _ r hr hd (Nat.le_refl _)
  exact ⟨p,hp,hlo,by rw [h]; exact Nat.mul_dvd_mul (Nat.dvd_refl _) hpm⟩

theorem initial_segment {n : Nat} (hn : 0<n) (hu : n<1509) :
    Full (A n) ↔ n=3 := by
  constructor
  · intro hf
    by_cases he : 2∣n
    · have := even_exclusion hn he hf
      omega
    by_cases h : n=3
    · exact h
    obtain ⟨p,hp,hl,hd⟩ := odd_large_prime (by omega) hf h
    have := Nat.le_of_dvd hn hd
    omega
  · intro h
    subst n
    intro p hp hd
    change p∣3*3 at hd
    have h3 : p∣3 := by
      by_cases he : p∣3
      · exact he
      · exact (cop hp he).dvd_of_dvd_mul_left hd
    have := hp.1
    have := Nat.le_of_dvd (by decide : 0<3) h3
    have he : p=3 := by
      by_cases h2 : p=2
      · subst p; omega
      · omega
    subst p
    decide

#print axioms lifting
#print axioms force
#print axioms path_forces
#print axioms completion
#print axioms unique_stop
#print axioms gcd_closed
#print axioms seed_criterion
#print axioms even_layers
#print axioms even_exclusion
#print axioms odd_large_prime
#print axioms initial_segment

end Contribution.PlusClosure
