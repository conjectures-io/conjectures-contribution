import Init

/-!
# Forced digit transitions for the one-two variant of Erdős 406

The least significant digit is at position zero. A window of value 5
reads 12 in ordinary ternary notation, and 7 reads 21.
-/
namespace Contribution.TernaryTransitions

def Clean (x : Nat) := ∀ i : Nat, 3^i ≤ x → x / 3^i % 3 ≠ 0
def Window (x r : Nat) := ∃ i : Nat, x / 3^i % 9 = r

theorem tail {x : Nat} (h : Clean x) : Clean (x/3) := by
  intro i hi
  have hpow : 3^(i+1) = 3^i * 3 := Nat.pow_succ _ _
  have hb : 3^(i+1) ≤ x := by
    rw [hpow]
    exact (Nat.le_div_iff_mul_le (by decide : 0 < 3)).mp hi
  rw [Nat.div_div_eq_div_mul,Nat.mul_comm,← hpow]
  exact h _ hb

theorem nz {x : Nat} (h : Clean x) (hp : 0 < x) : x%3 ≠ 0 := by
  simpa using h 0 (by rw [Nat.pow_zero]; omega)

theorem prepend {x r : Nat} (h : Window (x/3) r) : Window x r := by
  obtain ⟨i,h⟩ := h
  rw [Nat.div_div_eq_div_mul,Nat.mul_comm,← Nat.pow_succ] at h
  exact ⟨i+1,h⟩

/-- A terminal run of the low digit must continue up to the leading digit
if the indicated change is forbidden. -/
theorem constant_run {x d : Nat} (hd : d=1 ∨ d=2) (h : Clean x)
    (lo : x%3 = d) (hw : ¬ Window x (d+3*(3-d))) :
    ∃ m : Nat, 2*x+d = d*3^m := by
  induction x using Nat.strongRecOn with
  | ind x ih =>
    by_cases hz : x/3=0
    · exact ⟨1,by rcases hd with rfl|rfl <;> omega⟩
    have ht := tail h
    have hv := nz ht (by omega)
    have hs : x%9 ≠ d+3*(3-d) := fun he => hw ⟨0,by simpa using he⟩
    have hl : x/3%3=d := by rcases hd with rfl|rfl <;> omega
    obtain ⟨m,hm⟩ := ih (x/3) (by omega) ht hl (fun hw' => hw (prepend hw'))
    refine ⟨m+1,?_⟩
    rw [Nat.pow_succ,← Nat.mul_assoc]
    omega

/-- Missing 12 forces a high run of twos and a low run of ones. -/
theorem shape12 {x : Nat} (h : Clean x) (hw : ¬ Window x 5) :
    ∃ m k : Nat, k ≤ m ∧ 2*x+3^k+1 = 2*3^m := by
  induction x using Nat.strongRecOn with
  | ind x ih =>
    by_cases hz : x=0
    · exact ⟨0,0,by decide,by simp [hz]⟩
    have hl := nz h (by omega)
    by_cases hd : x%3=2
    · obtain ⟨m,hm⟩ := constant_run (Or.inr rfl) h hd hw
      exact ⟨m,0,Nat.zero_le _,by rw [Nat.pow_zero]; omega⟩
    obtain ⟨m,k,hle,hm⟩ := ih (x/3) (by omega) (tail h) (fun hw' => hw (prepend hw'))
    exact ⟨m+1,k+1,by omega,by rw [Nat.pow_succ,Nat.pow_succ]; omega⟩

/-- Missing 21 forces a high run of ones and a low run of twos. -/
theorem shape21 {x : Nat} (h : Clean x) (hw : ¬ Window x 7) :
    ∃ m k : Nat, k ≤ m ∧ 2*x+2 = 3^m+3^k := by
  induction x using Nat.strongRecOn with
  | ind x ih =>
    by_cases hz : x=0
    · exact ⟨0,0,by decide,by simp [hz]⟩
    have hl := nz h (by omega)
    by_cases hd : x%3=1
    · obtain ⟨m,hm⟩ := constant_run (Or.inl rfl) h hd hw
      exact ⟨m,0,Nat.zero_le _,by rw [Nat.pow_zero]; omega⟩
    obtain ⟨m,k,hle,hm⟩ := ih (x/3) (by omega) (tail h) (fun hw' => hw (prepend hw'))
    exact ⟨m+1,k+1,by omega,by rw [Nat.pow_succ,Nat.pow_succ]; omega⟩

private theorem periodic {a d t : Nat} (hd : 1 < d) (h : a^t%d=1) (n : Nat) :
    a^n%d = a^(n%t)%d := by
  calc
    _ = a^(n%t+t*(n/t))%d := by rw [Nat.mod_add_div]
    _ = _ := by
      rw [Nat.pow_add,Nat.pow_mul,Nat.mul_mod,Nat.pow_mod (a^t),h,Nat.one_pow]
      rw [Nat.mod_eq_of_lt hd,Nat.mul_one,Nat.mod_mod]

private theorem power16 {n : Nat} (hn : 4 ≤ n) : 2^n%16=0 := by
  have ht : 2^n = 16 * 2^(n-4) := by
    rw [show 16 = 2^4 by decide,← Nat.pow_add,Nat.add_sub_of_le hn]
  rw [ht,Nat.mul_mod_right]

private theorem residues (m : Nat) :
    (m%2=0 ∧ 3^m%8=1 ∧ (3^m%16=1 → 3^m%5=1)) ∨
    (m%2=1 ∧ 3^m%8=3) := by
  have ht : ∀ i : Fin 4,
      (i.val%2=0 ∧ 3^i.val%8=1 ∧ (3^i.val%16=1 → 3^i.val%5=1)) ∨
      (i.val%2=1 ∧ 3^i.val%8=3) := by decide +kernel
  rw [periodic (t:=4) (by decide : 1 < 8) (by decide : 3^4%8=1),periodic (t:=4) (by decide : 1 < 16) (by decide : 3^4%16=1),
      periodic (t:=4) (by decide : 1 < 5) (by decide : 3^4%5=1),← Nat.mod_mod_of_dvd m (by decide : 2 ∣ 4)]
  exact ht ⟨m%4,Nat.mod_lt _ (by decide)⟩

private theorem nonzero5 (n : Nat) : 2^n%5 ≠ 0 := by
  rw [periodic (t:=4) (by decide : 1 < 5) (by decide : 2^4%5=1)]
  exact (by decide +kernel : ∀ i : Fin 4, 2^i.val%5 ≠ 0) ⟨n%4,Nat.mod_lt _ (by decide)⟩

/-- The only relevant class for the exponent modulo 18 is 9. -/
theorem transfer (n : Nat) (h : (2^n+1)%27=0) : (2^n+1)%19=0 := by
  have ht : ∀ i : Fin 18, (2^i.val%27+1)%27=0 → (2^i.val%19+1)%19=0 := by
    decide +kernel
  rw [Nat.add_mod,periodic (t:=18) (by decide : 1 < 27) (by decide : 2^18%27=1)] at h
  rw [Nat.add_mod,periodic (t:=18) (by decide : 1 < 19) (by decide : 2^18%19=1)]
  exact ht ⟨n%18,Nat.mod_lt _ (by decide)⟩ h

private theorem square19 {m k : Nat} (hm : m%2=0) (hk : k%2=0) :
    (3^m%19 + 3^k%19)%19 ≠ 0 ∧ 3^k%19 ≠ (2*(3^m%19))%19 := by
  have ht : ∀ i j : Fin 18, i.val%2=0 → j.val%2=0 →
      (3^i.val%19 + 3^j.val%19)%19 ≠ 0 ∧ 3^j.val%19 ≠ (2*(3^i.val%19))%19 := by
    decide +kernel
  rw [periodic (t:=18) (by decide : 1 < 19) (by decide : 3^18%19=1),periodic (t:=18) (by decide : 1 < 19) (by decide : 3^18%19=1) k]
  exact ht ⟨m%18,Nat.mod_lt _ (by decide)⟩ ⟨k%18,Nat.mod_lt _ (by decide)⟩
    ((Nat.mod_mod_of_dvd m (by decide : 2 ∣ 18)).trans hm)
    ((Nat.mod_mod_of_dvd k (by decide : 2 ∣ 18)).trans hk)

private theorem no_unit {n m : Nat} (hn : 4 ≤ n) (h : 2^n+1=3^m) : False := by
  have hu := power16 hn
  have hz := nonzero5 n
  rcases residues m with ⟨_,_,he⟩|⟨_,_⟩
  · have := he (by omega)
    omega
  · omega

private theorem div27 {k : Nat} (hk : 3 ≤ k) : 3^k%27=0 := by
  have ht : 3^k = 27 * 3^(k-3) := by
    rw [show 27 = 3^3 by decide,← Nat.pow_add,Nat.add_sub_of_le hk]
  rw [ht,Nat.mul_mod_right]

private theorem square_gap {n m : Nat} (hn : 4 ≤ n) (hm : m%2=0)
    (h : 2^(n+1) = 3^m+7) (hp : 2^(n+1)%3=1) : False := by
  rw [periodic (t:=2) (by decide : 1 < 3) (by decide : 2^2%3=1)] at hp
  have he : (n+1)%2 = 0 := by
    rcases Nat.mod_two_eq_zero_or_one (n+1) with h0|h1
    · exact h0
    · rw [h1] at hp
      contradiction
  let a := 2^((n+1)/2)
  let b := 3^(m/2)
  have hsq : a^2 = b^2+7 := by
    unfold a b
    rw [← Nat.pow_mul,← Nat.pow_mul,show (n+1)/2*2=n+1 by omega,show m/2*2=m by omega,h]
  have hh : b < a := by
    apply Nat.lt_of_not_ge
    intro hl
    have := Nat.pow_le_pow_left hl 2
    omega
  have hdiff : 7 < a+b := by
    have ht : 8 ≤ a := Nat.pow_le_pow_right (by decide : 0 < 2)
      (show 3 ≤ (n+1)/2 from by omega)
    exact Nat.lt_of_lt_of_le (show 7 < a from ht) (Nat.le_add_right _ _)
  have hc := Nat.mul_le_mul_right (a+b) (show b+1 ≤ a from hh)
  rw [Nat.add_mul,Nat.one_mul,Nat.mul_add b,Nat.mul_add a,Nat.mul_comm b a,
      ← Nat.pow_two,← Nat.pow_two] at hc
  omega

theorem no_shape12 {n m k : Nat} (hn : 4 ≤ n) (hkm : k ≤ m)
    (h : 2*2^n+3^k+1=2*3^m) : False := by
  have hn16 := power16 hn
  have he : m%2=0 ∧ k%2=0 := by
    rcases residues m with ⟨_,_,_⟩|⟨_,_⟩ <;>
      rcases residues k with ⟨_,_,_⟩|⟨_,_⟩ <;> omega
  by_cases h0 : k=0
  · rw [h0,Nat.pow_zero] at h
    exact no_unit hn (m:=m) (by omega)
  by_cases h2 : k=2
  · rw [h2,show 3^2=9 by decide] at h
    rcases residues m with ⟨_,_,_⟩|⟨_,_⟩ <;> omega
  have hm := div27 (k:=m) (by omega)
  have hk := div27 (k:=k) (by omega)
  have ht := transfer (n+1) (by rw [Nat.pow_succ]; omega)
  rw [Nat.pow_succ] at ht
  have := (square19 he.1 he.2).2
  omega

theorem no_shape21 {n m k : Nat} (hn : 4 ≤ n) (hkm : k ≤ m)
    (h : 2*2^n+2 = 3^m+3^k) : False := by
  have hn16 := power16 hn
  have he : m%2=0 ∧ k%2=0 := by
    rcases residues m with ⟨_,_,_⟩|⟨_,_⟩ <;>
      rcases residues k with ⟨_,_,_⟩|⟨_,_⟩ <;> omega
  by_cases h0 : k=0
  · rw [h0,Nat.pow_zero] at h
    exact no_unit (n:=n+1) (m:=m) (by omega) (by rw [Nat.pow_succ]; omega)
  by_cases h2 : k=2
  · rw [h2,show 3^2=9 by decide] at h
    have ht : 3^m%3=0 := by
      rw [show m=m-1+1 by omega,Nat.pow_succ,Nat.mul_mod_left]
    exact square_gap hn he.1 (by rw [Nat.pow_succ]; omega) (by rw [Nat.pow_succ]; omega)
  have hm := div27 (k:=m) (by omega)
  have hk := div27 (k:=k) (by omega)
  have ht := transfer n (by omega)
  have := (square19 he.1 he.2).1
  omega

/-- Both ternary patterns are forced, starting already at exponent four. -/
theorem transitions {n : Nat} (hn : 4 ≤ n) (h : Clean (2^n)) :
    Window (2^n) 5 ∧ Window (2^n) 7 := by
  constructor
  · apply Classical.byContradiction
    intro hw
    obtain ⟨m,k,hkm,he⟩ := shape12 h hw
    exact no_shape12 hn hkm he
  · apply Classical.byContradiction
    intro hw
    obtain ⟨m,k,hkm,he⟩ := shape21 h hw
    exact no_shape21 hn hkm he

/-- A window 12 leaves a zero at its high position after doubling,
irrespective of the incoming carry from below. -/
theorem double_zero {x i : Nat} (hw : x / 3^i % 9 = 5) :
    3^(i+1) ≤ 2*x ∧ 2*x / 3^(i+1) % 3 = 0 := by
  have hp : 0 < 3^i := Nat.pow_pos (by decide)
  have hl : 2*(x / 3^i) ≤ 2*x / 3^i := by
    rw [Nat.le_div_iff_mul_le hp,Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)
  have hu : 2*x / 3^i < 2*(x / 3^i+1) := by
    rw [Nat.div_lt_iff_lt_mul hp,Nat.mul_assoc]
    exact Nat.mul_lt_mul_of_pos_left
      ((Nat.div_lt_iff_lt_mul hp).mp (Nat.lt_succ_self _)) (by decide)
  rw [Nat.pow_succ,← Nat.div_div_eq_div_mul]
  constructor
  · rw [Nat.mul_comm,← Nat.le_div_iff_mul_le hp]
    omega
  · omega

theorem isolated {n : Nat} (hn : 4 ≤ n) (h : Clean (2^n)) :
    ¬ Clean (2^(n+1)) := by
  obtain ⟨i,hi⟩ := (transitions hn h).1
  obtain ⟨ha,hb⟩ := double_zero hi
  rw [Nat.pow_succ,Nat.mul_comm]
  exact fun hc => hc (i+1) ha hb

/- Count the exponents surviving a low-digit test in any interval. -/
def stride (m : Nat) := 2*3^m

theorem lift (m : Nat) :
    ∃ c : Nat, c%3=1 ∧ 2^(stride m) = 1 + 3^(m+1)*c := by
  induction m with
  | zero => exact ⟨1,by decide,by decide⟩
  | succ m ih =>
    obtain ⟨c,hc,h⟩ := ih
    let u := 3^m*c
    refine ⟨c*(1+3*u+3*u^2),?_,?_⟩
    · rw [Nat.mul_mod,hc,Nat.one_mul]; omega
    · have he : stride (m+1)=stride m*3 := by
        unfold stride
        rw [Nat.pow_succ,Nat.mul_assoc]
      rw [he,Nat.pow_mul,h,Nat.pow_succ 3 (m+1),Nat.pow_succ' (m:=3) (n:=m)]
      unfold u
      grind

private theorem unit3 (n : Nat) : 2^n%3 ≠ 0 := by
  induction n with
  | zero => decide
  | succ n ih => rw [Nat.pow_succ]; omega


/-- Consecutive lifts preserve all low digits and advance the new one
by the same nonzero amount modulo three. -/
theorem shift (m n : Nat) :
    2^(n+stride m) % 3^(m+1) = 2^n % 3^(m+1) ∧
    2^(n+stride m) / 3^(m+1) % 3 = (2^n / 3^(m+1) + 2^n % 3) % 3 := by
  obtain ⟨c,hc,h⟩ := lift m
  have he : 2^(n+stride m) = 2^n + 3^(m+1)*(2^n*c) := by
    rw [Nat.pow_add,h]
    grind
  rw [he,Nat.add_mul_mod_self_left,Nat.add_mul_div_left _ _ (Nat.pow_pos (by decide : 0<3))]
  constructor
  · rfl
  · rw [Nat.add_mod,Nat.mul_mod,hc,Nat.mul_one,Nat.mod_mod]
    omega

def pass (m n : Nat) : Nat :=
  match m with
  | 0 => 1
  | i+1 => if 2^n / 3^i % 3 = 0 then 0 else pass i n

theorem pass_spec (m n : Nat) :
    pass m n = 1 ↔ ∀ i, i < m → 2^n / 3^i % 3 ≠ 0 := by
  induction m with
  | zero => simp [pass]
  | succ m ih =>
    rw [pass]
    split
    · rename_i he
      exact ⟨by intro h; contradiction, fun h => False.elim (h m (by omega) he)⟩
    · rename_i he
      rw [ih]
      constructor
      · intro h i hi
        by_cases heq : i=m
        · exact heq.symm ▸ he
        · exact h i (by omega)
      · exact fun h i hi => h i (by omega)

private theorem same {m a b : Nat} (h : 2^a%3^m=2^b%3^m) :
    pass m a = pass m b := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have h' : 2^a%3^m=2^b%3^m := by
      have hd := Nat.pow_dvd_pow 3 (Nat.le_succ m)
      rw [← Nat.mod_mod_of_dvd _ hd,h,Nat.mod_mod_of_dvd _ hd]
    rw [Nat.pow_succ] at h
    have he := congrArg (fun x : Nat => x / 3^m) h
    simp only [Nat.mod_mul_right_div_self] at he
    simp only [pass,he,ih h']

theorem two_of_three (m n : Nat) :
    pass (m+2) n + pass (m+2) (n+stride m) + pass (m+2) (n+stride m+stride m)
    = 2*pass (m+1) n := by
  obtain ⟨h1,e1⟩ := shift m n
  obtain ⟨h2,e2⟩ := shift m (n+stride m)
  have ht : 2^(n+stride m)%3 = 2^n%3 := by
    have hd : 3 ∣ 3^(m+1) := by rw [Nat.pow_succ]; exact Nat.dvd_mul_left _ _
    rw [← Nat.mod_mod_of_dvd _ hd,h1,Nat.mod_mod_of_dvd _ hd]
  rw [ht,Nat.add_mod _ (2^n%3),Nat.mod_mod,e1] at e2
  have aux : ∀ x y v : Nat, y%3 ≠ 0 →
      (if x%3=0 then 0 else v) + (if (x+y%3)%3=0 then 0 else v) +
      (if ((x+y%3)%3+y%3)%3=0 then 0 else v) = 2*v := by
    intro x y v hy
    have hx : x%3=0 ∨ x%3=1 ∨ x%3=2 := by omega
    have hz : y%3=1 ∨ y%3=2 := by omega
    rw [Nat.add_mod x (y%3),Nat.mod_mod]
    rcases hx with h|h|h <;> rcases hz with h'|h' <;> simp [h,h',Nat.two_mul]
  have hp : ∀ a, pass (m+2) a = if 2^a / 3^(m+1) % 3 = 0 then 0 else pass (m+1) a :=
    fun _ => rfl
  rw [hp,hp,hp,e1,e2,same h2,same h1]
  exact aux _ _ _ (unit3 n)

def hits (m a : Nat) : Nat → Nat
  | 0 => 0
  | t+1 => hits m a t + pass m (a+t)

private theorem join_hits (m a t s : Nat) :
    hits m a (t+s) = hits m a t + hits m (a+t) s := by
  induction s with
  | zero => simp [hits]
  | succ s ih =>
    rw [← Nat.add_assoc t s 1,hits,ih,hits,Nat.add_assoc a t s,Nat.add_assoc]

theorem lifted_hits (m a t : Nat) :
    hits (m+2) a t + hits (m+2) (a+stride m) t + hits (m+2) (a+stride m+stride m) t
    = 2 * hits (m+1) a t := by
  induction t with
  | zero => simp [hits]
  | succ t ih =>
    have h := two_of_three m (a+t)
    rw [show a+t+stride m+stride m=a+stride m+stride m+t by omega,
        show a+t+stride m=a+stride m+t by omega] at h
    simp only [hits]
    omega

/-- Every interval of length 2 * 3^m has exactly 2^(m+1) exponents
that pass the test on the lowest m+1 ternary digits. -/
theorem exact_hits (m a : Nat) : hits (m+1) a (stride m) = 2^(m+1) := by
  induction m with
  | zero =>
    have hab := unit3 (a+1)
    simp [stride,hits,pass,unit3 a,hab]
  | succ m ih =>
    have hs : stride (m+1) = stride m + (stride m + stride m) := by
      unfold stride
      rw [Nat.pow_succ]
      omega
    have hl := lifted_hits m a (stride m)
    rw [hs,join_hits,join_hits,← Nat.add_assoc,hl,ih,Nat.pow_succ 2 (m+1),Nat.mul_comm]

/-- Actual zero-free powers, with no implicit leading zero test. -/
noncomputable def weight (n : Nat) : Nat := by
  classical
  exact if Clean (2^n) then 1 else 0

noncomputable def actual (a : Nat) : Nat → Nat
  | 0 => 0
  | t+1 => actual a t + weight (a+t)

theorem passes {m n : Nat} (hn : 2*m ≤ n) (hc : Clean (2^n)) :
    pass (m+1) n = 1 := by
  apply (pass_spec _ _).mpr
  intro i hi
  apply hc
  have hb : 3^m ≤ 2^(2*m) := by
    rw [Nat.pow_mul]
    exact Nat.pow_le_pow_left (by decide) _
  exact Nat.le_trans (Nat.pow_le_pow_right (by decide) (show i ≤ m by omega))
    (Nat.le_trans hb (Nat.pow_le_pow_right (by decide) hn))

theorem compare_counts (m a t : Nat) :
    actual a t + (2*m-(a+t)) ≤ hits (m+1) a t + (2*m-a) := by
  induction t with
  | zero => simp [hits,actual]
  | succ t ih =>
    rw [actual,hits,weight]
    split
    · rename_i hc
      by_cases he : 2*m ≤ a+t
      · have := passes he hc
        omega
      · omega
    · omega

/-- Upper bound including the shorter powers at the beginning of the interval. -/
theorem actual_bound (m a : Nat) :
    actual a (stride m) ≤ 2^(m+1) + (2*m-a) := by
  have h := compare_counts m a (stride m)
  rw [exact_hits] at h
  omega

/-- The full candidate test gives both digit witnesses as well as isolation. -/
theorem candidate {n : Nat} (hn : 16 ≤ n) (hc : Clean (2^n)) :
    Window (2^n) 5 ∧ Window (2^n) 7 ∧ ¬ Clean (2^(n-1)) ∧ ¬ Clean (2^(n+1)) ∧
    ∀ m, 2*m ≤ n → pass (m+1) n = 1 := by
  obtain ⟨h5,h7⟩ := transitions (by omega) hc
  refine ⟨h5,h7,?_,isolated (by omega) hc,fun _ hm => passes hm hc⟩
  intro hp
  have hi := isolated (by omega) hp
  rw [Nat.sub_add_cancel (by omega : 1 ≤ n)] at hi
  exact hi hc

/-- A large finite interval illustrating the general bound. -/
theorem sample_bound (a : Nat) (ha : 38 ≤ a) :
    actual a 2324522934 ≤ 1048576 := by
  have ht := actual_bound 19 a
  rw [Nat.sub_eq_zero_of_le (by omega : 2*19 ≤ a),Nat.add_zero] at ht
  exact ht

end Contribution.TernaryTransitions

#print axioms Contribution.TernaryTransitions.transitions
#print axioms Contribution.TernaryTransitions.candidate
#print axioms Contribution.TernaryTransitions.two_of_three
#print axioms Contribution.TernaryTransitions.exact_hits
#print axioms Contribution.TernaryTransitions.actual_bound
#print axioms Contribution.TernaryTransitions.sample_bound
