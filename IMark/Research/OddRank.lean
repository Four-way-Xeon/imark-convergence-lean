import IMark.Research.OddPulse

/-!
# A rank for eliminating predicted even zeros

For odd steps split modulo three, normalize one unit step to one
modulo 108. In the twelve remaining cases a small rank decreases
when a putative predicted even zero is traced two subtractions back.
The finite table supplies only the ranks. Lean verifies the local
decrease for every admissible residue, as well as the normalization.
-/

namespace IMark.Long.OddPulse

def Good (u v : Nat) : Prop :=
  ¬ 4 ∣ u+v ∧ ¬ 9 ∣ u+v ∧ ¬ 9 ∣ 3*u+v ∧ ¬ 9 ∣ u+3*v

/-- Nonmultiples of three, or numbers divisible by nine but not by
twenty-seven. -/
def Level (n : Nat) : Prop := ¬ 3 ∣ n ∨ (9 ∣ n ∧ ¬ 27 ∣ n)

def Open (n : Nat) : Prop := ¬ 2 ∣ n ∧ Level n

def Shut (n : Nat) : Prop := 2 ∣ n ∧ ¬ 4 ∣ n ∧ Level n

instance (u v : Nat) : Decidable (Good u v) := by unfold Good; infer_instance
instance (n : Nat) : Decidable (Level n) := by unfold Level; infer_instance
instance (n : Nat) : Decidable (Open n) := by unfold Open; infer_instance
instance (n : Nat) : Decidable (Shut n) := by unfold Shut; infer_instance

/-- One predecessor is open, and both of its own predecessors have
strictly smaller rank. -/
def Ranking (u v : Nat) (R : Nat → Nat) : Prop :=
  (∀ n, R n ≤ 11) ∧ ∀ n, 2*u ≤ n → 2*v ≤ n → 2 ∣ n → ¬ Shut n →
    ∃ p, (p = u ∨ p = v) ∧ Open (n-p) ∧ R (n-p-u) < R n ∧ R (n-p-v) < R n

namespace RankTable

/-- Four bits for each of the even residues, least significant first. -/
private def row : Nat → Nat
  | 5 => 0x012101010b0b0ba909018107076505054303032101010505054303
  | 9 => 0x012101010701016501014301012501014301012101010501014301
  | 21 => 0x018701010301016501012301014301012101012301010901012101
  | 29 => 0x05410b0105070321030ba105076501032109054305010b01098703
  | 41 => 0x012107010b0505430903210107650b0543030187010105050ba903
  | 45 => 0x014301010701014301012101012501016501012101010501014301
  | 57 => 0x012301010501012101012701014301012101014301010301016501
  | 65 => 0x0ba10501050109870305410b016501032109054305010b07032103
  | 77 => 0x098101010b050543090121010765050ba90301210701050b054303
  | 81 => 0x012101010b0101430101210101650101430101870101050101a901
  | 93 => 0x012301010301012101014301016501018701012901010301012101
  | 101 => 0x0541050105010321030541050165070987090ba90b010b01032103
  | _ => 0

private def score (y r : Nat) := (row y >>> (4*(r/2)))%16

private def Down (y r p : Nat) : Prop :=
  Open ((r+108-p)%108) ∧ score y ((r+216-p-1)%108) < score y r ∧
  score y ((r+216-p-y)%108) < score y r

private instance (y r p : Nat) : Decidable (Down y r p) := by unfold Down; infer_instance

set_option synthInstance.maxSize 256 in
private theorem checked : ∀ y : Fin 108, y.val%2 = 1 → y.val%3 ≠ 1 → Good 1 y.val →
    ∀ j : Fin 54, score y.val (2*j.val) ≤ 11 ∧
      (¬ Shut (2*j.val) → Down y.val (2*j.val) 1 ∨ Down y.val (2*j.val) y.val) := by
  decide +kernel

variable {i s t y n a b d : Nat}

private theorem inverse (odd : s%2 = 1) (unit : ¬ 3 ∣ s) : ∃ i, (i*s)%108 = 1 := by
  have small : ∀ z : Fin 108, z.val%2 = 1 → ¬ 3 ∣ z.val →
      (z.val^17*z.val)%108 = 1 := by decide +kernel
  have t := small ⟨s%108,by omega⟩ (by simp only; omega) (by simp only; omega)
  refine ⟨(s%108)^17,?_⟩
  simpa only [Nat.mul_mod ((s%108)^17) s,Nat.mul_mod ((s%108)^17) (s%108),
    Nat.mod_mod] using t

private theorem invert (inv : (i*s)%108 = 1) (e : (i*n)%108 = a) :
    (s*a)%108 = n%108 := by
  rw [← e,Nat.mul_mod s (i*n%108),Nat.mod_mod,← Nat.mul_mod,
      ← Nat.mul_assoc,Nat.mul_comm s i,Nat.mul_mod (i*s),inv,Nat.one_mul,Nat.mod_mod]

private theorem reflect (inv : (i*s)%108 = 1) (hd : d ∣ 108)
    (e : (i*n)%108 = a%108) : d ∣ n ↔ d ∣ a := by
  have same {x y : Nat} (eq : x%108 = y%108) (hx : d ∣ x) : d ∣ y := by
    rw [Nat.dvd_iff_mod_eq_zero,← Nat.mod_mod_of_dvd y hd,← eq,
        Nat.mod_mod_of_dvd x hd,Nat.mod_eq_zero_of_dvd hx]
  constructor
  · intro dn
    exact same e (Nat.dvd_mul_left_of_dvd dn i)
  intro da
  exact same (invert inv e) (Nat.dvd_mul_left_of_dvd
    (same (Nat.mod_mod a 108).symm da) s)

private theorem normalized (inv : (i*s)%108 = 1) (e : (i*t)%108 = y)
    (odd : t%2 = 1) (sep : s%3 ≠ t%3) (good : Good s t) :
    y%2 = 1 ∧ y%3 ≠ 1 ∧ Good 1 y := by
  have back := invert inv e
  have sy : (s*y)%3 = t%3 := by omega
  rw [Nat.mul_mod] at sy
  have uy := reflect inv (by decide : 2 ∣ 108) (e.trans (Nat.mod_eq_of_lt
    (show y < 108 by omega)).symm)
  have sum : (i*(s+t))%108 = (1+y)%108 := by
    rw [Nat.mul_add,Nat.add_mod,inv,e]
  have left : (i*(3*s+t))%108 = (3*1+y)%108 := by
    rw [Nat.mul_add,Nat.mul_left_comm i 3,Nat.add_mod,Nat.mul_mod 3,inv,e]
  have right : (i*(s+3*t))%108 = (1+3*y)%108 := by
    rw [Nat.mul_add,Nat.mul_left_comm i 3,Nat.add_mod,Nat.mul_mod 3,inv,e]
    omega
  refine ⟨by omega,?_,?_⟩
  · intro h
    rw [h,Nat.mul_one,Nat.mod_mod] at sy
    contradiction
  unfold Good at *
  rw [← reflect inv (by decide : 4 ∣ 108) sum,← reflect inv (by decide : 9 ∣ 108) sum,
      ← reflect inv (by decide : 9 ∣ 108) left,← reflect inv (by decide : 9 ∣ 108) right]
  exact good

private theorem sub {p : Nat} (e : (i*n)%108 = a) (f : (i*p)%108 = b) (hp : p ≤ n) :
    (i*(n-p))%108 = (a+108-b)%108 := by
  have l : a < 108 := by omega
  have r : b < 108 := by omega
  have eq : (i*((n-p)+p))%108 = a := by rwa [Nat.sub_add_cancel hp]
  rw [Nat.mul_add,Nat.add_mod,f] at eq
  omega

private theorem forward (inv : (i*s)%108 = 1) (e : (i*n)%108 = a%108) :
    (Open n ↔ Open a) ∧ (Shut n ↔ Shut a) := by
  unfold Open Shut Level
  rw [reflect inv (by decide : 2 ∣ 108) e,reflect inv (by decide : 3 ∣ 108) e,
      reflect inv (by decide : 4 ∣ 108) e,reflect inv (by decide : 9 ∣ 108) e,
      reflect inv (by decide : 27 ∣ 108) e]
  simp

private theorem oriented (odd : s%2 = 1) (other : t%2 = 1) (unit : ¬ 3 ∣ s)
    (sep : s%3 ≠ t%3) (good : Good s t) : ∃ R, Ranking s t R := by
  obtain ⟨i,inv⟩ := inverse odd unit
  let y := (i*t)%108
  have eq : (i*t)%108 = y := rfl
  have hy : y < 108 := Nat.mod_lt _ (by decide)
  obtain ⟨oy,sy,gy⟩ := normalized inv eq other sep good
  let R := fun n => if 2 ∣ n then score y ((i*n)%108) else 0
  have use (n : Nat) (he : 2 ∣ n) :
      score y ((i*n)%108) ≤ 11 ∧
      (¬ Shut ((i*n)%108) → Down y ((i*n)%108) 1 ∨ Down y ((i*n)%108) y) := by
    have hn : 2 ∣ i*n := Nat.dvd_mul_left_of_dvd he i
    have h := checked ⟨y,hy⟩ oy sy gy ⟨(i*n%108)/2,by omega⟩
    simpa only [show 2*(i*n%108/2) = i*n%108 by omega] using h
  refine ⟨R,?_,?_⟩
  · intro n
    unfold R
    split
    · exact (use _ (by assumption)).1
    decide
  intro n hn ht he ns
  have tr : (i*n)%108 = ((i*n)%108)%108 := (Nat.mod_mod _ _).symm
  have now := (use n he).2 (fun h => ns ((forward inv tr).2.mpr h))
  have recover (p b : Nat) (which : p = s ∨ p = t)
      (eb : (i*p)%108 = b) (down : Down y (i*n%108) b) :
      Open (n-p) ∧ R (n-p-s) < R n ∧ R (n-p-t) < R n := by
    have first := sub (n := n) rfl eb (by omega)
    have step (q z : Nat) (w : q=s ∨ q=t) (f : (i*q)%108 = z) :
        R (n-p-q) = score y ((i*n%108+216-b-z)%108) := by
      have e := sub first f (by omega)
      have hb : b < 108 := by omega
      have hz : z < 108 := by omega
      unfold R
      rw [ite_eq_left (show 2 ∣ n-p-q by omega),e]
      congr 1
      omega
    refine ⟨(forward inv (first.trans (Nat.mod_mod _ _).symm)).1.mpr down.1,?_⟩
    rw [step s 1 (.inl rfl) inv,step t y (.inr rfl) eq,show R n = score y (i*n%108) by
      unfold R; rw [ite_eq_left he]]
    exact down.2
  rcases now with h|h
  · exact ⟨s,.inl rfl,recover s 1 (.inl rfl) inv h⟩
  exact ⟨t,.inr rfl,recover t y (.inr rfl) eq h⟩

end RankTable

theorem ranking {u v : Nat} (g : Split u v) (good : Good u v) : ∃ R, Ranking u v R := by
  obtain ⟨_,_,ou,ov,sep⟩ := g
  by_cases h : 3 ∣ u
  · have swap : Good v u := by unfold Good at *; omega
    obtain ⟨R,sz,step⟩ := RankTable.oriented ov ou (by omega) (Ne.symm sep) swap
    refine ⟨R,sz,?_⟩
    intro n a b e ns
    obtain ⟨p,w,x,y,z⟩ := step n b a e ns
    exact ⟨p,w.symm,x,z,y⟩
  exact RankTable.oriented ou ov h sep good

end IMark.Long.OddPulse
