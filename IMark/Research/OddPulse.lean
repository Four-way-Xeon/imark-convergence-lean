import IMark.Research.EvenScaleParity

/-!
# Two alternating increments for split odd steps

If the two odd steps differ modulo three, a uniform bound forces
a simple late outcome on even heaps and on odd nonmultiples of three.
An incorrect zero can then advance by s+t, followed by 2s. The
omitted subtraction at the second stage is blocked by an exact
third. The two-stage pattern repeats if 36 divides 3s+t.
-/

namespace IMark.Long.OddPulse

open Tracks

variable {u v c a n m s t : Nat} {f : Nat → Nat}

structure Split (u v : Nat) : Prop where
  pos : 0 < u
  lt : u < v
  odd₁ : u%2 = 1
  odd₂ : v%2 = 1
  sep : u%3 ≠ v%3

theorem pattern (g : Split u v) (ha : v ≤ a) (hn : a ≤ n) :
    (2 ∣ n → EvenScaleParity.trace u v 1 a 1 n ≠ 0) ∧
    (¬ 2 ∣ n → ¬ 3 ∣ n → EvenScaleParity.trace u v 1 a 1 n = 0) := by
  obtain ⟨hu,hv,ou,ov,sep⟩ := g
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h : a+v ≤ n
    · have walk := (EvenScaleParity.legal hu hv ha 1 1).1
      have lu := ih (n-u) (by omega) (by omega)
      have lv := ih (n-v) (by omega) (by omega)
      constructor
      · intro e z
        have zz := (zero_iff walk h).mp z
        by_cases d : 3 ∣ n-u
        · exact zz.1 (lv.2 (by omega) (by omega))
        exact zz.2.1 (lu.2 (by omega) d)
      intro odd nd
      exact (zero_iff walk h).mpr ⟨lv.1 (by omega),lu.1 (by omega),
        fun gate => by have := gate_dvd gate; omega⟩
    rw [EvenScaleParity.trace,ite_eq_right (by omega),Nat.div_one]
    split <;> simp_all <;> omega

theorem Split.labels (g : Split u v) (hc : PaperBound u v c) (hn : v+c ≤ n) :
    (2 ∣ n → value u v n ≠ 0) ∧ (¬ 2 ∣ n → ¬ 3 ∣ n → value u v n = 0) := by
  rw [hc.tail g.pos g.lt (real_legal g.pos g.lt v)
    (EvenScaleParity.legal g.pos g.lt (Nat.le_refl _) 1 1) hn]
  exact pattern g (Nat.le_refl _) (by omega)

def Profile (u v c : Nat) : Prop := ∀ n, v+c ≤ n →
  (2 ∣ n → value u v n ≠ 0) ∧ (¬ 2 ∣ n → ¬ 3 ∣ n → value u v n = 0)

theorem Split.profile (g : Split u v) (hc : PaperBound u v c) : Profile u v c :=
  fun _ hn => g.labels hc hn

theorem Profile.blocked (hc : Profile u v c)
    (hn : 3*(v+c) ≤ n) (odd : ¬ 2 ∣ n) (third : 3 ∣ n) (once : ¬ 9 ∣ n) :
    0 ∈ divValues u v n := by
  have z := (hc (n/3) (by omega)).2 (by omega) (by omega)
  exact List.mem_map.mpr ⟨n/3,mem_divisions.mpr
    ⟨3,by decide,by decide,by omega,third,rfl⟩,z⟩

theorem Profile.free (hc : Profile u v c) (g : Split u v)
    (hn : 6*(v+c) ≤ n) (even : 2 ∣ n)
    (cond : 4 ∣ n ∨ (3 ∣ n ∧ ¬ 9 ∣ n)) : 0 ∉ divValues u v n := by
  intro gate
  rcases gate_cases gate with ⟨_,z⟩|⟨_,z⟩
  · by_cases e : 2 ∣ n/2
    · exact (hc (n/2) (by omega)).1 e z
    exact ((real_zero_iff g.pos g.lt (by omega)).mp z).2.2
      (hc.blocked (by omega) e (by omega) (by omega))
  exact (hc (n/3) (by omega)).1 (by omega) z

theorem Split.free (g : Split u v) (hc : PaperBound u v c)
    (hn : 6*(v+c) ≤ n) (even : 2 ∣ n)
    (cond : 4 ∣ n ∨ (3 ∣ n ∧ ¬ 9 ∣ n)) : 0 ∉ divValues u v n :=
  (g.profile hc).free g hn even cond

/-- The predicted zero at m-2s blocks the s-predecessor.
The t-predecessor is forced to be nonzero by its own division gate. -/
private theorem hop (g : Split u v) (hf : Follows u v a f)
    (choice : (s = u ∧ t = v) ∨ (s = v ∧ t = u))
    (hm : a+2*v ≤ m) (z : f (m-2*s) = 0)
    (block : 0 ∈ divValues u v (m-t)) (free : 0 ∉ divValues u v m) : f m = 0 := by
  have b : f (m-t) ≠ 0 :=
    fun h => ((zero_iff hf (by have := g.lt; omega)).mp h).2.2 block
  have hv := g.lt
  apply (zero_iff hf (by omega)).mpr
  rcases choice with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · refine ⟨b,?_,free⟩
    intro h
    exact ((zero_iff hf (by omega)).mp h).2.1 (by rwa [show m-s-s=m-2*s by omega])
  refine ⟨?_,b,free⟩
  intro h
  exact ((zero_iff hf (by omega)).mp h).1 (by rwa [show m-s-s=m-2*s by omega])

/-- One period consists of a step of length u+v and a step of length
2s. The actual label at the end of every period is nonzero. -/
theorem Profile.pulseTrack (hc : Profile u v c) (g : Split u v) (choice : (s = u ∧ t = v) ∨ (s = v ∧ t = u))
    (hs : 36 ∣ 3*s+t) :
    ∃ a n, v ≤ a ∧ a ≤ n ∧ v+c ≤ n ∧ 2 ∣ n ∧
      ∀ j, guess u v a 0 (n+j*(3*s+t)) = 0 := by
  have ⟨hu,hv,ou,ov,sep⟩ := g
  have unit : ¬ 3 ∣ s := by omega
  let n := 36*(v+c)+30*s
  let a := n+1-v
  let F := guess u v a 0
  have leg : Legal u v a F := guess_legal hu hv (by unfold a n; omega) (by decide)
  have large : 36*(v+c) ≤ n := by unfold n; omega
  have start : a+v = n+1 := by unfold a; omega
  have all (j : Nat) : F (n+j*(3*s+t)) = 0 := by
    induction j with
    | zero =>
      rw [Nat.zero_mul,Nat.add_zero]
      unfold F
      rw [guess,ite_eq_right (by omega)]
    | succ j ih =>
      have h₀ : 36 ∣ j*(3*s+t) := Nat.dvd_mul_left_of_dvd hs j
      have h₁ : 36 ∣ (j+1)*(3*s+t) := Nat.dvd_mul_left_of_dvd hs (j+1)
      have eq : n+(j+1)*(3*s+t) = n+j*(3*s+t)+(u+v)+2*s := by
        rw [Nat.succ_mul]
        omega
      have land : F (n+j*(3*s+t)+(u+v)) = 0 := by
        apply (step hu hv leg.1 (by omega) ih).2.2.mpr
        apply hc.free g (by omega)
        · unfold n; omega
        left
        unfold n; omega
      apply hop g leg.1 choice (by omega)
      · rwa [eq,Nat.add_sub_cancel]
      · apply hc.blocked (by omega) <;> unfold n <;> omega
      apply hc.free g (by omega)
      · unfold n; omega
      right
      unfold n
      omega
  exact ⟨a,n,by unfold a; omega,by omega,by omega,by unfold n; omega,all⟩

theorem pulse (g : Split u v) (choice : (s = u ∧ t = v) ∨ (s = v ∧ t = u))
    (hs : 36 ∣ 3*s+t) (c : Nat) : ¬ PaperBound u v c := by
  intro hc
  obtain ⟨a,n,ha,an,late,even,all⟩ := (g.profile hc).pulseTrack g choice hs
  have ⟨hu,hv,_,_,_⟩ := g
  have leg := guess_legal hu hv ha (by decide : 0 ≤ 1)
  have long := Nat.le_mul_of_pos_right c (show 0 < 3*s+t by omega)
  have he := hc.tail hu hv leg (real_legal hu hv a) (m := n+c*(3*s+t)) (by omega)
  have hdiv : 36 ∣ c*(3*s+t) := Nat.dvd_mul_left_of_dvd hs c
  exact (g.labels hc (n := n+c*(3*s+t)) (by omega)).1 (by omega) (he ▸ all c)

end IMark.Long.OddPulse
