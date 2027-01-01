import IMark.Research.Transfer14Observation

/-!
# Recovering the opening from one sample per quotient row

For (1,4) the sample is at offset 2. For (2,3) it is at offset 1.
These are the first positive losing heaps of the two games. Every
extra layer in the rectangle doubles the guaranteed copy length.
The centre itself is deliberately excluded from the copied word.
-/

namespace IMark.Long.Rank.Observation

variable {u v x k L C : Nat}

def Mark (u v x : Nat) : Prop := value u v (x+(3-u)) = 0

def Rectangle (u v x k : Nat) : Prop :=
  ∀ i j, i ≤ k+1 → j ≤ k → Mark u v (2^i*3^j*x)

def Prefix (u v x L : Nat) : Prop :=
  ∀ t, 0 < t → t ≤ L → (value u v (x+t) = 0 ↔ value u v t = 0)

private theorem zero_rule (g : Star u v) (h : v ≤ x) :
    value u v x = 0 ↔ value u v (x-v) ≠ 0 ∧ value u v (x-u) ≠ 0 ∧
      (2 ∣ x → value u v (x/2) ≠ 0) ∧ (3 ∣ x → value u v (x/3) ≠ 0) := by
  rw [IMark.Long.Tracks.real_zero_iff g.pos.1 g.pos.2 h]
  have pos : 0 < x := by have := g.pos; omega
  have div (d : Nat) (hd : d = 2 ∨ d = 3) (dv : d ∣ x) (z : value u v (x/d) = 0) :
      0 ∈ divValues u v x :=
    List.mem_map.mpr ⟨_,mem_divisions.mpr ⟨d,by simp [hd],by omega,pos,dv,rfl⟩,z⟩
  constructor
  · rintro ⟨a,b,c⟩
    exact ⟨a,b,fun e z => c (div _ (.inl rfl) e z),fun e z => c (div _ (.inr rfl) e z)⟩
  rintro ⟨a,b,c,d⟩
  exact ⟨a,b,fun t => (IMark.Long.Tracks.gate_cases t).elim
    (fun e => c e.1 e.2) (fun e => d e.1 e.2)⟩

open IMark.Long.Tracks in
private theorem initial (g : Star u v) (here : Mark u v (2*x)) (half : Mark u v x) :
    Prefix u v (2*x) v := by
  have even : value u v (2*x+2*(3-u)) ≠ 0 := by
    intro z
    have pos : 0 < 2*x+2*(3-u) := by unfold Star at g; omega
    have e : 2*(x+(3-u)) = 2*x+2*(3-u) := by omega
    have dv : 2 ∣ 2*x+2*(3-u) := by omega
    have blocked : 0 ∈ divValues u v (2*x+2*(3-u)) :=
      List.mem_map.mpr ⟨_,mem_divisions.mpr ⟨2,by simp,by decide,pos,dv,by omega⟩,half⟩
    rw [value_eq,mex_eq_zero_iff] at z
    unfold divValues at blocked
    apply z
    obtain ⟨m,hm,hz⟩ := List.mem_map.mp blocked
    apply List.mem_map.mpr
    refine ⟨m,?_,hz⟩
    unfold moves
    split <;> unfold IMark.moves <;> split <;> simp [hm]
  intro t ht hi
  rcases g with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · change value 1 4 (2*x+2) = 0 at here
    change value 1 4 (2*x+4) ≠ 0 at even
    rcases (show t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 by omega) with rfl|rfl|rfl|rfl
    · have n := sub_u_ne (by decide) (by omega) here
      rw [show 2*x+2-1 = 2*x+1 by omega] at n
      exact iff_of_false n (by decide +kernel)
    · exact iff_of_true here (by decide +kernel)
    · exact iff_of_false (add_u_ne (by decide) here) (by decide +kernel)
    · exact iff_of_false even (by decide +kernel)
  · change value 2 3 (2*x+1) = 0 at here
    change value 2 3 (2*x+2) ≠ 0 at even
    rcases (show t = 1 ∨ t = 2 ∨ t = 3 by omega) with rfl|rfl|rfl
    · exact iff_of_true here (by decide +kernel)
    · exact iff_of_false even (by decide +kernel)
    · exact iff_of_false (add_u_ne (by decide) here) (by decide +kernel)

private theorem double (g : Star u v) (hd : 6 ∣ x) (seed : Prefix u v x v)
    (two : Prefix u v (x/2) L) (three : Prefix u v (x/3) L) :
    Prefix u v x (2*L) := by
  intro t ht hi
  induction t using Nat.strongRecOn with
  | ind t ih =>
    by_cases small : t ≤ v
    · exact seed t ht small
    have hu := g.pos
    rw [zero_rule g (by omega : v ≤ x+t),zero_rule g (by omega : v ≤ t),
      show x+t-v = x+(t-v) by omega,show x+t-u = x+(t-u) by omega]
    simp only [ne_eq,ih (t-v) (by omega) (by omega) (by omega),
      ih (t-u) (by omega) (by omega) (by omega),
      show (x+t)/2 = x/2+t/2 by omega,show (x+t)/3 = x/3+t/3 by omega,
      show (2 ∣ x+t) = (2 ∣ t) by apply propext; omega,
      show (3 ∣ x+t) = (3 ∣ t) by apply propext; omega,
      two (t/2) (by omega) (by omega),three (t/3) (by omega) (by omega)]

theorem Rectangle.seed (s : Rectangle u v x k) (g : Star u v) :
    Prefix u v (2^(k+1)*3^k*x) v := by
  have a := s (k+1) k (by omega) (by omega)
  have b := s k k (by omega) (by omega)
  have eq : 2^(k+1)*3^k*x = 2*(2^k*3^k*x) := by rw [Nat.pow_succ]; ac_rfl
  rw [eq] at a ⊢
  exact initial g a b

theorem Rectangle.copy (s : Rectangle u v x k) (g : Star u v) :
    Prefix u v (2^(k+1)*3^k*x) (2^k*v) := by
  induction k generalizing x with
  | zero => simpa using s.seed g
  | succ k ih =>
    have h₂ : Rectangle u v (3*x) k := by
      intro i j hi hj
      have e := s i (j+1) (by omega) (by omega)
      rwa [show 2^i*3^j*(3*x) = 2^i*3^(j+1)*x by rw [Nat.pow_succ]; ac_rfl]
    have h₃ : Rectangle u v (2*x) k := by
      intro i j hi hj
      have e := s (i+1) j (by omega) (by omega)
      rwa [show 2^i*3^j*(2*x) = 2^(i+1)*3^j*x by rw [Nat.pow_succ]; ac_rfl]
    let n := 2^(k+1+1)*3^(k+1)*x
    have e₂ : n = 2*(2^(k+1)*3^k*(3*x)) := by
      unfold n
      rw [Nat.pow_succ 2 (k+1),Nat.pow_succ 3]
      ac_rfl
    have e₃ : n = 3*(2^(k+1)*3^k*(2*x)) := by rw [e₂]; ac_rfl
    change Prefix u v n (2^(k+1)*v)
    rw [Nat.pow_succ',Nat.mul_assoc]
    apply double (x := n) g (by omega) (s.seed g)
    · rw [e₂,Nat.mul_div_cancel_left _ (by decide)]
      exact ih h₂
    rw [e₃,Nat.mul_div_cancel_left _ (by decide)]
    exact ih h₃

theorem Rectangle.returns (s : Rectangle u v x 5) (g : Star u v) :
    Returns u v (15552*x) := by
  have cap : span u ≤ 2^5*v := by rcases g with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide
  exact fun t ht le => s.copy g t ht (Nat.le_trans le cap)

theorem uniform_of_rectangles (g : Star u v)
    (hits : ∀ A, ∃ x, A ≤ x ∧ x ≤ A+C ∧ Rectangle u v x 5) :
    PaperBound u v (bound u (15552*(C+1)+offset u)) := by
  apply uniform_of_returns g
  intro a
  obtain ⟨x,lo,hi,s⟩ := hits (a/15552+1)
  exact ⟨15552*x,by omega,by omega,s.returns g⟩

end IMark.Long.Rank.Observation
