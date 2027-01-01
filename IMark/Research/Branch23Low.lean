import IMark.Research.Branch23LowProof
import IMark.Research.Branch23Packing

/-!
# All left neighbours of multiples of ten

From any zero at 10m-1 one can enter the six-successor process.
Only two possible new indices, 12m-1 and 72m-7, alter the code.
Their residues permit recovery of the original code on a common band.
-/

namespace IMark.Long.Branch23.Low

def Sample (m : Nat) := value 2 3 (10*m-1) = 0

def Candidate (m t : Nat) := t = m ∨ t = 3*m ∨ t = 36*m ∨ t = 72*m ∨
  t = 12*m-1 ∨ t = 72*m-7

/-- A function of the final code only. The two affine arrivals
have residues 11 and 5 modulo 12. -/
def decode (A c : Nat) : Nat :=
  if 18*A ≤ c+1 then
    if c%12 = 11 then code A ((c+1)/12) else code A ((c+7)/72)
  else c

variable {A m t : Nat}

theorem primitive (z : Sample m) (d : ¬ 3 ∣ m) : ∃ t, Candidate m t ∧ Hit t := by
  have rule : Check.Result (10*(m%3)) := by
    rcases (by omega : 10*(m%3) = 10 ∨ 10*(m%3) = 20) with h|h
    · rw [h]
      exact Check.step10
    rw [h]
    exact Check.step20
  unfold Sample at z
  rw [show 10*m-1 = 30*(m/3)+(10*(m%3)-1) by omega] at z
  obtain ⟨p,hp,v⟩ := rule _ z
  simp only [Check.tests,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [ResidueHits.Point.atIndex] at v
  · refine ⟨m,.inl rfl,.inr ?_⟩
    rwa [show 180*m+1 = 540*(m/3)+(18*(10*(m%3))+1) by omega]
  · refine ⟨3*m,.inr (.inl rfl),.inl ?_⟩
    rwa [show 180*(3*m)-1 = 1620*(m/3)+(54*(10*(m%3))-1) by omega]
  · refine ⟨3*m,.inr (.inl rfl),.inr ?_⟩
    rwa [show 180*(3*m)+1 = 1620*(m/3)+(54*(10*(m%3))+1) by omega]
  · refine ⟨12*m-1,.inr (.inr (.inr (.inr (.inl rfl)))),seed (by omega) ?_⟩
    rwa [show 30*(12*m-1)-1 = 1080*(m/3)+(36*(10*(m%3))-31) by omega]
  · refine ⟨36*m,.inr (.inr (.inl rfl)),seed (by omega) ?_⟩
    rwa [show 30*(36*m)-1 = 3240*(m/3)+(108*(10*(m%3))-1) by omega]
  · refine ⟨72*m-7,.inr (.inr (.inr (.inr (.inr rfl)))),seed (by omega) ?_⟩
    rwa [show 30*(72*m-7)-1 = 6480*(m/3)+(216*(10*(m%3))-211) by omega]
  · refine ⟨72*m,.inr (.inr (.inr (.inl rfl))),seed (by omega) ?_⟩
    rwa [show 30*(72*m)-1 = 6480*(m/3)+(216*(10*(m%3))-1) by omega]

private theorem direct (small : m+1 < 18*A) :
    decode A (code A m) = code A m := by
  have := code_le A m
  exact ite_eq_right (by omega)

theorem decode_le (A c : Nat) : decode A c ≤ c := by
  unfold decode
  split
  · split
    · exact Nat.le_trans (code_le _ _) (by omega)
    · exact Nat.le_trans (code_le _ _) (by omega)
  omega

theorem Candidate.same (d : ¬ 3 ∣ m) (lo : 3*A ≤ m) (hi : m+1 < 18*A)
    (h : Candidate m t) : decode A (code A t) = code A m := by
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl
  · exact direct hi
  · rw [code_three,direct hi]
  · rw [show 36*m = 2*(2*(3*(3*m))) by omega,code_two,code_two,code_three,code_three,direct hi]
  · rw [show 72*m = 2*(2*(2*(3*(3*m)))) by omega,
      code_two,code_two,code_two,code_three,code_three,direct hi]
  · have e : code A (12*m-1) = 12*m-1 := by
      rw [code,ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega),
        ite_eq_right (by omega),ite_eq_right (by omega)]
    rw [e,decode,ite_eq_left (by omega),ite_eq_left (by omega),show (12*m-1+1)/12 = m by omega]
  · have e : code A (72*m-7) = 72*m-7 := by
      rw [code,ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega),
        ite_eq_right (by omega),ite_eq_right (by omega)]
    rw [e,decode,ite_eq_left (by omega),ite_eq_right (by omega),show (72*m-7+7)/72 = m by omega]

theorem enter (z : Sample m) (lo : 3*A ≤ m) (hi : m+1 < 18*A) :
    ∃ t, 0 < t ∧ A ≤ t ∧ t ≤ 72*m ∧ Hit t ∧ decode A (code A t) = code A m := by
  by_cases d : 3 ∣ m
  · obtain ⟨t,rfl⟩ := d
    unfold Sample at z
    rw [show 10*(3*t)-1 = 30*t-1 by omega] at z
    exact ⟨t,by omega,by omega,by omega,seed (by omega) z,by rw [code_three,direct (by omega)]⟩
  obtain ⟨t,c,h⟩ := primitive z d
  have e := c.same d lo hi
  unfold Candidate at c
  exact ⟨t,by omega,by omega,by omega,h,e⟩

end IMark.Long.Branch23.Low
