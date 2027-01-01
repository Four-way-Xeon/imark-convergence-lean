import IMark.Research.RayExitOracle

/-!
# Both endpoint shapes occur after a single artificial insertion

This auxiliary game starts with a four-cell binary seed, follows the
numerical recurrence, forces a single loss at P, and then follows the
numerical recurrence forever. It is not the true game in the paper.
The three subsequent deletions are characterized exactly.
-/

namespace IMark.Long.Rank.Phase14.Exit.Edit

open SparseWaves

def Plain (x : Nat) := x%5=1 ∨ x%5=4
def Shape (P : Nat) := P%10=7 ∨ P%30=28
def Hole (P x : Nat) :=
  x=2*P ∨ x=3*P ∨ (P%10=7 ∧ x=P+4) ∨ (P%30=28 ∧ x=P+1)
def Changed (P x : Nat) := x=P ∨ (Plain x ∧ ¬Hole P x)

variable {P x : Nat}

theorem plain_rule (lo : 4 ≤ x) : Plain x ↔ Free 1 4 Plain x := by
  unfold Free Plain
  constructor
  · intro hit
    refine ⟨?_,?_,?_,?_⟩ <;> omega
  rintro ⟨a,b,_,_⟩
  rcases (by omega : x%5=0 ∨ x%5=1 ∨ x%5=2 ∨ x%5=3 ∨ x%5=4) with
    r|r|r|r|r
  · exact False.elim (a (.inr (by omega)))
  · exact .inl r
  · exact False.elim (a (.inl (by omega)))
  · exact False.elim (b (.inr (by omega)))
  exact .inr r

theorem hole_plain (shape : Shape P) (h : Hole P x) : Plain x := by
  unfold Shape at shape
  unfold Hole at h
  unfold Plain
  omega

private theorem must_be_hole {q : Nat} (no : ¬Changed P q) (plain : Plain q) :
    Hole P q := Classical.byContradiction (fun h => no (.inr ⟨plain,h⟩))

theorem changed_rule (size : 17 ≤ P) (shape : Shape P) (lo : P < x) :
    Changed P x ↔ Free 1 4 (Changed P) x := by
  unfold Shape at shape
  constructor
  · rintro (e|⟨p,no⟩)
    · omega
    obtain ⟨one,four,half,third⟩ := (plain_rule (by omega)).mp p
    unfold Plain at p
    unfold Hole at no
    refine ⟨?_,?_,?_,?_⟩
    · rintro (e|q)
      · omega
      exact one q.1
    · rintro (e|q)
      · omega
      exact four q.1
    · rintro d (e|q)
      · omega
      exact half d q.1
    rintro d (e|q)
    · omega
    exact third d q.1
  rintro ⟨one,four,half,third⟩
  have no : ¬Hole P x := by
    rintro (e|e|⟨_,e⟩|⟨_,e⟩)
    · exact half (by omega) (.inl (by omega))
    · exact third (by omega) (.inl (by omega))
    · exact four (.inl (by omega))
    exact one (.inl (by omega))
  refine .inr ⟨?_,no⟩
  unfold Plain
  by_cases good : x%5=1 ∨ x%5=4
  · exact good
  have h2 (d : 2 ∣ x) (p : Plain (x/2)) : Hole P (x/2) := must_be_hole (half d) p
  have h3 (d : 3 ∣ x) (p : Plain (x/3)) : Hole P (x/3) := must_be_hole (third d) p
  exfalso
  rcases (by omega : x%5=0 ∨ x%5=2 ∨ x%5=3) with r|r|r
  · have f := must_be_hole one (by unfold Plain; omega)
    have g := must_be_hole four (by unfold Plain; omega)
    unfold Hole at f g
    omega
  · have f := must_be_hole one (by unfold Plain; omega)
    unfold Hole at f
    by_cases d : 2 ∣ x
    · have g := h2 d (by unfold Plain; omega)
      unfold Hole at g
      omega
    have g := h3 (by omega) (by unfold Plain; omega)
    unfold Hole at g
    omega
  have f := must_be_hole four (by unfold Plain; omega)
  unfold Hole at f
  by_cases d : 2 ∣ x
  · have g := h2 d (by unfold Plain; omega)
    unfold Hole at g
    omega
  have g := h3 (by omega) (by unfold Plain; omega)
  unfold Hole at g
  omega

def base := restart 1 4 4 (fun n => if n%5=1 ∨ n%5=4 then 0 else 1)

def edited (P : Nat) := restart 1 4 (P+1) (fun n => if n=P then 0 else base n)

theorem base_zero (x : Nat) : base x = 0 ↔ Plain x := by
  induction x using Nat.strongRecOn with
  | ind x ih =>
    by_cases lo : x < 4
    · unfold base
      rw [restart,ite_eq_left lo]
      unfold Plain
      split <;> simp_all
    have eq : base x = mex ((moves 1 4 x).map base) := restart_tail _ _ _ _ _ (by omega)
    rw [RayCode14.updated (by omega) eq,plain_rule (by omega)]
    simp only [Free,ih (x-1) (by omega),ih (x-4) (by omega),
      ih (x/2) (by omega),ih (x/3) (by omega)]

theorem before (lt : x < P) : edited P x = base x := by
  unfold edited
  rw [restart,ite_eq_left (by omega : x < P+1)]
  simp [Nat.ne_of_lt lt]

theorem after (P : Nat) : SelfTail 1 4 (P+1) (edited P) := restart_tail _ _ _ _

theorem edited_zero (size : 17 ≤ P) (shape : Shape P) (x : Nat) :
    edited P x = 0 ↔ Changed P x := by
  induction x using Nat.strongRecOn with
  | ind x ih =>
    by_cases lt : x < P
    · rw [before lt,base_zero]
      have n : ¬Hole P x := by unfold Hole; omega
      simp [Changed,n,Nat.ne_of_lt lt]
    by_cases eq : x=P
    · subst x
      unfold edited
      rw [restart,ite_eq_left (Nat.lt_succ_self _)]
      simp [Changed]
    rw [RayCode14.updated (by omega) (after P x (by omega)),
        changed_rule size shape (by omega)]
    simp only [Free,ih (x-1) (by omega),ih (x-4) (by omega),
      ih (x/2) (by omega),ih (x/3) (by omega)]

theorem difference (size : 17 ≤ P) (shape : Shape P) (x : Nat) :
    ¬(edited P x=0 ↔ base x=0) ↔ x=P ∨ Hole P x := by
  rw [edited_zero size shape,base_zero]
  by_cases e : x=P
  · subst x
    have no : ¬Plain P := by unfold Plain; unfold Shape at shape; omega
    simp [no,Changed]
  by_cases hole : Hole P x
  · simp [Changed,hole,e,hole_plain shape hole]
  simp [Changed,e,hole]

theorem only_exception (size : 17 ≤ P) (shape : Shape P) (x : Nat) :
    edited P x = 0 ∧ Mask x ↔ x=P := by
  rw [edited_zero size shape]
  unfold Shape at shape
  constructor
  · rintro ⟨e|⟨p,_⟩,m⟩
    · exact e
    unfold Plain at p
    unfold Mask at m
    omega
  rintro rfl
  exact ⟨.inl rfl,by unfold Mask; omega⟩

end IMark.Long.Rank.Phase14.Exit.Edit
