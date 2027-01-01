import IMark.Research.RayLabels14

/-!
# Classification of first-game tails with no late losing multiple of five

For each legal finite set S the odd progression labels determine the
outcomes up to finite changes. Any such catalogue occurs in a numerical
play obeying full mex after some finite prefix.
-/

namespace IMark.Long.SparseWaves.RayCode14

variable {Z S T : Nat → Prop} {B x n N : Nat} {f g : Nat → Nat}

namespace Tail

private theorem right_entry (h : Tail Z B) (hn : 7800*B ≤ n) :
    Z (5*n+1) ↔ ¬ Twice (events (labels Z B)) (5*n+1+4) := by
  rw [h.right (by omega),Twice]
  by_cases d : 2 ∣ n+1
  · rw [and_iff_right d,and_iff_right (by omega : 2 ∣ 5*n+1+4),
      show (5*n+1+4)/2=5*((n+1)/2) by omega,h.recover_event (by omega)]
  · simp [d,show ¬ 2 ∣ 5*n+1+4 by omega]

theorem recover (h : Tail Z B) (hx : 40000*B ≤ x) :
    Z x ↔ Four.hit (events (labels Z B)) x := by
  have := h.large
  have d : x%5=0 ∨ x%5=1 ∨ x%5=2 ∨ x%5=3 ∨ x%5=4 := by omega
  rcases d with p | p | p | p | p
  · exact iff_of_false (h.off _ (by omega) (by omega)) (Four.no_five _ p)
  · simp only [Four.hit,p]
    simp
    rw [show x=5*(x/5)+1 by omega]
    exact h.right_entry (by omega)
  · simp only [Four.hit,p]
    simp
    rw [show x=5*(x/5)+2 by omega]
    exact h.no_mirror (by omega)
  · simp only [Four.hit,p]
    simp
    rw [show x+2=5*(x/5+1) by omega,h.recover_event (by omega),event,
      show 5*(x/5+1)-2=x by omega]
  · simp only [Four.hit,p]
    simp
    rw [show x+1=5*(x/5+1) by omega,show x+6=5*(x/5+1+1) by omega,
      h.recover_event (by omega),h.recover_event (by omega),← h.left (by omega),
      show 5*(x/5+1)-1=x by omega]

theorem classification (h : Tail Z B) :
    Catalog (labels Z B) (17*B) ∧ Models (labels Z B) Z :=
  ⟨h.catalog,40000*B,fun _ => h.recover⟩

end Tail

/-- Numerical plays are compared only at the level of outcomes. -/
def Same (f g : Nat → Nat) := ∃ b, ∀ x, b ≤ x → (f x = 0 ↔ g x = 0)

def Represents (S : Nat → Prop) (f : Nat → Nat) :=
  (∃ m, Catalog S m) ∧ Models S (fun n => f n = 0)

def Off (f : Nat → Nat) := ∃ b, ∀ x, b ≤ x → 5 ∣ x → f x ≠ 0

theorem Represents.off (p : Represents S f) : Off f := by
  obtain ⟨_,b,w⟩ := p
  exact ⟨b,fun x hx d z => Four.no_five _ (by omega : x%5=0) ((w _ hx).mp z)⟩

theorem Represents.same_iff (p : Represents S f) (q : Represents T g) :
    Same f g ↔ S = T := by
  obtain ⟨⟨m,h⟩,a,u⟩ := p
  obtain ⟨⟨n,w⟩,b,v⟩ := q
  constructor
  · rintro ⟨c,e⟩
    apply h.identify (Z := fun x => f x = 0) w ⟨a,u⟩
    exact ⟨b+c,fun x hx => (e x (by omega)).trans (v x (by omega))⟩
  · rintro rfl
    exact ⟨a+b,fun x hx => (u x (by omega)).trans (v x (by omega)).symm⟩

/-- The classification holds for every numerical self-recursive tail.
The catalogue can be empty for a modified prefix. -/
theorem classify (p : SelfTail 1 4 N f) :
    Off f ↔ ∃ S, Represents S f ∧ ∀ T, Represents T f → S = T := by
  constructor
  · rintro ⟨b,o⟩
    let B := N+b+200
    have a : Tail (fun n => f n = 0) B := by
      refine ⟨by unfold B; omega,?_,?_⟩
      · intro n hn
        exact updated (by unfold B at hn; omega) (p _ (by unfold B at hn; omega))
      · exact fun n hn => o _ (by unfold B at hn; omega)
    have r : Represents (labels (fun n => f n = 0) B) f :=
      ⟨⟨_,a.catalog⟩,a.classification.2⟩
    exact ⟨_,r,fun _ q => (r.same_iff q).mp ⟨0,fun _ _ => Iff.rfl⟩⟩
  · rintro ⟨_,q,_⟩
    exact q.off

/-- Every permissible catalogue occurs after an arbitrarily long genuine
prefix and a finite edit. The labels may be arbitrary positive integers coprime to six. -/
theorem realize {m : Nat} (h : Catalog S m) (a : Nat) :
    ∃ f, (∀ n, n < a → f n = value 1 4 n) ∧
      SelfTail 1 4 (max (3*a+4) (45*m)) f ∧ Represents S f := by
  obtain ⟨f,p,_,q,w⟩ := h.realize a
  exact ⟨f,p,q,⟨m,h⟩,a,w⟩

end IMark.Long.SparseWaves.RayCode14
