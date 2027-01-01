import IMark.Research.RayLabels23

/-!
# Classification of outcome tails with no late losing multiple of five

A finite set of positive labels, all prime to three and containing
no pair r, 2*r, specifies the entire zero sequence up to finite changes.
All such sets occur for numerical plays restarted from finite prefixes.
-/

namespace IMark.Long.SparseWaves.RayCode23

variable {Z S T : Nat → Prop} {B x n N : Nat} {f g : Nat → Nat}

namespace Tail

theorem recover_left (h : Tail Z B) (hx : 152000*B ≤ x) (hd : 5 ∣ x) :
    Left (events (labels Z B)) x ↔ Z (x-1) := by
  have := h.large
  by_cases d : 2 ∣ x
  · have no : ¬ Link (events (labels Z B)) (x-5) := by
      intro p
      have := h.catalog.family.shape _ p.1
      omega
    rw [Left,or_iff_left no,h.recover_even (by omega) hd,and_iff_right d]
  have no : ¬ events (labels Z B) x := fun e => d ((h.recover_even (by omega) hd).mp e).1
  rw [Left,or_iff_right no,Link,h.recover_even (by omega) (by omega),
    and_iff_right (show 2 ∣ x-5 by omega)]
  have t := h.odd_law (x := x-5) (by omega) (by omega)
  rw [show x-5+4=x-1 by omega] at t
  rw [t]
  by_cases e : 8 ∣ x-5
  · rw [h.recover_even (by omega) (by omega)]
  · simp only [e,false_and]

theorem recover_right (h : Tail Z B) (hx : 304000*B ≤ x) (hd : 5 ∣ x) :
    Right (events (labels Z B)) x ↔ Z (x+1) := by
  rw [h.right_law (by omega) hd]
  by_cases d : 2 ∣ x
  · rw [Right,Twice,h.recover_left (by omega) (by omega)]
  · simp only [Right,Twice,d,false_and]

theorem simple (h : Tail Z B) (hx : 305000*B ≤ x)
    (r : x%5=0 ∨ x%5=1 ∨ x%5=4) : Z x ↔ hit (events (labels Z B)) x := by
  have := h.large
  rcases r with p | p | p
  · exact iff_of_false (h.off _ (by omega) (by omega)) (center _ p)
  · rw [one _ p,h.recover_right (by omega) (by omega),show x-1+1=x by omega]
  · rw [four _ p,h.recover_left (by omega) (by omega),Nat.add_sub_cancel]

/-- The threshold for the complete formula is linear in the threshold
for the original zero rule and the absence of losing multiples of five. -/
theorem recover (h : Tail Z B) (hx : 1000000*B ≤ x) :
    Z x ↔ hit (events (labels Z B)) x := by
  have := h.large
  by_cases r : x%5=0 ∨ x%5=1 ∨ x%5=4
  · exact h.simple (by omega) r
  rw [h.rule _ (by omega),h.catalog.family.law (by omega)]
  unfold Free
  rw [h.simple (x := x-2) (by omega) (by omega),
    h.simple (x := x-3) (by omega) (by omega)]
  have bad : x%5=2 ∨ x%5=3 := by omega
  have half (d : 2 ∣ x) := h.simple (x := x/2) (by omega) (by
    have cases : x/2%5=2 ∨ x/2%5=3 ∨ x/2%5=0 ∨ x/2%5=1 ∨ x/2%5=4 := by omega
    rcases cases with a | a | a <;> omega)
  have third (d : 3 ∣ x) := h.simple (x := x/3) (by omega) (by
    have cases : x/3%5=2 ∨ x/3%5=3 ∨ x/3%5=0 ∨ x/3%5=1 ∨ x/3%5=4 := by omega
    rcases cases with a | a | a <;> omega)
  constructor
  · rintro ⟨a,b,c,e⟩
    exact ⟨a,b,fun d q => c d ((half d).mpr q),fun d q => e d ((third d).mpr q)⟩
  · rintro ⟨a,b,c,e⟩
    exact ⟨a,b,fun d q => c d ((half d).mp q),fun d q => e d ((third d).mp q)⟩

theorem classification (h : Tail Z B) :
    Catalog (labels Z B) (210*B) ∧ Models (labels Z B) Z :=
  ⟨h.catalog,1000000*B,fun _ => h.recover⟩

end Tail

/-- Numerical plays are compared only at the level of outcomes. -/
def Same (f g : Nat → Nat) := ∃ b, ∀ x, b ≤ x → (f x = 0 ↔ g x = 0)

def Represents (S : Nat → Prop) (f : Nat → Nat) :=
  (∃ m, Catalog S m) ∧ Models S (fun n => f n = 0)

def Off (f : Nat → Nat) := ∃ b, ∀ x, b ≤ x → 5 ∣ x → f x ≠ 0

theorem Represents.off (p : Represents S f) : Off f := by
  obtain ⟨_,b,w⟩ := p
  exact ⟨b,fun x hx d z => center _ (by omega : x%5=0) ((w _ hx).mp z)⟩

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
theorem classify (p : SelfTail 2 3 N f) :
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
prefix and a finite edit. There is no condition excluding a ratio of eight. -/
theorem realize {m : Nat} (h : Catalog S m) (a : Nat) :
    ∃ f, (∀ n, n < a → f n = value 2 3 n) ∧
      SelfTail 2 3 (max (3*a+3) (90*m+10)) f ∧ Represents S f := by
  obtain ⟨f,p,q,w⟩ := h.realize a
  exact ⟨f,p,q,⟨m,h⟩,a,w⟩

end IMark.Long.SparseWaves.RayCode23
