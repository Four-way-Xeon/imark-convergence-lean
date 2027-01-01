import IMark.Research.InverseQuietRows

/-!
# All centre patterns of the second game

Consecutive active dyadic levels share the same diagonal word. At a left
endpoint that word must alternate. With no left endpoint, consecutive true
bits are forbidden and every three consecutive bits contain a true bit.
Every marking, including an arbitrary nonperiodic marking, admits centres.
-/

namespace IMark.Long.Inverse.Quiet

variable {s : Int → Bool} {c F : Sheet} {i j : Int}

/-- The one-dimensional condition on a diagonal word. -/
def Line (f : Int → Bool) :=
  ∀ j, f j = true ↔ f (j-1) = false ∧ f (j+1) = false

def Alternates (f : Int → Bool) := ∀ j, f j = !f (j-1)

theorem line_iff (f : Int → Bool) : Line f ↔
    (∀ j, f j = true → f (j+1) = false) ∧
    (∀ j, f (j-1) = false → f j = false → f (j+1) = true) := by
  constructor
  · intro h
    refine ⟨fun j a => ((h j).mp a).2,?_⟩
    intro j left mid
    have q := h j
    grind
  rintro ⟨h,k⟩ j
  have a := h j
  have b := h (j-1)
  rw [show j-1+1=j by omega] at b
  have d := k j
  grind

theorem Alternates.line {f : Int → Bool} (a : Alternates f) : Line f := by
  intro j
  have b := a j
  have d := a (j+1)
  rw [show j+1-1=j by omega] at d
  grind

namespace Consistent

variable (ok : Consistent s c)
include ok

theorem off (a : ¬Active s i) (j : Int) : c i j = false := by
  have h := ok i j
  grind

/-- If both adjacent levels are active, the centre rule copies diagonally.
When the lower-left bit is false, one of its predecessors is true. That
forces one of the two intervening bits to be true. -/
theorem diagonal (a : Active s i) (b : Active s (i-1)) (j : Int) :
    c i j = c (i-1) (j-1) := by
  have p := ok i j
  have q := ok (i-1) j
  have r := ok i (j-1)
  have t := ok (i-1) (j-1)
  have l := ok (i-1-1) j
  have d := ok i (j-1-1)
  grind

theorem start (a : Active s i) (b : ¬Active s (i-1)) : Alternates (c i) := by
  intro j
  have q := ok i j
  have r := ok.off b j
  grind

theorem line (a : Active s i) : Line (c i) := by
  by_cases b : Active s (i-1)
  · intro j
    have same := ok.diagonal a b (j+1)
    rw [show j+1-1=j by omega] at same
    have m := ok i j
    grind
  exact (ok.start a b).line

end Consistent

/-- F i records the word at level i, indexed by j-i.
Inactive levels use the zero word so that the parametrisation is unique. -/
def Phases (s : Int → Bool) (F : Sheet) :=
  ∀ i, (¬Active s i → ∀ d, F i d = false) ∧
    (Active s i → Line (F i) ∧
      (¬Active s (i-1) → Alternates (F i)) ∧
      (Active s (i-1) → F i = F (i-1)))

def read (c : Sheet) : Sheet := fun i d => c i (d+i)

def paint (F : Sheet) : Sheet := fun i j => F i (j-i)

theorem recover (c : Sheet) : paint (read c) = c := by
  funext i j
  simp [paint,read]

theorem identify (F : Sheet) : read (paint F) = F := by
  funext i d
  simp [paint,read]

theorem extract (ok : Consistent s c) : Phases s (read c) := by
  intro i
  refine ⟨fun a d => ok.off a _,fun a => ⟨?_,?_,?_⟩⟩
  · intro d
    unfold read
    rw [show d-1+i=d+i-1 by omega,show d+1+i=d+i+1 by omega]
    exact ok.line a _
  · intro b d
    unfold read
    rw [show d-1+i=d+i-1 by omega]
    exact ok.start a b _
  intro b
  funext d
  unfold read
  rw [show d+(i-1)=d+i-1 by omega]
  exact ok.diagonal a b _

theorem assemble (q : Phases s F) : Consistent s (paint F) := by
  intro i j
  unfold paint
  by_cases a : Active s i
  · obtain ⟨one,two,three⟩ := (q i).2 a
    by_cases b : Active s (i-1)
    · have r := one (j-i)
      rw [← three b,show j-(i-1)=j-i+1 by omega,show j-1-i=j-i-1 by omega]
      grind
    have d := two b (j-i)
    have z := (q (i-1)).1 b (j-(i-1))
    rw [show j-1-i=j-i-1 by omega]
    grind
  have z := (q i).1 a (j-i)
  grind

theorem centre_codes : Consistent s c ↔ ∃ F, Phases s F ∧ c = paint F := by
  constructor
  · exact fun ok => ⟨read c,extract ok,(recover c).symm⟩
  rintro ⟨F,q,rfl⟩
  exact assemble q

/-- One compatible family for every word of dyadic marks. -/
def stripes (s : Int → Bool) : Sheet :=
  fun i d => s i && s (i-1) && decide (d%2 = 1)

private theorem stripe_alt : Alternates (fun d => decide (d%2 = 1)) := by
  intro j
  apply Bool.eq_iff_iff.mpr
  simp
  omega

theorem striped (s : Int → Bool) : Phases s (stripes s) := by
  intro i
  constructor
  · intro a d
    unfold Active at a
    simp [stripes,a]
  intro a
  have e : stripes s i = (fun d => decide (d%2 = 1)) := by
    funext d
    simp [stripes,a.1,a.2]
  refine ⟨by rw [e]; exact stripe_alt.line, fun _ => by rw [e]; exact stripe_alt,?_⟩
  intro b
  rw [e]
  funext d
  simp [stripes,b.1,b.2]

def stripedGrid (s : Int → Bool) := layout s (paint (stripes s))

theorem any_marks (s : Int → Bool) :
    Law 2 3 (stripedGrid s) ∧ Five (stripedGrid s) ∧ code (stripedGrid s) = s := by
  have a := full23 (assemble (striped s))
  exact ⟨a.1,a.2,rfl⟩

theorem possibilities (n : Nat) :
    (∃ X, Law 2 3 X ∧ Five X ∧ delay 2 X 0 0 = n) ↔ n = 0 ∨ n = 1 ∨ n = 5 := by
  constructor
  · rintro ⟨X,_,_,rfl⟩
    simp only [delay]
    split
    · simp
    split
    · simp
    split <;> simp
  rintro (rfl|rfl|rfl)
  · let s : Int → Bool := fun _ => false
    exact ⟨_,(any_marks s).1,(any_marks s).2.1,by decide +kernel⟩
  · let s : Int → Bool := fun i => decide (i < 0)
    exact ⟨_,(any_marks s).1,(any_marks s).2.1,by decide +kernel⟩
  let s : Int → Bool := fun _ => true
  exact ⟨_,(any_marks s).1,(any_marks s).2.1,by decide +kernel⟩

def diagonals (f : Int → Bool) := layout (fun _ => true) (paint (fun _ => f))

theorem full_line {f : Int → Bool} (a : Line f) :
    Law 2 3 (diagonals f) ∧ Five (diagonals f) := by
  apply full23
  apply assemble
  intro i
  have b : Active (fun _ => true) i := ⟨rfl,rfl⟩
  have c : Active (fun _ => true) (i-1) := ⟨rfl,rfl⟩
  exact ⟨fun z => (z b).elim,fun _ => ⟨a,fun z => (z c).elim,fun _ => rfl⟩⟩

/-- On these abstract arrays both traces exist, but they coincide from
offset 4 to the centre. Realizability by the game is a separate question. -/
theorem merged {f : Int → Bool} (a : Line f) :
    Two 2 3 (diagonals f) ∧ ¬∃ p, Split 2 3 (diagonals f) p := by
  obtain ⟨h,w⟩ := full_line a
  have g : Rank.Star 2 3 := .inr ⟨rfl,rfl⟩
  refine ⟨two g h w,?_⟩
  rw [split_iff g h w]
  change ¬ 5 < 3
  decide

theorem period_three : Line (fun d => decide (d%3=0)) := by
  intro d
  simp
  omega

theorem two_without_split :
    ∃ X, Law 2 3 X ∧ Five X ∧ Two 2 3 X ∧ ¬∃ p, Split 2 3 X p :=
  ⟨_,(full_line period_three).1,(full_line period_three).2,merged period_three⟩

end IMark.Long.Inverse.Quiet
