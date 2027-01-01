import IMark.Research.Density

/-!
# Finite changes to the self-recursive game

Both division moves in this file read the sequence itself. This is a
variation of the initial-value problem, not a guessed trace in the paper.
The definitions separate a forced nonzero at an injected heap from a
position at which a normal move already prevents a zero.
-/

namespace IMark.Long.SparseWaves

open scoped Classical

variable {u v m n d k : Nat} {E Z B : Nat → Prop}

/-- A zero is permitted by every legal follower at this heap. -/
def Free (u v : Nat) (Z : Nat → Prop) (n : Nat) : Prop :=
  ¬ Z (n-u) ∧ ¬ Z (n-v) ∧ (2 ∣ n → ¬ Z (n/2)) ∧ (3 ∣ n → ¬ Z (n/3))

/-- Every forced bit is effective. All other heaps obey the game rule. -/
structure Response (u v : Nat) (Z B : Nat → Prop) : Prop where
  law : ∀ n, v ≤ n → (Z n ↔ Free u v Z n ∧ ¬ B n)
  effective : ∀ n, B n → v ≤ n ∧ Free u v Z n

/-- An event and its first appearance along its ray. -/
def Birth (E : Nat → Prop) (n : Nat) := E n ∧ ¬ E (n/3)

def Twice (E : Nat → Prop) (n : Nat) := 2 ∣ n ∧ E (n/2)

theorem twice_two (E : Nat → Prop) (n : Nat) : Twice E (2*n) ↔ E n := by
  simp [Twice,Nat.dvd_mul_right]

/-- A finite or infinite set of origins and all their positive-scale images. -/
def Rays (S : Nat → Prop) (x : Nat) := ∃ m j, S m ∧ x = 3^j*m

theorem Rays.first {S : Nat → Prop} (e : S n) : Rays S n :=
  ⟨n,0,e, by simp⟩

theorem Rays.next {S : Nat → Prop} (e : Rays S n) : Rays S (3*n) := by
  obtain ⟨m,j,he,rfl⟩ := e
  exact ⟨m,j+1,he,by rw [Nat.pow_succ',Nat.mul_assoc]⟩

theorem Rays.origin {S : Nat → Prop} (h : Birth (Rays S) n) : S n := by
  obtain ⟨⟨m,j,e,rfl⟩,first⟩ := h
  cases j with
  | zero => simpa using e
  | succ j =>
    exact False.elim (first ⟨m,j,e,by rw [Nat.pow_succ',Nat.mul_assoc,
      Nat.mul_div_cancel_left _ (by decide : 0 < 3)]⟩)

/-- An unrestricted finite initial segment followed by genuine mex updates. -/
def SelfTail (u v N : Nat) (f : Nat → Nat) : Prop :=
  ∀ n, N ≤ n → f n = mex ((moves u v n).map f)

/-- Restart a game from a prescribed numerical prefix. -/
def restart (u v N : Nat) (seed : Nat → Nat) (n : Nat) : Nat :=
  if n < N then seed n else
    mex ((moves u v n).attach.map fun q => restart u v N seed q.val)
termination_by n
decreasing_by exact smaller q.property

theorem restart_tail (u v N : Nat) (seed : Nat → Nat) :
    SelfTail u v N (restart u v N seed) := by
  intro x hx
  rw [restart,ite_eq_right (by omega)]
  simp

private theorem update (hu : 0 < u) (hv : u < v) (hn : v ≤ n)
    {f : Nat → Nat} (h : f n = mex ((moves u v n).map f)) :
    f n = 0 ↔ Free u v (fun m => f m = 0) n := by
  rw [h,mex_eq_zero_iff]
  simp [moves,IMark.moves,hu,show 0 < v by omega,show u ≤ n by omega,hn,
    divisions, Free, eq_comm]
  <;> grind

/-- A finite set of interventions can be isolated exactly, without
replacing the numerical values between them. -/
def altered (u v : Nat) (Z B : Nat → Prop) (f : Nat → Nat) : Prop :=
  (∀ n, n < v → f n = if Z n then 0 else 1) ∧
  (∀ n, v ≤ n → ¬ B n → f n = mex ((moves u v n).map f)) ∧
  (∀ n, B n → f n = 1 ∧ mex ((moves u v n).map f) = 0)

private noncomputable def play (u v : Nat) (Z B : Nat → Prop) (n : Nat) : Nat :=
  if n < v then (if Z n then 0 else 1) else
  if B n then 1 else mex ((moves u v n).attach.map fun q => play u v Z B q.val)
termination_by n
decreasing_by exact smaller q.property

private theorem play_eq (u v : Nat) (Z B : Nat → Prop) (n : Nat) :
    play u v Z B n = if n < v then (if Z n then 0 else 1) else
      if B n then 1 else mex ((moves u v n).map (play u v Z B)) := by
  rw [play]
  simp

theorem Response.intervene (h : Response u v Z B) (hu : 0 < u) (hv : u < v) :
    ∃ f, altered u v Z B f ∧ ∀ n, f n = 0 ↔ Z n := by
  let f := play u v Z B
  have normal (n : Nat) (hn : v ≤ n) (hb : ¬ B n) :
      f n = mex ((moves u v n).map f) := by
    simpa [show ¬ n < v by omega,hb] using play_eq u v Z B n
  have seed (n : Nat) (hn : n < v) : f n = if Z n then 0 else 1 := by
    simpa [hn] using play_eq u v Z B n
  have at_drop (n : Nat) (hb : B n) : f n = 1 := by
    have := (h.effective n hb).1
    simpa [show ¬ n < v by omega,hb] using play_eq u v Z B n
  have correct (n : Nat) : f n = 0 ↔ Z n := by
    induction n using Nat.strongRecOn with
    | ind n ih =>
      by_cases low : n < v
      · simp [seed n low]
      have hn : v ≤ n := by omega
      by_cases b : B n
      · simp [at_drop n b,h.law n hn,b]
      rw [update hu hv hn (normal n hn b), h.law n hn,and_iff_left b]
      simp only [Free,ih (n-u) (by omega),ih (n-v) (by omega),
        ih (n/2) (by omega),ih (n/3) (by omega)]
  refine ⟨f,⟨seed,normal,?_⟩,correct⟩
  intro n b
  have ⟨hn,hfree⟩ := h.effective n b
  refine ⟨at_drop n b, ?_⟩
  rw [mex_eq_zero_iff]
  have hf : Free u v (fun m => f m = 0) n := by simpa only [Free,correct] using hfree
  simp [moves,IMark.moves,hu,show 0 < v by omega,show u ≤ n by omega,hn,
    divisions, Free, eq_comm] at hf ⊢
  <;> grind

theorem Response.restart_valid (h : Response u v Z B) (hu : 0 < u) (hv : u < v)
    (a N : Nat) (low : a+v ≤ N) (wide : 3*a ≤ N) (stop : ∀ n, N ≤ n → ¬ B n)
    (seed : Nat → Nat) (known : ∀ n, a ≤ n → n < N → (seed n = 0 ↔ Z n)) :
    ∀ n, a ≤ n → (restart u v N seed n = 0 ↔ Z n) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn
    by_cases e : n < N
    · rw [restart,ite_eq_left e]
      exact known n hn e
    rw [update hu hv (by omega) (restart_tail u v N seed n (by omega)), h.law n (by omega),
      and_iff_left (stop n (by omega))]
    simp only [Free]
    rw [ih (n-u) (by omega) (by omega),ih (n-v) (by omega) (by omega),
      ih (n/2) (by omega) (by omega),ih (n/3) (by omega) (by omega)]

theorem Response.restart_exists (h : Response u v Z B) (hu : 0 < u) (hv : u < v)
    (a N : Nat) (low : a+v ≤ N) (wide : 3*a ≤ N) (stop : ∀ n, N ≤ n → ¬ B n) :
    ∃ f, (∀ n, n < a → f n = value u v n) ∧ (∀ n, a ≤ n → n < N → f n ≤ 1) ∧
      SelfTail u v N f ∧ ∀ n, a ≤ n → (f n = 0 ↔ Z n) := by
  let seed := fun n => if n < a then value u v n else if Z n then 0 else 1
  let f := restart u v N seed
  have follow : SelfTail u v N f := restart_tail u v N seed
  refine ⟨f,?_,?_,follow,?_⟩
  · intro n hn
    unfold f
    rw [restart,ite_eq_left (by omega)]
    simp [seed,hn]
  · intro n hn lt
    unfold f
    rw [restart,ite_eq_left lt]
    simp only [seed,ite_eq_right (show ¬ n < a by omega)]
    split <;> omega
  apply h.restart_valid hu hv a N low wide stop seed
  intro n hn _
  simp [seed,show ¬ n < a by omega]

end IMark.Long.SparseWaves
