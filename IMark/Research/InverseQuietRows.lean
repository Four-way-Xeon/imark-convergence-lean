import IMark.Research.InverseQuietClass
import IMark.Research.InverseRank

/-!
# The two traces under a winning fifth offset

Fix the division inputs of the array while varying the subtraction history.
An explicit competitor and the original row exhaust all solutions. Arbitrarily
far to the left, one bit determines the next full memory. In the second
game the two traces have already merged near the centre exactly on those
dyadic levels where the two adjacent marks are present.
-/

namespace IMark.Long.Inverse.Quiet

open Rank

variable {u v n m t : Nat} {i j : Int} {X : Plane}
  {H p q : Nat → Bool}

def other (u t : Nat) : Bool :=
  let r := t%30
  decide (r%5 = 0 ∨ (u = 1 ∧ (r = 7 ∨ r = 17 ∨ r = 23)) ∨
    (u = 2 ∧ (r = 1 ∨ r = 11 ∨ r = 19)))

def other23 (s : Int → Bool) (i : Int) (t : Nat) : Bool :=
  let drop := s (i-1-1) && !s (i-1)
  if t = 1 then !drop
  else if t = 4 then drop
  else if t = 6 then s (i-1)
  else other 2 t

def rival (u : Nat) (X : Plane) (i j : Int) (t : Nat) : Bool :=
  if u = 1 then other 1 t
  else if t = 0 then !(gate X i j 0)
  else other23 (code X) i t

private theorem cycle (h : n%30 = m%30) : other u n = other u m := by
  simp only [other, h]

private theorem response (g : Star u v) (t : Nat) :
    Rule u v (signal u) (other u) t := by
  have valid : ∀ n : Fin 30, Rule u v (signal u) (other u) n.val := by
    rcases g with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> unfold Rule <;> decide +kernel
  have eq : t%30 = (t%30)%30 := by omega
  unfold Rule
  rw [cycle eq, gated eq, cycle (by omega : (t+u)%30 = (t%30+u)%30),
    cycle (by omega : (t+v)%30 = (t%30+v)%30)]
  exact valid ⟨t%30,by omega⟩

private theorem other_tail (X : Plane) (i j : Int) (ht : 7 ≤ t) :
    rival 2 X i j t = other 2 t := by
  simp [rival, other23, show t ≠ 0 by omega, show t ≠ 1 by omega,
    show t ≠ 4 by omega, show t ≠ 6 by omega]

theorem play23 (s : Int → Bool) (c : Sheet) (i j : Int) :
    Row 2 3 (layout s c) i j (rival 2 (layout s c) i j) := by
  intro t
  by_cases late : 12 ≤ t
  · unfold Rule
    rw [gate_tail _ _ _ _ late, other_tail _ _ _ (by omega : 7 ≤ t),
      other_tail _ _ _ (by omega : 7 ≤ t+2), other_tail _ _ _ (by omega : 7 ≤ t+3)]
    exact response (.inr ⟨rfl,rfl⟩) t
  have cases : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨
      t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [Rule, rival, gate, layout, code, other23, word23, ordinary, other] <;> grind

theorem play (g : Star u v) (h : Law u v X) (w : Five X) (i j : Int) :
    Row u v X i j (rival u X i j) := by
  rcases g with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · rw [classify14 h w]
    exact fun t => response (.inl ⟨rfl,rfl⟩) t
  obtain ⟨s,c,_,e⟩ := complete23.mp ⟨h,w⟩
  rw [e]
  exact play23 s c i j

theorem rival_five (u : Nat) (X : Plane) (i j : Int) :
    rival u X i j 5 = true := by unfold rival; split <;> rfl

/-- Equal memories at offset n determine every smaller offset. -/
private theorem agree (g : Star u v) (a : ∀ t, Rule u v H p t)
    (b : ∀ t, Rule u v H q t)
    (same : ∀ k, k < v → p (n+k) = q (n+k)) (ht : t ≤ n) : p t = q t := by
  have := g.pos
  induction n with
  | zero =>
    rw [show t = 0 by omega]
    exact same 0 (by omega)
  | succ n ih =>
    by_cases e : t = n+1
    · rw [e]
      exact same 0 (by omega)
    apply ih _ (by omega)
    intro k hk
    cases k with
    | zero =>
      have ueq : p (n+u) = q (n+u) := by
        rw [show n+u = n+1+(u-1) by omega]
        exact same _ (by omega)
      have veq : p (n+v) = q (n+v) := by
        rw [show n+v = n+1+(v-1) by omega]
        exact same _ (by omega)
      rw [Nat.add_zero, a n, b n, ueq, veq]
    | succ k =>
      rw [show n+k.succ = n+1+k by omega]
      exact same k (by omega)

private theorem pin14 (a : ∀ k, k ≤ 8 → Rule 1 4 (signal 1) p k) :
    p 1 = !p 5 ∧ p 2 = false ∧ p 3 = false ∧ p 4 = !p 5 := by
  have a1 := a 1 (by decide)
  have a2 := a 2 (by decide)
  have a3 := a 3 (by decide)
  have a4 := a 4 (by decide)
  have a8 := a 8 (by decide)
  simp [Rule,signal,ordinary] at a1 a2 a3 a4 a8
  grind

private theorem pin23 (a : ∀ k, k ≤ 8 → Rule 2 3 (signal 2) p k) :
    p 2 = !p 5 ∧ p 3 = !p 5 ∧ p 4 = false := by
  have a2 := a 2 (by decide)
  have a3 := a 3 (by decide)
  have a4 := a 4 (by decide)
  have a6 := a 6 (by decide)
  simp [Rule,signal,ordinary] at a2 a3 a4 a6
  grind

private theorem pin (g : Star u v)
    (a : ∀ k, k ≤ 8 → Rule u v (signal u) p k)
    (b : ∀ k, k ≤ 8 → Rule u v (signal u) q k)
    (eq : p 5 = q 5) : ∀ k, k < v → p (u+k) = q (u+k) := by
  intro k hk
  rcases g with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · have l := pin14 a
    have r := pin14 b
    have cases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
    rcases cases with rfl|rfl|rfl|rfl <;> grind
  have l := pin23 a
  have r := pin23 b
  have cases : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  rcases cases with rfl|rfl|rfl <;> grind

theorem input (g : Star u v) (h : Law u v X) (w : Five X)
    (i j : Int) (ht : 12 ≤ t) : gate X i j t = signal u t := by
  unfold gate signal
  rw [left g h w (by omega : 4 ≤ t/2),left g h w (by omega : 4 ≤ t/3)]

private theorem shift (g : Star u v) (h : Law u v X) (w : Five X)
    (a : Row u v X i j p) (hn : 12 ≤ n) (d : n%30 = 0) (k : Nat) :
    Rule u v (signal u) (fun z => p (n+z)) k := by
  have r := a (n+k)
  unfold Rule at r
  rw [input g h w i j (by omega), gated (by omega : (n+k)%30 = k%30),
    Nat.add_assoc, Nat.add_assoc] at r
  exact r

/-- One shared bit controls the entire memory to its right. -/
theorem from_bit (g : Star u v) (h : Law u v X) (w : Five X)
    (a : Row u v X i j p) (b : Row u v X i j q)
    (hn : 12 ≤ n) (d : n%30 = 0) (eq : p (n+5) = q (n+5)) (ht : t ≤ n+u) :
    p t = q t := by
  apply agree g a b _ ht
  have same := pin g (fun k _ => shift g h w a hn d k)
    (fun k _ => shift g h w b hn d k) eq
  intro k hk
  rw [Nat.add_assoc]
  exact same k hk

private theorem pigeon (a b c : Bool) : a = b ∨ a = c ∨ b = c := by
  cases a <;> cases b <;> cases c <;> decide

theorem choices (g : Star u v) (h : Law u v X) (w : Five X)
    (a : Row u v X i j p) : p = X i j ∨ p = rival u X i j := by
  by_cases e : p = X i j
  · exact Or.inl e
  by_cases f : p = rival u X i j
  · exact Or.inr f
  obtain ⟨r,first⟩ := Classical.not_forall.mp (mt funext e)
  obtain ⟨s,second⟩ := Classical.not_forall.mp (mt funext f)
  let n := 30*(r+s+1)
  have hn : 12 ≤ n := by unfold n; omega
  have d : n%30 = 0 := by unfold n; omega
  rcases pigeon (p (n+5)) (X i j (n+5)) (rival u X i j (n+5)) with l|m|b
  · exact (first (from_bit g h w a (h i j) hn d l (by unfold n; omega))).elim
  · exact (second (from_bit g h w a (play g h w i j) hn d m (by unfold n; omega))).elim
  have same := from_bit g h w (h i j) (play g h w i j) hn d b (by omega : 5 ≤ n+u)
  rw [w,rival_five] at same
  contradiction

theorem different (w : Five X) (u : Nat) (i j : Int) : rival u X i j ≠ X i j := by
  intro eq
  have e := congrFun eq 5
  rw [w,rival_five] at e
  contradiction

theorem exact_rows (g : Star u v) (h : Law u v X) (w : Five X) :
    Row u v X i j p ↔ p = X i j ∨ p = rival u X i j := by
  refine ⟨choices g h w,?_⟩
  rintro (rfl|rfl)
  · exact h i j
  exact play g h w i j

theorem two (g : Star u v) (h : Law u v X) (w : Five X) : Two u v X :=
  ⟨rival u X 0 0, play g h w 0 0, different w u 0 0, fun _ a =>
    choices g h w (i := 0) (j := 0) a⟩


/-- Number of equal bits starting at the centre. -/
def delay (u : Nat) (X : Plane) (i j : Int) : Nat :=
  if u = 1 then 0 else
  if code X i && code X (i-1) then 5 else if X (i-1) j 0 then 1 else 0

def Together (p q : Nat → Bool) (d : Nat) :=
  (∀ t, t < d → p t = q t) ∧ p d ≠ q d

private theorem delay23 {s : Int → Bool} {c : Sheet} (ok : Consistent s c) (i j : Int) :
    Together (rival 2 (layout s c) i j) (layout s c i j) (delay 2 (layout s c) i j) := by
  have here := ok i j
  have prior := ok i (j-1)
  have lower := ok (i-1) j
  unfold Active at here prior lower
  by_cases both : s i = true ∧ s (i-1) = true
  · have dur : delay 2 (layout s c) i j = 5 := by simp [delay, code_layout, both.1, both.2]
    rw [dur]
    refine ⟨?_,?_⟩
    · intro t ht
      have cases : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 := by omega
      rcases cases with rfl|rfl|rfl|rfl|rfl <;>
        simp [rival,gate,layout,code,other23,word23,ordinary,other,both.1,both.2] <;> grind
    rw [rival_five, (full23 ok).2]
    decide
  have a : c i j = false := by grind
  have b : c i (j-1) = false := by grind
  have dur : delay 2 (layout s c) i j = if c (i-1) j then 1 else 0 := by
    simp [delay,layout,code,word23,both]
  rw [dur]
  cases e : c (i-1) j
  · refine ⟨fun t ht => ?_,?_⟩
    · simp at ht
    simp [rival,gate,layout,a,b,e]
  have d : s (i-1) = true := by grind
  have f : s i = false := by grind
  refine ⟨?_,?_⟩
  · intro t ht
    have tz : t = 0 := by simp at ht; exact ht
    rw [tz]
    simp [rival,gate,layout,a,e]
  simp [rival,layout,code,other23,word23,d,f]

theorem first_difference (g : Star u v) (h : Law u v X) (w : Five X) (i j : Int) :
    Together (rival u X i j) (X i j) (delay u X i j) := by
  rcases g with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · rw [classify14 h w]
    exact ⟨fun _ ht => (Nat.not_lt_zero _ ht).elim,by change true ≠ false; decide⟩
  obtain ⟨s,c,b,rfl⟩ := complete23.mp ⟨h,w⟩
  exact delay23 b i j

theorem every_window (g : Star u v) (h : Law u v X) (w : Five X) (i j : Int) :
    (∀ t, ∃ k, k < v ∧ rival u X i j (t+k) ≠ X i j (t+k)) ↔ delay u X i j < v := by
  obtain ⟨early,diff⟩ := first_difference g h w i j
  constructor
  · intro windows
    obtain ⟨k,hk,ne⟩ := windows 0
    apply Classical.byContradiction
    intro high
    exact ne (early _ (by omega))
  intro small t
  apply Classical.byContradiction
  intro no
  have same (k : Nat) (hk : k < v) : rival u X i j (t+k) = X i j (t+k) :=
    Classical.byContradiction fun ne => no ⟨k,hk,ne⟩
  apply diff
  by_cases d : delay u X i j ≤ t
  · exact agree g (play g h w i j) (h i j) same d
  have e := same (delay u X i j-t) (by omega)
  rwa [Nat.add_sub_of_le (by omega : t ≤ delay u X i j)] at e

theorem split_iff (g : Star u v) (h : Law u v X) (w : Five X) :
    (∃ p, Split u v X p) ↔ delay u X 0 0 < v := by
  constructor
  · rintro ⟨p,play',far⟩
    rcases choices g h w (i := 0) (j := 0) play' with rfl|rfl
    · obtain ⟨_,_,ne⟩ := far 0
      exact (ne rfl).elim
    exact (every_window g h w _ _).mp far
  intro low
  exact ⟨_,play g h w 0 0,(every_window g h w _ _).mpr low⟩

theorem no_bound (g : Star u v) (a : Real u v X) (w : Five X) :
    ¬∃ c, PaperBound u v c := (two_iff g).mpr ⟨X,a,two g (a.law g) w⟩

end IMark.Long.Inverse.Quiet
