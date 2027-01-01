import IMark.Research.InverseQuietHead

/-!
# Complete inverse profiles from the fifth offset

A short local check rules out the first deviation from the ordinary pair
of losing residues beyond the head of each row. The period 30 tracks only
the quotient gates and does not impose periodicity on the unknown profile.
-/

namespace IMark.Long.Inverse.Quiet

def signal (u n : Nat) :=
  (decide (2 ∣ n) && ordinary u (n/2)) || (decide (3 ∣ n) && ordinary u (n/3))

set_option maxHeartbeats 6000000 in
theorem extend14 {r : Nat} (hr : r < 30) (x : Nat → Bool)
    (initial : ∀ t, t < 4 → x t = ordinary 1 (r+t))
    (play : ∀ t, t ≤ 13 → Rule 1 4 (fun z => signal 1 (r+z)) x t) :
    x 4 = ordinary 1 (r+4) := by
  have h0 := initial 0 (by decide)
  have h1 := initial 1 (by decide)
  have h2 := initial 2 (by decide)
  have h3 := initial 3 (by decide)
  have p0 := play 0 (by decide)
  have p1 := play 1 (by decide)
  have p2 := play 2 (by decide)
  have p3 := play 3 (by decide)
  have p4 := play 4 (by decide)
  have p5 := play 5 (by decide)
  have p6 := play 6 (by decide)
  have p7 := play 7 (by decide)
  have p8 := play 8 (by decide)
  have p9 := play 9 (by decide)
  have p10 := play 10 (by decide)
  have p11 := play 11 (by decide)
  have p12 := play 12 (by decide)
  have p13 := play 13 (by decide)
  have choices : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 ∨
      r = 8 ∨ r = 9 ∨ r = 10 ∨ r = 11 ∨ r = 12 ∨ r = 13 ∨ r = 14 ∨ r = 15 ∨
      r = 16 ∨ r = 17 ∨ r = 18 ∨ r = 19 ∨ r = 20 ∨ r = 21 ∨ r = 22 ∨ r = 23 ∨
      r = 24 ∨ r = 25 ∨ r = 26 ∨ r = 27 ∨ r = 28 ∨ r = 29 := by omega
  rcases choices with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|
    rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [Rule, signal, ordinary] at h0 h1 h2 h3 p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 ⊢ <;>
    grind
set_option maxHeartbeats 6000000 in
theorem extend23 {r : Nat} (hr : r < 30) (x : Nat → Bool)
    (initial : ∀ t, t < 3 → x t = ordinary 2 (r+t))
    (play : ∀ t, t ≤ 11 → Rule 2 3 (fun z => signal 2 (r+z)) x t) :
    x 3 = ordinary 2 (r+3) := by
  have h0 := initial 0 (by decide)
  have h1 := initial 1 (by decide)
  have h2 := initial 2 (by decide)
  have p0 := play 0 (by decide)
  have p1 := play 1 (by decide)
  have p2 := play 2 (by decide)
  have p3 := play 3 (by decide)
  have p4 := play 4 (by decide)
  have p5 := play 5 (by decide)
  have p6 := play 6 (by decide)
  have p7 := play 7 (by decide)
  have p8 := play 8 (by decide)
  have p9 := play 9 (by decide)
  have p10 := play 10 (by decide)
  have p11 := play 11 (by decide)
  have choices : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 ∨
      r = 8 ∨ r = 9 ∨ r = 10 ∨ r = 11 ∨ r = 12 ∨ r = 13 ∨ r = 14 ∨ r = 15 ∨
      r = 16 ∨ r = 17 ∨ r = 18 ∨ r = 19 ∨ r = 20 ∨ r = 21 ∨ r = 22 ∨ r = 23 ∨
      r = 24 ∨ r = 25 ∨ r = 26 ∨ r = 27 ∨ r = 28 ∨ r = 29 := by omega
  rcases choices with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|
    rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [Rule, signal, ordinary] at h0 h1 h2 p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 ⊢ <;>
    grind

open Rank

variable {u v t n m : Nat} {i j : Int} {X : Plane}

private theorem cyclic (h : n%30 = m%30) : ordinary u n = ordinary u m := by
  apply Bool.eq_iff_iff.mpr
  simp only [ordinary, decide_eq_true_eq]
  omega

theorem gated (h : n%30 = m%30) : signal u n = signal u m := by
  apply Bool.eq_iff_iff.mpr
  simp only [signal, ordinary, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  omega

/-- Start at offset t-v. All quotient offsets needed to determine
the next bit t are at least 4 and strictly below t. -/
private theorem next (g : Star u v) (h : Law u v X) (large : 16 ≤ t)
    (prior : ∀ s, s < t → 4 ≤ s → ∀ i j, X i j s = ordinary u s) (i j : Int) :
    X i j t = ordinary u t := by
  let a := t-v
  let r := a%30
  let x := fun k => X i j (a+k)
  have hv : 1 ≤ v ∧ v ≤ 4 := by rcases g with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide
  have hr : r < 30 := Nat.mod_lt _ (by decide)
  have cycle (k : Nat) : (a+k)%30 = (r+k)%30 := by
    unfold r
    omega
  have start (k : Nat) (hk : k < v) : x k = ordinary u (r+k) := by
    exact (prior (a+k) (by unfold a; omega) (by unfold a; omega) i j).trans (cyclic (cycle _))
  have play (k : Nat) (hk : k ≤ v+9) :
      Rule u v (fun z => signal u (r+z)) x k := by
    have left := prior ((a+k)/2) (by unfold a; omega) (by unfold a; omega) (i-1) j
    have down := prior ((a+k)/3) (by unfold a; omega) (by unfold a; omega) i (j-1)
    have step := h i j (a+k)
    simp only [Rule, x]
    rw [← gated (cycle k)]
    unfold Rule gate at step
    rw [left, down, Nat.add_assoc, Nat.add_assoc] at step
    exact step
  have get : x v = ordinary u (r+v) := by
    rcases g with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact extend14 hr x start play
    · exact extend23 hr x start (fun k hk => play k (by omega))
  have ans := get.trans (cyclic (cycle v).symm)
  unfold x at ans
  rwa [show a+v=t by unfold a; omega] at ans

/-- An initially ordinary strip of width twelve is already infinite. -/
theorem extend (g : Star u v) (h : Law u v X)
    (head : ∀ i j t, 4 ≤ t → t ≤ 15 → X i j t = ordinary u t)
    (ht : 4 ≤ t) (i j : Int) : X i j t = ordinary u t := by
  induction t using Nat.strongRecOn generalizing i j with
  | ind t ih =>
    by_cases large : 16 ≤ t
    · exact next g h large ih i j
    exact head i j t ht (by omega)

theorem left (g : Star u v) (h : Law u v X) (w : Five X)
    (ht : 4 ≤ t) (i j : Int) : X i j t = ordinary u t := by
  apply extend g h _ ht
  intro a b n lo hi
  rcases g with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact Four.head h (Four.clear h w) a b hi
  exact Three.fixed h w a b lo hi

def plain14 : Plane := fun _ _ => ordinary 1

abbrev Sheet := Int → Int → Bool

def centres (X : Plane) : Sheet := fun i j => X i j 0

def layout (s : Int → Bool) (c : Sheet) : Plane :=
  fun i j t => if t = 0 then c i j else word23 s i t

def Active (s : Int → Bool) (i : Int) := s i = true ∧ s (i-1) = true

def Consistent (s : Int → Bool) (c : Sheet) :=
  ∀ i j, c i j = true ↔ Active s i ∧ c (i-1) j = false ∧ c i (j-1) = false

theorem classify14 (h : Law 1 4 X) (w : Five X) : X = plain14 := by
  funext i j t
  by_cases ht : 4 ≤ t
  · exact left (.inl ⟨rfl,rfl⟩) h w ht i j
  exact Four.head h (Four.clear h w) _ _ (by omega)

theorem classify23 (h : Law 2 3 X) (w : Five X) :
    Consistent (code X) (centres X) ∧ X = layout (code X) (centres X) := by
  have a (i j : Int) :
      X i j 1 = code X i ∧ X i j 2 = !code X (i-1) ∧ X i j 3 = !code X i := by
    have fst := Three.invariant h w i j
    obtain ⟨_,b,c⟩ := Three.first h w i j
    rw [Three.invariant h w (i-1) j] at b
    rw [fst] at c
    exact ⟨fst,b,c⟩
  constructor
  · intro i j
    obtain ⟨_,b,d⟩ := a i j
    have law := h i j 0
    simp [Rule,gate,b,d] at law
    unfold centres Active
    rw [law]
    simp
    grind
  funext i j t
  by_cases ht : 4 ≤ t
  · rw [left (.inr ⟨rfl,rfl⟩) h w ht]
    simp [layout, word23, show t ≠ 0 by omega, show t ≠ 1 by omega,
      show t ≠ 2 by omega, show t ≠ 3 by omega]
  have cases : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 := by omega
  obtain ⟨f,b,d⟩ := a i j
  rcases cases with rfl|rfl|rfl|rfl
  · rfl
  · exact f
  · exact b
  exact d

theorem ordinary_rule (g : Star u v) (t : Nat) :
    Rule u v (signal u) (ordinary u) t := by
  have valid : ∀ n : Fin 30, Rule u v (signal u) (ordinary u) n.val := by
    rcases g with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> unfold Rule <;> decide +kernel
  have eq : t%30 = (t%30)%30 := by omega
  unfold Rule
  rw [cyclic eq, gated eq, cyclic (by omega : (t+u)%30 = (t%30+u)%30),
    cyclic (by omega : (t+v)%30 = (t%30+v)%30)]
  exact valid ⟨t%30,by omega⟩

theorem full14 : Law 1 4 plain14 ∧ Five plain14 :=
  ⟨fun _ _ t => ordinary_rule (.inl ⟨rfl,rfl⟩) t,fun _ _ => rfl⟩

variable {s : Int → Bool} {c : Sheet}

theorem code_layout : code (layout s c) = s := rfl
theorem centres_layout : centres (layout s c) = c := rfl

theorem standard (s : Int → Bool) (c : Sheet) (i j : Int) (ht : 4 ≤ t) :
    layout s c i j t = ordinary 2 t := by
  simp [layout, word23, show t ≠ 0 by omega, show t ≠ 1 by omega,
    show t ≠ 2 by omega, show t ≠ 3 by omega]

theorem gate_tail (s : Int → Bool) (c : Sheet) (i j : Int) (ht : 12 ≤ t) :
    gate (layout s c) i j t = signal 2 t := by
  unfold gate signal
  rw [standard _ _ _ _ (by omega : 4 ≤ t/2), standard _ _ _ _ (by omega : 4 ≤ t/3)]

theorem full23 (ok : Consistent s c) : Law 2 3 (layout s c) ∧ Five (layout s c) := by
  refine ⟨?_,fun _ _ => rfl⟩
  intro i j t
  by_cases late : 12 ≤ t
  · unfold Rule
    rw [gate_tail _ _ _ _ late, standard _ _ _ _ (by omega : 4 ≤ t),
      standard _ _ _ _ (by omega : 4 ≤ t+2), standard _ _ _ _ (by omega : 4 ≤ t+3)]
    exact ordinary_rule (.inr ⟨rfl,rfl⟩) t
  have center := ok i j
  unfold Active at center
  have cases : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨
      t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [Rule, gate, layout, word23, ordinary] <;> grind

theorem complete14 : Law 1 4 X ∧ Five X ↔ X = plain14 := by
  exact ⟨fun a => classify14 a.1 a.2,fun e => e.symm ▸ full14⟩

theorem complete23 : Law 2 3 X ∧ Five X ↔ ∃ s c, Consistent s c ∧ X = layout s c := by
  constructor
  · rintro ⟨h,w⟩
    exact ⟨code X,centres X, classify23 h w⟩
  rintro ⟨s,c,a,rfl⟩
  exact full23 a

theorem unique23 (eq : X = layout s c) : s = code X ∧ c = centres X := by
  rw [eq, code_layout, centres_layout]
  exact ⟨rfl,rfl⟩

theorem no_centres : Consistent s (fun _ _ => false) ↔ Separated s := by
  simp only [Consistent, Active, Separated]
  constructor
  · intro a i hi
    have b := a i 0
    grind
  intro a i j
  have b := a i
  grind

theorem clear14 : Law 1 4 X ∧ Clear X ↔ X = plain14 := by
  refine ⟨fun a => classify14 a.1 (five_of_clear (.inl ⟨rfl,rfl⟩) a.1 a.2),?_⟩
  rintro rfl
  exact ⟨full14.1,fun _ _ => rfl⟩

theorem clear23 : Law 2 3 X ∧ Clear X ↔
    ∃ s, Separated s ∧ X = layout s (fun _ _ => false) := by
  constructor
  · rintro ⟨h,w⟩
    have a := classify23 h (five_of_clear (.inr ⟨rfl,rfl⟩) h w)
    have eq : centres X = (fun _ _ => false) := funext fun i => funext (w i)
    rw [eq,no_centres] at a
    exact ⟨code X,a⟩
  rintro ⟨s,a,rfl⟩
  exact ⟨(full23 (no_centres.mpr a)).1,fun _ _ => rfl⟩

end IMark.Long.Inverse.Quiet
