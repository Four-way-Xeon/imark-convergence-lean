import IMark.Research.CommonRayRecover

/-!
# Counting the overlap of the two sets of losing positions

Each five-heap block starts at 5*n-1. When the two rules hold, the
overlap consists of one possible first-game event and the left and
right events of the second game. A factor-three interval aligned at
120*n-6 makes all three event counts stationary.
-/

namespace IMark.Long.CommonRay

open CommonThin SevenGrid.Left Rank.Phase14 Density Waves23
open scoped Classical

variable {a b m n k x : Nat}

def leftBit (n : Nat) := mark 2 3 (5*n-1)
def rightBit (n : Nat) := mark 2 3 (5*n+1)
def nextBit (n : Nat) := Tail.hit (n+1)

private theorem cell14 (h : A x → B x) :
    bit x + mark 1 4 x + mark 2 3 x = 1 + mark 1 4 x := by
  unfold bit Win A B mark at *
  split <;> split <;> split <;> grind

private theorem cell23 (h : B x → A x) :
    bit x + mark 1 4 x + mark 2 3 x = 1 + mark 2 3 x := by
  unfold bit Win A B mark at *
  split <;> split <;> split <;> grind

theorem Rules.block (h : Rules a b) (l : cut a b ≤ n) :
    wins (5*n-1) 5 + count 1 4 (5*n-1) 5 + count 2 3 (5*n-1) 5 =
      5 + leftBit n + rightBit n + nextBit n := by
  have u := cell23 (h.left l)
  have v := cell23 (h.right l)
  have w := cell14 (h.three l)
  unfold cut at l
  have z := h.first.center n (by omega)
  have off : ¬ A (5*n+2) := h.first.right_off n (by omega)
  have q := cell14 (x := 5*n) (fun e => False.elim (z e))
  have r := cell14 (fun e => False.elim (off e))
  have small : mark 1 4 (5*n)=0 := by simp [mark,z]
  have no : mark 1 4 (5*n+2)=0 := by unfold A at off; simp [mark,off]
  unfold wins count leftBit rightBit nextBit Tail.hit
  simp only [total,Nat.add_zero,show 5*n-1+1=5*n by omega,
    show 5*n+1+1=5*n+2 from rfl,show 5*n+2+1=5*n+3 from rfl,
    show 5*(n+1)-2=5*n+3 by omega]
  omega

theorem Rules.sum (h : Rules a b) (l : cut a b ≤ n) (k : Nat) :
    wins (5*n-1) (5*k) + count 1 4 (5*n-1) (5*k) + count 2 3 (5*n-1) (5*k) =
      5*k + total leftBit n k + total rightBit n k + total Tail.hit (n+1) k := by
  induction k generalizing n with
  | zero => simp [wins,count,total]
  | succ k ih =>
    have s := h.block l
    have p := ih (n := n+1) (by omega)
    have pos : 0 < n := by unfold cut at l; omega
    unfold wins count nextBit at *
    rw [Nat.mul_succ, Nat.add_comm (5*k),total_add,total_add,total_add,
      show 5*n-1+5=5*(n+1)-1 by omega,
      show total leftBit n (k+1)=leftBit n+total leftBit (n+1) k from rfl,
      show total rightBit n (k+1)=rightBit n+total rightBit (n+1) k from rfl,
      show total Tail.hit (n+1) (k+1)=Tail.hit (n+1)+total Tail.hit (n+1+1) k from rfl]
    omega

private theorem left_zero (h : Rays.Law b) (l : 2*b ≤ n) (m : ¬ 3 ∣ n/2) :
    leftBit n=0 := by
  have e : ¬ L (5*n) := by
    intro p
    apply m
    rcases (double_left h l).mp p with ⟨_,q⟩|⟨_,q,_⟩ <;>
      exact ((h.even _ (by omega)).mp q).1
  change value 2 3 (5*n-1) ≠ 0 at e
  simp [leftBit,mark,e]

private theorem right_zero (h : Rays.Law b) (l : b ≤ n) (d : ¬2 ∣ n) :
    rightBit n=0 := by
  have e : value 2 3 (5*n+1) ≠ 0 := fun p => d ((h.right _ l).mp p).1
  simp [rightBit,mark,e]

private theorem shift {f : Nat → Nat} (l : 1 ≤ n)
    (a : f (n-1)=0) (b : f (3*n-1)=0) :
    total f (n-1) (2*n) = total f n (2*n) := by
  have e := slide f (n-1) (2*n)
  rw [show n-1+2*n=3*n-1 by omega,show n-1+1=n by omega,a,b] at e
  omega

theorem first_count (h : Tail.Law a) (l : a ≤ n) :
    count 1 4 (120*n-6) (240*n) + 2*Tail.seeds a = 96*n := by
  have p := h.pos
  have empty (m : Nat) (u : a ≤ m) : Tail.deficit (24*m-1)=0 := by
    have z : ¬ Tail.event (24*m-1) := fun q => by
      have := ((h.triple _ (by omega)).mp q).1
      omega
    have t : ¬ Tail.event (12*m) := fun q => h.odd _ (by omega) q (by omega)
    unfold Tail.deficit Tail.echoHit
    rw [ite_eq_left (by omega),show (24*m-1+1)/2=12*m by omega]
    unfold Tail.event at z t
    simp [Tail.hit,mark,z,t]
  have eq := h.interval_count (n := 24*n-1) (by omega) (2*(24*n))
  rw [shift (n := 24*n) (by omega) (empty n l)
    (by rw [show 3*(24*n)-1=24*(3*n)-1 by omega]; exact empty _ (by omega)),
    h.deficit_count (by omega),show 5*(24*n-1)-1=120*n-6 by omega,
    show 5*(2*(24*n))=240*n by omega] at eq
  omega

private noncomputable def indicator (P : Prop) := if P then 1 else 0

private theorem sample (h : Rays.Law b) (l : b ≤ n) :
    leftBit (2*n)=indicator (Rays.event n) ∧
    leftBit (2*n+1)=indicator (RayCounts.paired n) := by
  have p : value 2 3 (10*n+5-1)=0 ↔ RayCounts.paired n := h.odd n l
  have q : value 2 3 (10*n-1)=0 ↔ Rays.event n := Iff.rfl
  unfold leftBit mark indicator
  rw [show 5*(2*n)=10*n by omega,show 5*(2*n+1)=10*n+5 by omega]
  exact ⟨by split <;> split <;> grind,by split <;> split <;> grind⟩

private theorem total_left (h : Rays.Law b) (l : b ≤ n) (k : Nat) :
    total leftBit (2*n) (2*k) =
      total (fun i => indicator (Rays.event i)) n k +
      total (fun i => indicator (RayCounts.paired i)) n k := by
  induction k generalizing n with
  | zero => simp [total]
  | succ k ih =>
    obtain ⟨a,c⟩ := sample h l
    have p := ih (n := n+1) (by omega)
    rw [show 2*(k+1)=2+2*k by omega,total_add,
      show 2*n+2=2*(n+1) by omega,p]
    simp only [total,Nat.add_zero,a,c]
    omega

private theorem total_right (h : Rays.Law b) (l : b ≤ n) (k : Nat) :
    total rightBit (2*n) (2*k) = total leftBit n k := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    have e : value 2 3 (5*(2*n)+1)=0 ↔ value 2 3 (5*n-1)=0 := by
      change R (5*(2*n)) ↔ L (5*n)
      rw [h.right _ (by omega),and_iff_right (by omega : 2 ∣ 2*n),show 2*n/2=n by omega]
    have t : rightBit (2*n)=leftBit n := by
      unfold rightBit leftBit mark
      split <;> split <;> grind
    have o := right_zero h (n := 2*n+1) (by omega) (by omega)
    rw [show 2*(k+1)=2+2*k by omega,total_add,
      show 2*n+2=2*(n+1) by omega,ih (by omega)]
    simp only [total,Nat.add_zero,t,o]

theorem triple (h : Rays.Law b) (l : b ≤ n) : Rays.event (3*n) ↔ Rays.event n := by
  rw [h.even _ (by omega),and_iff_right (Nat.dvd_mul_right _ _),show 3*n/3=n by omega]

def Stable (P : Nat → Prop) (b : Nat) :=
  ∀ n, b ≤ n → (P (3*n) ↔ P n) ∧ (P n → 3 ∣ n)

theorem Stable.same {P : Nat → Prop} (h : Stable P b) (l : b ≤ n) :
    RayCounts.triples P n = RayCounts.triples P b := by
  let f := fun x => indicator (P x)
  have step (t : Nat) (u : b ≤ t) : total f (t+1) (2*(t+1))=total f t (2*t) := by
    have off (x : Nat) (hx : b ≤ x) (nd : ¬3 ∣ x) : f x=0 := by
      exact ite_eq_right (fun a => nd ((h x hx).2 a))
    have q : total f (3*t) 3=f t := by
      have p : f (3*t)=f t := by
        have eq := (h t u).1
        unfold f indicator
        split <;> split <;> grind
      simp only [total,Nat.add_zero,off (3*t+1) (by omega) (by omega),
        off (3*t+1+1) (by omega) (by omega),p]
    have eq := total_add f t (2*t) 3
    rw [show t+2*t=3*t by omega,q,show 2*t+3=2*(t+1)+1 by omega,total] at eq
    omega
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le l
  clear l
  change total f (b+j) (2*(b+j))=total f b (2*b)
  induction j with
  | zero => rfl
  | succ j ih => rw [Nat.add_succ,step _ (by omega),ih]

theorem event_stable (h : Rays.Law b) : Stable Rays.event b :=
  fun i l => ⟨triple h l,fun q => ((h.even i l).mp q).1⟩

theorem pair_stable (h : Rays.Law b) : Stable RayCounts.paired (8*b) := by
  intro i l
  have e := event_stable h i (by omega)
  refine ⟨?_,fun p => e.2 p.1⟩
  unfold RayCounts.paired
  by_cases d : 8 ∣ i
  · rw [e.1,show 3*i/8=3*(i/8) by omega,triple h (by omega)]
    simp [d,show 8 ∣ 3*i by omega]
  · simp [d,show ¬8 ∣ 3*i by omega]

noncomputable def eventCount (b : Nat) := RayCounts.triples Rays.event b

noncomputable def pairCount (b : Nat) := RayCounts.triples RayCounts.paired (8*b)

private theorem left_count (h : Rays.Law b) (l : 8*b ≤ n) :
    total leftBit (2*n) (2*(2*n)) = eventCount b + pairCount b := by
  rw [total_left h (by omega)]
  change RayCounts.triples Rays.event n + RayCounts.triples RayCounts.paired n = _
  rw [(event_stable h).same (by omega),(pair_stable h).same l]
  rfl

theorem extras (h : Rays.Law b) (l : 4*b ≤ n) :
    total leftBit (24*n-1) (48*n) + total rightBit (24*n-1) (48*n) =
      2*(eventCount b+pairCount b) := by
  have p := h.pos
  rw [show 48*n=2*(24*n) by omega,
    shift (n := 24*n) (by omega) (left_zero h (by omega) (by omega))
      (left_zero h (by omega) (by omega)),
    shift (n := 24*n) (by omega) (right_zero h (by omega) (by omega))
      (right_zero h (by omega) (by omega)),
    show 24*n=2*(12*n) by omega,left_count h (by omega),total_right h (by omega),
    show 12*n=2*(6*n) by omega,left_count h (by omega)]
  omega

end IMark.Long.CommonRay
