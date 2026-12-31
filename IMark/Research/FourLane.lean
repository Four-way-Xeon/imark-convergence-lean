import IMark.Research.FourLaneData

/-!
# A four-row obstruction without prescribed residues

Give each of the rows 1,2,3,6 an arbitrary complete progression of
true zeros modulo five on the same top interval. Under a uniform
bound, opposite offsets are forced on rows 2 and 3. The local tables
either contradict the four progressions or force a second progression
free of division gates on row 2 or 6. The latter progression conflicts
with an actual zero by subtraction.

The proof covers all positions on the free progression by sliding
the certified windows. Its starting point is unrestricted.
-/

namespace IMark.Long.FourLane

open Tracks
open LaneGrid (Opposite)

variable {s : LaneGrid.Check.Spec} {u v A B c r d m q : Nat}

/-- The four residues are measured after projection to the top row.
They can be chosen independently, including coincident choices. -/
def Square (u v A B : Nat) : Prop :=
  ∃ r a b p, Bands.Full u v 1 A B r ∧ Bands.Full u v 2 A B a ∧
    Bands.Full u v 3 A B b ∧ Bands.Full u v 6 A B p

private def rival (s : LaneGrid.Check.Spec) := if mode s = 2 then 1 else 0

private theorem cases_mode (s : LaneGrid.Check.Spec) :
    mode s = 0 ∨
    (mode s = 2 ∧ s.u = 1 ∧ s.x = 4) ∨
    (mode s = 6 ∧ (s.z = s.u ∨ s.z = 5-s.u)) := by
  unfold mode
  split <;> try omega
  split <;> omega

/-- The 18 half positions and 12 third positions cover every possible
division on the indicated residue within the aligned window. -/
private theorem slot (hk : mode s = 2 ∨ mode s = 6)
    (hd : d = 2 ∨ d = 3) (div : mode s*d ∣ m)
    (hl : A+2520 ≤ m) (hr : m+4095 ≤ B) (eq : m%5 = (r+rival s)%5) :
    ∃ k i, Aligned s A B r k ∧ i < 30 ∧
      (spot s i).atIndex k = m/(mode s*d) := by
  rcases hk with h|h
  · let k := (m-1440)/72-(((m-1440)/72+5-(3*r)%5)%5)
    have left : 72*k+1440 ≤ m := by unfold k; omega
    have right : m < 72*k+1800 := by unfold k; omega
    have rem : (72*k)%5 = r%5 := by unfold k; omega
    have frame : Aligned s A B r k := by
      constructor <;> simp [slope,h] <;> omega
    simp only [rival,h,ite_true] at eq
    rw [h] at div
    rcases hd with rfl|rfl
    · refine ⟨k,(m-72*k-1456)/20,frame,?_,?_⟩
      · omega
      simp only [spot,ResidueHits.Point.atIndex,h,ite_true]
      split <;> simp only <;> omega
    · refine ⟨k,18+(m-72*k-1446)/30,frame,?_,?_⟩
      · omega
      simp only [spot,ResidueHits.Point.atIndex,h,ite_true]
      split <;> simp only <;> omega
  · let k := (m-1440)/216-(((m-1440)/216+5-r%5)%5)
    have left : 216*k+1440 ≤ m := by unfold k; omega
    have right : m < 216*k+2520 := by unfold k; omega
    have rem : (216*k)%5 = r%5 := by unfold k; omega
    have frame : Aligned s A B r k := by
      constructor <;> simp [slope,h] <;> omega
    simp [rival,h] at eq
    rw [h] at div
    rcases hd with rfl|rfl
    · refine ⟨k,(m-216*k-1440)/60,frame,?_,?_⟩
      · omega
      simp only [spot,ResidueHits.Point.atIndex,h,show ¬ (6:Nat) = 2 by decide,ite_false]
      split <;> simp only <;> omega
    · refine ⟨k,18+(m-216*k-1440)/90,frame,?_,?_⟩
      · omega
      simp only [spot,ResidueHits.Point.atIndex,h,show ¬ (6:Nat) = 2 by decide,ite_false]
      split <;> simp only <;> omega

private theorem Frame.closed (f : Frame s A B r) (g : Rank.Star s.u s.v)
    (ho : Opposite s.u s.x s.y) (hz : s.z < 5) (hk : mode s = 2 ∨ mode s = 6)
    (hd : d = 2 ∨ d = 3) (div : mode s*d ∣ m)
    (hl : A+2520 ≤ m) (hr : m+4095 ≤ B) (eq : m%5 = (r+rival s)%5) :
    value s.u s.v (m/(mode s*d)) ≠ 0 := by
  intro z
  obtain ⟨k,i,aligned,hi,e⟩ := slot hk hd div hl hr eq
  obtain ⟨hints,ok⟩ := verified (i := i) g ho hz (by split <;> omega)
  exact test_sound g f aligned (fun _ => by rwa [e]) ok

private theorem Frame.free (f : Frame s A B r) (g : Rank.Star s.u s.v)
    (ho : Opposite s.u s.x s.y) (hz : s.z < 5) (hk : mode s = 2 ∨ mode s = 6)
    {L U : Nat} (lo : A+2520 ≤ mode s*L) (hi : mode s*U+4095 ≤ B)
    (hq : (mode s*q)%5 = (r+rival s)%5) :
    Bands.Free s.u s.v L U q := by
  intro n ln un nr gate
  have l := Nat.le_trans lo (Nat.mul_le_mul_left (mode s) ln)
  have h := Nat.mul_le_mul_left (mode s) un
  have rem : (mode s*n)%5 = (r+rival s)%5 := by
    rw [Nat.mul_mod,nr,← Nat.mul_mod,hq]
  have block (d : Nat) (hd : d = 2 ∨ d = 3) (dv : d ∣ n) :
      value s.u s.v (n/d) ≠ 0 := by
    have hdv := Nat.mul_dvd_mul (Nat.dvd_refl (mode s)) dv
    have hb := f.closed g ho hz hk hd hdv l (by omega) rem
    rwa [← Nat.div_div_eq_div_mul, Nat.mul_div_cancel_left _ (by omega : 0 < mode s)] at hb
  rcases gate_cases gate with ⟨hd,hz⟩|⟨hd,hz⟩
  · exact block 2 (.inl rfl) hd hz
  exact block 3 (.inr rfl) hd hz

private theorem Frame.impossible (f : Frame s A B r) (g : Rank.Star s.u s.v)
    (ho : Opposite s.u s.x s.y) (hz : s.z < 5)
    (hc : PaperBound s.u s.v c) (hw : A+6*c+7340 ≤ B) : False := by
  by_cases direct : mode s = 0
  · let k := A/648+1+(2*r+5-(A/648+1)%5)%5
    have al : Aligned s A B r k := by
      constructor <;> simp [slope,direct,k] <;> omega
    obtain ⟨_,ok⟩ := verified (i := 0) g ho hz (by split <;> omega)
    exact test_sound g f al (fun h => False.elim (h direct)) ok
  have cases := (cases_mode s).resolve_left direct
  have hk : mode s = 2 ∨ mode s = 6 := by omega
  let L := (A+2520)/mode s+1
  let q := if mode s = 2 then 3*(r+1) else r
  have lo : A+2520 ≤ mode s*L := Nat.le_of_lt (Nat.lt_mul_div_succ _ (by omega))
  have hi : mode s*(L+c+10)+4095 ≤ B := by
    unfold L
    rcases hk with h|h <;> rw [h] <;> omega
  have hq : (mode s*q)%5 = (r+rival s)%5 := by rcases hk with h|h <;> simp [q,rival,h] <;> omega
  have free := f.free g ho hz hk lo hi hq
  let n := L+c+6+(q+5-(L+c+6)%5)%5
  have hn : L+c+6 ≤ n ∧ n ≤ L+c+10 ∧ n%5 = q%5 := by unfold n; omega
  have ln : 0 < L := Nat.succ_pos _
  have rem : (mode s*n)%5 = (r+rival s)%5 := by
    rw [Nat.mul_mod,hn.2.2,← Nat.mul_mod,hq]
  have p := free.after g hc hn.1 hn.2.1 hn.2.2
  have ht : s.u+s.v = 5 := by unfold Rank.Star at g; omega
  have hit (e j : Nat) (he : e = s.u ∨ e = s.v)
      (full : Bands.Full s.u s.v (mode s) A B (r+j))
      (eq : (mode s*(n-e))%5 = (r+j)%5) : False := by
    have h := full (mode s*(n-e)) (Nat.le_trans (by omega : A ≤ mode s*L)
      (Nat.mul_le_mul_left _ (by omega))) (Nat.le_trans
        (Nat.mul_le_mul_left _ (by omega : n-e ≤ L+c+10)) (by omega))
      eq (Nat.dvd_mul_right _ _)
    rw [Nat.mul_div_cancel_left _ (by omega : 0 < mode s)] at h
    rcases he with rfl|rfl
    · exact sub_u_ne g.pos.1 (by omega) p h
    exact sub_v_ne (by have := g.pos; omega) (by omega) p h
  rcases cases with ⟨h,hu,hx⟩|⟨h,hz⟩
  · apply hit s.u s.x (.inl rfl) (by rw [h]; exact f.half)
    rw [h]
    simp [rival,h] at rem
    omega
  rcases hz with h₁|h₁
  · apply hit s.v s.z (.inr rfl) (by rw [h]; exact f.sixth)
    rw [h]
    simp [rival,h] at rem
    omega
  apply hit s.u s.z (.inl rfl) (by rw [h]; exact f.sixth)
  rw [h]
  simp [rival,h] at rem
  omega

theorem Square.bound (sq : Square u v A B) (g : Rank.Star u v) (hc : PaperBound u v c) :
    B < A+6*c+7340 := by
  apply Nat.lt_of_not_ge
  intro hw
  obtain ⟨r,a,b,p,top,half,third,sixth⟩ := sq
  let off := fun t => (t+5-r%5)%5
  have eq (t : Nat) : (r+off t)%5 = t%5 := by unfold off; omega
  have lt (t : Nat) : off t < 5 := by unfold off; omega
  have sides := LaneGrid.opposite g hc (by omega) top half third (eq a) (eq b) (lt a) (lt b)
  have frame : Frame ⟨u,v,off a,off b,off p⟩ A B r :=
    ⟨top,(fun m hl hr e => half m hl hr (e.trans (eq a))),
      (fun m hl hr e => third m hl hr (e.trans (eq b))),
      (fun m hl hr e => sixth m hl hr (e.trans (eq p)))⟩
  exact frame.impossible g sides (lt p) hc hw

theorem no_bound (g : Rank.Star u v)
    (h : ∀ w, ∃ A B, A+w ≤ B ∧ Square u v A B) : ¬ ∃ c, PaperBound u v c := by
  rintro ⟨c,hc⟩
  obtain ⟨A,B,le,sq⟩ := h (6*c+7340)
  have := sq.bound g hc
  omega

end IMark.Long.FourLane
