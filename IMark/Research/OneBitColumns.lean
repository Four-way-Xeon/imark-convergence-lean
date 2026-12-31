import IMark.Research.OneBitFilter
import IMark.Research.Sparse

/-!
# Sixty simultaneous starting heaps

A column records 61 predictions at a common delay. Each column is
stored at a multiple of 64. The extra prediction supplies the last
shifted comparison. Only columns 0 to 39 enter this verification.
-/

namespace IMark.Long.OneBit.Batch

open Rank IMark.Bits

variable {u v b d t j ds word ref : Nat} {start : Bool} {z : Kind}

def col (w t : Nat) := (w >>> (64*t)) % 2^61

def nextCol (u v ds : Nat) (start : Bool) (w t : Nat) : Nat :=
  if t < v then (if start then 2^61-1 else 0)
  else flipLow 61 ((ds >>> t) ||| col w (t-u) ||| col w (t-v))

def valid (u v ds : Nat) (start : Bool) (w : Nat) :=
  (List.range 40).all fun t => col w t == nextCol u v ds start w t

/-- Evaluation only. A wrong result is rejected by `valid`. -/
def build (u v ds : Nat) (start : Bool) : Nat :=
  (List.range 40).foldl (fun w t => w ||| (nextCol u v ds start w t <<< (64*t))) 0

def Reads (u v b ds : Nat) :=
  ∀ i, i < 100 → ds.testBit i = gates u v (b+i)

def Truth (u v b ref : Nat) :=
  ∀ i, 36 ≤ i → i < 100 → ref.testBit i = trueBit u v (b+i)

def init (v : Nat) (start : Bool) := if start then 2^v-1 else 0

theorem valid.read (g : Star u v) (h : Reads u v b ds)
    (ok : valid u v ds start word = true) (hj : j < 61) (ht : t < 40) :
    (col word t).testBit j = run u v (b+j) (init v start) (b+j+t) := by
  induction t using Nat.strongRecOn with
  | ind t ih =>
    have r := beq_iff_eq.mp (List.all_eq_true.mp ok t (List.mem_range.mpr ht))
    rw [r,nextCol]
    by_cases small : t < v
    · rw [ite_eq_left small,run,fromBits,ite_eq_right (show ¬(0 < u ∧ u < v ∧ b+j+v ≤ b+j+t) by omega)]
      have hi : b+j+v-1-(b+j+t) < v := by omega
      have ones (n l : Nat) (p : l < n) : (2^n-1 : Nat).testBit l = true := by simp [p]
      cases start
      · simp [init]
      exact (ones _ _ hj).trans (ones _ _ hi).symm
    unfold run at ih ⊢
    rw [ite_eq_right small,fromBits_tracks g (gates u v) (b+j) (init v start) (b+j+t) (by omega)]
    rw [show b+j+t-u = b+j+(t-u) by have := g.pos; omega,
      show b+j+t-v = b+j+(t-v) by omega]
    have pos := g.pos
    rw [Bool.eq_iff_iff,flipLow_spec hj,Nat.testBit_or,Nat.testBit_or,
      Nat.testBit_shiftRight,h _ (by omega),ih _ (show t-u < t by omega) (by omega),
      ih _ (show t-v < t by omega) (by omega),show b+(t+j) = b+j+t by omega]
    simp

structure Box where
  zero : Nat
  one : Nat
  truth : Nat

def Box.Valid (box : Box) (u v b : Nat) : Prop :=
  Truth u v b box.truth ∧ ∃ ds, Reads u v b ds ∧
    valid u v ds true box.zero = true ∧ valid u v ds false box.one = true

def Box.rival (box : Box) (z : Kind) (t : Nat) :=
  match z with
  | .truth => box.truth >>> t
  | .ones => col box.one t
  | .next => col box.zero (t-1) >>> 1

def Box.atTime (box : Box) (z : Kind) (t : Nat) :=
  col box.zero t ^^^ box.rival z t

def Box.early (box : Box) (z : Kind) :=
  box.atTime z 36 ||| box.atTime z 37 ||| box.atTime z 38 ||| box.atTime z 39

variable {box : Box}

theorem Box.Valid.atTime (ok : box.Valid u v b) (g : Star u v)
    (hj : j < 60) (lo : 36 ≤ t) (hi : t < 40) :
    (box.atTime z t).testBit j = true ↔ ¬ Pass z u v (b+j) t := by
  obtain ⟨truth,ds,h,zero,one⟩ := ok
  have pred (i l : Nat) (m : i < 61) (n : l < 40) :
      (col box.zero l).testBit i = predicted u v (b+i) (b+i+l) :=
    valid.read g h zero m n
  have corr : (box.rival z t).testBit j = other z u v (b+j) (b+j+t) := by
    cases z with
    | truth =>
      rw [Box.rival,other,Nat.testBit_shiftRight,truth _ (by omega) (by omega)]
      congr 1; omega
    | ones => exact valid.read g h one (by omega) hi
    | next =>
      rw [Box.rival,other,Nat.testBit_shiftRight,pred _ _ (by omega) (by omega),
        show b+(1+j) = b+j+1 by omega,show b+j+1+(t-1) = b+j+t by omega]
  rw [Box.atTime,Nat.testBit_xor,pred _ _ (by omega) hi,corr,Pass]
  simp

theorem Box.Valid.early (ok : box.Valid u v b) (g : Star u v) (hj : j < 60) :
    (box.early z).testBit j = true ↔ Detects z u v (b+j) := by
  have bit (t : Nat) (l : 36 ≤ t) (r : t < 40) :=
    Box.Valid.atTime (z := z) ok g hj l r
  simp only [Box.early,Nat.testBit_or,Bool.or_eq_true,bit 36 (by decide) (by decide),
    bit 37 (by decide) (by decide),bit 38 (by decide) (by decide),bit 39 (by decide) (by decide)]
  constructor
  · rintro (((h|h)|h)|h)
    · exact ⟨0,by decide,h⟩
    · exact ⟨1,by decide,h⟩
    · exact ⟨2,by decide,h⟩
    · exact ⟨3,by decide,h⟩
  rintro ⟨i,hi,bad⟩
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl|rfl|rfl|rfl
  · exact .inl (.inl (.inl bad))
  · exact .inl (.inl (.inr bad))
  · exact .inl (.inr bad)
  exact .inr bad

end IMark.Long.OneBit.Batch
