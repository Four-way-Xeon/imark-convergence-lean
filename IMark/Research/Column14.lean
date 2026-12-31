import IMark.Research.AffineSample
import IMark.Research.Transfer14Tail
import IMark.Research.PredecessorBounds
import IMark.Research.Column14Book1
import IMark.Research.Column14Book4
import IMark.Research.Column14Book6
import IMark.Research.Column14Book11
import IMark.Research.Column14Book16
import IMark.Research.Column14Book19
import IMark.Research.Column14Book21
import IMark.Research.Column14Book24
import IMark.Research.Column14Book29

/-!
# Nine individual tests for the game with subtractions 1 and 4

Fix any one of the residues 1, 4, 6, 11, 16, 19, 21, 24 or 29 modulo
thirty. Pointwise convergence holds exactly when the progression has
arbitrarily late winning heaps. A finite interval in the progression
suffices for each requested starting index. The theorem about 10n+1
also combines the three corresponding residues.

All arguments use the actual outcome sequence. No assertion that
the tests succeed for every starting index is made here.
-/

namespace IMark.Long.Column14

open AffineSample Rank
open Rank.Phase14.Tail (Law event)

variable {h b n a : Nat}

theorem good (hh : h ∈ columns) : (scheme h).Good := by
  simp [columns] at hh
  rcases hh with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> unfold Scheme.Good <;> decide +kernel

theorem checked (hh : h ∈ columns) : (scheme h).Excluded := by
  simp [columns] at hh
  rcases hh with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Book1.impossible
  · exact Book4.impossible
  · exact Book6.impossible
  · exact Book11.impossible
  · exact Book16.impossible
  · exact Book19.impossible
  · exact Book21.impossible
  · exact Book24.impossible
  · exact Book29.impossible

theorem at_center (hh : h ∈ columns) (large : 8*group h ≤ n)
    (z : value 1 4 (5*n) = 0) :
    ∃ a, a ∈ scales h ∧ ∃ j, j ≤ a+1 ∧ value 1 4 (30*(a*(n/group h)+j-1)+h) ≠ 0 :=
  Scheme.at_center (good hh) (checked hh) large z

private theorem event_residue (law : Law b) (hn : b ≤ n) (he : event n) :
    n%6 = 3 := by
  have := law.odd _ hn he
  have := ((law.triple _ hn).mp he).1
  omega

theorem forced (law : Law b) (hn : b ≤ n) (hh : h ∈ columns) :
    value 1 4 (30*n+h) = 0 := by
  have left (m : Nat) (hm : b ≤ m) (off : m%6 ≠ 2 ∧ m%6 ≠ 3) :
      value 1 4 (5*m-1) = 0 := by
    apply (law.left_rule _ hm).mpr
    exact ⟨fun e => off.2 (event_residue law hm e), fun e =>
      off.1 (by have := event_residue law (by omega) e; omega)⟩
  have right (m : Nat) (hm : 2*b ≤ m) (off : m%6 ≠ 5) :
      value 1 4 (5*m+1) = 0 := by
    apply (law.right_rule _ (by omega)).mpr
    rintro ⟨d,e⟩
    have := event_residue law (by omega) e
    omega
  simp [columns] at hh
  rcases hh with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · rw [show 30*n+1 = 5*(6*n+0)+1 by omega]
    exact right _ (by omega) (by omega)
  · rw [show 30*n+4 = 5*(6*n+1)-1 by omega]
    exact left _ (by omega) (by omega)
  · rw [show 30*n+6 = 5*(6*n+1)+1 by omega]
    exact right _ (by omega) (by omega)
  · rw [show 30*n+11 = 5*(6*n+2)+1 by omega]
    exact right _ (by omega) (by omega)
  · rw [show 30*n+16 = 5*(6*n+3)+1 by omega]
    exact right _ (by omega) (by omega)
  · rw [show 30*n+19 = 5*(6*n+4)-1 by omega]
    exact left _ (by omega) (by omega)
  · rw [show 30*n+21 = 5*(6*n+4)+1 by omega]
    exact right _ (by omega) (by omega)
  · rw [show 30*n+24 = 5*(6*n+5)-1 by omega]
    exact left _ (by omega) (by omega)
  · rw [show 30*n+29 = 5*(6*n+6)-1 by omega]
    exact left _ (by omega) (by omega)

def low (h : Nat) : Nat :=
  if h = 1 then 4 else if h = 16 then 2 else if h = 19 ∨ h = 24 ∨ h = 29 then 1 else 6

def high (h : Nat) : Nat :=
  if h = 1 ∨ h = 19 then 36 else if h = 24 ∨ h = 29 then 6 else 12

theorem scale_limits (hh : h ∈ columns) (ha : a ∈ scales h) :
    0 < low h ∧ low h ≤ a ∧ a ≤ high h := by
  simp [columns] at hh
  rcases hh with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [low,high,scales] at ha ⊢ <;> omega

/-- The argument and bound are indices in the selected progression. -/
def last (h N : Nat) := high h * (108 * max 8 (N/low h+1) + 3)

theorem next (hh : h ∈ columns) (hp : Pointwise 1 4) (N : Nat) :
    ∃ n, N ≤ n ∧ n ≤ last h N ∧ value 1 4 (30*n+h) ≠ 0 := by
  let A := max 8 (N/low h+1)
  have q : group h = 36 ∨ group h = 72 ∨ group h = 216 := by
    unfold group
    split
    · omega
    split <;> omega
  have ge : 8 ≤ A := by unfold A; omega
  have hz := Phase14.pointwise_iff.mp hp (5*group h*A)
  obtain ⟨m,lo,hi,⟨r,rfl⟩,z⟩ := (Predecessor.window14 _).mp hz
  have range : 8*group h ≤ r ∧ A ≤ r/group h ∧ r/group h ≤ 108*A+2 := by
    rcases q with e|e|e <;> rw [e] at lo hi ⊢ <;> omega
  obtain ⟨a,ha,j,hj,e⟩ := at_center hh range.1 z
  obtain ⟨pos,dl,dh⟩ := scale_limits hh ha
  have small : N < low h*A := by
    rw [Nat.mul_comm]
    exact (Nat.div_lt_iff_lt_mul pos).mp (by unfold A; omega)
  have start := Nat.mul_le_mul dl range.2.1
  have stop := Nat.mul_le_mul dh (show r/group h+1 ≤ 108*A+3 by omega)
  rw [Nat.mul_add a,Nat.mul_one] at stop
  refine ⟨_,by omega,?_,e⟩
  change a*(r/group h)+j-1 ≤ high h*(108*A+3)
  omega

theorem pointwise_iff (hh : h ∈ columns) :
    Pointwise 1 4 ↔ ∀ N, ∃ n, N ≤ n ∧ value 1 4 (30*n+h) ≠ 0 := by
  constructor
  · intro hp N
    obtain ⟨n,lo,_,e⟩ := next hh hp N
    exact ⟨n,lo,e⟩
  · intro many
    apply Classical.byContradiction
    intro no
    obtain ⟨b,law⟩ := Phase14.Tail.failure_iff.mp no
    obtain ⟨n,lo,hz⟩ := many b
    exact hz (forced law lo hh)

theorem pointwise_iff_bounded (hh : h ∈ columns) :
    Pointwise 1 4 ↔ ∀ N, ∃ n, N ≤ n ∧ n ≤ last h N ∧ value 1 4 (30*n+h) ≠ 0 := by
  refine ⟨next hh, fun e => (pointwise_iff hh).mpr ?_⟩
  intro N
  obtain ⟨n,lo,_,hz⟩ := e N
  exact ⟨n,lo,hz⟩

theorem pointwise_iff_16 :
    Pointwise 1 4 ↔ ∀ N, ∃ n, N ≤ n ∧ value 1 4 (30*n+16) ≠ 0 :=
  pointwise_iff (by decide)

theorem pointwise_iff_ten_one :
    Pointwise 1 4 ↔ ∀ N, ∃ n, N ≤ n ∧ value 1 4 (10*n+1) ≠ 0 := by
  constructor
  · intro hp N
    obtain ⟨n,lo,e⟩ := (pointwise_iff (h := 1) (by decide)).mp hp N
    exact ⟨3*n,by omega,by rwa [show 10*(3*n)+1 = 30*n+1 by omega]⟩
  intro many
  apply Classical.byContradiction
  intro no
  obtain ⟨b,law⟩ := Phase14.Tail.failure_iff.mp no
  obtain ⟨n,lo,hz⟩ := many (3*b)
  have ht : 10*(n%3)+1 ∈ columns := by simp [columns]; omega
  apply hz
  rw [show 10*n+1 = 30*(n/3)+(10*(n%3)+1) by omega]
  exact forced law (by omega) ht

end IMark.Long.Column14
