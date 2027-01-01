import IMark.Research.SevenGridRead
import IMark.Research.ShiftCoverCount

/-!
# A single reading on every progression Dn+7

A common settling bound would imply a lower frequency independent of
the positive step D. For the first game count losses, for the second
count wins. No second offset or additional comparison is needed.
-/

namespace IMark.Long.SevenGrid

open MultipleDensity ShiftCover

variable {u v x a b c D : Nat}

def Alert (u v x : Nat) := ¬ Reads u v x

instance : DecidablePred (Alert u v) := fun _ => by unfold Alert Reads; infer_instance

def source (u : Nat) := if u=1 then 18 else 6
def cap (u : Nat) := if u=1 then 72 else 6

theorem anchor (g : Rank.Star u v) (hx : 0 < x) (z : value u v (source u*x)=0) :
    ∃ i j, 2^i*3^j ≤ cap u ∧ Alert u v (2^i*3^j*x) := by
  rcases g with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · have mark {n : Nat} (p : Z (n+7)) : Alert 1 4 n :=
      fun h => (by decide : ¬1=2) (h.mp p)
    rcases five hx z with h|h|h|h|h
    · exact ⟨2,1,by decide,mark h⟩
    · exact ⟨1,2,by decide,mark h⟩
    · exact ⟨3,1,by decide,mark h⟩
    · exact ⟨2,2,by decide,mark h⟩
    · exact ⟨3,2,by decide,mark h⟩
  · exact ⟨1,1,by decide,fun h => second (Nat.dvd_mul_right 6 x) z (h.mpr rfl)⟩

theorem cover (g : Rank.Star u v) (p : RectCover u v a b) :
    Cover (Alert u v) (cap u*(2^a*3^b)) := by
  intro x hx
  have hs : 0 < source u := by unfold source; split <;> decide
  obtain ⟨i,hi,j,hj,z⟩ := p (source u*x) (Nat.mul_pos hs hx)
  have pos : 0 < 2^i*3^j := Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))
  obtain ⟨s,t,st,w⟩ := anchor g (Nat.mul_pos pos hx)
    (by rw [Nat.mul_comm (2^i*3^j),← Nat.mul_assoc]; exact z)
  refine ⟨s+i,t+j,?_⟩
  rw [Nat.pow_add,Nat.pow_add,show 2^s*2^i*(3^t*3^j)=2^s*3^t*(2^i*3^j) by ac_rfl]
  exact ⟨Nat.mul_le_mul st (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hi)
    (Nat.pow_le_pow_right (by decide) hj)),by rwa [Nat.mul_assoc]⟩

/-- A finite list of multipliers of the form 2^i*3^j suffices at every
base exactly when the projection weights are bounded. -/
theorem finite_iff (g : Rank.Star u v) :
    (∃ M, Cover (Alert u v) M) ↔ ¬ OffsetGrid.Unbounded u v := by
  constructor
  · rintro ⟨M,p⟩ w
    obtain ⟨x,hx,s⟩ := (unbounded_iff g).mp w (M+1)
    obtain ⟨i,j,l,e⟩ := p x hx
    obtain ⟨a,b⟩ := exponents l
    exact e (s i j (by omega) (by omega))
  · intro h
    have no : ¬ Grid.Deep u v := by
      intro deep
      apply h
      apply OffsetGrid.deep_iff_unbounded.mp
      exact (OffsetGrid.deep_iff_exact g.pos.1 g.pos.2 (by unfold Rank.Star at g;omega)).mpr deep
    obtain ⟨k,p⟩ := covered_iff.mpr no
    exact ⟨_,cover (a := k) (b := k) g p⟩

theorem uniform (g : Rank.Star u v) (h : PaperBound u v c) :
    Cover (Alert u v) (cap u*(2*scale v c^2)) := by
  obtain ⟨a,b,le,e⟩ := small_rectangle g.pos.1 g.pos.2 (by unfold Rank.Star at g;omega) h
  intro x hx
  obtain ⟨i,j,p,q⟩ := cover g e x hx
  exact ⟨i,j,Nat.le_trans p (Nat.mul_le_mul_left _ le),q⟩

theorem density (g : Rank.Star u v) (h : PaperBound u v c) (pos : 0 < D) (N : Nat) :
    N/(6*cap u*scale v c^2) ≤ ShiftCover.count (Alert u v) D N := by
  rw [show 6*cap u*scale v c^2=cap u*(2*scale v c^2)*3 by
    rw [show 6=2*3 by decide]; ac_rfl]
  exact (uniform g h).count pos N

end IMark.Long.SevenGrid
