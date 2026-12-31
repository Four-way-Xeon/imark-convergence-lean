import IMark.Research.TurnsBands

/-!
# A single marked position per quotient

A node at n may carry any residue seen among the zeros in [n,n+4].
The two parents at floor(n/2) and floor(n/3) must have labels whose
projections protect the chosen residue. The choices in the two branches
need not agree at their common ancestor.

Each extra level doubles the guaranteed length of a progression.
A diamond of two levels then forces either identical projections or
two distinct progressions at the common ancestor. Either event gives
a quantitative obstruction to uniform convergence.
-/

namespace IMark.Long.ProtectedGrid

open Tracks

variable {u v n m k a b r p q c w : Nat}

/-- A complete zero progression on the indicated closed interval. -/
def Lane (u v n w r : Nat) : Prop :=
  ∀ x, n ≤ x → x ≤ n+w → x%5 = r%5 → value u v x = 0

/-- At depth zero exactly one position is tested. At positive depth
each branch only has to supply a label compatible with this node. -/
def Marked (u v : Nat) : Nat → Nat → Nat → Prop
  | 0, n, r => Lane u v n 4 r
  | k+1, n, r => Lane u v n 4 r ∧ ∃ a b,
      Marked u v k (n/2) a ∧ Marked u v k (n/3) b ∧
      flank (2*u) r (2*a) ∧ flank (2*u) r (3*b)

private theorem Lane.blocks (h : Lane u v n w r) (g : Rank.Star u v) (hw : 4 ≤ w)
    (lo : n ≤ m) (hi : m ≤ n+w) (adj : flank u m r) : value u v m ≠ 0 := by
  have hu := g.pos.1
  have hv := g.pos.2
  have h5 : u+v = 5 := by unfold Rank.Star at g; omega
  rcases adj with ad|ad
  · by_cases e : m+u ≤ n+w
    · exact fun hz => add_u_ne hu hz (h _ (by omega) e ad)
    exact fun hz => sub_v_ne (by omega) (by omega) hz (h _ (by omega) (by omega) (by omega))
  · by_cases e : m+v ≤ n+w
    · exact fun hz => add_v_ne (by omega) hz (h _ (by omega) e (by omega))
    exact fun hz => sub_u_ne hu (by omega) hz (h _ (by omega) (by omega) (by omega))

/-- Using the following neighbour near the left boundary avoids any
loss of width upon passing from the two parent intervals to the child. -/
theorem Lane.free (g : Rank.Star u v) (hw : 4 ≤ w)
    (ha : Lane u v (n/2) w a) (hb : Lane u v (n/3) w b)
    (h₂ : flank (2*u) r (2*a)) (h₃ : flank (2*u) r (3*b)) :
    Bands.Free u v n (n+2*w) r := by
  intro x lo hi hr gate
  rcases gate_cases gate with ⟨hd,hz⟩|⟨hd,hz⟩
  · apply ha.blocks g hw (by omega) (by omega) _ hz
    unfold flank at *
    omega
  · apply hb.blocks g hw (by omega) (by omega) _ hz
    unfold flank at *
    omega

theorem Marked.lane (h : Marked u v k n r) (g : Rank.Star u v) :
    Lane u v n (4*2^k) r := by
  induction k generalizing n r with
  | zero => simpa [Marked] using h
  | succ k ih =>
    rw [Marked] at h
    obtain ⟨seed,a,b,ma,mb,fa,fb⟩ := h
    have hw : 4 ≤ 4*2^k := Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide))
    have hf := Lane.free g hw (ih ma) (ih mb) fa fb
    intro x lo hi hr
    rw [Nat.pow_succ, ← Nat.mul_assoc] at hi
    let y := n+(r+5-n%5)%5
    have ly : n ≤ y := by unfold y; omega
    have hy : y ≤ n+4 := by unfold y; omega
    have ry : y%5 = r%5 := by unfold y; omega
    exact hf.persist g ly (by omega) (by omega) ry hr (seed _ ly hy ry)

private theorem Lane.project₂ (h : Lane u v (n/2) w a) :
    Bands.Full u v 2 n (n+2*w) (2*a) := by
  intro x lo hi hr hd
  exact h _ (by omega) (by omega) (by omega)

private theorem Lane.project₃ (h : Lane u v (n/3) w b) (he : (2*a)%5 = (3*b)%5) :
    Bands.Full u v 3 n (n+2*w) (2*a) := by
  intro x lo hi hr hd
  exact h _ (by omega) (by omega) (by omega)

private theorem Lane.pattern (g : Rank.Star u v) (hw : 4 ≤ w)
    (hp : Lane u v n w p) (hq : Lane u v n w q) (ne : p%5 ≠ q%5) :
    ∃ t, Pattern u v n (n+w) t := by
  have diff : ¬ flank u q p := by
    intro e
    let x := n+(q+5-n%5)%5
    have hx : n ≤ x ∧ x ≤ n+w ∧ x%5 = q%5 := by unfold x; omega
    exact hp.blocks g hw hx.1 hx.2.1 (by unfold flank at *; omega) (hq x hx.1 hx.2.1 hx.2.2)
  have off : q%5 = (p+2*u)%5 ∨ p%5 = (q+2*u)%5 := by
    unfold flank at diff
    rcases g with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> omega
  rcases off with off|off
  · refine ⟨p+u,?_⟩
    intro x lo hi hx
    rcases hx with h₁|h₂
    · exact hp x lo hi (by omega)
    exact hq x lo hi (by omega)
  · refine ⟨q+u,?_⟩
    intro x lo hi hx
    rcases hx with h₁|h₂
    · exact hq x lo hi (by omega)
    exact hp x lo hi (by omega)

/-- At the top, the two projections differ by zero or ±u modulo five.
If the two branches use the same label at n/6 they also differ by
zero or ±2u. The intersection consists just of zero. -/
theorem diamond (g : Rank.Star u v)
    (fa : flank (2*u) r (2*a)) (fb : flank (2*u) r (3*b))
    (fp : flank (2*u) a (3*p)) (fq : flank (2*u) b (2*q)) :
    (2*a)%5 = (3*b)%5 ∨ p%5 ≠ q%5 := by
  unfold flank at *
  rcases g with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> omega

theorem Marked.bound (h : Marked u v (k+2) n r) (g : Rank.Star u v)
    (hc : PaperBound u v c) : 4*2^k < c+44 := by
  rw [Marked] at h
  obtain ⟨_,a,b,ma,mb,fa,fb⟩ := h
  have ha := ma.lane g
  have hb := mb.lane g
  rw [Marked] at ma mb
  obtain ⟨_,_,p,_,mp,_,fp⟩ := ma
  obtain ⟨_,q,_,mq,_,fq,_⟩ := mb
  rcases diamond g fa fb fp fq with same|different
  · have h := Bands.bound g ha.project₂ (hb.project₃ same) hc
    rw [Nat.pow_succ,← Nat.mul_assoc 4] at h
    omega
  · have hw : 4 ≤ 4*2^k := Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide))
    rw [show n/3/2 = n/2/3 by omega] at mq
    obtain ⟨t,ht⟩ := Lane.pattern g hw (mp.lane g) (mq.lane g) different
    rcases g with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · have := Tracks.bound14 hc ht
      omega
    have := Tracks.bound23 hc ht
    omega

/-- The starting heap and root label are free to vary with the depth. -/
def Deep (u v : Nat) : Prop := ∀ k, ∃ n r, Marked u v k n r

theorem Deep.no_bound (h : Deep u v) (g : Rank.Star u v) :
    ¬ ∃ c, PaperBound u v c := by
  rintro ⟨c,hc⟩
  obtain ⟨n,r,m⟩ := h (c+44+2)
  have := m.bound g hc
  have := Nat.lt_pow_self (n := c+44) (by decide : 1 < 2)
  omega

end IMark.Long.ProtectedGrid
