import IMark.Research.FifthStairLimits
import IMark.Research.FifthStairLabels
import IMark.Research.FifthStairOpening

/-!
# Complete staircase for both games with a single divisor

At the second step pair the short and long windows alternate. Both
types of boundary can cross the end of a digit scale.
-/

namespace IMark.Driven.Fifth.Stair

variable {t : Kind} {k q r s c : Nat} {b : Bool} {F : Nat → Nat}

private theorem index_big {j : Nat} (h : Nat) (t : Kind) (k : Nat) :
    d t k*c+j≤index (d t k) j c h := by
  have hd := large t k
  induction h with
  | zero => exact Nat.le_refl _
  | succ h ih =>
    have z := Nat.le_mul_of_pos_left c (by omega : 0<d t k)
    rw [index]
    exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (by omega)) _

private def Can14 (t : Kind) (k q : Nat) := 8≤q ∧ Before t k q 6 six

private theorem can14 (ht : u t=1) (k c h : Nat) (hc : c=2 ∨ c=5) :
    Can14 t k (index (d t k) 1 c h) := by
  have hd := large t k
  have big := index_big (c:=c) (j:=1) h t k
  have := Nat.mul_le_mul_left (d t k) (by omega : 2≤c)
  exact ⟨by omega,by omega,(label14 t k c h ht hc).2⟩

private theorem cut14 (ht : u t=1) (ex : (game t k).ExactWait F)
    (h : Can14 t k q) (j : Can14 t k r) (g : Link t k b q r)
    (f : Link t k (!b) r s) : Span14 (d t k) (d t k*q) (d t k*r) F := by
  constructor
  · intro a lo hi
    exact Nat.le_antisymm (early14_le ht ex h.1 h.2 g hi) (far14_ge ht ex h.1 h.2 g lo)
  intro a lo hi
  exact Nat.le_antisymm (rise14_le ht ex j.1 j.2 f hi) (late14_ge ht ex h.1 h.2 g lo)

theorem formula14 (ht : u t=1) (hk : Chosen t k) (ex : (game t k).ExactWait F) :
    Formula14 (d t k) F := by
  have l (h : Nat) := can14 ht k 2 h (.inl rfl)
  have r (h : Nat) := can14 ht k 5 h (.inr rfl)
  constructor
  · intro a ha
    refine Nat.le_antisymm (rise14_le ht ex (l 0).1 (l 0).2 (links14 hk ht 0).1 ha) ?_
    exact Nat.le_trans (opening14 ht ex) (by simpa using ex.mono (Nat.zero_le a))
  intro h
  obtain ⟨a,z⟩ := links14 hk ht h
  exact ⟨cut14 ht ex (l h) (r h) a z,cut14 ht ex (r h) (l (h+1)) z (links14 hk ht (h+1)).1⟩

private def Can23 (t : Kind) (k : Nat) (b : Bool) (q : Nat) :=
  ∃ c, Before t k q (mult b) (many b c)

private theorem can8 (ht : u t=2) (k c h : Nat) (hc : c=1 ∨ c=5) :
    Can23 t k false (index (d t k) 3 c h) := by
  have hd := large t k
  have big := index_big (c:=c) (j:=3) h t k
  have := Nat.le_mul_of_pos_right (d t k) (by omega : 0<c)
  exact ⟨false,show 8<_ by omega,(label8 t k c h ht hc).2⟩

private theorem can11 (ht : u t=2) (k c h : Nat) (hc : c=3 ∨ c=7) :
    Can23 t k true (index (d t k) 3 c h) := by
  have hd := large t k
  have big := index_big (c:=c) (j:=3) h t k
  have := Nat.mul_le_mul_left (d t k) (by omega : 3≤c)
  obtain ⟨z,hz,r⟩ := (label11 t k c h ht hc).2
  rcases hz with rfl|rfl
  · exact ⟨false,show 11<_ by omega,r⟩
  exact ⟨true,show 11<_ by omega,r⟩

private theorem cut23 (ht : u t=2) (ex : (game t k).ExactWait F)
    (h : Can23 t k b q) (j : Can23 t k (!b) r)
    (g : Link t k b q r) (f : Link t k (!b) r s) :
    Span23 (d t k) (mult b) (mult (!b)) (d t k*q) (d t k*r) (d t k*s) F := by
  obtain ⟨_,u⟩ := h
  obtain ⟨_,v⟩ := j
  intro a lo hi
  exact Nat.le_antisymm (early23_le ht ex v f hi) (late23_ge ht ex u g f lo)

theorem formula23 (ht : u t=2) (hk : Chosen t k) (ex : (game t k).ExactWait F) :
    Formula23 (d t k) F := by
  have l (h : Nat) := can8 ht k 1 h (.inl rfl)
  have r (h : Nat) := can11 ht k 3 h (.inl rfl)
  have m (h : Nat) := can8 ht k 5 h (.inr rfl)
  have z (h : Nat) := can11 ht k 7 h (.inr rfl)
  constructor
  · intro a ha
    obtain ⟨_,can⟩ := l 0
    refine Nat.le_antisymm (early23_le ht ex can (links23 hk ht 0).1 ha) ?_
    exact Nat.le_trans (opening23 ht ex) (by simpa using ex.mono (Nat.zero_le a))
  intro h
  obtain ⟨p,q,r',s⟩ := links23 hk ht h
  exact ⟨cut23 ht ex (l h) (r h) p q,cut23 ht ex (r h) (m h) q r',
    cut23 ht ex (m h) (z h) r' s,cut23 ht ex (z h) (l (h+1)) s (links23 hk ht (h+1)).1⟩

private theorem options {d : Nat} (hd : 1<d) (hm : d%5=1) : d=6 ∨ ∃ k, d=11+5*k := by
  by_cases e : d=6
  · exact .inl e
  exact .inr ⟨d/5-2,by omega⟩

theorem first_pair {z : Nat} (hz : 1<z) (hm : z%5=1)
    (ex : (row14 z hz).ExactWait F) : Formula14 z F := by
  rcases options hz hm with rfl|⟨k,rfl⟩
  · exact formula14 (t:=0) (k:=0) rfl (fun _ => rfl) ex
  exact formula14 (t:=1) (k:=k) rfl (fun h => by contradiction) ex

theorem second_pair {z : Nat} (hz : 1<z) (hm : z%5=1)
    (ex : (row23 z hz).ExactWait F) : Formula23 z F := by
  rcases options hz hm with rfl|⟨k,rfl⟩
  · exact formula23 (t:=2) (k:=0) rfl (fun _ => rfl) ex
  exact formula23 (t:=3) (k:=k) rfl (fun h => by contradiction) ex

end IMark.Driven.Fifth.Stair
