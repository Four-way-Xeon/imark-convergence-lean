import IMark.Research.High

/-!
# Two low layers suffice in both starred games

The constants below bound the extra delay after resolving values zero and
one. They are not convergence bounds for the two games.
-/

namespace IMark.Long.Rank.High

variable {u v a b m c j : Nat} {P : Nat → Prop}

set_option maxHeartbeats 8000000 in
private theorem check23 : root 2 3 36 4 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
private theorem branch00 : first 1 4 28 18 0 0 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
private theorem branch01 : first 1 4 28 18 0 1 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
private theorem branch02 : first 1 4 28 18 0 2 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
private theorem branch10 : first 1 4 28 18 1 0 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
private theorem branch11 : first 1 4 28 18 1 1 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
private theorem branch12 : first 1 4 28 18 1 2 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
private theorem branch20 : first 1 4 28 18 2 0 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
private theorem branch21 : first 1 4 28 18 2 1 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
private theorem branch22 : first 1 4 28 18 2 2 = true := by decide +kernel

private theorem check14 : root 1 4 29 18 = true := by
  apply combine
  intro s t hs ht
  have h₁ : s = 0 ∨ s = 1 ∨ s = 2 := by omega
  have h₂ : t = 0 ∨ t = 1 ∨ t = 2 := by omega
  rcases h₁ with rfl|rfl|rfl <;> rcases h₂ with rfl|rfl|rfl
  · exact branch00
  · exact branch01
  · exact branch02
  · exact branch10
  · exact branch11
  · exact branch12
  · exact branch20
  · exact branch21
  · exact branch22

theorem close14 (cl : Closed 1 4 b P) (hm : b + 60 ≤ m) : P m := by
  let n := b + 35 - (b + 17)%36
  exact root_sound (n := n) (Or.inl ⟨rfl, rfl⟩) cl
    (by omega) (by omega) (by omega) check14 (by omega)

theorem close23 (cl : Closed 2 3 b P) (hm : b + 73 ≤ m) : P m := by
  let n := max b 5 + 35 - (max b 5 + 31)%36
  exact root_sound (n := n) (Or.inr ⟨rfl, rfl⟩) cl
    (by omega) (by omega) (by omega) check23 (by omega)

/-- On both starred rows every high disagreement is cut off in bounded time. -/
def delay (u : Nat) := if u = 1 then 60 else 73

theorem close (g : Star u v) (cl : Closed u v b P) (hm : b + delay u ≤ m) : P m := by
  rcases g with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact close14 cl hm
  · exact close23 cl hm

/-- Independent of any assumptions about synchronization of lower layers. -/
theorem high_sync (g : Star u v) (hj : 2 ≤ j) :
    Sync u v (v + delay u) (block u v j) := by
  intro a p q hp hq m hm
  apply close (b := a+v) (P := fun n => p n = q n) g _ (by omega)
  intro n hn h
  rw [hp n hn, hq n hn]
  rcases h with h|⟨h,h'⟩
  · simp [block, show value u v n < j by omega]
  · rw [h,h']

end IMark.Long.Rank.High
