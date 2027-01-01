import IMark.Research.InversePaletteData

/-!
# A single coherent nonzero omission fixes every offset

Adding 6*(5-r) aligns residue r with zero, preserving divisibility by
both divisors. Parent offsets then agree modulo five with the corresponding
aligned quotients. The first ten bits from the finite checks suffice to
apply the local extension theorem at every later bit.
-/

namespace IMark.Long.Inverse.Quiet.Palette

open Rank

variable {u v r t : Nat} {R : Colour} {X : Plane} {i j : Int}

def delta (r : Nat) := 6*(5-r)

def grid (u : Nat) (R : Colour) : Plane := fun i j t => ordinary u (t+delta (R i j))

private theorem congruent {a b : Nat} (e : a%5 = b%5) : ordinary u a = ordinary u b := by
  simp only [ordinary,e]

theorem inputs (p : Phase R) (u : Nat) (i j : Int) (t : Nat) :
    gate (grid u R) i j t = signal u (t+delta (R i j)) := by
  have b := p.range i j
  have a2 : 2 ∣ t ↔ 2 ∣ t+delta (R i j) := by unfold delta; omega
  have a3 : 3 ∣ t ↔ 3 ∣ t+delta (R i j) := by unfold delta; omega
  have b2 : (t/2+delta (R (i-1) j))%5 = ((t+delta (R i j))/2)%5 := by
    rw [p.half]
    unfold delta
    omega
  have b3 : (t/3+delta (R i (j-1)))%5 = ((t+delta (R i j))/3)%5 := by
    rw [p.third]
    unfold delta
    omega
  unfold gate grid signal
  rw [congruent b2, congruent b3]
  simp only [a2,a3]

theorem full (g : Star u v) (p : Phase R) :
    Law u v (grid u R) ∧ Avoid R (grid u R) := by
  constructor
  · intro i j t
    unfold Rule
    rw [inputs p]
    unfold grid
    rw [show t+u+delta (R i j)=t+delta (R i j)+u by omega,
      show t+v+delta (R i j)=t+delta (R i j)+v by omega]
    exact ordinary_rule g _
  intro i j
  have b := p.range i j
  have e : (R i j+delta (R i j))%5 = 0 := by unfold delta; omega
  unfold grid ordinary
  rw [e]
  rcases g with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rfl

private theorem initial (g : Star u v) (p : Phase R) (h : Law u v X) (w : Avoid R X)
    (i j : Int) (small : t < 10) : X i j t = grid u R i j t := by
  have b := p.range i j
  have data : Check.Head u v (R i j) := by
    have cases : R i j = 1 ∨ R i j = 2 ∨ R i j = 3 ∨ R i j = 4 := by omega
    rcases g with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · rcases cases with a|a|a|a <;> rw [a]
      · exact Check.head14_1
      · exact Check.head14_2
      · exact Check.head14_3
      · exact Check.head14_4
    rcases cases with a|a|a|a <;> rw [a]
    · exact Check.head23_1
    · exact Check.head23_2
    · exact Check.head23_3
    · exact Check.head23_4
  rw [data R X p h w i j rfl t small]
  apply congruent
  unfold delta
  omega

theorem classify (g : Star u v) (p : Phase R) (h : Law u v X) (w : Avoid R X) :
    X = grid u R := by
  funext i j t
  have hv : 1 ≤ v ∧ v ≤ 4 := by rcases g with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide
  induction t using Nat.strongRecOn generalizing i j with
  | ind t ih =>
    by_cases small : t < 10
    · exact initial g p h w i j small
    let a := t-v
    let d := delta (R i j)
    let r := (a+d)%30
    let x := fun k => X i j (a+k)
    have hr : r < 30 := Nat.mod_lt _ (by decide)
    have cycle (k : Nat) : (a+k+d)%30 = (r+k)%30 := by unfold r; omega
    have step (k : Nat) : ordinary u (a+k+d) = ordinary u (r+k) := by
      apply congruent
      have := cycle k
      omega
    have start (k : Nat) (hk : k < v) : x k = ordinary u (r+k) :=
      (ih (a+k) (by unfold a; omega) i j).trans (step k)
    have play (k : Nat) (hk : k ≤ v+9) :
        Rule u v (fun z => signal u (r+z)) x k := by
      have gates : gate X i j (a+k) = gate (grid u R) i j (a+k) := by
        unfold gate
        rw [ih ((a+k)/2) (by unfold a; omega), ih ((a+k)/3) (by unfold a; omega)]
      have eq := h i j (a+k)
      unfold Rule at eq
      rw [gates,inputs p,gated (cycle k),Nat.add_assoc,Nat.add_assoc] at eq
      exact eq
    have ans : x v = ordinary u (r+v) := by
      rcases g with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact extend14 hr x start play
      · exact extend23 hr x start (fun k hk => play k (by omega))
    have endrow := ans.trans (step v).symm
    unfold x at endrow
    rw [show a+v=t by unfold a; omega] at endrow
    exact endrow

theorem complete (g : Star u v) (p : Phase R) :
    Law u v X ∧ Avoid R X ↔ X = grid u R := by
  exact ⟨fun a => classify g p a.1 a.2,fun e => e.symm ▸ full g p⟩

end IMark.Long.Inverse.Quiet.Palette
