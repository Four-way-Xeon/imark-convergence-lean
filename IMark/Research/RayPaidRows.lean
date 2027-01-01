import IMark.Research.RayPaidCells

/-!
# Soundness of the one-losing-follower marker and all game rows
-/

namespace IMark.Long.Rank.Phase14.Paid.Witness

open Transfer.Check Density
open Balance (p half third clk)

variable (x : Witness) {r i j b s : Nat}

theorem mark_eq (n : Nat) : (decide (value 1 4 n=0)).toNat=mark 1 4 n := by
  by_cases e : value 1 4 n=0 <;> simp [mark,e]

private theorem active (hr : r < 9) (hi : i < 120) (yes : x.env (singleAt r i)=true) :
    6 ∣ x.heap r (i+4) ∧
    (x.env (p r i)).toNat + (x.env (p r (i+3))).toNat +
    (x.env (half r i)).toNat + (x.env (third r i)).toNat=1 := by
  have ht := x.height hr
  rw [x.val_single hr (by omega),decide_eq_true_eq] at yes
  refine ⟨yes.1,?_⟩
  have both := yes.1
  rw [x.val_p hr (by omega),x.val_p hr (by omega),x.val_half hr (by omega),
    x.val_third hr (by omega)]
  simp only [trueBit,division,show 2 ∣ x.heap r (i+4) by omega,
    show 3 ∣ x.heap r (i+4) by omega,decide_true,Bool.true_and,mark_eq]
  have eq := yes.2
  rw [show x.heap r (i+4)-4=x.heap r i by unfold heap;omega,
    show x.heap r (i+4)-1=x.heap r (i+3) by unfold heap;omega] at eq
  exact eq

private theorem pairs (a b c d : Bool) (sum : a.toNat+b.toNat+c.toNat+d.toNat=1) :
    (((a=true ∨ b=true) ∨ c=true) ∨ d=true) ∧
    (a=false ∨ b=false) ∧ (a=false ∨ c=false) ∧ (a=false ∨ d=false) ∧
    (b=false ∨ c=false) ∧ (b=false ∨ d=false) ∧ (c=false ∨ d=false) := by
  cases a <;> cases b <;> cases c <;> cases d <;> first | decide | contradiction

private theorem certify_ok (hr : r < 9) (hi : i < 120) (j : Nat) :
    Holds x.env (certify r i j) := by
  by_cases e : x.env (singleAt r i)=false
  · unfold certify
    repeat' first | split
    all_goals simp [e]
    split <;> simp [e]
  obtain ⟨dv,sum⟩ := x.active hr hi (by simp_all)
  obtain ⟨one,m01,m02,m03,m12,m13,m23⟩ := pairs _ _ _ _ sum
  have := x.height hr
  unfold certify
  split
  · rw [holds_union,holds_pos,x.val_clk hr (Or.inl rfl) (by omega),decide_eq_true_eq]
    right
    unfold heap at dv
    omega
  split
  · rw [holds_union,holds_pos,x.val_clk hr (Or.inr rfl) (by omega),decide_eq_true_eq]
    right
    unfold heap at dv
    omega
  split
  · simp only [holds_union,holds_pos,holds_neg]
    grind
  dsimp only
  split
  · rename_i lt
    simp only [holds_union,holds_neg]
    let a := (j-14)/4
    let d := (j-14)%4
    have options : (a=0 ∧ d=1) ∨ (a=0 ∧ d=2) ∨ (a=0 ∧ d=3) ∨
        (a=1 ∧ d=2) ∨ (a=1 ∧ d=3) ∨ (a=2 ∧ d=3) := by unfold a d;omega
    change (_ ∨ x.env (followers r i a)=false) ∨ x.env (followers r i d)=false
    rcases options with ⟨l,q⟩|⟨l,q⟩|⟨l,q⟩|⟨l,q⟩|⟨l,q⟩|⟨l,q⟩ <;>
      rw [l,q] <;> simp [followers] <;> grind
  exact holds_top

theorem row_ok (hr : r < 9) (i j : Nat) : Holds x.env (row r i j) := by
  unfold row
  split
  · exact holds_top
  rename_i hi
  have hi' : i < 120 := by omega
  split
  · apply x.nor_ok
    rw [x.val_p (by omega) (by omega), x.val_p (by omega) (by omega),
      x.val_p (by omega) (by omega), x.val_half (by omega) (by omega),
      x.val_third (by omega) (by omega)]
    exact x.run hr i
  split
  · exact x.gates_ok hr hi' (Or.inl rfl) _
  split
  · exact x.gates_ok hr hi' (Or.inr rfl) _
  exact x.certify_ok hr hi' _

theorem tie_ok (hr : r < 9) (hb : b < 22) (s : Nat) : Holds x.env (tie r b s) := by
  unfold tie
  split
  · rename_i ok
    rw [holds_union,holds_union,holds_neg,holds_neg,holds_pos,
      x.val_twice hr (by omega),x.val_clk (by omega) (Or.inl rfl) (by omega),
      x.val_single (by omega) (by omega)]
    by_cases equal : x.center (r+3)%2=s
    · have q := x.center_two (r := r+3) (by omega) (by omega)
      rw [Nat.add_sub_cancel] at q
      have low := x.height hr
      have eq : x.heap (r+3) (10*b-52-5*s+4)=10*x.index r b-12 := by
        unfold heap index
        omega
      rw [eq]
      cases decide (Single _) <;> simp
    simp [equal]
  exact holds_top

end IMark.Long.Rank.Phase14.Paid.Witness
