import IMark.Research.Transfer14Single60LightModel

/-!
# Covering all ordinary centre residues with three levels

At most three exceptional residues remain, all in the second game.
The offset in each row spans exactly the row's origin coefficient,
so the chosen windows have no gaps between consecutive values of b.
-/

namespace IMark.Long.Train.Single60.Light

variable {u v n : Nat}

private theorem same_extra {y t : Nat} (e : y%36 = t%36) :
    extra u y ↔ extra u t := by unfold extra; rw [e]

theorem ordinary (g : Rank.Star u v) (hn : 72 ≤ n) (z : value u v (5*n) = 0)
    (good : u = 1 ∨ ¬ rare (5*n)) : Located u v n := by
  apply Classical.byContradiction
  intro no
  by_cases special : extra u (5*n)
  · rcases g with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · let b := (5*n-144)/216
      let t := 144+(5*n-144)%216
      have bounds : 144 ≤ t ∧ t < 360 ∧ 5*n = 216*b+t := by unfold b t; omega
      have act : enabled 1 t := .inr ⟨(same_extra (by omega : (5*n)%36 = t%36)).mp special,
        .inl ⟨rfl,bounds.1,bounds.2.1⟩⟩
      have tar : target 1 t = 0 := by rw [target,ite_eq_right (by omega),ite_eq_left rfl]
      exact Attempt.contradiction ⟨.inl ⟨rfl,rfl⟩,b,t,n,216,.inr (.inr rfl),act,
        by rw [tar]; decide +kernel,by rw [phase,tar,ite_eq_right (by decide)]; omega,
        bounds.2.2,z,no⟩
    let b := (5*n-72)/108
    let t := 72+(5*n-72)%108
    have bounds : 72 ≤ t ∧ t < 180 ∧ 5*n = 108*b+t := by unfold b t; omega
    have ok : ¬ rare t := by unfold rare at *; omega
    have act : enabled 2 t := .inr ⟨(same_extra (by omega : (5*n)%36 = t%36)).mp special,
      .inr ⟨rfl,bounds.1,bounds.2.1,ok⟩⟩
    have tar : target 2 t = 4 := by rw [target,ite_eq_right (by omega),ite_eq_right (by decide)]
    exact Attempt.contradiction ⟨.inr ⟨rfl,rfl⟩,b,t,n,108,.inr (.inl rfl),act,
      by rw [tar]; decide +kernel,by rw [phase,tar,ite_eq_left rfl]; omega,
      bounds.2.2,z,no⟩
  let b := (5*n-24)/36
  let t := 24+(5*n-24)%36
  have bounds : 24 ≤ t ∧ t < 60 ∧ 5*n = 36*b+t := by unfold b t; omega
  have act : enabled u t := .inl ⟨bounds.1,bounds.2.1,fun h =>
    special ((same_extra (by omega : (5*n)%36 = t%36)).mpr h)⟩
  have tar : target u t = 5 := by rw [target,ite_eq_left bounds.2.1]
  exact Attempt.contradiction ⟨g,b,t,n,36,.inl rfl,act,
    by rw [tar]; decide +kernel,by rw [phase,tar,ite_eq_right (by decide)]; omega,
    bounds.2.2,z,no⟩

end IMark.Long.Train.Single60.Light
