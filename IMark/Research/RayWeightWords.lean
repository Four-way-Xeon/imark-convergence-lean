import Std

/-!
# Decoding an ultimately periodic colour from one full period

Two length-m words on a periodic tail of least positive period m
coincide exactly when their starting positions agree modulo m.
-/

namespace IMark.Long.OffsetGrid.WeightColour

variable {f : Nat → Nat} {A x y m p : Nat}

def Period (f : Nat → Nat) (A p : Nat) := ∀ n, A ≤ n → f (n+p) = f n

structure Least (f : Nat → Nat) (A m : Nat) : Prop where
  pos : 0 < m
  repeats : Period f A m
  first : ∀ p, 0 < p → Period f A p → m ≤ p

theorem least_of_period (pos : 0 < p) (per : Period f A p) : ∃ m, Least f A m := by
  induction p using Nat.strongRecOn with
  | ind p ih =>
    by_cases small : ∃ t, 0 < t ∧ t < p ∧ Period f A t
    · obtain ⟨t,ht,lt,good⟩ := small
      exact ih t lt ht good
    exact ⟨p,pos,per,fun t ht good => Nat.le_of_not_gt (fun lt => small ⟨t,ht,lt,good⟩)⟩

private theorem repeat_many (per : Period f A m) (hx : A ≤ x) (i : Nat) :
    f (x+i*m) = f x := by
  induction i with
  | zero => simp
  | succ i ih => rw [Nat.succ_mul,← Nat.add_assoc,per _ (by omega),ih]

theorem Period.same (per : Period f A m) (hx : A ≤ x) (hy : A ≤ y)
    (same : x%m=y%m) : f x = f y := by
  obtain ⟨a,b,eq⟩ := Nat.mod_eq_mod_iff.mp same
  rw [← repeat_many per hx a,eq,repeat_many per hy]

private theorem shift (hm : 0 < m) (x y : Nat) :
    ∃ t, t < m ∧ (x+t)%m=y%m := by
  refine ⟨(m-x%m+y)%m,Nat.mod_lt _ hm,?_⟩
  rw [Nat.add_mod_mod,← Nat.mod_add_mod x m,← Nat.add_assoc,
    Nat.add_sub_of_le (Nat.le_of_lt (Nat.mod_lt _ hm)),Nat.add_mod_left]

theorem Least.decode (q : Least f A m) (hx : A ≤ x) (hy : A ≤ y) :
    (∀ t, t < m → f (x+t) = f (y+t)) ↔ x%m=y%m := by
  constructor
  · intro same
    obtain ⟨d,hd,eq⟩ := shift q.pos x y
    by_cases zero : d=0
    · simpa [zero] using eq
    have short : Period f A d := by
      intro n hn
      obtain ⟨t,ht,hit⟩ := shift q.pos x n
      have both : (n+d)%m=(y+t)%m := by
        rw [← Nat.add_mod_eq_add_mod_right d hit,Nat.add_right_comm,
          Nat.add_mod_eq_add_mod_right t eq]
      rw [q.repeats.same (by omega) (by omega) both,← same t ht,
        q.repeats.same (by omega) hn hit]
    exact False.elim (Nat.not_le_of_gt hd (q.first d (by omega) short))
  intro eq t _
  exact q.repeats.same (by omega) (by omega) (Nat.add_mod_eq_add_mod_right t eq)

theorem Least.nontrivial (q : Least f A m) (varies : ∃ x y, A ≤ x ∧ A ≤ y ∧ f x ≠ f y) :
    1 < m := by
  have := q.pos
  obtain ⟨x,y,hx,hy,diff⟩ := varies
  by_cases eq : m=1
  · exact False.elim (diff (q.repeats.same hx hy (by rw [eq]; omega)))
  omega

end IMark.Long.OffsetGrid.WeightColour
