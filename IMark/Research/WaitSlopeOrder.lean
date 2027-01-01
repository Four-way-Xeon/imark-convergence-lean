import IMark.Research.WaitSlopeSearch

/-!
# Selecting rational endpoints by integer comparisons

The denominator of every candidate is positive. A single left fold
selects an extreme candidate without division, using cross products.
A direction of true selects the upper endpoint, false the lower.
-/

namespace IMark.Driven.Joint.Slope

variable {b : Nat} {Q : Type} {r s t : Rate} {hi : Bool}

def Beats (hi : Bool) (r s : Rate) : Prop :=
  if hi then r.2*s.1 ≤ r.1*s.2 else r.1*s.2 ≤ r.2*s.1

instance (hi : Bool) (r s : Rate) : Decidable (Beats hi r s) := by
  unfold Beats
  infer_instance

theorem Beats.refl (hi : Bool) (r : Rate) : Beats hi r r := by
  simp [Beats,Nat.mul_comm]

private theorem chain {a b c d e f : Nat} (hd : 0 < d) (l : b*c ≤ a*d) (r : d*e ≤ c*f) :
    b*e ≤ a*f := by
  have x := Nat.mul_le_mul_left b r
  have y := Nat.mul_le_mul_right f l
  rw [← Nat.mul_assoc,Nat.mul_right_comm,← Nat.mul_assoc] at x
  rw [Nat.mul_right_comm a] at y
  exact Nat.le_of_mul_le_mul_right (Nat.le_trans x y) hd

theorem Beats.trans (h : Beats hi r s) (g : Beats hi s t) (pos : 0 < s.2) :
    Beats hi r t := by
  cases hi with
  | true => exact chain pos h g
  | false =>
    change r.1*s.2 ≤ r.2*s.1 at h
    change s.1*t.2 ≤ s.2*t.1 at g
    change r.1*t.2 ≤ r.2*t.1
    rw [Nat.mul_comm r.1,Nat.mul_comm r.2] at h ⊢
    rw [Nat.mul_comm s.1,Nat.mul_comm s.2] at g
    exact chain pos g h

theorem Beats.flip (bad : ¬ Beats hi r s) : Beats hi s r := by
  cases hi <;> simp only [Beats,Bool.false_eq_true,ite_false,ite_true] at bad ⊢
  · rw [Nat.mul_comm s.1,Nat.mul_comm s.2]
    exact Nat.le_of_not_ge bad
  · rw [Nat.mul_comm s.2,Nat.mul_comm s.1]
    exact Nat.le_of_not_ge bad

def keep (hi : Bool) (r s : Rate) := if Beats hi r s then r else s

private theorem keep_spec (hi : Bool) (r s : Rate) :
    (keep hi r s = r ∨ keep hi r s = s) ∧ Beats hi (keep hi r s) r ∧ Beats hi (keep hi r s) s := by
  unfold keep
  split
  · exact ⟨.inl rfl,Beats.refl _ _,by assumption⟩
  · exact ⟨.inr rfl,Beats.flip (by assumption),Beats.refl _ _⟩

private theorem fold_spec (hi : Bool) (r : Rate) (rs : List Rate)
    (pos : ∀ x ∈ r::rs, 0 < x.2) :
    rs.foldl (keep hi) r ∈ r::rs ∧ ∀ x ∈ r::rs, Beats hi (rs.foldl (keep hi) r) x := by
  induction rs generalizing r with
  | nil => simp [Beats.refl]
  | cons s ss ih =>
    obtain ⟨same,br,bs⟩ := keep_spec hi r s
    have incl : keep hi r s::ss ⊆ r::s::ss := by
      intro x h
      rcases List.mem_cons.mp h with rfl|h
      · simp only [List.mem_cons]
        exact same.imp_right Or.inl
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)
    have all : ∀ x ∈ keep hi r s::ss, 0 < x.2 := fun x h => pos x (incl h)
    obtain ⟨mem,beats⟩ := ih _ all
    refine ⟨incl mem,?_⟩
    intro x hx
    have top := beats _ List.mem_cons_self
    have hp := all _ List.mem_cons_self
    rcases List.mem_cons.mp hx with rfl|h
    · exact top.trans br hp
    rcases List.mem_cons.mp h with rfl|h
    · exact top.trans bs hp
    exact beats _ (List.mem_cons_of_mem _ h)

/-- The fallback is never used for the graph of a total function. -/
def select (hi : Bool) : List Rate → Rate
  | [] => (0,1)
  | r::rs => rs.foldl (keep hi) r

variable (A : Reader b Q) [DecidableEq Q]

def endpoint (hi : Bool) := select hi (rates A)

/-- Return the lower and upper slopes as numerator-denominator pairs.
Both folds share the same finite candidate list. -/
def endpoints : Rate × Rate :=
  let rs := rates A
  (select false rs,select true rs)

theorem endpoint_spec (hb : 1 < b) {F : Nat → Nat}
    (read : A.Reads (fun a c => F a=c)) (hi : Bool) :
    endpoint A hi ∈ rates A ∧ ∀ r ∈ rates A, Beats hi (endpoint A hi) r := by
  unfold endpoint
  cases e : rates A with
  | nil => exact (rates_nonempty A hb read e).elim
  | cons r rs =>
    exact fold_spec hi r rs (fun x h => rates_pos A x (by rw [e]; exact h))

end IMark.Driven.Joint.Slope
