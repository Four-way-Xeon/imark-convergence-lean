import IMark.Research.Turns14Height
import IMark.Research.SparseBirth

/-!
# Exact timing in the first game

Allow short initial pieces of an all-zero guess before the first
one-bit implication. The recurrence still needs only a bounded amount
of local information in addition to earlier costs. Its output records
the earliest guess producing an extra zero at a given position. A
missing zero is accounted for by one more subtraction step.
-/

namespace IMark.Long.Rank.Turns14

variable {a c t d i : Nat}

def guessed (a : Nat) := bit 0 (guess 1 4 a 0)

theorem guessed_tracks (a : Nat) : Tracks 1 4 a gate (guessed a) :=
  zero_tracks (guess_zero_legal game a).1

/-- An initial segment of at most 69 positions, counting the seed.
This uses at most 65 blocking letters. -/
def initial (t i : Nat) :=
  if 3 ≤ i ∧ i ≤ t ∧ guessed (t-i) t = true then i+1 else 0

def active (t : Nat) : Nat :=
  if 3 ≤ t ∧ real t = false then
    max (maximum (initial t) 69)
      (maximum (fun i => extend t (i+1) (active (t-(i+1)))) 57)
  else 0
termination_by t
decreasing_by omega

/-- The earlier time realizing a positive cost is an actual guess
with the required discrepancy. -/
theorem active_witness (h : 0 < active t) :
    ∃ a, a+3 ≤ t ∧ a+active t = t+1 ∧ guessed a t = true ∧ real t = false := by
  induction t using Nat.strongRecOn with
  | ind t ih =>
    have ht : 3 ≤ t ∧ real t = false := by
      rw [active] at h
      split at h
      · assumption
      omega
    let f := fun i => extend t (i+1) (active (t-(i+1)))
    have he : active t = max (maximum (initial t) 69) (maximum f 57) := by
      rw [active,ite_eq_left ht]
    by_cases e : maximum f 57 ≤ maximum (initial t) 69
    · obtain ⟨i,_,hi⟩ := maximum_attained (show 0 < maximum (initial t) 69 by omega)
      have eq : active t = initial t i := by omega
      unfold initial at eq
      split at eq
      · rename_i hy
        exact ⟨t-i,by omega,by omega,hy.2.2,ht.2⟩
      omega
    obtain ⟨i,_,hi⟩ := maximum_attained (show 0 < maximum f 57 by omega)
    have eq : active t = f i := by omega
    unfold f extend at eq
    split at eq
    · rename_i hy
      obtain ⟨b,hb,hcost,hx,_⟩ := ih _ (by omega) hy.2.2
      refine ⟨b,by omega,by omega,?_,ht.2⟩
      have force := (permits_iff (by omega) (by omega)).mp hy.2.1
      exact force _ ((guessed_tracks b).restrict (by omega)) hx
    omega

theorem active_lower (ha : a+3 ≤ t) (hx : guessed a t = true) (hy : real t = false) :
    t+1 ≤ a+active t := by
  induction t using Nat.strongRecOn with
  | ind t ih =>
    let f := fun i => extend t (i+1) (active (t-(i+1)))
    have he : active t = max (maximum (initial t) 69) (maximum f 57) := by
      rw [active,ite_eq_left ⟨by omega,hy⟩]
    by_cases short : t ≤ a+68
    · have ge := maximum_ge (initial t) (show t-a < 69 by omega)
      have eq : initial t (t-a) = t-a+1 := by
        rw [initial,ite_eq_left ⟨by omega,by omega,by rwa [show t-(t-a) = a by omega]⟩]
      omega
    obtain ⟨s,hl,hr,hq,force⟩ := predecessor (guessed_tracks a) (by omega) (by omega) hx hy
    have hs : real s = false := by
      apply Bool.eq_false_iff.mpr
      intro hk
      have := force _ (reference _) hk
      rw [hy] at this
      contradiction
    have hb := ih s hr (by omega) hq hs
    have permit := (permits_iff (by omega) (by omega)).mpr force
    have ge := maximum_ge f (show t-s-1 < 57 by omega)
    have eq : f (t-s-1) = active s + (t-s) := by
      unfold f extend
      rw [show t-s-1+1 = t-s by omega,show t-(t-s) = s by omega,
        ite_eq_left ⟨by omega,permit,by omega⟩]
    omega

def extra (d h : Nat) := if 0 < h then h+d else 0

def finalScore (t : Nat) :=
  max (active t) (if real t then
    max (extra 1 (active (t-1))) (extra 4 (active (t-4))) else 0)

private theorem disagreement_bound (h : Sync 1 4 c gate)
    (he : guessed a t ≠ real t) : t+1 ≤ a+c := by
  by_cases ht : a+c ≤ t
  · exact False.elim (he (h a _ _ (guessed_tracks a) (reference a) _ ht))
  omega

theorem finalScore_of_sync (h : Sync 1 4 c gate) (t : Nat) : finalScore t ≤ c := by
  have base : active t ≤ c := by
    by_cases hh : 0 < active t
    · obtain ⟨a,_,eq,hx,hy⟩ := active_witness hh
      have := disagreement_bound (a := a) (t := t) h (by simp [hx,hy])
      omega
    omega
  have more (d : Nat) (hd : d = 1 ∨ d = 4) (ht : real t = true) :
      extra d (active (t-d)) ≤ c := by
    unfold extra
    split
    · rename_i hx
      obtain ⟨a,ha,eq,he,_⟩ := active_witness hx
      have bad : guessed a t ≠ real t := by
        rw [ht,guessed_tracks a t (by omega)]
        rcases hd with rfl|rfl <;> simp [he]
      have := disagreement_bound h bad
      omega
    omega
  unfold finalScore
  split
  · rename_i ht
    have := more 1 (.inl rfl) ht
    have := more 4 (.inr rfl) ht
    omega
  omega

private theorem of_finalScore (h : ∀ t, finalScore t ≤ c) (hc : 38 ≤ c) :
    Sync 1 4 c gate := by
  apply (Sparse.sync_iff_guess game).mpr
  intro a t ht
  have cap := h t
  unfold finalScore at cap
  have sub (m : Nat) (hm : a+3 ≤ m) (hx : guessed a m = true) (hy : real m = false) :
      m+1 ≤ a+active m := active_lower hm hx hy
  suffices he : guessed a t = real t by
    simpa only [guessed,real,bit,decide_eq_true_eq] using Bool.eq_iff_iff.mp he
  apply Bool.eq_iff_iff.mpr
  constructor
  · intro hx
    cases e : real t with
    | true => rfl
    | false => have := sub t (by omega) hx e; omega
  · intro hy
    rw [ite_eq_left hy] at cap
    rw [guessed_tracks a t (by omega)]
    rw [reference 0 t (by omega)] at hy
    simp only [Bool.not_eq_true',Bool.or_eq_false_iff] at hy ⊢
    refine ⟨⟨hy.1.1,?_⟩,?_⟩
    · apply Bool.eq_false_iff.mpr
      intro he
      have := sub (t-1) (by omega) he hy.1.2
      have eq : extra 1 (active (t-1)) = active (t-1)+1 := by
        rw [extra,ite_eq_left (by omega)]
      omega
    · apply Bool.eq_false_iff.mpr
      intro he
      have := sub (t-4) (by omega) he hy.2
      have eq : extra 4 (active (t-4)) = active (t-4)+4 := by
        rw [extra,ite_eq_left (by omega)]
      omega

theorem sync_iff_finalScore : Sync 1 4 c gate ↔ ∀ t, finalScore t ≤ c := by
  refine ⟨finalScore_of_sync,?_⟩
  intro h
  have hs := of_finalScore (c := max 38 c)
    (fun t => Nat.le_trans (h t) (Nat.le_max_right _ _)) (by omega)
  have := IMark.Long.lower14 _ (bound_of_zero14_tight hs)
  rwa [show max 38 c = c by omega] at hs

end IMark.Long.Rank.Turns14
