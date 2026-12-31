import IMark.Research.Turns14

/-!
# Longest one-bit implication paths for subtractions 1 and 4

The value at `t` is zero if no path is available. Otherwise it is
four plus the largest span of a path ending at `t`. Each transition
examines only the last 57 blockers and the preceding 57 costs.
-/

namespace IMark.Long.Rank.Turns14

variable {s t i d k n c : Nat} {f : Nat → Nat}

def maximum (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | k+1 => max (maximum f k) (f k)

theorem maximum_ge (f : Nat → Nat) (hi : i < k) : f i ≤ maximum f k := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [maximum]
    by_cases he : i = k
    · rw [he]
      omega
    have := ih (by omega)
    omega

theorem maximum_attained (hp : 0 < maximum f k) :
    ∃ i, i < k ∧ maximum f k = f i := by
  induction k with
  | zero => simp [maximum] at hp
  | succ k ih =>
    rw [maximum] at hp ⊢
    by_cases he : maximum f k ≤ f k
    · exact ⟨k,by omega,Nat.max_eq_right he⟩
    obtain ⟨i,hi,h⟩ := ih (by omega)
    exact ⟨i,by omega,by omega⟩

def extend (t d h : Nat) :=
  if d ≤ t ∧ permits (t-d) t = true ∧ 0 < h then h+d else 0

def score (t : Nat) : Nat :=
  if 3 ≤ t ∧ real t = false then
    max 4 (maximum (fun i => extend t (i+1) (score (t-(i+1)))) 57)
  else 0
termination_by t
decreasing_by omega

theorem attained (hp : 0 < score t) :
    ∃ s, 3 ≤ s ∧ Path s t ∧ real t = false ∧ s+score t = t+4 := by
  induction t using Nat.strongRecOn with
  | ind t ih =>
    have ht : 3 ≤ t ∧ real t = false := by
      rw [score] at hp
      split at hp
      · assumption
      omega
    let f := fun i => extend t (i+1) (score (t-(i+1)))
    have he : score t = max 4 (maximum f 57) := by
      rw [score,ite_eq_left ht]
    by_cases hb : maximum f 57 ≤ 4
    · exact ⟨t,ht.1,.start,ht.2,by omega⟩
    obtain ⟨i,hi,hx⟩ := maximum_attained (show 0 < maximum f 57 by omega)
    have hh : 0 < f i := by omega
    unfold f extend at hh
    split at hh
    · rename_i h
      obtain ⟨s,hs,path,_,eq⟩ := ih (t-(i+1)) (by omega) h.2.2
      have edge : Edge (t-(i+1)) t := ⟨by omega,by omega,h.2.1⟩
      refine ⟨s,hs,.next path edge,ht.2,?_⟩
      have hval : f i = score (t-(i+1)) + (i+1) := by
        unfold f extend
        rw [ite_eq_left h]
      omega
    omega

theorem Path.cost (hs : 3 ≤ s) (path : Path s t) (ht : real t = false) :
    t+4 ≤ s+score t := by
  induction path with
  | start =>
    rw [score,ite_eq_left ⟨hs,ht⟩]
    omega
  | @next m n path edge ih =>
    have := path.le
    obtain ⟨hl,hr,hp⟩ := edge
    have hm : real m = false := by
      apply Bool.eq_false_iff.mpr
      intro e
      have hh := (permits_iff (by omega) (by omega)).mp hp _ (reference _) e
      rw [ht] at hh
      contradiction
    have hb := ih hm
    let f := fun i => extend n (i+1) (score (n-(i+1)))
    have ge := maximum_ge f (show n-m-1 < 57 by omega)
    have he : f (n-m-1) = score m + (n-m) := by
      unfold f extend
      rw [show n-m-1+1 = n-m by omega,show n-(n-m) = m by omega,
        ite_eq_left ⟨by omega,hp,by omega⟩]
    have hval : score n = max 4 (maximum f 57) := by
      rw [score,ite_eq_left ⟨by omega,ht⟩]
    omega

theorem cap_iff_score : Cap c ↔ ∀ t, score t ≤ c := by
  constructor
  · intro h t
    by_cases e : 0 < score t
    · obtain ⟨s,hs,path,ht,eq⟩ := attained e
      have := h s t hs path ht
      omega
    omega
  · intro h s t hs path ht
    have := path.cost hs ht
    have := h t
    omega

theorem score_of_bound (h : PaperBound 1 4 c) : ∀ t, score t ≤ c :=
  cap_iff_score.mp (cap_of_bound h)

theorem bound_of_score (h : ∀ t, score t ≤ c) : PaperBound 1 4 (c+562) :=
  bound_of_cap (cap_iff_score.mpr h)

theorem bound_iff_score :
    (∃ c, PaperBound 1 4 c) ↔ ∃ c, ∀ t, score t ≤ c := by
  constructor
  · rintro ⟨c,h⟩
    exact ⟨c,score_of_bound h⟩
  · rintro ⟨c,h⟩
    exact ⟨_,bound_of_score h⟩

end IMark.Long.Rank.Turns14
