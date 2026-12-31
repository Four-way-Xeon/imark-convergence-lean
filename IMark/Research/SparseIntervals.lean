import IMark.Research.SparseTrichotomy
import IMark.Research.SparseBounds

/-!
# Exact local times on consecutive intervals of starts

For every starting heap in each of the two displayed ranges, the
absolute last heap admitting a zero discrepancy is constant. None of
the intermediate starts requires a new numerical certificate.
-/

namespace IMark.Long.Sparse

open Rank

variable {u v a c n : Nat}

/-- A failed paired test is witnessed within the next v positions. -/
def Split (u v a c : Nat) : Prop :=
  ∃ m, a+c ≤ m ∧ m < a+c+v ∧
    ¬(probe u v a true m = 0 ↔ probe u v a false m = 0)

theorem split_iff (g : Star u v) (ha : v ≤ a) : Split u v a c ↔ ¬Test u v a c := by
  constructor
  · rintro ⟨m,hm,_,he⟩ h
    exact he (h m hm)
  · intro ne
    apply Classical.byContradiction
    intro ns
    apply ne
    apply propagate g.pos.1 g.pos.2 (probe_legal g ha true).1 (probe_legal g ha false).1
    intro j hj
    apply Classical.byContradiction
    exact fun e => ns ⟨_,by omega,by omega,e⟩

/-- The single legal pair at a persistent start differs somewhere
in every sliding window, forever. -/
theorem Persistent.every_window (g : Star u v) (h : Persistent u v a) (c : Nat) :
    Split u v a c :=
  (split_iff g (Nat.le_of_lt h.1.1)).mpr (h.2 c)

/-- Exact synchronization times of every size from the reset width
upward, attained along arbitrarily late consecutive stretches. -/
def Descents (u v : Nat) : Prop :=
  ∀ k b, ∃ a, b ≤ a ∧ ∀ j, j ≤ k → Exact u v (a+j) (width u+k-j)

private theorem least_time {n : Nat} (h : LocalBound u v a n) : ∃ t, Exact u v a t := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hl : ∃ c, c < n ∧ LocalBound u v a c
    · obtain ⟨c,hc,he⟩ := hl
      exact ih c hc he
    exact ⟨n,fun c => ⟨fun hc => Nat.le_of_not_gt (fun e => hl ⟨c,e,hc⟩),
      fun he => h.weaken he⟩⟩

theorem descents_iff (g : Star u v) :
    Descents u v ↔ Pointwise u v ∧ ¬∃ c, PaperBound u v c := by
  constructor
  · intro h
    constructor
    · rw [pointwise_iff_local g]
      intro b
      obtain ⟨a,ha,h₀⟩ := h 0 (b+v)
      have hl : LocalBound u v a (width u) := by
        exact (h₀ 0 (by decide) _).mpr (by omega)
      have he := ((local_iff g (by omega)).mp hl).extend (by omega : b ≤ a)
        (show a+width u ≤ b+(a+width u) by omega)
      refine ⟨a+width u,?_⟩
      intro f t hf ht i hi
      simpa only [bit,decide_eq_true_eq] using
        Bool.eq_iff_iff.mp (he _ _ (zero_tracks hf.1) (zero_tracks ht.1) i hi)
    · rintro ⟨c,hc⟩
      obtain ⟨a,_,h₀⟩ := h (c+1) v
      have hl : LocalBound u v a c :=
        fun f t hf ht m hm => by rw [hc.tail g.pos.1 g.pos.2 hf ht hm]
      have := (h₀ 0 (by omega) c).mp hl
      omega
  · intro h k b
    obtain ⟨a,ha,hp,he⟩ := (large_iff g).mpr h (b+width u+k)
    obtain ⟨c,hc⟩ := (pointwise_iff_local g).mp h.1 a
    obtain ⟨t,ht⟩ := least_time hc
    have hv := hp.1
    have hl : b+width u+k < t := by
      by_cases hs : t ≤ b+width u+k
      · exact False.elim (he (((local_test g hp (by omega)).mp ((ht _).mpr hs))))
      omega
    let s := t-(width u+k)
    refine ⟨a+s,by omega,?_⟩
    intro j hj
    have h' := ht.shift (k := s+j) g (by omega) (by omega)
    rwa [show a+s+j = a+(s+j) by omega, show width u+k-j = t-(s+j) by omega]

/-- For 1,271,716 consecutive starts the absolute last disagreement
heap is 492988956761360. -/
theorem interval14 (k : Nat) (hk : k ≤ 1271715) :
    Exact 1 4 (492988955489610+k) (1271751-k) := by
  have h : Exact 1 4 492988955489610 1271751 := fun _ => profile14.exact
  exact h.shift (Or.inl ⟨rfl,rfl⟩) (by decide) (by change k+36 ≤ _; omega)

/-- For 1,146,413 consecutive starts the absolute last disagreement
heap is 3838520983. -/
theorem interval23 (k : Nat) (hk : k ≤ 1146412) :
    Exact 2 3 (3837374544+k) (1146440-k) := by
  have h : Exact 2 3 3837374544 1146440 := fun _ => profile23.exact
  exact h.shift (Or.inr ⟨rfl,rfl⟩) (by decide) (by change k+28 ≤ _; omega)

end IMark.Long.Sparse
