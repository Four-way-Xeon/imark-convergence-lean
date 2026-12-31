import IMark.Research.TurnsHeight
import IMark.Research.Transfer23

/-!
# The path criterion in the i-Mark game

For two subtraction families all four Boolean layers admit scalar
path costs. For the starred pair `2,3`, the zero layer alone suffices.
In that case the zero synchronization time is within eight of the
maximum cost, whenever the latter is bounded.
-/

namespace IMark.Long.Rank.Turns

variable {u v c s t j : Nat}

private theorem reference (g : Family u v) (j : Nat) :
    Tracks u v 0 (block u v j) (bit j (value u v)) := by
  intro m hm
  have h := real_follows g.order.1 g.order.2.1 0 m hm
  have hit (xs : List Nat) : mex xs = j ↔ ¬mex xs < j ∧ j ∉ xs := by
    constructor
    · intro e
      exact ⟨by omega,by rw [← e]; exact mex_not_mem xs⟩
    · rintro ⟨_,he⟩
      have : ¬j < mex xs := fun hl => he (mem_of_lt_mex hl)
      omega
  apply Bool.eq_iff_iff.mpr
  simp only [block,bit,h,decide_eq_true_eq,hit,List.mem_cons,
    Bool.not_eq_true',Bool.or_eq_false_iff]
  grind

def cost (u v j : Nat) := height u v (block u v j) (bit j (value u v))

theorem cost_of_bound (g : Family u v) (h : PaperBound u v c) (j t : Nat) :
    cost u v j t ≤ 2*v+c :=
  (cap_iff g (reference g j)).mp
    (cap_of_sync g (reference g j) (to_layer g.order.1 g.order.2.1 h j)) t

theorem bound_of_cost (g : Family u v) (h : ∀ j, j < 4 → ∀ t, cost u v j t ≤ c) :
    PaperBound u v (4*(c+3*v-1)) := by
  have := g.order
  apply of_layers g.order.1 g.order.2.1 (by omega)
  intro i hi
  exact sync_of_cap g (reference g i) ((cap_iff g (reference g i)).mpr (h i hi))

theorem bound_iff_cost (g : Family u v) :
    (∃ c, PaperBound u v c) ↔ ∃ c, ∀ j, j < 4 → ∀ t, cost u v j t ≤ c := by
  constructor
  · rintro ⟨c,h⟩
    exact ⟨_,fun i _ t => cost_of_bound g h i t⟩
  · rintro ⟨c,h⟩
    exact ⟨_,bound_of_cost g h⟩

theorem family23 : Family 2 3 := by unfold Family; decide

abbrev gate23 := block 2 3 0
abbrev score23 := cost 2 3 0

theorem gate23_iff : gate23 t = true ↔ 0 ∈ divValues 2 3 t := by
  simp [gate23,block]

/-- The complete list of allowed edges. Only the two turns need a
blocked intermediate vertex. -/
theorem edge23 : Edge 2 3 gate23 s t ↔
    0 ∉ divValues 2 3 t ∧
      (t = s+5 ∨
       (t = s+4 ∧ 0 ∈ divValues 2 3 (s+1)) ∨
       (t = s+6 ∧ 0 ∈ divValues 2 3 (s+4))) := by
  simp only [Edge, Bool.eq_false_iff, ne_eq, gate23_iff]
  constructor
  · rintro ⟨h,e | ⟨e,_,y⟩ | ⟨e,y⟩⟩
    · exact ⟨h,.inl e⟩
    · exact ⟨h,.inr (.inl ⟨e,by rwa [show s+1 = t-3 by omega]⟩)⟩
    · exact ⟨h,.inr (.inr ⟨e,by rwa [show s+4 = t-2 by omega]⟩)⟩
  · rintro ⟨h,e | ⟨e,y⟩ | ⟨e,y⟩⟩
    · exact ⟨h,.inl e⟩
    · exact ⟨h,.inr (.inl ⟨e,by decide,by rwa [show t-3 = s+1 by omega]⟩)⟩
    · exact ⟨h,.inr (.inr ⟨e,by rwa [show t-2 = s+4 by omega]⟩)⟩

theorem no_two_turns23 (h₄ : Edge 2 3 gate23 s (s+4))
    (h₆ : Edge 2 3 gate23 s (s+6)) : False := by
  have hx := (edge23.mp h₄).1
  rcases (edge23.mp h₆).2 with e | ⟨e,_⟩ | ⟨_,hy⟩
  · omega
  · omega
  exact hx hy

theorem score_of_sync23 (h : Sync 2 3 c gate23) (t : Nat) : score23 t ≤ c :=
  (cap_iff family23 (reference family23 0)).mp
    (cap_of_sync family23 (reference family23 0) h) t

theorem sync_of_score23 (h : ∀ t, score23 t ≤ c) : Sync 2 3 (c+8) gate23 := by
  rw [show c+8 = c+3*3-1 by omega]
  exact sync_of_cap family23 (reference family23 0)
    ((cap_iff family23 (reference family23 0)).mpr h)

theorem score_of_bound23 (h : PaperBound 2 3 c) (t : Nat) : score23 t ≤ c :=
  score_of_sync23 (zero_of_bound Transfer.Local23.Bridge.star23 h) t

theorem bound_of_score23 (h : ∀ t, score23 t ≤ c) : PaperBound 2 3 (2*c+701) := by
  rw [show 2*c+701 = 2*(c+8)+685 by omega]
  exact bound_of_zero23 (sync_of_score23 h)

theorem bound_iff_score23 :
    (∃ c, PaperBound 2 3 c) ↔ ∃ c, ∀ t, score23 t ≤ c := by
  constructor
  · rintro ⟨c,h⟩
    exact ⟨_,score_of_bound23 h⟩
  · rintro ⟨c,h⟩
    exact ⟨_,bound_of_score23 h⟩

theorem path_lower23 (h : PaperBound 2 3 c) (hs : 2 ≤ s)
    (path : Path 2 3 gate23 s t) (ht : value 2 3 t ≠ 0) : t+3 ≤ s+c := by
  have e := path.cost family23 (reference family23 0) (by omega) (by simp [bit,ht])
  have hscore := score_of_bound23 h t
  unfold score23 cost at hscore
  omega

/-- This is an equivalence with the original full-value question.
The left side is not assumed or established. -/
theorem no_bound_iff_paths23 :
    (¬ ∃ c, PaperBound 2 3 c) ↔
      ∀ k, ∃ s t, 2 ≤ s ∧ s+k ≤ t ∧ Path 2 3 gate23 s t ∧ value 2 3 t ≠ 0 := by
  constructor
  · intro h k
    have ne : ¬ ∀ t, score23 t ≤ k+3 := fun hc => h ⟨_,bound_of_score23 hc⟩
    obtain ⟨t,ht⟩ := Classical.not_forall.mp ne
    unfold score23 cost at ht
    obtain ⟨s,hs,path,hp,eq⟩ := attained family23
      (show 0 < height 2 3 gate23 (bit 0 (value 2 3)) t by unfold gate23; omega)
    unfold gate23 at eq
    exact ⟨s,t,by omega,by omega,path,by simpa [bit] using hp⟩
  · rintro h ⟨c,hc⟩
    obtain ⟨s,t,hs,hl,path,ht⟩ := h c
    have := path_lower23 hc hs path ht
    omega

end IMark.Long.Rank.Turns
