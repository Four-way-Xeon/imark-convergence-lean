import IMark.Research.SparseRange
import IMark.Research.SparseAligned

/-!
# Testing only starts of weight zero or one

These reductions apply to all pairs of positive subtractions u < v
with exact division by two and three. In particular a numerical waiting
bound depending only on the weight of the starting heap already implies
a single uniform bound. The argument does not require u+v = 5.
-/

namespace IMark.Long.Sparse

open OffsetGrid Rank

variable {u v a b n c j L : Nat} {P : Nat → Prop}

def Frequent (P : Nat → Prop) (L : Nat) : Prop :=
  ∀ a, ∃ b, a ≤ b ∧ b ≤ a+L ∧ P b

/-- Pull back from a marked set of starts with gaps of at most L+1. -/
theorem Frequent.bound (hp : Frequent P L) (hu : 0 < u) (hv : u < v)
    (hc : ∀ b, P b → FullBound u v b c) : PaperBound u v (max v (c+L)) := by
  refine ⟨Nat.le_max_left _ _,?_⟩
  intro a f g hf hg m hm _
  obtain ⟨b,lo,hi,pb⟩ := hp a
  exact (hc b pb).pull hu hv (c := max v (c+L)) lo (by omega) _ _ hf hg _ hm

theorem Frequent.iff_uniform (hp : Frequent P L) (hu : 0 < u) (hv : u < v) :
    (∃ c, PaperBound u v c) ↔ ∃ c, ∀ b, P b → FullBound u v b c := by
  constructor
  · rintro ⟨c,h⟩
    exact ⟨c,fun _ _ _ _ hf hg _ hm => h.tail hu hv hf hg hm⟩
  rintro ⟨c,h⟩
  exact ⟨_,hp.bound hu hv h⟩

theorem Frequent.iff_pointwise (hp : Frequent P L) :
    Pointwise u v ↔ ∀ b, P b → ∃ t, ∀ f, Follows u v b f →
      ∀ n, t ≤ n → f n = value u v n := by
  refine ⟨fun pw b _ => pw b,?_⟩
  intro h a
  obtain ⟨b,lo,_,pb⟩ := hp a
  obtain ⟨t,ht⟩ := h b pb
  exact ⟨t,fun f hf => ht f (fun i hi => hf i (by omega))⟩

/-- Within three steps of a+v there is a heap having neither divisor.
It is a true zero or a subtraction from it leads to a true zero. -/
theorem frequent_losing (hu : 0 < u) (hv : u < v) :
    Frequent (fun b => value u v b = 0) (v+3) := by
  intro a
  have pick : ∃ b, a+v ≤ b ∧ b ≤ a+v+3 ∧ (b%6 = 1 ∨ b%6 = 5) := by
    by_cases h₀ : (a+v)%6 = 1 ∨ (a+v)%6 = 5
    · exact ⟨a+v,by omega,by omega,h₀⟩
    by_cases h₁ : (a+v+1)%6 = 1 ∨ (a+v+1)%6 = 5
    · exact ⟨a+v+1,by omega,by omega,h₁⟩
    by_cases h₂ : (a+v+2)%6 = 1 ∨ (a+v+2)%6 = 5
    · exact ⟨a+v+2,by omega,by omega,h₂⟩
    exact ⟨a+v+3,by omega,by omega,by omega⟩
  obtain ⟨b,lo,hi,hd⟩ := pick
  by_cases eu : value u v (b-u) = 0
  · exact ⟨b-u,by omega,by omega,eu⟩
  by_cases ev : value u v (b-v) = 0
  · exact ⟨b-v,by omega,by omega,ev⟩
  exact ⟨b,by omega,by omega,(IMark.Long.Tracks.real_zero_iff hu hv (by omega)).mpr
    ⟨ev,eu,by rw [Facts.no_div hd]; simp⟩⟩

theorem double_losing (hn : 0 < n) (hz : value u v n = 0) :
    weight u v (2*n) = 1 := by
  have member : n ∈ divisions [2,3] (2*n) := mem_divisions.mpr
    ⟨2,by simp,by decide,by omega,by omega,by omega⟩
  have step : n ∈ moves u v (2*n) := by
    unfold moves IMark.moves
    split <;> split <;> simp [member]
  have ne : value u v (2*n) ≠ 0 := by
    rw [value_eq]
    intro eq
    have bad := mex_not_mem ((moves u v (2*n)).map (value u v))
    rw [eq] at bad
    exact bad (List.mem_map.mpr ⟨n,step,hz⟩)
  have := mt weight_pos.mp (not_not_intro hz)
  rw [weight_eq ne,half_exact (by omega),Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
  omega

theorem frequent_double (hu : 0 < u) (hv : u < v) :
    Frequent (fun b => ∃ n, 0 < n ∧ b = 2*n ∧ value u v n = 0) (2*v+8) := by
  intro a
  obtain ⟨n,lo,hi,hz⟩ := frequent_losing hu hv (a/2+1)
  exact ⟨2*n,by omega,by omega,n,by omega,rfl,hz⟩

def overhead (v j : Nat) := if j = 0 then v+3 else 2*v+8

theorem frequent_weight (hu : 0 < u) (hv : u < v) (hj : j ≤ 1) :
    Frequent (fun b => weight u v b = j) (overhead v j) := by
  intro a
  have : j = 0 ∨ j = 1 := by omega
  rcases this with rfl|rfl
  · obtain ⟨b,lo,hi,hz⟩ := frequent_losing hu hv a
    have := mt weight_pos.mp (not_not_intro hz)
    exact ⟨b,lo,hi,by omega⟩
  obtain ⟨b,lo,hi,n,pos,rfl,hz⟩ := frequent_double hu hv a
  exact ⟨_,lo,hi,double_losing pos hz⟩

theorem bound_of_weight (hu : 0 < u) (hv : u < v) (hj : j ≤ 1)
    (hc : ∀ b, weight u v b = j → FullBound u v b c) :
    PaperBound u v (c+overhead v j) := by
  have h := (frequent_weight hu hv hj).bound hu hv hc
  rwa [Nat.max_eq_right (show v ≤ c+overhead v j by unfold overhead; split <;> omega)] at h

theorem bound_iff_weight (hu : 0 < u) (hv : u < v) (hj : j ≤ 1) :
    (∃ c, PaperBound u v c) ↔ ∃ c, ∀ b, weight u v b = j → FullBound u v b c :=
  (frequent_weight hu hv hj).iff_uniform hu hv

theorem pointwise_iff_weight (hu : 0 < u) (hv : u < v) (hj : j ≤ 1) :
    Pointwise u v ↔ ∀ b, weight u v b = j → ∃ t, ∀ f, Follows u v b f →
      ∀ n, t ≤ n → f n = value u v n :=
  (frequent_weight hu hv hj).iff_pointwise

/-- An arbitrary bound function of the starting weight carries no
extra freedom for the existence question. Its value at zero suffices. -/
theorem bound_iff_weight_function (hu : 0 < u) (hv : u < v) :
    (∃ c, PaperBound u v c) ↔ ∃ F : Nat → Nat, ∀ a, FullBound u v a (F (weight u v a)) := by
  constructor
  · rintro ⟨c,h⟩
    exact ⟨fun _ => c,fun _ _ _ hf hg _ hi => h.tail hu hv hf hg hi⟩
  rintro ⟨F,h⟩
  apply (bound_iff_weight hu hv (by decide : 0 ≤ 1)).mpr
  exact ⟨F 0,fun a ha => by simpa only [ha] using h a⟩

end IMark.Long.Sparse
