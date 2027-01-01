import IMark.Research.Transfer14FrontEightChoices
import IMark.Research.Transfer14FrontEightScale
import IMark.Research.Transfer14FrontFive

/-!
# One family of fixed offsets for arbitrarily many tests

Each test may specify its own positive input function and its own
finite colouring of starting positions. We fix one slope, offset and
colour for every test. For every finite prefix, all its tests are met
at the same parameter values on a set with common ternary scales and
bounded gaps on arbitrarily long stretches.
-/

namespace IMark.Long.Train.Choices

variable {P D : Nat → Prop} {u v c k w b a d : Nat}

def Schedule (P D : Nat → Prop) (w b a : Nat) : Prop :=
  ∀ (f colour : Nat → Nat → Nat) (k : Nat), 0 < k →
    (∀ i x, 0 < x → 0 < f i x) → (∀ i m, colour i m < k) →
    ∃ s t z : Nat → Nat,
      (∀ i, D (s i) ∧ t i < w ∧ z i < k) ∧
      ∀ n, Rich (fun x => ∀ i, i < n →
        ∃ m, m+a = s i*f i x+b*t i ∧ P m ∧ colour i m = z i)

theorem schedule (hw : 0 < w)
    (cover : ∀ x, 0 < x → ∃ s t m, s ≤ d ∧ D s ∧ t < w ∧ m+a = s*x+b*t ∧ P m) :
    Schedule P D w b a := by
  intro f colour k hk pos cap
  let F (i j x : Nat) : Prop :=
    D (j/k/w) ∧ ∃ m, m+a = j/k/w*f i x+b*(j/k%w) ∧ P m ∧ colour i m = j%k
  have all (i x : Nat) (hx : 0 < x) : ∃ j, j < ((d+1)*w)*k ∧ F i j x := by
    obtain ⟨s,t,m,hs,ok,ht,off,p⟩ := cover (f i x) (pos i x hx)
    let j := t+w*s
    have dj : j/w = s := by
      unfold j
      rw [Nat.add_mul_div_left _ _ hw,Nat.div_eq_of_lt ht,Nat.zero_add]
    have rj : j%w = t := by unfold j; rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt ht]
    have val : (colour i m+k*j)/k = j := by
      rw [Nat.add_mul_div_left _ _ hk,Nat.div_eq_of_lt (cap i m),Nat.zero_add]
    refine ⟨colour i m+k*j,?_,?_⟩
    · rw [← Nat.div_lt_iff_lt_mul hk,val,← Nat.div_lt_iff_lt_mul hw,dj]
      omega
    · unfold F
      rw [val,dj,rj,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (cap i m)]
      exact ⟨ok,m,off,p,rfl⟩
  obtain ⟨g,_,rich⟩ := simultaneous F all
  refine ⟨fun i => g i/k/w,fun i => g i/k%w,fun i => g i%k,?_,?_⟩
  · intro i
    obtain ⟨x,hx⟩ := (rich (i+1)).exists
    exact ⟨(hx i (by omega)).1,Nat.mod_lt _ hw,Nat.mod_lt _ hk⟩
  · intro n
    apply (rich n).mono
    intro x hx i hi
    exact (hx i hi).2

theorem five_schedule (g : Rank.Star u v) (hc : PaperBound u v c) :
    Schedule (fun m => Run u v m 5) (Aligned.Slope v c) 27 1 15 := by
  apply schedule (d := Aligned.limit v c) (by decide)
  intro x hx
  obtain ⟨s,m,hs,lo,hi,h⟩ := Aligned.five_cover g hc hx
  exact ⟨s,m+15-s*x,m,hs.1,hs,by omega,by omega,h⟩

theorem stream_schedule_of_check (checked : Eight.CheckPush) (hc : PaperBound 1 4 c) :
    Schedule Eight.Stream (Eight.Slope c) 99 5 205 := by
  apply schedule (d := Eight.limit c) (by decide)
  intro x hx
  obtain ⟨s,m,hs,lo,hi,res,h⟩ := Eight.raw_of_check checked hc hx
  exact ⟨s,(m+205-s*x)/5,m,hs.1,hs,by omega,by omega,h⟩

theorem eight_schedule_of_check (checked : Eight.CheckPush) (hc : PaperBound 1 4 c) :
    Schedule (fun m => Run 1 4 m 8) (Eight.Slope c) 99 1 41 := by
  apply schedule (d := Eight.limit c) (by decide)
  intro x hx
  obtain ⟨s,m,hs,lo,hi,h⟩ := Eight.cover_of_check checked hc hx
  exact ⟨s,m+41-s*x,m,hs.1,hs,by omega,by omega,h⟩

end IMark.Long.Train.Choices
