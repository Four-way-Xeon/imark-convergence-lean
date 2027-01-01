import IMark.Research.Mirror17Anchor
import IMark.Research.TripleInterior

/-!
# A single affine relation between losing centres and directed changes

The numerator, denominator, additive shift, direction of change and
one arbitrary finite colour can all be fixed before choosing a ternary
subinterval. An intermediate statement allows any base in which the
losing centres have interior.
-/

namespace IMark.Long.ScaleChange

open Rank IMark.Ternary

variable {u v x n m d K b : Nat}

def Directed (u d m : Nat) := Rare u m ∧ ¬ Rare u (d*m)

theorem Directed.drop (h : Directed u d m) (hd : d = 2 ∨ d = 3) : Drop u m := by
  rcases hd with rfl|rfl
  · exact ⟨h.1,Or.inl h.2⟩
  · exact ⟨h.1,Or.inr h.2⟩

theorem Drop.direction (h : Drop u m) : ∃ d, (d = 2 ∨ d = 3) ∧ Directed u d m := by
  rcases h with ⟨z,a|a⟩
  · exact ⟨2,Or.inl rfl,z,a⟩
  · exact ⟨3,Or.inr rfl,z,a⟩

private theorem Test.approx (h : Test n m) :
    ∃ q, 1 ≤ q ∧ q ≤ 144 ∧ q*n ≤ m ∧ m ≤ q*n+1 := by
  rcases h with e|⟨a,ha,e⟩
  · exact ⟨144,by omega⟩
  have := (show ∀ i ∈ scales, 1 ≤ i ∧ i ≤ 144 by decide) a ha
  exact ⟨a,by omega⟩

def error := 53748144

/-- The two possible denominators are retained for every source. -/
theorem locate (g : Star u v) (hx : 720 ≤ x) (hit : value u v (5*x) = 0) :
    ∃ a r e d m, 1 ≤ a ∧ a ≤ 124416 ∧ (r = 36 ∨ r = 432) ∧
      e ≤ 2*error ∧ (d = 2 ∨ d = 3) ∧ 1 ≤ m ∧
      a*x+e = r*m+error ∧ Directed u d m := by
  obtain ⟨s,r,y,hs,us,hr,hy,signal,left,right⟩ := project g hx hit
  have hu : u = 1 ∨ u = 2 := by unfold Star at g; omega
  obtain ⟨m,test,drop⟩ := detect hu hy signal
  obtain ⟨d,hd,change⟩ := drop.direction
  obtain ⟨q,hq,uq,lo,hi⟩ := test.approx
  have qr : q*(r*y) = r*(q*y) := Nat.mul_left_comm _ _ _
  have l := Nat.mul_le_mul_left q left
  have h := Nat.mul_le_mul_left q right
  rw [Nat.mul_add,qr,← Nat.mul_assoc q s,Nat.mul_comm q 373248] at l h
  have l' := Nat.mul_le_mul_left r lo
  have h' := Nat.mul_le_mul_left r hi
  rw [Nat.mul_succ] at h'
  have size : q*s ≤ 124416 := Nat.mul_le_mul uq us
  have pos : 0 < q*s := Nat.mul_pos hq hs
  have big := Nat.le_mul_of_pos_left y hq
  refine ⟨q*s,r,r*m+error-q*s*x,d,m,pos,size,hr,?_,hd,by omega,?_,change⟩ <;>
    unfold error <;> omega

/-- Relation between the original centre index x and the sample number m. -/
def Link (u v a r e d : Nat) (colour : Nat → Nat → Nat) (z x : Nat) :=
  value u v (5*x) = 0 ∧
    ∃ m, 1 ≤ m ∧ a*x+e = r*m+error ∧ Directed u d m ∧ colour x m = z

private theorem extract {F : Nat → Nat → Prop} {B : Nat} (hb : 1 < b)
    (h : IMark.GrowthScale.Interior b (fun n => ∃ i, i < B ∧ F i n)) :
    ∃ i, i < B ∧ IMark.GrowthScale.Interior b (F i) :=
  h.piece (D := B) hb F (fun _ z => z)

def Valid (u v : Nat) (colour : Nat → Nat → Nat) (a r e d z x : Nat) :=
  1 ≤ a ∧ (r = 36 ∨ r = 432) ∧ (d = 2 ∨ d = 3) ∧ Link u v a r e d colour z x

/-- All five choices work simultaneously. The source set can be
intersected with an arbitrary predicate supplied by the caller. -/
theorem select {P : Nat → Prop} (g : Star u v) (hb : 1 < b)
    (hits : IMark.GrowthScale.Interior b P) (source : ∀ x, P x → value u v (5*x) = 0)
    (colour : Nat → Nat → Nat) (few : ∀ x m, colour x m < K) :
    ∃ a r e d z, a ≤ 124416 ∧ r ≤ 432 ∧ e ≤ 2*error ∧ d ≤ 3 ∧ z < K ∧
      IMark.GrowthScale.Interior b (fun x => P x ∧ Valid u v colour a r e d z x) := by
  have all : IMark.GrowthScale.Interior b (fun x =>
      ∃ a, a < 124417 ∧ ∃ r, r < 433 ∧ ∃ e, e < 2*error+1 ∧
      ∃ d, d < 4 ∧ ∃ z, z < K ∧ P x ∧ Valid u v colour a r e d z x) := by
    apply hits.rational (N := 720) (D := 1) (E := 0) hb
    intro x hx px
    obtain ⟨a,r,e,d,m,ha,ua,hr,he,hd,hm,eq,h⟩ := locate g hx (source x px)
    refine ⟨1,1,x,by decide,by decide,by decide,by decide,?_,by omega,by omega⟩
    exact ⟨a,by omega,r,by omega,e,by omega,d,by omega,colour x m,few x m,px,ha,hr,
      hd,source x px,m,hm,eq,h,rfl⟩
  obtain ⟨a,ha,h⟩ := extract hb all
  obtain ⟨r,hr,h⟩ := extract hb h
  obtain ⟨e,he,h⟩ := extract hb h
  obtain ⟨d,hd,h⟩ := extract hb h
  obtain ⟨z,hz,h⟩ := extract hb h
  exact ⟨a,r,e,d,z,by omega,by omega,by omega,by omega,hz,h⟩

theorem fixed (g : Star u v) (pw : Pointwise u v)
    (colour : Nat → Nat → Nat) (few : ∀ x m, colour x m < K) :
    ∃ a r e d z, 1 ≤ a ∧ a ≤ 124416 ∧ (r = 36 ∨ r = 432) ∧ e ≤ 2*error ∧
      (d = 2 ∨ d = 3) ∧ z < K ∧ Interior (Link u v a r e d colour z) := by
  obtain ⟨a,r,e,d,z,ua,_,he,_,hz,h⟩ := select (b := 3) g (by decide)
    ((Stars.pointwise_iff_interior g).mp pw) (fun _ t => t) colour few
  obtain ⟨_,_,_,ha,hr,hd,_⟩ := Train.visits_late h 0
  refine ⟨a,r,e,d,z,ha,ua,hr,he,hd,hz,?_⟩
  apply h.rational (N := 0) (D := 1) (E := 0) (by decide)
  rintro x _ ⟨_,_,_,_,link⟩
  exact ⟨1,1,x,by decide,by decide,by decide,by decide,link,by omega,by omega⟩

end IMark.Long.ScaleChange
