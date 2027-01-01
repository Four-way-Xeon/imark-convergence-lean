import IMark.Research.OddOrder
import IMark.Research.ParameterTiles

/-!
# The first two positive orders of three

A square of side 36 suffices for order one. A square of side 324
suffices for order two. Retain also pairs with unequal orders so
that the complementary proportions can be bounded from below.
-/

namespace IMark.Long.OddOrder.Density
open ParameterTiles

/-- In addition to the partition, alignedFail is a subset of no that
avoids both double-even witnesses and the older odd obstructions. -/
inductive Kind where
  | yes | no | mixed | alignedFail

/-- Both steps have the same positive order at three. -/
def Same (u v : Nat) : Prop :=
  ∃ k, 0<k ∧ ThirdLayers.Exact k u ∧ ThirdLayers.Exact k v

def Pass (u v : Nat) := Same u v ∧ ∃ c, PaperBound u v c

def Fail (u v : Nat) := Same u v ∧ ¬∃ c, PaperBound u v c

abbrev Test (k x y : Nat) :=
  x%2=1 ∧ y%4=x%4 ∧ (x%3=y%3 ∨ (2 ∣ k ∧ ¬9 ∣ x+y))

abbrev Units (x y : Nat) := ¬3 ∣ x ∧ ¬3 ∣ y

def Fits (s : Kind) (k x y : Nat) : Prop :=
  match s with
  | .yes => Units x y ∧ Test k x y
  | .no => Units x y ∧ ¬Test k x y
  | .mixed => ¬(3 ∣ x ∧ 3 ∣ y) ∧ ¬Units x y
  | .alignedFail => Units x y ∧ x%2=1 ∧ y%4=x%4 ∧ ¬Test k x y

instance (s : Kind) (k x y : Nat) : Decidable (Fits s k x y) := by
  cases s <;> unfold Fits <;> infer_instance

def Assigned (s : Kind) (u v : Nat) : Prop :=
  ∃ k x y, 0<k ∧ u=3^k*x ∧ v=3^k*y ∧ Fits s k x y

variable {s : Kind} {u v x y k : Nat}

theorem assigned_yes (lt : u<v) (h : Assigned .yes u v) : Pass u v := by
  obtain ⟨k,x,y,hk,rfl,rfl,⟨hx,hy⟩,good⟩ := h
  exact ⟨⟨k,hk,ThirdLayers.exact_mul hx,ThirdLayers.exact_mul hy⟩,
    (classification hk (Nat.lt_of_mul_lt_mul_left lt) hx hy).mpr good⟩

theorem assigned_no (lt : u<v) (h : Assigned .no u v) : Fail u v := by
  obtain ⟨k,x,y,hk,rfl,rfl,⟨hx,hy⟩,bad⟩ := h
  exact ⟨⟨k,hk,ThirdLayers.exact_mul hx,ThirdLayers.exact_mul hy⟩,
    mt (classification hk (Nat.lt_of_mul_lt_mul_left lt) hx hy).mp bad⟩

private theorem unique {i j n : Nat} (a : ThirdLayers.Exact i n) (b : ThirdLayers.Exact j n) :
    i=j := by
  have le : i≤j := by
    apply Classical.byContradiction
    intro h
    exact b.2 (Nat.dvd_trans (Nat.pow_dvd_pow _ (show j+1≤i by omega)) a.1)
  have ge : j≤i := by
    apply Classical.byContradiction
    intro h
    exact a.2 (Nat.dvd_trans (Nat.pow_dvd_pow _ (show i+1≤j by omega)) b.1)
  omega

theorem assigned_mixed (h : Assigned .mixed u v) : ¬Same u v := by
  obtain ⟨k,x,y,_,rfl,rfl,one,other⟩ := h
  rintro ⟨j,_,a,b⟩
  have hp : 0<3^k := Nat.pow_pos (by decide)
  have eq : j=k := by
    by_cases hx : 3 ∣ x
    · exact unique b (ThirdLayers.exact_mul (fun hy => one ⟨hx,hy⟩))
    exact unique a (ThirdLayers.exact_mul hx)
  subst j
  apply other
  unfold ThirdLayers.Exact at a b
  rw [Nat.pow_succ,Nat.mul_dvd_mul_iff_left hp] at a b
  exact ⟨a.2,b.2⟩

theorem common (a : Assigned s u v) : 3 ∣ u ∧ 3 ∣ v := by
  obtain ⟨k,x,y,hk,rfl,rfl,_⟩ := a
  have d : 3 ∣ 3^k := Nat.dvd_trans (by decide : 3 ∣ 3^1) (Nat.pow_dvd_pow _ hk)
  exact ⟨Nat.dvd_mul_right_of_dvd d _,Nat.dvd_mul_right_of_dvd d _⟩

theorem nine (a : Assigned s u v) : Assigned s (9*u) (9*v) := by
  obtain ⟨k,x,y,hk,rfl,rfl,h⟩ := a
  refine ⟨2+k,x,y,by omega,?_,?_,?_⟩
  · rw [Nat.pow_add,Nat.mul_assoc]
  · rw [Nat.pow_add,Nat.mul_assoc]
  cases s <;> simp only [Fits,Test] at * <;> omega

def First (s : Kind) (u v : Nat) := Assigned s u v ∧ ¬(9 ∣ u ∧ 9 ∣ v)

def Second (s : Kind) (u v : Nat) := Assigned s u v ∧ 9 ∣ u ∧ 9 ∣ v ∧ ¬(27 ∣ u ∧ 27 ∣ v)

private def codes (s : Kind) (k m : Nat) :=
  (List.range (m*m)).filter (fun t => decide (Fits s k (t/m+1) (t%m+1)))

private def pair1 (i j t : Nat) : Nat × Nat :=
  (3*(12*i+(t/12+1)),3*(12*j+(t%12+1)))

private def pair2 (i j t : Nat) : Nat × Nat :=
  (9*(36*i+(t/36+1)),9*(36*j+(t%36+1)))

def size1 : Kind → Nat
  | .yes => 4
  | .no => 60
  | .mixed => 64
  | .alignedFail => 4

def size2 : Kind → Nat
  | .yes => 60
  | .no => 516
  | .mixed => 576
  | .alignedFail => 12

private theorem unit (h : Fits s k x y) : ¬(3 ∣ x ∧ 3 ∣ y) := by
  cases s <;> simp only [Fits,Units] at h <;> omega

def layer1 (s : Kind) : Tile (First s) 36 (size1 s) where
  block := fun i j => (codes s 1 12).map (pair1 i j)
  «length» := by
    intro i j
    rw [List.length_map]
    cases s <;> decide +kernel
  distinct := by
    intro i j
    have nd : (codes s 1 12).Nodup := List.nodup_range.filter _
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp _ nd
    intro a b ne eq
    have l := congrArg Prod.fst eq
    have r := congrArg Prod.snd eq
    simp only [pair1] at l r
    omega
  valid := by
    intro i j ij p hp
    obtain ⟨t,hit,rfl⟩ := List.mem_map.mp hp
    obtain ⟨ht,yes⟩ := List.mem_filter.mp hit
    have := List.mem_range.mp ht
    have h := of_decide_eq_true yes
    have a := unit h
    simp only [pair1]
    refine ⟨by omega,by omega,by omega,by omega,
      ⟨1,12*i+(t/12+1),12*j+(t%12+1),by decide,rfl,rfl,?_⟩,by omega⟩
    cases s <;> simp only [Fits,Test,Units] at * <;> omega

set_option maxHeartbeats 1200000 in
def layer2 (s : Kind) : Tile (Second s) 324 (size2 s) where
  block := fun i j => (codes s 2 36).map (pair2 i j)
  «length» := by
    intro i j
    rw [List.length_map]
    cases s <;> decide +kernel
  distinct := by
    intro i j
    have nd : (codes s 2 36).Nodup := List.nodup_range.filter _
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp _ nd
    intro a b ne eq
    have l := congrArg Prod.fst eq
    have r := congrArg Prod.snd eq
    simp only [pair2] at l r
    omega
  valid := by
    intro i j ij p hp
    obtain ⟨t,hit,rfl⟩ := List.mem_map.mp hp
    obtain ⟨ht,yes⟩ := List.mem_filter.mp hit
    have := List.mem_range.mp ht
    have h := of_decide_eq_true yes
    have a := unit h
    simp only [pair2]
    refine ⟨by omega,by omega,by omega,by omega,
      ⟨2,36*i+(t/36+1),36*j+(t%36+1),by decide,rfl,rfl,?_⟩,by omega,by omega,by omega⟩
    cases s <;> simp only [Fits,Test,Units] at * <;> omega

end IMark.Long.OddOrder.Density
