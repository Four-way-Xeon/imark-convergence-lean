import IMark.Research.SevenGridErrors
import IMark.Research.SparseGenerate

/-!
# A concrete common run of 896 errors

The first heap has a losing half in game one. The heap one step after
the run has a losing half in game two. In particular the common run
cannot extend by another step for any legal choices at this start.
-/

namespace IMark.Long.SevenGrid

open Sparse Tracks

private def rows14 : List Sparse.Line := (sparse% 1 4 from 57175440 length 9048 seeds 0,0).1
private def rows23 : List Sparse.Line := (sparse% 2 3 from 57175440 length 9048 seeds 0,0).1

private def check (ls : List Line) (j x : Nat) (b : Bool) :=
  let p := Sparse.get ls j
  decide (p.start ≤ x ∧ x-p.start < p.size ∧ p.bits.testBit (x-p.start) = b)

private theorem valid {u v j x : Nat} {ls : List Line} {b : Bool}
    (l : 0 < u) (r : u < v) (h : Sparse.checked u v ls=true) (q : check ls j x b) :
    value u v x=0 ↔ b := by
  have p := checked_sound l r h j
  unfold check at q
  obtain ⟨a,c,d⟩ := of_decide_eq_true q
  have t := p _ c
  rw [Nat.add_sub_cancel' a,d] at t
  exact t.symm

private def tests (ls : List Line) (t : Nat) : Bool :=
  let m := 28592227-5*t
  check ls 0 m false &&
    (decide (t=895) || ((decide (¬2 ∣ m) || check ls 2 (m/2) false) &&
      (decide (¬3 ∣ m) || check ls 3 (m/3) false)))

private theorem corridor {u v : Nat} {ls : List Line} (g : Rank.Star u v)
    (ok : Sparse.checked u v ls=true) (book : ∀ t : Fin 896, tests ls t.val) :
    Grid.Corridor u v 28592227 895 := by
  have eq : u+v=5 := by unfold Rank.Star at g; omega
  constructor
  · intro m t e lt gate
    have p := book ⟨t,by omega⟩
    unfold tests at p
    dsimp only at p
    rw [show 28592227-5*t=m by rw [eq] at e; omega] at p
    simp only [Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at p
    have q := p.2.resolve_left (by omega)
    rcases gate_cases gate with ⟨d,z⟩|⟨d,z⟩
    · exact Bool.false_ne_true ((valid g.pos.1 g.pos.2 ok
        (q.1.resolve_left (fun k => k d))).mp z)
    · exact Bool.false_ne_true ((valid g.pos.1 g.pos.2 ok
        (q.2.resolve_left (fun k => k d))).mp z)
  · intro m t e le z
    have p := book ⟨t,by omega⟩
    unfold tests at p
    dsimp only at p
    rw [show 28592227-5*t=m by rw [eq] at e; omega] at p
    rw [Bool.and_eq_true] at p
    exact Bool.false_ne_true ((valid g.pos.1 g.pos.2 ok p.1).mp z)

private theorem valid14 : Sparse.checked 1 4 rows14=true := by decide +kernel
private theorem valid23 : Sparse.checked 2 3 rows23=true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem tests14 : ∀ t : Fin 896, tests rows14 t.val := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem tests23 : ∀ t : Fin 896, tests rows23 t.val := by decide +kernel

theorem sample : Shared 28587750 895 :=
  shared_of_corridors (by decide) (by decide : 28592227=28587750+2+5*895)
    (corridor (.inl ⟨rfl,rfl⟩) valid14 tests14)
    (corridor (.inr ⟨rfl,rfl⟩) valid23 tests23)

theorem endpoints :
    value 1 4 14293876=0 ∧ value 2 3 14296116=0 :=
  ⟨(valid (j := 2) (b := true) (by decide) (by decide) valid14 (by decide +kernel)).mpr rfl,
   (valid (j := 2) (b := true) (by decide) (by decide) valid23 (by decide +kernel)).mpr rfl⟩

theorem stops {g : Nat → Nat} (h : Follows 2 3 28587750 g) : g 28592232 ≠ 0 := by
  intro z
  have q := ((zero_iff h (by decide)).mp z).2.2
  exact q (List.mem_map.mpr ⟨14296116,mem_divisions.mpr
    ⟨2,by decide,by decide,by decide,by decide,by decide⟩,endpoints.2⟩)

theorem correct_at_boundary {g : Nat → Nat} (h : Follows 2 3 28587750 g) :
    g 28592232 ≠ 0 ∧ value 2 3 28592232 ≠ 0 :=
  ⟨stops h,stops (real_follows (by decide) (by decide) 28587750)⟩

theorem exact_sample (R : Nat) : Shared 28587750 R ↔ R ≤ 895 := by
  constructor
  · rintro ⟨_,g,_,h,_,_,_,_,_,_,_,_,bad⟩
    exact Nat.le_of_not_gt fun high => stops h.1 (bad 896 high).2.1
  · intro l
    obtain ⟨f,g,p,q,a,b,c,d,e,r,s,t,bad⟩ := sample
    exact ⟨f,g,p,q,a,b,c,d,e,r,s,t,fun j hj => bad j (Nat.le_trans hj l)⟩

end IMark.Long.SevenGrid
