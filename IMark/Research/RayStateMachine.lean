import IMark.Research.ComplexityAutomatic

/-!
# Turning bounded continuation codes into digit machines

Two prefixes are equivalent if every common suffix yields equal outputs.
The supplied codes need only refine equivalence. Their transitions need
not be deterministic yet. Choose one representative for each actual
equivalence class to get a deterministic machine without extra states.
A finite exceptional set then costs at most the sum of its digit lengths,
plus one state to handle the zero prefix.
-/

namespace IMark.Long.OffsetGrid.StateCost

open Complexity

variable {b N x y L : Nat} {F G : Nat → Nat}

def future (b : Nat) (F : Nat → Nat) (x : Nat) (j : Nat) (r : Fin (b^j)) :=
  F (b^j*x+r.val)

theorem future_step (h : future b F x=future b F y) (d : Fin b) :
    future b F (b*x+d.val)=future b F (b*y+d.val) := by
  funext j r
  have lt : r.val+b^j*d.val < b^(j+1) := by rw [Nat.pow_succ];exact pair_lt r.isLt d.isLt
  have out := congrFun (congrFun h (j+1)) ⟨_,lt⟩
  simp only [future,Nat.pow_succ,Nat.mul_add,Nat.mul_assoc] at out ⊢
  rw [show b^j*(b*x)+b^j*d.val+r.val=b^j*(b*x)+(r.val+b^j*d.val) by omega,
    show b^j*(b*y)+b^j*d.val+r.val=b^j*(b*y)+(r.val+b^j*d.val) by omega]
  exact out

theorem future_read (h : future b F x=future b F y) : F x=F y := by
  have out := congrFun (congrFun h 0) ⟨0,by simp⟩
  simpa [future] using out

private noncomputable def rep {α : Type} (g : Nat → α) (z : α) := by
  classical
  exact if h : ∃ n, g n=z then Classical.choose h else 0

private theorem rep_exists {α : Type} (g : Nat → α) (n : Nat) : g (rep g (g n))=g n := by
  have h : ∃ x, g x=g n := ⟨n,rfl⟩
  unfold rep
  rw [dite_eq_left h]
  exact Classical.choose_spec h

theorem realize (tag : Nat → Nat) (cap : ∀ n, tag n < N)
    (sound : ∀ x y, tag x=tag y → future b F x=future b F y) :
    Nonempty (DigitMachine b N F) := by
  let z := future b F
  let state (n : Nat) : Fin N := ⟨tag (rep z (z n)),cap _⟩
  have recover (n : Nat) : z n=z (rep state (state n)) := by
    let p := rep state (state n)
    have eq : state n=state p := (rep_exists state n).symm
    have same := sound _ _ (congrArg Fin.val eq)
    change z (rep z (z n))=z (rep z (z p)) at same
    rw [rep_exists z n,rep_exists z p] at same
    exact same
  refine ⟨⟨state,fun q d => state (b*rep state q+d.val),fun q => F (rep state q),?_,?_⟩⟩
  · intro n _ d
    have e := future_step (recover n) d
    change z (b*n+d.val)=z (b*rep state (state n)+d.val) at e
    apply Fin.ext
    exact congrArg (fun t => tag (rep z t)) e
  exact fun n _ => future_read (recover n)

private theorem index_unique {l : List Nat} (a : x ∈ l) (d : y ∈ l)
    (same : l.idxOf x=l.idxOf y) : x=y := by
  have ax := List.getElem_idxOf (List.idxOf_lt_length_iff.mpr a)
  have ay := List.getElem_idxOf (List.idxOf_lt_length_iff.mpr d)
  simp only [same] at ax
  exact ax.symm.trans ay

/-- A correction on a list of inputs below b^L costs at most L states
per listed input. Duplicate entries are allowed. -/
theorem patch (hb : 1 < b) (M : DigitMachine b N F) (hits : List Nat)
    (short : ∀ m ∈ hits, m < b^L) (agree : ∀ m, m ∉ hits → G m=F m) :
    Nonempty (DigitMachine b (N+hits.length*L+1) G) := by
  let special := 0 :: hits.flatMap (fun m => (List.range L).map (fun t => m/b^t))
  have size : special.length=hits.length*L+1 := by
    simp [special,List.length_flatMap,List.map_const',List.sum_replicate_nat]
  let tag (x : Nat) := if x ∈ special then N+special.idxOf x else (M.state x).val
  have high (x : Nat) (no : x ∉ special) : 0 < x := by
    by_cases e : x=0
    · simp [special,e] at no
    omega
  have clean (x : Nat) (no : x ∉ special) (j r : Nat) (lt : r < b^j) :
      G (b^j*x+r)=F (b^j*x+r) := by
    apply agree
    intro hit
    have cap := short _ hit
    have low := Nat.le_mul_of_pos_right (b^j) (high x no)
    have less := (Nat.pow_lt_pow_iff_right hb).mp (by omega : b^j < b^L)
    apply no
    apply List.mem_cons_of_mem
    apply List.mem_flatMap.mpr
    refine ⟨_,hit,List.mem_map.mpr ⟨j,List.mem_range.mpr less,?_⟩⟩
    rw [Nat.add_comm,Nat.add_mul_div_left _ _ (by omega : 0 < b^j),Nat.div_eq_of_lt lt]
    simp
  apply realize tag
  · intro n
    unfold tag
    split
    · next h => have := List.idxOf_lt_length_iff.mpr h;omega
    have := (M.state n).isLt
    omega
  intro x y eq
  unfold tag at eq
  split at eq <;> split at eq
  · next a d => rw [index_unique a d (by omega)]
  · have := (M.state y).isLt;omega
  · have := (M.state x).isLt;omega
  next a d =>
    funext j r
    unfold future
    rw [clean x a j _ r.isLt,clean y d j _ r.isLt]
    exact M.aligned_blocks hb (high x a) (high y d) (Fin.ext eq) r.isLt

end IMark.Long.OffsetGrid.StateCost
