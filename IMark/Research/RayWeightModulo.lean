import IMark.Research.RayWeightSignal
import IMark.Research.ComplexityAutomatic

/-!
# No automatic residue of the weight after a last centre

For every modulus m at least two, even an automaton that determines
the residue only on a tail of the multiples of five would imply
pointwise convergence. Reading the indices on the progression works
as well. Neither the base nor the modulus must be prime.
-/

namespace IMark.Long.OffsetGrid.WeightMod

open Rank Complexity LastCenter WeightResidue

variable {u v L m b d A N c x y j i : Nat} {f : Nat → Nat}

private theorem congruent (input : x%m=y%m)
    (output : weight u v (5*x)%m=weight u v (5*y)%m) :
    Matches u v m c x ↔ Matches u v m c y := by
  unfold Matches
  rw [Nat.add_assoc,Nat.add_assoc,Nat.add_mod (2*weight u v (5*x)),
    Nat.mul_mod_mul_left,output,← Nat.mul_mod_mul_left,← Nat.add_mod,
    Nat.mul_mod_mul_left,input,← Nat.mul_mod_mul_left]

private def key (machine : DigitMachine b N f) (d m x : Nat) :=
  x%m + m*(machine.state (d*x)).val

private theorem copy (machine : DigitMachine b N f) (hb : 1 < b)
    (hm : 1 < m) (hd : 0 < d) (small : d ≤ 5)
    (read : ∀ x y, A ≤ x → A ≤ y → f (d*x) = f (d*y) →
      weight u v (5*x)%m = weight u v (5*y)%m)
    (hx : 0 < x) (hy : 0 < y) (equal : key machine d m x = key machine d m y)
    (big : A ≤ b^j) (short : 5*i < b^j) :
    Matches u v m c (b^j*x+i) ↔ Matches u v m c (b^j*y+i) := by
  obtain ⟨res,st⟩ := pair_unique (Nat.mod_lt x (by omega : 0 < m))
    (Nat.mod_lt y (by omega : 0 < m)) equal
  apply congruent
  · rw [Nat.add_mod,Nat.mul_mod,res,← Nat.mul_mod,← Nat.add_mod]
  have left := Nat.le_mul_of_pos_right (b^j) hx
  have right := Nat.le_mul_of_pos_right (b^j) hy
  apply read _ _ (by omega) (by omega)
  rw [Nat.mul_add d (b^j*x),Nat.mul_add d (b^j*y),
    Nat.mul_left_comm d (b^j) x,Nat.mul_left_comm d (b^j) y]
  exact machine.aligned_blocks hb (Nat.mul_pos hd hx) (Nat.mul_pos hd hy)
    (Fin.ext st) (Nat.lt_of_le_of_lt (Nat.mul_le_mul_right i small) short)

private theorem uniform (machine : DigitMachine b N f) (hb : 1 < b)
    (hm : 1 < m) (hd : 0 < d) (small : d ≤ 5)
    (read : ∀ x y, A ≤ x → A ≤ y → f (d*x) = f (d*y) →
      weight u v (5*x)%m = weight u v (5*y)%m)
    (often : ∀ x, 0 < x → ∃ B, ∀ T, B ≤ T → ∃ i, 5*i < T ∧ ¬ Matches u v m c (T*x+i))
    (q : Nat) :
    ∃ J, ∀ j, J ≤ j → ∀ x, 0 < x → key machine d m x < q →
      ∃ i, 5*i < b^j ∧ ¬ Matches u v m c (b^j*x+i) := by
  induction q with
  | zero => exact ⟨0,by intro j hj x hx e; omega⟩
  | succ q ih =>
    obtain ⟨J,old⟩ := ih
    by_cases seen : ∃ y, 0 < y ∧ key machine d m y = q
    · obtain ⟨y,hy,eq⟩ := seen
      obtain ⟨K,good⟩ := often y hy
      refine ⟨J+K+A,?_⟩
      intro j high x hx le
      by_cases low : key machine d m x < q
      · exact old j (by omega) x hx low
      have tall : j < b^j := Nat.lt_pow_self hb
      obtain ⟨i,hi,hit⟩ := good (b^j) (by omega)
      refine ⟨i,hi,?_⟩
      exact fun z => hit ((copy machine hb hm hd small read hx hy (by omega) (by omega) hi).mp z)
    refine ⟨J,?_⟩
    intro j high x hx le
    exact old j high x hx (Nat.lt_of_le_of_ne (by omega) (fun e => seen ⟨x,hx,e⟩))

/-- Any alphabet and any decoding are allowed. It suffices that equal
outputs on late inputs imply equal weight residues. -/
theorem not_automatic (h : LastCenter u v L) (g : Star u v)
    (hb : 1 < b) (hm : 1 < m) (hd : 0 < d) (small : d ≤ 5)
    (read : ∀ x y, A ≤ x → A ≤ y → f (d*x) = f (d*y) →
      weight u v (5*x)%m = weight u v (5*y)%m) : ¬ Automatic b f := by
  rintro ⟨N,⟨machine⟩⟩
  obtain ⟨l,hl⟩ := h.dvd
  have pos : 0 < l := by have := h.size; omega
  obtain ⟨a,r,s,pattern⟩ := classes pos hm
  obtain ⟨J,good⟩ := uniform machine hb hm hd small read
    (c := code l r) (fun _ hx => populated h g hl hm pattern hx) (m*N)
  obtain ⟨z,_,quiet⟩ := gaps h g hl hm pattern (2*b^J) 0
  let x := z/b^J+1
  have pow : 0 < b^J := Nat.pow_pos (by omega)
  have left : z < b^J*x := Nat.lt_mul_div_succ z pow
  have right : b^J*x ≤ z+b^J := by
    unfold x
    rw [Nat.mul_succ]
    have := Nat.mul_div_le z (b^J)
    omega
  have state : key machine d m x < m*N :=
    pair_lt (Nat.mod_lt _ (by omega : 0 < m)) (machine.state (d*x)).isLt
  obtain ⟨i,hi,miss⟩ := good J (Nat.le_refl _) x (Nat.succ_pos _) state
  apply miss
  have hit := quiet (b^J*x+i-z) (by omega)
  rwa [Nat.add_sub_of_le (by omega : z ≤ b^J*x+i)] at hit

theorem column (h : LastCenter u v L) (g : Star u v) (hb : 1 < b) (hm : 1 < m) :
    ¬ Automatic b (fun n => weight u v (5*n)%m) :=
  not_automatic h g hb hm (by decide : 0 < 1) (by decide)
    (A := 0) (by intro x y _ _ eq; simpa only [Nat.one_mul] using eq)

theorem all_heaps (h : LastCenter u v L) (g : Star u v) (hb : 1 < b) (hm : 1 < m) :
    ¬ Automatic b (fun n => weight u v n%m) :=
  not_automatic h g hb hm (by decide : 0 < 5) (by decide)
    (A := 0) (fun _ _ _ _ eq => eq)

theorem pointwise_of_automatic (g : Star u v) (hb : 1 < b) (hm : 1 < m)
    (aut : Automatic b (fun n => weight u v (5*n)%m)) : Pointwise u v := by
  apply Classical.byContradiction
  intro no
  obtain ⟨L,h⟩ := (lastCenter_iff g).mpr no
  exact column h g hb hm aut

end IMark.Long.OffsetGrid.WeightMod
