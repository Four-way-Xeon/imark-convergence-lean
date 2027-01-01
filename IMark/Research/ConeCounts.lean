import IMark.Research.Density

/-!
# Extracting complete intervals from sparse multiplicative samples

The list of integer scales may be arbitrary. Each bad point can spoil
only one of the disjoint candidate intervals at its own scale. This
also applies to sequences of whole base-b cylinders with a common
positive prefix, when a different exceptional set occurs on each level.
-/

namespace IMark.Long.ConeCounts

open Density

variable {B : Nat → Nat} {a b n k N r p x w : Nat} {D : List Nat}

/-- Total cost over the dilates of the half-open interval [a,a+w). -/
def cost (B : Nat → Nat) (a w : Nat) (D : List Nat) :=
  (D.map fun d => total B (d*a) (d*w)).sum

theorem add (B : Nat → Nat) (a u v : Nat) (D : List Nat) :
    cost B a (u+v) D = cost B a u D + cost B (a+u) v D := by
  induction D with
  | nil => simp [cost]
  | cons d ds ih =>
    have step (x k : Nat) : cost B x k (d::ds) = total B (d*x) (d*k) + cost B x k ds := by
      simp [cost]
    rw [step,step,step,ih,Nat.mul_add,Nat.mul_add,total_add]
    omega

theorem sub (h : x ≤ a) (e : a+w ≤ x+n) : total B a w ≤ total B x n := by
  have l := total_add B x (a-x) (w+(x+n-(a+w)))
  rw [show a-x+(w+(x+n-(a+w))) = n by omega,Nat.add_sub_of_le h,total_add B a] at l
  omega

theorem inside (d : Nat) (hd : d ∈ D) : total B (d*a) (d*w) ≤ cost B a w D := by
  induction D with
  | nil => simp at hd
  | cons q ds ih =>
    rw [show cost B a w (q::ds) = total B (q*a) (q*w)+cost B a w ds by simp [cost]]
    rcases List.mem_cons.mp hd with rfl|h
    · omega
    exact Nat.le_trans (ih h) (Nat.le_add_left _ _)

/-- One output interval works for all the scales and all offsets. -/
theorem extract (small : cost B a (r*w) D < w) :
    ∃ x, a ≤ x ∧ x+r ≤ a+r*w ∧ ∀ d ∈ D, ∀ i < d*r, B (d*x+i) = 0 := by
  induction w generalizing a with
  | zero => omega
  | succ w ih =>
    rw [Nat.mul_succ,Nat.add_comm (r*w) r,add] at small
    by_cases empty : cost B a r D = 0
    · refine ⟨a,Nat.le_refl _,by rw [Nat.mul_succ]; omega,?_⟩
      intro d hd i hi
      have h := Nat.le_trans
        (sub (B := B) (x := d*a) (a := d*a+i) (w := 1) (n := d*r) (by omega) (by omega))
        (inside (a := a) (w := r) d hd)
      rw [total,total] at h
      omega
    obtain ⟨x,hx,s,f⟩ := ih (a := a+r) (by omega)
    exact ⟨x,by omega,by rw [Nat.mul_succ]; omega,f⟩

/-- Consecutive powers, from one through b^N inclusive. -/
def scales (b N : Nat) := (List.range (N+1)).map fun j => b^j

theorem mem_scales (b : Nat) (h : k ≤ N) : b^k ∈ scales b N :=
  List.mem_map.mpr ⟨k,List.mem_range.mpr (by omega),rfl⟩

/-- A weak sparseness assumption. For every requested number of
levels and reciprocal density there is one consecutive run of
cylinders meeting it. The starting depth is free. -/
def Sparse (B : Nat → Nat) (b p : Nat) :=
  ∀ N M, ∃ k, ∀ j, j ≤ N → M*total B (b^(k+j)*p) (b^(k+j)) < b^(k+j)

/-- Conversely one of the next N+1 levels always has density at least
1/M. This property concerns every depth, including zero. -/
def Dense (B : Nat → Nat) (b p N M : Nat) :=
  ∀ k, ∃ j, j ≤ N ∧ b^(k+j) ≤ M*total B (b^(k+j)*p) (b^(k+j))

theorem Dense.not_sparse {M : Nat} (dense : Dense B b p N M) :
    ¬ Sparse B b p := by
  intro h
  obtain ⟨k,low⟩ := h N M
  obtain ⟨j,hj,hi⟩ := dense k
  exact Nat.not_lt_of_ge hi (low _ hj)

private theorem combine {C : Nat} (f : Nat → Nat) (l : List Nat) (ne : l ≠ [])
    (h : ∀ d ∈ l, C*f d < d*w) :
    C*(l.map f).sum < l.sum*w := by
  induction l with
  | nil => contradiction
  | cons a l ih =>
    rw [List.map_cons,List.sum_cons,List.sum_cons,Nat.mul_add,Nat.add_mul]
    have first := h a (by simp)
    by_cases z : l = []
    · simpa [z] using first
    have := ih z (fun d hd => h d (List.mem_cons_of_mem _ hd))
    omega

theorem low_cost (h : ∀ j, j ≤ N →
    (scales b N).sum*total B (b^(k+j)*p) (b^(k+j)) < b^(k+j)) :
    cost B (b^k*p) (b^k) (scales b N) < b^k := by
  have ne : scales b N ≠ [] := List.ne_nil_of_mem (mem_scales b (Nat.le_refl N))
  apply Nat.lt_of_mul_lt_mul_left (a := (scales b N).sum)
  exact combine (fun d => total B (d*(b^k*p)) (d*b^k)) (scales b N) ne (by
    intro d hd
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hd
    have eq : b^(k+j) = b^j*b^k := by rw [Nat.pow_add,Nat.mul_comm]
    rw [← Nat.mul_assoc,← eq]
    exact h j (Nat.le_of_lt_succ (List.mem_range.mp hj)))

/-- All cells at the exact scaled positions are clean. -/
theorem chain (h : cost B a w (scales b N) < w) (hb : 0 < b) :
    ∃ x, a ≤ x ∧ x < a+w ∧ ∀ j, j ≤ N → B (b^j*x) = 0 := by
  obtain ⟨x,l,r,f⟩ := extract (B := B) (a := a) (w := w) (r := 1)
    (D := scales b N) (by rwa [Nat.one_mul])
  rw [Nat.one_mul] at r
  refine ⟨x,l,by omega,?_⟩
  intro j hj
  exact f _ (mem_scales b hj) 0 (by rw [Nat.mul_one]; exact Nat.pow_pos hb)

/-- This holds for an arbitrary marker. No uniform convergence
hypothesis is part of the extraction. -/
theorem Sparse.chain (h : Sparse B b p) (hb : 0 < b) (hp : 0 < p) (N : Nat) :
    ∃ x, 0 < x ∧ ∀ j, j ≤ N → B (b^j*x) = 0 := by
  obtain ⟨k,low⟩ := h N (scales b N).sum
  obtain ⟨x,lo,_,yes⟩ := ConeCounts.chain (low_cost low) hb
  exact ⟨x,Nat.lt_of_lt_of_le (Nat.mul_pos (Nat.pow_pos hb) hp) lo,yes⟩

end IMark.Long.ConeCounts
