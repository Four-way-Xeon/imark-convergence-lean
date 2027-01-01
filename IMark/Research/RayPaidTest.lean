import IMark.Research.RayPaidBridge
import IMark.Research.RaySideCount
import IMark.Research.PredecessorBounds

/-!
# One-condition coverage criteria for the first starred game

The affine inheritance hypothesis of the preliminary count argument
is unnecessary. A weaker, zero-only coverage test also suffices.
No tested block may start a new run of losing centres under the
certificate's local hypotheses. Following a run down to its first
member yields a bounded search interval from any centre hit.
-/

namespace IMark.Long.Rank.Phase14.Paid

open Density Tail IMark.Long.Tracks

variable {n x B : Nat}

private theorem unique_zero {a d q r : Nat} (high : mex [a,d,q,r]=4) :
    (if a=0 then 1 else 0) + (if d=0 then 1 else 0) +
    (if q=0 then 1 else 0) + (if r=0 then 1 else 0) = (1 : Nat) := by
  have mem (k : Nat) (lt : k < 4) := mem_of_lt_mex (Nat.lt_of_lt_of_eq lt high.symm)
  have i := mem 0 (by decide)
  have j := mem 1 (by decide)
  have l := mem 2 (by decide)
  have t := mem 3 (by decide)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at i j l t
  grind

theorem single_of_four (size : 4 ≤ x) (high : value 1 4 x=4) : Single x := by
  have dv := six_of_four size high
  rw [six_rule size dv] at high
  exact ⟨dv,unique_zero high⟩

private theorem cheaper (size : 4 ≤ x) :
    fourMark x ≤ (decide (Single x)).toNat := by
  unfold fourMark
  split
  · next high => simp [single_of_four size high]
  omega

theorem relax (size : 3 ≤ n)
    (h : 2 ≤ count 1 4 (5*n-1) 5 + fourMark (10*n-12) + fourMark (5*n-7)) :
    Enough n := by
  have := cheaper (x := 10*n-12) (by omega)
  have := cheaper (x := 5*n-7) (by omega)
  unfold Enough window
  omega

private theorem onset (size : 2 ≤ n) (hit : value 1 4 (5*n)=0) :
    ∃ m, n/2 < m ∧ m ≤ n ∧ value 1 4 (5*m)=0 ∧ value 1 4 (5*m-5) ≠ 0 := by
  apply Classical.byContradiction
  intro no
  have all (i : Nat) (low : n/2 ≤ n-i) : value 1 4 (5*(n-i))=0 := by
    induction i with
    | zero => exact hit
    | succ i ih =>
      have yes := ih (by omega)
      apply Classical.byContradiction
      intro prev
      exact no ⟨n-i,by omega,by omega,yes,by rwa [show 5*(n-i)-5=5*(n-(i+1)) by omega]⟩
  have x := all (n-2*(n/2)) (by omega)
  have y := all (n-n/2) (by omega)
  rw [show 5*(n-(n-2*(n/2)))=2*(5*(n/2)) by omega] at x
  rw [show 5*(n-(n-n/2))=5*(n/2) by omega] at y
  exact quotient_ne (.inl rfl) (by omega) x y

theorem obstruction (size : 540 ≤ n) (hit : value 1 4 (5*n)=0) :
    ∃ k, n/36 ≤ k+10 ∧ k ≤ 2*n+11 ∧ ¬Enough k := by
  obtain ⟨m,lo,hi,now,prev⟩ := onset (by omega) hit
  apply Classical.byContradiction
  intro no
  apply prev
  apply no_onset m (by omega) _ now
  intro r hr i cap
  have d : 0 < Balance.denom r ∧ Balance.denom r ≤ 36 :=
    (by decide +kernel : ∀ r : Fin 9, 0 < Balance.denom r.val ∧ Balance.denom r.val ≤ 36)
      ⟨r,hr⟩
  have lower := Nat.div_le_div_left (a := n) d.2 d.1
  have mono := Nat.div_le_div_right (c := Balance.denom r) (by omega : n ≤ 2*m)
  have upper := Nat.div_le_self (2*m) (Balance.denom r)
  apply Classical.byContradiction
  intro missing
  exact no ⟨_,by omega,by omega,missing⟩

/-- The endpoint is a block index, not a heap number. -/
def last (B : Nat) := 7776*(B+15)+177

/-- One successful finite coverage interval excludes every later
losing multiple of five from the stated linear threshold onward. -/
theorem cutoff (ok : ∀ m, B ≤ m → m ≤ last B → Enough m) :
    ∀ x, 180*(B+15) ≤ x → 5 ∣ x → value 1 4 x ≠ 0 := by
  intro x large dv zero
  obtain ⟨y,lo,hi,⟨n,rfl⟩,hit⟩ :=
    (Predecessor.window14 (180*(B+15))).mp ⟨x,large,dv,zero⟩
  change _ ≤ max 669 (108*(180*(B+15)-1)+525) at hi
  obtain ⟨k,l,r,miss⟩ := obstruction (by omega) hit
  exact miss (ok k (by omega) (by unfold last;omega))

theorem failure_iff_single :
    ¬ Pointwise 1 4 ↔ ∃ B, ∀ n, B ≤ n → Enough n := by
  constructor
  · intro fail
    obtain ⟨b,h⟩ := Tail.failure_iff.mp fail
    have := h.pos
    exact ⟨2500*b,fun _ size => relax (by omega) (Nat.le_of_eq (prescribed h size).symm)⟩
  rintro ⟨B,all⟩
  exact failure_of_no_five ⟨_,cutoff (B := B) (fun m lo _ => all m lo)⟩

/-- A single inequality on each late block suffices. -/
theorem failure_iff_covered : ¬Pointwise 1 4 ↔ ∃ B, Covered B := by
  constructor
  · intro fail
    obtain ⟨B,_,q⟩ := Tail.failure_iff_fours.mp fail
    exact ⟨B,q⟩
  rintro ⟨B,p⟩
  exact failure_iff_single.mpr ⟨B+3,fun n lo => relax (by omega) (p n (by omega))⟩

theorem failure_iff_exact :
    ¬Pointwise 1 4 ↔ ∃ B, ∀ n, B ≤ n →
      count 1 4 (5*n-1) 5 + fourMark (10*n-12) + fourMark (5*n-7)=2 := by
  constructor
  · intro fail
    obtain ⟨b,h⟩ := Tail.failure_iff.mp fail
    exact ⟨2500*b,fun _ hn => prescribed h hn⟩
  rintro ⟨B,p⟩
  exact failure_iff_covered.mpr ⟨B,fun _ hn => Nat.le_of_eq (p _ hn).symm⟩

theorem bounded_iff :
    Pointwise 1 4 ↔ ∀ B, ∃ k, B ≤ k ∧ k ≤ last B ∧ ¬Enough k := by
  constructor
  · intro yes B
    apply Classical.byContradiction
    intro no
    have all : ∀ k, B ≤ k → k ≤ last B → Enough k := by
      intro k lo hi
      exact Classical.byContradiction (fun e => no ⟨k,lo,hi,e⟩)
    exact failure_of_no_five ⟨_,cutoff all⟩ yes
  intro hits
  apply Classical.byContradiction
  intro fail
  obtain ⟨B,good⟩ := failure_iff_single.mp fail
  obtain ⟨m,lo,_,bad⟩ := hits B
  exact bad (good m lo)

end IMark.Long.Rank.Phase14.Paid
