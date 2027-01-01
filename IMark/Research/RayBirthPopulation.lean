import IMark.Research.RayBirthBalance
import IMark.Research.RayExitCatalog

/-!
# Reading the entire primitive catalogue by net starts

If no intrinsic exception follows P, all rises lie below P+9 and
all stops below floor(P/3). The difference of these finite counts
is exactly the number of primitive labels. It stabilizes already
on any shell [N,3N+4) with 3N > P+4.
-/

namespace IMark.Long.Rank.Phase14.Exit

open IMark.Ternary

variable {P M N : Nat}

private theorem succ_count (Q : Nat → Prop) [DecidablePred Q] (n : Nat) :
    tally Q (n+1) = tally Q n + if Q n then 1 else 0 := by
  simp [tally,List.range_succ,List.filter_append]
  split <;> simp_all

private theorem constant {Q : Nat → Prop} [DecidablePred Q]
    (absent : ∀ y, N ≤ y → ¬Q y) (le : N ≤ M) : tally Q M = tally Q N := by
  induction M with
  | zero => rw [show N=0 by omega]
  | succ M ih =>
    by_cases l : N ≤ M
    · rw [succ_count,ih l,ite_eq_right (absent M l),Nat.add_zero]
    rw [show N=M+1 by omega]

theorem Clear.net (h : Clear P) (lo : P+4 < 3*N) :
    tally Rise (P+9) + tally Marked N =
    tally Stop (P/3) + tally Marked (3*N+4) := by
  have eq := balance N
  rw [constant (N := P+9) (Q := Rise)
      (fun _ l r => by have := h.rise_bound r; omega) (by omega : P+9 ≤ 3*N+4),
    constant (N := P/3) (Q := Stop)
      (fun _ l r => by have := h.stop_bound r; omega) (by omega : P/3 ≤ N)] at eq
  exact eq

open scoped Classical

/-- The number of all possible primitive labels up to the proven cap.
Under Clear P this includes every primitive label. -/
noncomputable def population (P : Nat) := tally Primitive ((P+10)/5+1)

private theorem triple_count (m : Nat) :
    tally Label (3*m) = tally Label m + tally Primitive (3*m) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have a : ¬ Primitive (3*m) := fun q => q.2 (Nat.dvd_mul_right _ _)
    have b : Primitive (3*m+1) ↔ Label (3*m+1) := by
      exact ⟨And.left,fun q => ⟨q,by omega⟩⟩
    have c : Primitive (3*m+1+1) ↔ Label (3*m+1+1) := by
      exact ⟨And.left,fun q => ⟨q,by omega⟩⟩
    rw [show 3*m.succ=3*m+1+1+1 by omega,succ_count Label,succ_count Label,
      succ_count Label,succ_count Label m,succ_count Primitive,succ_count Primitive,
      succ_count Primitive]
    simp only [a,b,c,label_step,ite_false]
    simp only [show 3*m+1+1=3*m+2 by omega]
    omega

private theorem mark_step (h : Clear P) (lo : P < 15*M-10) :
    tally Marked (5*(M+1)-2) =
      tally Marked (5*M-2) + if Label M then 1 else 0 := by
  have a : Marked (5*M-2) ↔ Label M := by
    rw [Marked,h.label lo,Tail.event]
    exact and_congr (by omega) Iff.rfl
  have b : ¬Marked (5*M-2+1) := fun q => by have := q.1; omega
  have c : ¬Marked (5*M-2+1+1) := fun q => by have := q.1; omega
  have d : ¬Marked (5*M-2+1+1+1) := fun q => by have := q.1; omega
  have e : ¬Marked (5*M-2+1+1+1+1) := fun q => by have := q.1; omega
  rw [show 5*(M+1)-2=5*M-2+1+1+1+1+1 by omega,succ_count,succ_count,
    succ_count,succ_count,succ_count]
  simp only [a,b,c,d,e,ite_false,Nat.add_zero]

private theorem segment (h : Clear P) (lo : P < 15*M-10) (le : M ≤ N) :
    tally Marked (5*N-2) + tally Label M =
    tally Marked (5*M-2) + tally Label N := by
  induction N with
  | zero => omega
  | succ n ih =>
    by_cases l : M ≤ n
    · rw [mark_step h (by omega),succ_count Label n]
      have := ih l
      omega
    rw [show M=n+1 by omega]

theorem Clear.population_eq (h : Clear P) :
    tally Rise (P+9) = tally Stop (P/3) + Exit.population P := by
  let m := P+2
  have lo : P < 15*m-10 := by unfold m; omega
  have eq := h.net (by omega : P+4 < 3*(5*m-2))
  rw [show 3*(5*m-2)+4=5*(3*m)-2 by omega] at eq
  have seg := segment h lo (by omega : m ≤ 3*m)
  rw [triple_count] at seg
  have all : tally Primitive (3*m) = Exit.population P :=
    constant (N := (P+10)/5+1)
      (fun _ high q => by have := h.catalog.bound _ q; omega) (by omega)
  rw [all] at seg
  omega

theorem Clear.shell (h : Clear P) (lo : P+4 < 3*N) :
    tally Marked (3*N+4) = tally Marked N + population P := by
  have := h.net lo
  have := h.population_eq
  omega

theorem Clear.nonempty (h : Clear P) : 0 < population P := by
  obtain ⟨r,m⟩ := SparseWaves.RayCode14.actual_nonempty h.represents
  have := h.catalog.bound _ m
  unfold population tally
  exact List.length_pos_of_mem (List.mem_filter.mpr
    ⟨List.mem_range.mpr (by omega : r < (P+10)/5+1),decide_eq_true m⟩)

end IMark.Long.Rank.Phase14.Exit
