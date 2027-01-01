import IMark.Research.Branch23Giant
import IMark.Research.RayRates

/-!
# Counting terminal events by their invariant code

On the sparse branch, every code seen in the actual game has a terminal
representative in every sufficiently late ternary band. This gives one
unit for the end of a chain and two for the event itself, per code.
-/

namespace IMark.Long.Branch23

open Rank Rays RayCounts Density OutcomeLoss
open scoped Classical

variable {A b q n p : Nat} {P : Nat → Prop}

private theorem at_end (h : Law b) (lo : b ≤ n) (e : event n) (A : Nat) :
    ∃ r, b ≤ r ∧ r < 3*b ∧ terminal r ∧ code A r = code A n := by
  apply Classical.byContradiction
  intro no
  have pos := h.pos
  have grow (i) (hi : b ≤ i) (z : event i) (same : code A i = code A n) : event (4*i) := by
    obtain ⟨r,j,l,u,w,g⟩ := (h.ray hi).mp z
    rw [g,Nat.mul_comm,code_power] at same
    have follow : event (4*r) := Classical.byContradiction
      (fun a => no ⟨r,l,u,⟨w,a⟩,same⟩)
    rw [g,← Nat.mul_assoc]
    have up := Nat.le_mul_of_pos_right (4*r) (Nat.pow_pos (n := j) (by decide : 0 < 3))
    apply (h.ray (by omega)).mpr
    obtain ⟨s,k,ls,us,ws,eq⟩ := (h.ray (by omega)).mp follow
    exact ⟨s,k+j,ls,us,ws,by rw [eq,Nat.pow_add,Nat.mul_assoc]⟩
  have large (k : Nat) : b ≤ 4^k*n :=
    Nat.le_trans lo (Nat.le_mul_of_pos_left n (Nat.pow_pos (by decide)))
  have all (k : Nat) : event (4^k*n) ∧ code A (4^k*n) = code A n := by
    induction k with
    | zero => simp [e]
    | succ k ih =>
      rw [Nat.pow_succ',Nat.mul_assoc]
      refine ⟨grow _ (large k) ih.1 ih.2,?_⟩
      rw [show 4*(4^k*n) = 2*(2*(4^k*n)) by omega,code_two,code_two,ih.2]
  obtain ⟨s,k,ls,us,_,eq⟩ := (h.ray (large (3*b))).mp (all _).1
  have hc : Nat.Coprime (4^(3*b)) (3^k) := (by decide : Nat.Coprime 4 3).pow _ _
  have hd : 4^(3*b) ∣ s := hc.dvd_of_dvd_mul_right ⟨n,eq.symm⟩
  have hle := Nat.le_of_dvd (by omega : 0 < s) hd
  have hlt : 3*b < 4^(3*b) := Nat.lt_pow_self (by decide)
  omega

theorem Hit.terminal (z : Hit q) (pos : 0 < q) (lo : A ≤ q) (h : Law b) :
    ∃ r, b ≤ r ∧ r < 3*b ∧ RayCounts.terminal r ∧ code A r = code A q := by
  obtain ⟨t,hb,_,either,same⟩ := z.window pos lo (N := b+q) (by omega)
  have old : ∃ n, b ≤ n ∧ event n ∧ code A n = code A q := by
    rcases either with l|r
    · refine ⟨18*t,by omega,?_,?_⟩
      · change value 2 3 (10*(18*t)-1) = 0
        rwa [show 10*(18*t) = 180*t by omega]
      rw [show 18*t = 2*(3*(3*t)) by omega,code_two,code_three,code_three,same]
    · have right : Waves23.R (5*(36*t)) := by
        change value 2 3 (5*(36*t)+1) = 0
        rwa [show 5*(36*t) = 180*t by omega]
      have left := ((h.right _ (by omega)).mp right).2
      refine ⟨9*t,by omega,?_,?_⟩
      · change Waves23.L (10*(9*t))
        rwa [show 10*(9*t) = 5*(36*t/2) by omega]
      rw [show 9*t = 3*(3*t) by omega,code_three,code_three,same]
  obtain ⟨n,l,e,c⟩ := old
  obtain ⟨r,x,y,a,d⟩ := at_end h l e A
  exact ⟨r,x,y,a,d.trans c⟩

private theorem filtered (P : Nat → Prop) (b : Nat) :
    ((List.range' b (2*b)).filter (fun i => decide (P i))).length = triples P b := by
  change _ = total (fun i => if P i then 1 else 0) b (2*b)
  generalize 2*b = k
  induction k generalizing b with
  | zero => rfl
  | succ k ih =>
    rw [List.range'_succ,List.filter_cons,total]
    by_cases hp : P b <;> simp [hp,ih,Nat.add_comm]

theorem terminal_count (h : Law b) (sub : ∀ i, terminal i → P i) :
    130870 ≤ triples P b := by
  rw [← filtered,← size]
  have cover : Matches first block (fun r => b ≤ r ∧ r < 3*b ∧ P r) := by
    apply collect
    intro q e
    obtain ⟨pos,lo,z⟩ := supply e
    obtain ⟨r,l,u,t,c⟩ := z.terminal pos lo h
    exact ⟨r,⟨l,u,sub _ t⟩,c⟩
  apply cover.count distinct
  intro r hr
  exact List.mem_filter.mpr ⟨List.mem_range'.mpr ⟨r-b,by omega,by omega⟩,
    decide_eq_true hr.2.2⟩

theorem loss (h : Law b) : 392610 ≤ RayCounts.loss b := by
  have e := terminal_count (P := event) h (fun _ t => t.1)
  have t := terminal_count (P := terminal) h (fun _ z => z)
  unfold RayCounts.loss
  omega

theorem interval (h : ¬ Rank.Pointwise 2 3) :
    ∃ r N : Nat, 392610 ≤ r ∧ ∀ n, N ≤ n → count 2 3 (120*n-6) (240*n) + r = 96*n := by
  obtain ⟨b,hb⟩ := Phase23.failure_iff_rays.mp h
  exact ⟨_,4*b,loss hb,fun _ hn => RayCounts.exact_count hb hn⟩

theorem slope (hp : Linear 2 3 p) : ∃ r, 392610 ≤ r ∧ p = 5*r := by
  have fail : ¬ Rank.Pointwise 2 3 :=
    fun h => hp.excludes (superlog (.inr ⟨rfl,rfl⟩) h)
  obtain ⟨_,h⟩ := Phase23.failure_iff_rays.mp fail
  exact ⟨_,loss h,unique hp (Direction.rate23 h)⟩

theorem prefix_bound :
    ∃ C : Nat, ∀ j N : Nat, 3^j ≤ N →
      1963050*j + 5*count 2 3 0 N ≤ 2*N+7+C := by
  apply Direction.lower (.inr ⟨rfl,rfl⟩)
  intro r h
  obtain ⟨_,_,_⟩ := slope h
  omega

end IMark.Long.Branch23
