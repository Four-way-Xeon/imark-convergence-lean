import IMark.Research.Branch23LowBlock
import IMark.Research.Branch23Explicit

/-!
# 392606 codes from one finite interval

Each code must occur in every later window and in every hypothetical
catalogue. The terminal-event argument then gives the same improvement
for prefix and moving-interval estimates.
-/

namespace IMark.Long.Branch23.Low

open SparseWaves.RayCode23 Rank Rays RayCounts Density OutcomeLoss Cascade.ScaleCost
open scoped Classical

variable {S P : Nat → Prop} {N M j w b p : Nat}

/-- Choose the codes once, before either the window or the catalogue. -/
theorem uniform_list :
    ∃ Q : List Nat, Q.length = 392606 ∧ (Q.map (code first)).Nodup ∧
      (∀ N, ceiling ≤ N → Matches first Q (fun t => N ≤ t ∧ t < 36*N ∧ Hit t)) ∧
      ∀ S, Represents S (value 2 3) → Matches first Q S := by
  obtain ⟨Q,sz,nd,z⟩ := batch
  refine ⟨Q,sz,nd,?_,?_⟩
  · intro N h
    apply windows
    intro q hq
    obtain ⟨a,c,d,e⟩ := z q hq
    exact ⟨a,c,Nat.le_trans d h,e⟩
  intro S h
  apply labels _ h
  intro q hq
  obtain ⟨a,c,_,e⟩ := z q hq
  exact ⟨a,c,e⟩

theorem many_hits (hn : ceiling ≤ N) :
    ∃ T : List Nat, T.length = 392606 ∧ T.Nodup ∧ (T.map (code first)).Nodup ∧
      ∀ t ∈ T, N ≤ t ∧ t < 36*N ∧ Hit t := by
  obtain ⟨Q,sz,nd,z,_⟩ := uniform_list
  rw [← sz]
  exact (z N hn).distinct nd

theorem many_labels (p : Represents S (value 2 3)) :
    ∃ T : List Nat, T.length = 392606 ∧ T.Nodup ∧ (T.map (code first)).Nodup ∧
      ∀ t ∈ T, S t := by
  obtain ⟨Q,sz,nd,_,z⟩ := uniform_list
  rw [← sz]
  exact (z S p).distinct nd

theorem many_giants (p : Represents S (value 2 3)) :
    ∃ T : List Nat, T.length = 392605 ∧ T.Nodup ∧ (T.map (code first)).Nodup ∧
      ∀ t ∈ T, S t ∧ 4*10^57 < t := by
  have sub : ∀ q ∈ indices.erase (3*pivot), q ≠ 3*pivot ∧ q ∈ indices :=
    fun _ h => Low.unique.mem_erase_iff.mp h
  obtain ⟨Q,sz,nd,z⟩ := choose_distinct (fun q h => (sub q h).2) (Low.unique.erase _)
  rw [List.length_erase_of_mem midpoint,size] at sz
  have keep : Matches first Q (fun r => S r ∧ 4*10^57 < r) := by
    apply collect
    intro q hq
    obtain ⟨a,c,_,e,m,hm,eq⟩ := z q hq
    obtain ⟨r,same,d⟩ := e.label a c p
    have g := giant (sub m hm).2 (sub m hm).1
    have u := decode_le first (code first q)
    have v := code_le first r
    exact ⟨r,⟨same,by omega⟩,d⟩
  change Q.length = 392605 at sz
  rw [← sz]
  exact keep.distinct nd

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
    392606 ≤ triples P b := by
  obtain ⟨Q,sz,nd,z⟩ := batch
  rw [← filtered,← sz]
  have cover : Matches first Q (fun r => b ≤ r ∧ r < 3*b ∧ P r) := by
    apply collect
    intro q e
    obtain ⟨pos,lo,_,hit⟩ := z q e
    obtain ⟨r,l,u,t,c⟩ := hit.terminal pos lo h
    exact ⟨r,⟨l,u,sub _ t⟩,c⟩
  apply cover.count nd
  intro r hr
  exact List.mem_filter.mpr ⟨List.mem_range'.mpr ⟨r-b,by omega,by omega⟩,decide_eq_true hr.2.2⟩

theorem loss (h : Law b) : 1177818 ≤ RayCounts.loss b := by
  have e := terminal_count (P := event) h (fun _ t => t.1)
  have t := terminal_count (P := terminal) h (fun _ z => z)
  unfold RayCounts.loss
  omega

theorem interval (h : ¬ Pointwise 2 3) :
    ∃ r N : Nat, 1177818 ≤ r ∧ ∀ n, N ≤ n → count 2 3 (120*n-6) (240*n) + r = 96*n := by
  obtain ⟨b,hb⟩ := Phase23.failure_iff_rays.mp h
  exact ⟨_,4*b,loss hb,fun _ hn => RayCounts.exact_count hb hn⟩

theorem slope (hp : Linear 2 3 p) : ∃ r, 1177818 ≤ r ∧ p = 5*r := by
  have fail : ¬ Pointwise 2 3 :=
    fun h => hp.excludes (superlog (.inr ⟨rfl,rfl⟩) h)
  obtain ⟨_,h⟩ := Phase23.failure_iff_rays.mp fail
  exact ⟨_,loss h,OutcomeLoss.unique hp (Direction.rate23 h)⟩

theorem lower (hp : p ≤ 5889090) : Direction.Lower 2 3 p := by
  apply Direction.lower (.inr ⟨rfl,rfl⟩)
  intro r h
  obtain ⟨_,_,_⟩ := slope h
  omega

theorem family (hp : p ≤ 5889090) (hn : 3^j ≤ N) :
    p*j + 5*count 2 3 0 N ≤ 2*N+7+p*(1685*p+1754) := by
  have e := explicit (u := 2) (v := 3) (.inr ⟨rfl,rfl⟩) (lower hp) hn
  rw [allowance,show (rateAt 2+5)*(p+1)+69 = 1685*p+1754 by
    rw [show rateAt 2 = 1680 by decide]
    omega] at e
  exact e

theorem numeric (hn : 3^j ≤ N) :
    5889090*j + 5*count 2 3 0 N ≤ 2*N+58438137361812367 := by
  have e := family (Nat.le_refl _) hn
  rw [Nat.add_assoc,show 7+5889090*(1685*5889090+1754) = 58438137361812367
    by decide +kernel] at e
  exact e

theorem shifted (hn : 3^(9923118405+j) ≤ N) :
    5889090*j + 5*count 2 3 0 N ≤ 2*N := by
  have := numeric hn
  omega

theorem quadratic (hp : p ≤ 5889090) (hn : 3^(3370*p+1754) ≤ N) :
    1685*p^2 + 5*count 2 3 0 N ≤ 2*N+7 := by
  have := family hp hn
  rw [Nat.mul_add,Nat.mul_left_comm p 3370,Nat.mul_add p (1685*p),
    Nat.mul_left_comm p 1685] at this
  rw [Nat.pow_two]
  omega

theorem moving_window (hm : 3^19787342455 ≤ M) (hw : 3^(j+10)*M ≤ M+w) :
    5889090*j + 5*count 2 3 M w ≤ 2*w :=
  moving (.inr ⟨rfl,rfl⟩) (lower (Nat.le_refl 5889090)) (by decide)
    (Nat.le_trans (Nat.pow_le_pow_right (by decide)
      (show exponentAt 2 5889090 ≤ 19787342455 by decide)) hm) hw

end IMark.Long.Branch23.Low
