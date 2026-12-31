import IMark.Research.Transfer14FrontFiveBook14
import IMark.Research.Transfer14FrontFiveBook23
import IMark.Research.Transfer14FrontFiveModel
import IMark.Research.ComplexityRectangle
import IMark.Research.TernaryCommon

/-!
# Five consecutive centre hits near smooth multiples

Assume a uniform bound c. For each positive integer x, a losing
progression of five consecutive multiples of five begins within fifteen
blocks of a smooth multiple of x. The factor is at most
279936 · max(15,⌊(c−v)/5⌋+2)² and is divisible by 18.

A single factor and a single signed displacement work on arbitrarily
long stretches with bounded gaps and also at common ternary scales.
The five hits may be given any finite colouring before making that
choice.
-/

namespace IMark.Long.Train.Aligned

open Rank PebbleScale

variable {u v c h x z k : Nat}

/-- The local assertion does not assume a convergence bound. -/
theorem aligned_five (g : Star u v) (hh : 3 ≤ h)
    (hz : value u v (5*(46656*h)) = 0) : Near u v h := by
  apply Classical.byContradiction
  intro no
  have hb : v ≤ 4 := by unfold Star at g; omega
  let w : Model := ⟨u,v,h,g.pos.1,g.pos.2,hb,hh,hz,no⟩
  rcases g with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact Game14.impossible w.models
  · exact Game23.impossible w.models

def limit (v c : Nat) := 279936*(MultipleDensity.scale v c)^2

def Slope (v c s : Nat) : Prop :=
  s ≤ limit v c ∧ ∃ a b, 1 ≤ a ∧ 2 ≤ b ∧ s = 2^a*3^b

/-- The local index differs from s·x by an integer in [−15,11]. -/
theorem five_cover (g : Star u v) (hc : PaperBound u v c) (hx : 0 < x) :
    ∃ s m, Slope v c s ∧ s*x ≤ m+15 ∧ m ≤ s*x+11 ∧ Run u v m 5 := by
  have sum : u+v = 5 := by unfold Star at g; omega
  obtain ⟨a,b,cap,box⟩ := MultipleDensity.small_rectangle g.pos.1 g.pos.2 sum hc
  obtain ⟨i,hi,j,hj,hz⟩ := box (5*(46656*(3*x))) (by omega)
  let d := 2^i*3^j
  have pos : 0 < d := Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))
  have hi' : d ≤ 2^a*3^b := Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hi)
    (Nat.pow_le_pow_right (by decide) hj)
  have large : 3 ≤ 3*x*d := Nat.le_trans (by omega : 3 ≤ 3*x) (Nat.le_mul_of_pos_right _ pos)
  have centre : value u v (5*(46656*(3*x*d))) = 0 := by
    rwa [show 5*(46656*(3*x*d)) = 5*(46656*(3*x))*d by ac_rfl]
  obtain ⟨r,m,ha,hb,lo,up,run⟩ := aligned_five g large centre
  let s := factor r*3*d
  have eq : s*x = factor r*(3*x*d) := by unfold s; ac_rfl
  refine ⟨s,m,⟨?_,?_⟩,by rwa [eq],by rwa [eq],run⟩
  · have tab : ∀ t : Fin 49, factor t.val*3 ≤ 139968 := by decide +kernel
    have hf : factor r*3 ≤ 139968 := tab ⟨r,by omega⟩
    have := Nat.mul_le_mul hf (Nat.le_trans hi' cap)
    unfold s limit
    omega
  · refine ⟨6-r/7+i,6-r%7+1+j,by omega,by omega,?_⟩
    unfold s factor d
    rw [Nat.pow_add 2, Nat.pow_add 3, Nat.pow_succ]
    ac_rfl

def Hits (u v s t : Nat) (colour : Nat → Nat) (z x : Nat) : Prop :=
  ∃ m, m+15 = s*x+t ∧ Run u v m 5 ∧ colour m = z

/-- The recurrence is in the multipliers x. Both statements use
the same slope s, offset t−15 and colour z. -/
theorem coloured_five (g : Star u v) (hc : PaperBound u v c)
    (hk : 0 < k) (colour : Nat → Nat) (small : ∀ m, colour m < k) :
    ∃ s t z L, Slope v c s ∧ t ≤ 26 ∧ z < k ∧
      Stretches (Hits u v s t colour z) L ∧ CommonScales (Hits u v s t colour z) := by
  let F (i x : Nat) := Slope v c (i/k/27) ∧ Hits u v (i/k/27) (i/k%27) colour (i%k) x
  have cover (x : Nat) (hx : 0 < x) :
      ∃ i, i < ((limit v c+1)*27)*k ∧ F i x := by
    obtain ⟨s,m,hs,lo,up,run⟩ := five_cover g hc hx
    let t := m+15-s*x
    let j := t+27*s
    have ht : t < 27 := by unfold t; omega
    have hm := small m
    have h₁ : (colour m+k*j)/k = j := by rw [Nat.add_mul_div_left _ _ hk,Nat.div_eq_of_lt hm,Nat.zero_add]
    have h₂ : j/27 = s := by unfold j; omega
    have h₃ : j%27 = t := by unfold j; omega
    refine ⟨colour m+k*j,(Nat.div_lt_iff_lt_mul hk).mp ?_,?_⟩
    · rw [h₁]
      have := hs.1
      omega
    · unfold F
      rw [h₁,h₂,h₃,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hm]
      exact ⟨hs,m,by unfold t; omega,run,rfl⟩
  obtain ⟨i,L,_,st,com⟩ := common_piece F cover
  obtain ⟨_,_,hit⟩ := st 1 0
  obtain ⟨_,_,_,hs,_⟩ := hit 0 (by decide)
  have eq : F i = Hits u v (i/k/27) (i/k%27) colour (i%k) := by
    funext x
    exact propext (and_iff_right hs)
  rw [eq] at st com
  exact ⟨_,_,_,L,hs,by omega,Nat.mod_lt _ hk,st,com⟩

private def base (i : Nat) := 3*i+1+i%2

private theorem coprime (i : Nat) : Nat.Coprime (base i) 6 := by
  have h : base i % 6 = 1 ∨ base i % 6 = 5 := by unfold base; omega
  unfold Nat.Coprime
  rw [Nat.gcd_comm,Nat.gcd_rec]
  rcases h with h|h <;> rw [h] <;> decide

private theorem recover {s i : Nat} (hs : Slope v c s) : Nat.Coprime (base i) s := by
  obtain ⟨_,a,b,_,_,rfl⟩ := hs
  have div : 2^a*3^b ∣ 6^(a+b) := by
    rw [show 6^(a+b) = 2^(a+b)*3^(a+b) from Nat.mul_pow 2 3 _]
    exact Nat.mul_dvd_mul (Nat.pow_dvd_pow _ (by omega)) (Nat.pow_dvd_pow _ (by omega))
  exact Nat.Coprime.coprime_dvd_right div ((coprime i).pow_right _)

private theorem multiples {s : Nat} (hs : Slope v c s) (i : Nat) :
    36 ∣ s*(2*base i) := by
  obtain ⟨_,a,b,ha,hb,rfl⟩ := hs
  have h : 18 ∣ 2^a*3^b :=
    Nat.mul_dvd_mul (Nat.pow_dvd_pow 2 ha) (Nat.pow_dvd_pow 3 hb)
  exact Nat.mul_dvd_mul h (Nat.dvd_mul_right _ _)

/-- The inflated anchors are multiples of 36. Distinct starts after
stripping factors of two and three therefore leave ten blocks of
separation even after spending all 26 units of displacement. -/
theorem separated_fives (g : Star u v) (hc : PaperBound u v c) :
    ∃ f : Nat → Nat, (∀ i, Run u v (f i) 5 ∧ f i ≤ (6*i+4)*limit v c+11) ∧
      ∀ i j, i ≠ j → f i+10 ≤ f j ∨ f j+10 ≤ f i := by
  have ex (i : Nat) := five_cover g hc (x := 2*base i) (by unfold base; omega)
  obtain ⟨s,hs⟩ := Classical.skolem.mp ex
  obtain ⟨f,hf⟩ := Classical.skolem.mp hs
  refine ⟨f,?_,?_⟩
  · intro i
    obtain ⟨h,_,hi,run⟩ := hf i
    have up : 2*base i ≤ 6*i+4 := by unfold base; omega
    refine ⟨run,Nat.le_trans hi (Nat.add_le_add_right ?_ _)⟩
    rw [Nat.mul_comm]
    exact Nat.mul_le_mul up h.1
  intro i j ne
  obtain ⟨si,li,hi,_⟩ := hf i
  obtain ⟨sj,lj,hj,_⟩ := hf j
  have di := multiples si i
  have dj := multiples sj j
  apply Classical.byContradiction
  intro no
  have eq : s i*(2*base i) = s j*(2*base j) := by omega
  rw [Nat.mul_left_comm, Nat.mul_left_comm (s j)] at eq
  have e : s i*base i = s j*base j := by omega
  have ij : base i ∣ base j := by
    apply (recover (i := i) sj).dvd_of_dvd_mul_left
    rw [← e]
    exact Nat.dvd_mul_left _ _
  have ji : base j ∣ base i := by
    apply (recover (i := j) si).dvd_of_dvd_mul_left
    rw [e]
    exact Nat.dvd_mul_left _ _
  have := Nat.dvd_antisymm ij ji
  unfold base at this
  omega

/-- The displayed number is a count of disjoint runs with starts ≤ N. -/
theorem five_count (g : Star u v) (hc : PaperBound u v c) (N : Nat) :
    ∃ L : List Nat, L.length = (N-11)/(6*limit v c) ∧ L.Nodup ∧
      (∀ m, m ∈ L → m ≤ N ∧ Run u v m 5) ∧
      ∀ m, m ∈ L → ∀ n, n ∈ L → m < n → m+10 ≤ n := by
  obtain ⟨f,spec,apart⟩ := separated_fives g hc
  let q := (N-11)/(6*limit v c)
  refine ⟨(List.range q).map f,by simp [q],?_,?_,?_⟩
  · rw [List.nodup_iff_pairwise_ne,List.pairwise_iff_getElem]
    intro i j _ _ h
    simp only [List.getElem_map,List.getElem_range]
    have := apart i j (Nat.ne_of_lt h)
    omega
  · intro m hm
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hm
    have le : 6*i+4 ≤ 6*q := by have := List.mem_range.mp hi; omega
    have h₁ := Nat.mul_le_mul_right (limit v c) le
    have h₂ : 6*limit v c*q ≤ N-11 := Nat.mul_div_le _ _
    rw [Nat.mul_right_comm] at h₂
    have h₃ : 0 < q := Nat.lt_of_le_of_lt (Nat.zero_le i) (List.mem_range.mp hi)
    have h₄ := Nat.div_le_self (N-11) (6*limit v c)
    change q ≤ N-11 at h₄
    have := (spec i).2
    exact ⟨by omega,(spec i).1⟩
  intro m hm n hn lt
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hm
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp hn
  have := apart i j (fun e => (Nat.ne_of_lt lt) (congrArg f e))
  omega

end IMark.Long.Train.Aligned
