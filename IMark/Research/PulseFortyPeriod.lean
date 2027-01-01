import IMark.Research.PulseForty
import IMark.Research.PulseLeftMissCount
import IMark.Research.Transfer14RightTwenty
import IMark.Research.Neighbours23Giant

/-!
# Left-neighbour periods and a uniform convergence bound

A tail period on the samples D*n-1 (n positive) forces every late
multiple of that period to give a winning sample, for any D>0.
For D>1, bounded projection weights then give an explicit uniform
bound and remove the cutoff. When D divides 40 the stopping estimate
on the progression 40*n-1 rules out unbounded weights.

Periodicity is an infinite hypothesis throughout this module.
-/

namespace IMark.Long.Pulse.Forty.Period

open Neighbours23 Neighbours23.Reverse
open SamplePeriod (Tail)
open OffsetGrid (Unbounded)

variable {D A p m : Nat}

private theorem index (hd : 0 < D) (n : Nat) :
    D*n+(D-1) = D*(n+1)-1 := by rw [Nat.mul_succ]; omega

/-- The residue zero of the period, in the positive indexing, is eventually absent. -/
theorem multiples (h : Tail 2 3 D (D-1) A p) (hd : 0 < D) (hp : 0 < p)
    (late : A < p*m) : ¬ Z (D*p*m-1) := by
  obtain ⟨y,lo,_,win⟩ := LeftMiss.interval (Nat.mul_pos hd hp) (x := m+41) (by omega)
  have same := h.shift (n := p*m-1) (by omega) (y-m)
  have e : p*m-1+p*(y-m)+1 = p*y := by
    have := Nat.mul_le_mul_left p (show m ≤ y by omega)
    rw [Nat.mul_sub]
    omega
  rw [index hd,index hd,e,Nat.sub_add_cancel (by omega),← Nat.mul_assoc,← Nat.mul_assoc] at same
  exact fun z => win (same.mpr z)

theorem strict (h : Tail 2 3 D (D-1) A p) (hd : 1 < D) (hp : 0 < p)
    (low : ¬ Unbounded 2 3) :
    Tail 2 3 D (D-1) 0 p ∧ NoLeft (D*p) ∧ PrefixBound (D*p) ∧
      Toeplitz ∧ PaperBound 2 3 (2*earlySpan (D*p)+689) := by
  have pos := Nat.mul_pos (show 0 < D by omega) hp
  have empty : NoLeft (D*p*(A+1)) := by
    intro n hn
    rw [Nat.mul_assoc (D*p)]
    apply multiples h (by omega) hp
    have a := Nat.le_mul_of_pos_right (A+1) hn
    have b := Nat.le_mul_of_pos_left ((A+1)*n) hp
    omega
  have toe := (empty.tight (Nat.mul_pos pos (Nat.succ_pos A)) low).toeplitz
  have pure := toe.remove_cutoff (by omega : 0 < D-1) h
  have all : NoLeft (D*p) := fun _ hn => multiples pure (by omega) hp (Nat.mul_pos hp hn)
  exact ⟨pure,all,all.tight pos low,toe,all.early_linear pos low⟩

theorem dichotomy (h : Tail 2 3 D (D-1) A p) (hd : 1 < D) (hp : 0 < p) :
    (Tail 2 3 D (D-1) 0 p ∧ NoLeft (D*p) ∧ PrefixBound (D*p) ∧
      Toeplitz ∧ PaperBound 2 3 (2*earlySpan (D*p)+689)) ∨
    (Unbounded 2 3 ∧ 5 ∣ D*p ∧ ∀ n, A ≤ n →
      (Z (D*n+(D-1)) ↔ (D*(n+1)-1)%5 = 2 ∨ (D*(n+1)-1)%5 = 3)) := by
  by_cases high : Unbounded 2 3
  · refine .inr ⟨high,h.five (.inr ⟨rfl,rfl⟩) high (by omega) hp,?_⟩
    intro n hn
    have eq := h.ordinary (.inr ⟨rfl,rfl⟩) high (by omega) hp hn
    rw [index (by omega : 0 < D)] at eq ⊢
    exact eq
  exact .inl (strict h hd hp high)

theorem bounded (dv : D ∣ 40) (h : Tail 2 3 D (D-1) A p) (hp : 0 < p) :
    ¬ Unbounded 2 3 := by
  intro high
  have hd := Nat.pos_of_dvd_of_pos dv (by decide)
  obtain ⟨n,hn,_,z⟩ := interval (n := A+1) (by omega)
  let k := 40/D*n
  have a := Nat.le_mul_of_pos_left n (Nat.pos_of_mul_pos_left
    (by rw [Nat.mul_div_cancel' dv]; decide : 0 < D*(40/D)))
  have b : D*k = 40*n := by unfold k; rw [← Nat.mul_assoc,Nat.mul_div_cancel' dv]
  have lo : A < k := by unfold k; omega
  have eq := h.ordinary (.inr ⟨rfl,rfl⟩) high hd hp (show A ≤ k-1 by omega)
  rw [index hd,Nat.sub_add_cancel (by omega),b] at eq
  have := eq.mp z
  omega

/-- The offset is D-1 in zero-based indexing. -/
theorem periodic (dv : D ∣ 40) (hd : 1 < D) (h : Tail 2 3 D (D-1) A p)
    (hp : 0 < p) :
    Tail 2 3 D (D-1) 0 p ∧ NoLeft (D*p) ∧ PrefixBound (D*p) ∧
      Toeplitz ∧ PaperBound 2 3 (2*earlySpan (D*p)+689) :=
  strict h hd hp (bounded dv h hp)

theorem size (dv : D ∣ 40) (hd : 1 < D) (h : Tail 2 3 D (D-1) A p)
    (hp : 0 < p) :
    (D*p%3 = 0 → 163587 < D*p) ∧ (D*p%3 = 1 → 107002 < D*p) ∧
      (D*p%3 = 2 → 81797 < D*p) := by
  have pos := Nat.mul_pos (show 0 < D by omega) hp
  have empty := (periodic dv hd h hp).2.1
  have low := bounded dv h hp
  have out : ¬ Early.InRange (D*p) := by
    intro small
    have freq := (Early.dichotomy pos small).resolve_left fun ex => low ex.2
    exact (frequent_iff pos (.inr low)).mp freq empty
  unfold Early.InRange at out
  omega

theorem giant (dv : D ∣ 40) (hd : 1 < D) (h : Tail 2 3 D (D-1) A p)
    (hp : 0 < p) : ¬ D*p ∣ 5*(2^63*3^93) := by
  intro d
  have empty := (periodic dv hd h hp).2.1
  rw [show 5*(2^63*3^93) = 3*Sparse.rayCenter by decide +kernel] at d
  obtain ⟨pos,z⟩ := ray_seed d
  have positive := Nat.pos_of_mul_pos_left (Nat.lt_trans (by decide : 0 < 1) pos)
  exact empty _ positive z

/-- For the sample at 40*n-1 itself, no transient and a linear bound. -/
theorem forty (h : Tail 2 3 40 39 A p) (hp : 0 < p) :
    Tail 2 3 40 39 0 p ∧ NoLeft (40*p) ∧ 2045 ≤ p ∧ ¬ p ∣ 2^60*3^93 ∧
      PaperBound 2 3 ((if 3 ∣ p then 1920 else 3840)*p+689) := by
  have t : Tail 2 3 40 (40-1) A p := h
  obtain ⟨pure,empty,_,_,uniform⟩ := periodic (by decide) (by decide) t hp
  have a := size (by decide) (by decide) t hp
  have b := giant (by decide) (by decide) t hp
  refine ⟨pure,empty,by omega,?_,?_⟩
  · intro e
    apply b
    rw [show 5*(2^63*3^93) = 40*(2^60*3^93) by decide +kernel]
    exact Nat.mul_dvd_mul_left _ e
  rw [show (if 3 ∣ p then 1920 else 3840)*p+689 = 2*earlySpan (40*p)+689 by
    unfold earlySpan; split <;> split <;> omega]
  exact uniform

end IMark.Long.Pulse.Forty.Period
