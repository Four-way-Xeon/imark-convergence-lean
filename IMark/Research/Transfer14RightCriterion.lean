import IMark.Research.Transfer14RightPeriods

/-!
# One exact test given a periodic tail on 1+Dn

The input hypothesis is an infinite statement about the actual
outcomes. Once it is supplied, the sample at any multiple of its period
past the cutoff distinguishes the two alternatives. A hit gives an
explicit uniform bound and removes the cutoff. A miss gives unbounded
projection weights and fixes the sample to the ordinary residues.
-/

namespace IMark.Long.Neighbours23.Reverse.Period

open GrowthSquare (place)
open OffsetGrid (Unbounded)
open SamplePeriod (Tail)

variable {D A p m : Nat}

/-- All multiples of the period beyond an observed one agree. -/
private theorem multiples (h : Tail 2 3 D 1 A p) (late : A ≤ p*m)
    {k : Nat} (le : m ≤ k) : Z (D*(p*k)+1) ↔ Z (D*(p*m)+1) := by
  have same := h.shift late (k-m)
  rw [← Nat.mul_add,Nat.add_sub_of_le le] at same
  exact same

/-- A hit at any sampled period multiple on the tail forces exact
periodicity back to index zero. -/
theorem strict (h : Tail 2 3 D 1 A p) (hd : 0 < D) (hp : 0 < p)
    (late : A ≤ p*m) (hit : Z (D*(p*m)+1)) :
    Tail 2 3 D 1 0 p ∧ RightAll (D*p) := by
  have first : RightAll (D*p*(m+1)) := by
    intro n
    by_cases zero : n = 0
    · rw [zero,Nat.mul_zero]
      decide +kernel
    rw [Nat.mul_assoc,Nat.mul_assoc]
    exact (multiples h late (Nat.le_trans (Nat.le_succ m)
      (Nat.le_mul_of_pos_right (m+1) (by omega : 0 < n)))).mpr hit
  have all := (first.prefix (Nat.mul_pos (Nat.mul_pos hd hp) (Nat.succ_pos m))).toeplitz
  have pure := all.remove_cutoff (by decide) h
  refine ⟨pure,?_⟩
  intro n
  have eq := pure.shift (Nat.le_refl 0) n
  rw [Nat.zero_add,Nat.mul_zero] at eq
  rw [Nat.mul_assoc]
  exact eq.mpr (by decide +kernel)

/-- A miss propagates through an entire smooth orbit. The two
possible sources of a large weight both suffice. -/
theorem unbounded (h : Tail 2 3 D 1 A p) (hd : 0 < D) (hp : 0 < p)
    (late : A ≤ p*m) (miss : ¬ Z (D*(p*m)+1)) : Unbounded 2 3 := by
  let x := D*(p*(m+1))
  have pos : 0 < x := Nat.mul_pos hd (Nat.mul_pos hp (Nat.succ_pos _))
  intro R
  have all : Pressure.Miss x (Pressure.cap (R+1)) := by
    intro i j _ z
    have large : m ≤ 2^i*3^j*(m+1) := Nat.le_trans (Nat.le_succ m)
      (Nat.le_mul_of_pos_left _ (Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))))
    rw [place,show x = D*(p*(m+1)) by rfl,Nat.mul_left_comm (2^i*3^j) D,
      Nat.mul_left_comm (2^i*3^j) p] at z
    exact miss ((multiples h late large).mp z)
  obtain ⟨y,_,_,_,high⟩ := all.peak pos (k := 0) (by simp)
  rcases high with big|big
  · exact ⟨y,big⟩
  exact ⟨y-5,big⟩

/-- This includes the explicit numerical bound and the exact
classification of the negative branch on the whole given tail. -/
theorem dichotomy (h : Tail 2 3 D 1 A p) (hd : 0 < D) (hp : 0 < p)
    (late : A ≤ p*m) :
    (Z (D*(p*m)+1) ∧ Tail 2 3 D 1 0 p ∧ PrefixBound (D*p) ∧
      PaperBound 2 3 (2*earlySpan (D*p)+689)) ∨
    (¬ Z (D*(p*m)+1) ∧ Unbounded 2 3 ∧ 5 ∣ D*p ∧ (¬ ∃ c, PaperBound 2 3 c) ∧
      ∀ n, A ≤ n → (Z (D*n+1) ↔ (D*n+1)%5 = 2 ∨ (D*n+1)%5 = 3)) := by
  by_cases hit : Z (D*(p*m)+1)
  · obtain ⟨pure,all⟩ := strict h hd hp late hit
    exact .inl ⟨hit,pure,all.prefix (Nat.mul_pos hd hp),all.uniform (Nat.mul_pos hd hp)⟩
  have high := unbounded h hd hp late hit
  have g : Rank.Star 2 3 := .inr ⟨rfl,rfl⟩
  exact .inr ⟨hit,high,h.five g high hd hp,
    OffsetGrid.no_bound (by decide) (by decide) (by decide) high,
    fun _ start => h.ordinary g high hd hp start⟩

theorem uniform_iff (h : Tail 2 3 D 1 A p) (hd : 0 < D) (hp : 0 < p)
    (late : A ≤ p*m) :
    (∃ c, PaperBound 2 3 c) ↔ Z (D*(p*m)+1) := by
  rcases dichotomy h hd hp late with ⟨hit,_,_,bound⟩|⟨miss,_,_,fail,_⟩
  · exact iff_of_true ⟨_,bound⟩ hit
  exact iff_of_false fail miss

/-- Under the periodic-tail hypothesis the bounded-weight residual
case is impossible. The Toeplitz property follows in the positive case. -/
theorem equivalent (h : Tail 2 3 D 1 A p) (hd : 0 < D) (hp : 0 < p) :
    ((∃ c, PaperBound 2 3 c) ↔ ¬ Unbounded 2 3) ∧
    ((∃ c, PaperBound 2 3 c) ↔ Toeplitz) ∧
    ((∃ c, PaperBound 2 3 c) ↔ Tail 2 3 D 1 0 p) := by
  have late := Nat.le_mul_of_pos_left A hp
  rcases dichotomy h hd hp late with ⟨_,pure,pre,bound⟩|⟨_,high,_,fail,_⟩
  · have yes : ∃ c, PaperBound 2 3 c := ⟨_,bound⟩
    exact ⟨iff_of_true yes (fun u =>
      OffsetGrid.no_bound (by decide) (by decide) (by decide) u yes),
      iff_of_true yes pre.toeplitz,iff_of_true yes pure⟩
  refine ⟨iff_of_false fail (fun low => low high),iff_of_false fail
    (fun repeats => fail repeats.uniform),iff_of_false fail ?_⟩
  intro all
  have hit : Z (D*(p*0)+1) := by rw [Nat.mul_zero,Nat.mul_zero]; decide +kernel
  exact fail ((uniform_iff all hd hp (Nat.zero_le _)).mpr hit)

/-- An eventual period coprime to five on a step coprime to five
already forces the displayed numerical uniform bound. -/
theorem prime_bound (h : Tail 2 3 D 1 A p) (unit : ¬ 5 ∣ D*p) :
    PaperBound 2 3 (2*earlySpan (D*p)+689) := by
  have pos : 0 < D*p := by omega
  have hd := Nat.pos_of_mul_pos_right pos
  have hp := Nat.pos_of_mul_pos_left pos
  rcases dichotomy h hd hp (Nat.le_mul_of_pos_left A hp) with
    ⟨_,_,_,bound⟩|⟨_,_,five,_⟩
  · exact bound
  exact (unit five).elim

/-- In particular there can be no finite prefix of exceptions
before a progression of right hits. -/
theorem eventually_all (hd : 0 < D) (all : ∀ n, A ≤ n → Z (D*n+1)) : RightAll D := by
  have tail : Tail 2 3 D 1 A 1 := fun n hn => iff_of_true (all _ (by omega)) (all _ hn)
  have right := (strict tail hd (by decide) (Nat.le_mul_of_pos_left A (by decide : 0 < 1))
    (all _ (by omega))).2
  rwa [Nat.mul_one] at right

end IMark.Long.Neighbours23.Reverse.Period
