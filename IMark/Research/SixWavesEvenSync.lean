import IMark.Research.SixWavesEven

/-!
# Synchronization when the common exponent is positive and even

The 108-residue rank for the unscaled pair (1,5) also works on the
top row here. It only uses the true zero positions in Open and the
forced division zeros in Shut. After zero agreement, going back two
moves from a discrepancy at an odd heap must travel exactly six
units. Eight such steps suffice to find a forced agreement.
-/

namespace IMark.Long.SixWaves

open Tracks OddPulse

variable {A j n m t a : Nat} {f : Nat → Nat}

private def Walk (A t : Nat) (f : Nat → Nat) :=
  ∀ n, t+5 ≤ n → f (A*n) =
    mex (f (A*(n-5)) :: f (A*(n-1)) :: divValues A (5*A) (A*n))

private theorem walk (hf : Follows A (5*A) a f) (l : a ≤ A*t) : Walk A t f := by
  intro n hn
  have x := Nat.mul_le_mul_left A hn
  rw [Nat.mul_add,Nat.mul_comm A 5] at x
  rw [hf _ (by omega),Nat.mul_sub_left_distrib,Nat.mul_sub_left_distrib,
    Nat.mul_one,Nat.mul_comm A 5]

private theorem Walk.zero (h : Walk A t f) (l : t+5 ≤ n) :
    f (A*n) = 0 ↔ f (A*(n-1)) ≠ 0 ∧ f (A*(n-5)) ≠ 0 ∧
      0 ∉ divValues A (5*A) (A*n) := by
  rw [h n l,mex_eq_zero_iff]
  simp only [List.mem_cons,not_or,ne_eq]
  grind

private theorem descend (p : Square A j) (h : Walk A t f)
    {R : Nat → Nat} (rank : Ranking 1 5 R)
    (late : t+108+10*R n ≤ n) (even : 2 ∣ n) : f (A*n) ≠ 0 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro z
    obtain ⟨l,r,gate⟩ := (h.zero (by omega)).mp z
    have shut : ¬Shut n := fun e => gate (p.shut_gate (by omega) e)
    obtain ⟨b,choice,op,left,right⟩ := rank.2 n (by omega) (by omega) even shut
    have win : f (A*(n-b)) ≠ 0 := by rcases choice with rfl|rfl <;> assumption
    have free := ((scaled_zero_iff p.pos (by omega)).mp (p.open_zero (by omega) op)).2.2
    apply win
    exact (h.zero (by omega)).mpr
      ⟨ih _ (by omega) (by omega) (by omega),ih _ (by omega) (by omega) (by omega),free⟩

private theorem agree_open (p : Square A j) (h : Walk A t f) (late : t+223 ≤ n)
    (op : Open n) : f (A*n) = value A (5*A) (A*n) := by
  obtain ⟨R,rank⟩ := ranking (by constructor <;> decide : Split 1 5) (by decide)
  have z := p.open_zero (by omega) op
  have free := ((scaled_zero_iff p.pos (by omega)).mp z).2.2
  have odd := op.1
  have := rank.1 (n-1)
  have := rank.1 (n-5)
  unfold Scaled at z
  rw [z,h.zero (by omega)]
  exact ⟨descend p h rank (by omega) (by omega),
    descend p h rank (by omega) (by omega),free⟩

private theorem odd_error (p : Square A j) (h : Walk A t f) (late : t+223 ≤ n)
    (odd : ¬2 ∣ n) (bad : f (A*n) ≠ value A (5*A) (A*n)) :
    3 ∣ n ∧ ¬ (9 ∣ n ∧ ¬27 ∣ n) := by
  have closed : ¬Level n := fun lv => bad (agree_open p h late ⟨odd,lv⟩)
  unfold Level at closed
  omega

private theorem back_step (p : Square A j) (h : Walk A t f) (l : t+5 ≤ n)
    (bad : f (A*n) ≠ value A (5*A) (A*n)) :
    ∃ b, (b = 1 ∨ b = 5) ∧ f (A*(n-b)) ≠ value A (5*A) (A*(n-b)) := by
  by_cases left : f (A*(n-1)) = value A (5*A) (A*(n-1))
  · refine ⟨5,.inr rfl,?_⟩
    intro right
    apply bad
    rw [h n l,walk (real_follows p.pos p.cone.lt 0) (Nat.zero_le (A*t)) n l,left,right]
  exact ⟨1,.inl rfl,left⟩

private theorem odd_agree (p : Square A j) (h : Walk A t f) (late : t+275 ≤ n)
    (odd : ¬2 ∣ n) : f (A*n) = value A (5*A) (A*n) := by
  apply Classical.byContradiction
  intro bad
  have all (i : Nat) (hi : i ≤ 8) :
      f (A*(n-6*i)) ≠ value A (5*A) (A*(n-6*i)) := by
    induction i with
    | zero => simpa using bad
    | succ i ih =>
      have diff := ih (by omega)
      obtain ⟨b,hb,db⟩ := back_step p h (by omega) diff
      obtain ⟨c,hc,dc⟩ := back_step p h (by omega) db
      have z := (odd_error p h (by omega) (by omega) diff).1
      have z' := (odd_error p h (by omega) (by omega) dc).1
      rwa [show n-6*(i+1) = n-6*i-b-c by omega]
  have d := (odd_error p h (by omega) odd bad).1
  have visit : ∀ r : Fin 27, 3 ∣ r.val →
      ∃ i : Fin 9, r.val = (6*i.val+9)%27 := by decide +kernel
  obtain ⟨i,r⟩ := visit ⟨n%27,by omega⟩ (by simp only;omega)
  change n%27 = (6*i.val+9)%27 at r
  exact (odd_error p h (by omega) (by omega) (all i (by omega))).2 (by omega)

theorem Square.full (p : Square A j) (hf : Follows A (5*A) a f)
    (late : a+281*A ≤ n) : f n = value A (5*A) n := by
  by_cases d : A ∣ n
  · obtain ⟨q,eq⟩ := d
    let t := a/A+1
    have size := Nat.mod_lt a p.pos
    have div := Nat.div_add_mod a A
    have l : a ≤ A*t := by unfold t; rw [Nat.mul_succ]; omega
    have h := walk hf l
    have bound : t+280 ≤ q := by
      apply Nat.le_of_mul_le_mul_left _ p.pos
      unfold t
      rw [Nat.mul_add,Nat.mul_succ,Nat.mul_comm A 280]
      omega
    rw [eq]
    by_cases odd : ¬2 ∣ q
    · exact odd_agree p h (by omega) odd
    apply Classical.byContradiction
    intro bad
    obtain ⟨b,c,e⟩ := back_step p h (by omega) bad
    have hq : 2 ∣ q := Classical.byContradiction odd
    have large : 5 ≤ q := Nat.le_trans (Nat.le_trans (by decide : 5 ≤ 280) (Nat.le_add_left _ _)) bound
    have hb : ¬2 ∣ q-b := by rcases c with rfl|rfl <;> omega
    exact e (odd_agree p h (by omega) hb)
  exact ExactThird.outside p.cone (k := j+1)
    (by rw [← p.eq];exact Nat.dvd_refl _) (by rw [← p.eq];exact Nat.dvd_mul_left _ _)
    hf (by rwa [← p.eq]) (by omega)

theorem Square.bound (p : Square A j) : PaperBound A (5*A) (281*A) := by
  refine ⟨by omega,?_⟩
  intro a f g hf hg n late _
  exact (p.full hf.1 late).trans (p.full hg.1 late).symm

end IMark.Long.SixWaves
