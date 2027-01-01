import IMark.Research.OppositeDry
import IMark.Research.ThirdOff
import IMark.Research.OddZeroSync

/-!
# Uniform convergence on the opposite-unit branch

After even zeros have disappeared on the top row, use the residue
rank to eliminate predicted even zeros as well. A discrepancy at
an odd index can then move back only by x+y every two steps.
That increment is divisible by three and not by nine.
-/

namespace IMark.Long.Opposite

open Tracks OddPulse

variable {A x y k h n t a B : Nat} {f : Nat → Nat}

private def Walk (A x y t : Nat) (f : Nat → Nat) :=
  ∀ n, t+y ≤ n → f (A*n) =
    mex (f (A*(n-y)) :: f (A*(n-x)) :: divValues (A*x) (A*y) (A*n))

private theorem walk (hf : Follows (A*x) (A*y) a f) (l : a ≤ A*t) : Walk A x y t f := by
  intro n hn
  have m := Nat.mul_le_mul_left A hn
  rw [Nat.mul_add] at m
  rw [hf _ (by omega),Nat.mul_sub_left_distrib,Nat.mul_sub_left_distrib]

private theorem Walk.zero (w : Walk A x y t f) (l : t+y ≤ n) :
    f (A*n) = 0 ↔ f (A*(n-x)) ≠ 0 ∧ f (A*(n-y)) ≠ 0 ∧
      0 ∉ divValues (A*x) (A*y) (A*n) := by
  rw [w n l,mex_eq_zero_iff]
  simp only [List.mem_cons,not_or,ne_eq]
  grind

private theorem descend (g : Game A x y k h) (r : Ready A x y k B)
    (w : Walk A x y t f) {R : Nat → Nat} (rank : Ranking x y R)
    (late : t+18*(B+y)+2*y+2*y*R n ≤ n) (even : 2 ∣ n) : f (A*n) ≠ 0 := by
  have := g.facts
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro z
    obtain ⟨l,q,gate⟩ := (w.zero (by omega)).mp z
    have shut : ¬Shut n := fun e => gate (r.shut_gate g (by omega) e)
    obtain ⟨p,choice,op,left,right⟩ := rank.2 n (by omega) (by omega) even shut
    have win : f (A*(n-p)) ≠ 0 := by rcases choice with rfl|rfl <;> assumption
    have free := ((g.zero (by omega)).mp (r.open_zero g (by omega) op)).2.2
    have a := Nat.mul_le_mul_left (2*y) left
    have b := Nat.mul_le_mul_left (2*y) right
    rw [Nat.mul_succ] at a b
    exact win ((w.zero (by omega)).mpr
      ⟨ih _ (by omega) (by omega) (by omega),ih _ (by omega) (by omega) (by omega),free⟩)

private theorem agree_open (g : Game A x y k h) (r : Ready A x y k B)
    (w : Walk A x y t f) (late : t+bitCost y B ≤ n)
    (op : Open n) : f (A*n) = value (A*x) (A*y) (A*n) := by
  have := g.lt
  unfold bitCost at late
  obtain ⟨R,rank⟩ := ranking g.split g.good
  have z := r.open_zero g (by omega) op
  have free := ((g.zero (by omega)).mp z).2.2
  have odd := op.1
  have := g.facts
  have := Nat.mul_le_mul_left (2*y) (rank.1 (n-x))
  have := Nat.mul_le_mul_left (2*y) (rank.1 (n-y))
  unfold Z at z
  rw [z,w.zero (by omega)]
  exact ⟨descend g r w rank (by omega) (by omega),
    descend g r w rank (by omega) (by omega),free⟩

private theorem odd_error (g : Game A x y k h) (r : Ready A x y k B)
    (w : Walk A x y t f) (late : t+bitCost y B ≤ n)
    (odd : ¬2 ∣ n) (bad : f (A*n) ≠ value (A*x) (A*y) (A*n)) :
    3 ∣ n ∧ ¬ (9 ∣ n ∧ ¬27 ∣ n) := by
  have closed : ¬Level n := fun lv => bad (agree_open g r w late ⟨odd,lv⟩)
  unfold Level at closed
  omega

private theorem back_step (g : Game A x y k h) (w : Walk A x y t f)
    (l : t+y ≤ n) (bad : f (A*n) ≠ value (A*x) (A*y) (A*n)) :
    ∃ p, (p = x ∨ p = y) ∧ f (A*(n-p)) ≠ value (A*x) (A*y) (A*(n-p)) := by
  by_cases left : f (A*(n-x)) = value (A*x) (A*y) (A*(n-x))
  · refine ⟨y,.inr rfl,?_⟩
    intro right
    apply bad
    rw [w n l,walk (real_follows g.same.pos g.same.lt 0) (Nat.zero_le (A*t)) n l,left,right]
  exact ⟨x,.inl rfl,left⟩

private theorem reach {d : Nat} (hn : 3 ∣ n) (hd : 3 ∣ d) (hnine : ¬9 ∣ d) :
    ∃ i ≤ 8, n%27 = (i*d+9)%27 := by
  have table : ∀ x y : Fin 27, 3 ∣ x.val → 3 ∣ y.val → ¬9 ∣ y.val →
      ∃ j : Fin 9, x.val = (j.val*y.val+9)%27 := by decide +kernel
  obtain ⟨j,e⟩ := table ⟨n%27,by omega⟩ ⟨d%27,by omega⟩
    (by simp only; omega) (by simp only; omega) (by simp only; omega)
  refine ⟨j,by omega,?_⟩
  change n%27 = (j.val*(d%27)+9)%27 at e
  rw [Nat.add_mod,Nat.mul_mod] at e ⊢
  simpa only [Nat.mod_mod] using e

private theorem odd_agree (g : Game A x y k h) (r : Ready A x y k B)
    (w : Walk A x y t f) (late : t+bitCost y B+16*y ≤ n) (odd : ¬2 ∣ n) :
    f (A*n) = value (A*x) (A*y) (A*n) := by
  apply Classical.byContradiction
  intro bad
  have := g.facts
  have all (i : Nat) (hi : i ≤ 8) :
      f (A*(n-i*(x+y))) ≠ value (A*x) (A*y) (A*(n-i*(x+y))) ∧
      ¬2 ∣ n-i*(x+y) := by
    induction i with
    | zero => simpa using And.intro bad odd
    | succ i ih =>
      obtain ⟨diff,par⟩ := ih (by omega)
      have size := Nat.mul_le_mul (show i ≤ 7 by omega) (show x+y ≤ 2*y by omega)
      obtain ⟨b,hb,db⟩ := back_step g w (by omega) diff
      obtain ⟨c,hc,dc⟩ := back_step g w (by omega) db
      have z := (odd_error g r w (by omega) par diff).1
      have z' := (odd_error g r w (by omega) (by omega) dc).1
      rw [Nat.succ_mul i (x+y),show n-(i*(x+y)+(x+y))=n-i*(x+y)-b-c by omega]
      exact ⟨dc,by omega⟩
  obtain ⟨i,hi,mod⟩ := reach (odd_error g r w (by omega) odd bad).1
    (by omega : 3 ∣ x+y) (by omega)
  have size := Nat.mul_le_mul hi (show x+y ≤ 2*y by omega)
  obtain ⟨diff,par⟩ := all i hi
  exact (odd_error g r w (by omega) par diff).2 (by omega)

def cost (A y B : Nat) := A*(bitCost y B+17*y+1)

theorem Ready.full (r : Ready A x y k B) (g : Game A x y k h)
    (hf : Follows (A*x) (A*y) a f) (late : a+cost A y B ≤ n) :
    f n = value (A*x) (A*y) n := by
  by_cases d : A ∣ n
  · obtain ⟨q,eq⟩ := d
    let t := a/A+1
    have div := Nat.div_add_mod a A
    have rem := Nat.mod_lt a g.size
    have l : a ≤ A*t := by unfold t; rw [Nat.mul_succ]; omega
    have w := walk hf l
    have bound : t+bitCost y B+17*y ≤ q := by
      apply Nat.le_of_mul_le_mul_left _ g.size
      unfold cost at late
      rw [Nat.mul_add,Nat.mul_one,Nat.mul_add A (bitCost y B)] at late
      unfold t
      rw [Nat.mul_add,Nat.mul_add A (a/A+1),Nat.mul_succ]
      omega
    rw [eq]
    by_cases odd : ¬2 ∣ q
    · exact odd_agree g r w (by omega) odd
    apply Classical.byContradiction
    intro bad
    obtain ⟨b,choice,e⟩ := back_step g w (by omega) bad
    have large : y ≤ q := Nat.le_trans (Nat.le_trans (show y ≤ 17*y by omega) (Nat.le_add_left _ _)) bound
    have := g.facts
    exact e (odd_agree g r w (by omega) (by omega))
  apply ThirdLayers.outside g.same (k := k) (by rw [← g.power];exact Nat.dvd_mul_right _ _)
    (by rw [← g.power];exact Nat.dvd_mul_right _ _) hf (by rwa [← g.power])
  have b := r.late
  unfold startAt at b
  have e := Nat.le_mul_of_pos_left B g.size
  have q := Nat.mul_le_mul_left A (show B+4*y ≤ bitCost y B+17*y+1 by unfold bitCost;omega)
  rw [Nat.mul_add A B,Nat.mul_left_comm A 4] at q
  unfold cost at late
  omega

theorem Ready.bound (r : Ready A x y k B) (g : Game A x y k h) :
    PaperBound (A*x) (A*y) (cost A y B) := by
  refine ⟨Nat.mul_le_mul_left _ (by omega),?_⟩
  intro a f f' hf hf' n late _
  exact (r.full g hf.1 late).trans (r.full g hf'.1 late).symm

theorem Game.uniform (g : Game A x y k h) (cop : Nat.Coprime x y) :
    ∃ c, PaperBound (A*x) (A*y) c := by
  obtain ⟨B,r⟩ := g.extinct cop
  exact ⟨_,r.bound g⟩

end IMark.Long.Opposite
