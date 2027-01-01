import IMark.Research.RayWeightBase

/-!
# State lower bounds at the base-dependent exponent

With c | b prime to six, the relevant two scales are
(bc)^(2k) states and (b²c)^(2k) positions. Only the statement
about prefixes and late windows uses failure of pointwise convergence.
-/

namespace IMark.Long.OffsetGrid.WeightBase

open Rank GrowthWeight Complexity WeightPair

variable {u v b c N x L n J k : Nat} {f F : Nat → Nat}

def threshold (b c J k : Nat) := 400000000*(side b c J k)^2

theorem side_pos (hb : 1 < b) (h : Admits b c) (J k : Nat) :
    0 < side b c J k := by
  rw [side_eq]
  exact Nat.mul_pos (Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos (by omega)))
    (Nat.pow_pos h.pos)

theorem square (b c J k : Nat) : (side b c J k)^2 = (b^J)^2*(b^2*c)^(2*k) := by
  rw [side,Nat.mul_pow,← Nat.pow_mul (b^2*c),Nat.mul_comm k 2]

theorem local_count (g : Star u v) (hb : 1 < b) (h : Admits b c) (M : DigitMachine b N F)
    (sep : f 1 ≠ f 2) (big : 10000000 < b^J) (high : threshold b c J k ≤ weight u v x) :
    ∃ a, a%5=x%5 ∧ a+(side b c J k)^2 < x ∧
      ∃ errors : List Nat, errors.Nodup ∧ tests b c k+1 ≤ errors.length+N ∧
        ∀ m ∈ errors, a < m ∧ m < a+(side b c J k)^2 ∧ Error u v x f F m := by
  obtain ⟨a,_,res,far,room⟩ := large g (n := side b c J k) (side_pos hb h J k) high
  obtain ⟨l,unique,many,whereAt⟩ := count g hb h M sep big room
  refine ⟨a,res,by omega,l,unique,many,?_⟩
  intro m mem
  obtain ⟨lo,hi,r,rest⟩ := whereAt m mem
  exact ⟨lo,hi,r.trans res,rest⟩

/-- Correctness on just a partial column below x suffices. -/
theorem column_lt (g : Star u v) (hb : 1 < b) (h : Admits b c) (M : DigitMachine b N F)
    (sep : f 1 ≠ f 2)
    (big : 10000000 < b^J) (few : N ≤ tests b c k)
    (reads : ∀ m, m < x → m%5=x%5 → value u v m=1 ∨ value u v m=2 →
      F m=f (value u v m)) : weight u v x < threshold b c J k := by
  apply Nat.lt_of_not_ge
  intro high
  obtain ⟨a,_,endBefore,l,_,many,whereAt⟩ := local_count g hb h M sep big high
  cases l with
  | nil => simp at many;omega
  | cons m l =>
    obtain ⟨_,hi,r,score,wrong⟩ := whereAt m (by simp)
    exact wrong (reads m (by omega) r score)

private theorem room_after (g : Star u v) (hn : 0 < n)
    (high : 400000000*n^2 ≤ weight u v (x+650000000*n^2)) : Large u v x n := by
  have sq := Nat.pow_pos (n := 2) hn
  let r := 130000000*n^2
  have z := zone_of_weight g (x := x+650000000*n^2) (r := r) (by unfold r;omega)
  rw [show x+650000000*n^2-5*r=x by unfold r;omega] at z
  exact fun m lo cap rem => z.sub (by unfold r;omega) (by unfold r;omega) rem

/-- An explicit window size, simultaneous over the predictor and its
interpretation. The onset is controlled by the last losing multiple L. -/
theorem errors_after (g : Star u v) (last : LastCenter u v L) (hb : 1 < b) (h : Admits b c)
    (M : DigitMachine b N F) (sep : f 1 ≠ f 2) (big : 10000000 < b^J)
    (late : (2*threshold b c J k+1)*L ≤ x) :
    ∃ errors : List Nat, errors.Nodup ∧ tests b c k+1 ≤ errors.length+N ∧
      ∀ m ∈ errors, x < m ∧ m ≤ x+(side b c J k)^2+5 ∧ 5 ∣ m ∧
        (value u v m=1 ∨ value u v m=2) ∧ F m ≠ f (value u v m) := by
  let a := x+(5-x%5)
  let y := a+650000000*(side b c J k)^2
  have base : 5 ∣ a := by unfold a;omega
  have hit : 5 ∣ y := by unfold y;omega
  have high : threshold b c J k ≤ weight u v y := by
    have bound := tail_lower last.size last.last hit
    apply Nat.le_of_not_gt
    intro low
    have strict := Nat.mul_lt_mul_of_pos_right (show 2*weight u v y+1 < 2*threshold b c J k+1
      by omega) (show 0 < L by have := last.size;omega)
    have : x ≤ y := by unfold y a;omega
    omega
  have room := room_after (x := a) (n := side b c J k) g (side_pos hb h J k) high
  obtain ⟨l,unique,many,whereAt⟩ := count g hb h M sep big room
  refine ⟨l,unique,many,?_⟩
  intro m mem
  obtain ⟨lo,hi,r,rest⟩ := whereAt m mem
  have : x ≤ a ∧ a ≤ x+5 := by unfold a;omega
  exact ⟨by omega,by omega,by omega,rest⟩

/-- A common lower bound against machines accurate only on the centre
positions with true value 1 or 2, up to a finite cutoff. -/
theorem prefix_states (g : Star u v) (fail : ¬Pointwise u v) (hb : 1 < b) (h : Admits b c) :
    ∃ C : Nat, ∀ k N, ∀ F f : Nat → Nat, DigitMachine b N F → f 1 ≠ f 2 →
      (∀ m, m < C*(b^2*c)^(2*k) → 5 ∣ m → value u v m=1 ∨ value u v m=2 →
        F m=f (value u v m)) → (b*c)^(2*k) < N := by
  obtain ⟨L,last⟩ := (lastCenter_iff g).mpr fail
  obtain ⟨J,big,_⟩ := next_power hb (by decide : 0 < 10000000)
  let D := 400000000*(b^J)^2
  refine ⟨5*(2*D+1)*L,?_⟩
  intro k N F f M sep reads
  let T := (b^2*c)^(2*k)
  let x := 5*(2*D+1)*L*T
  have pos : 0 < T := Nat.pow_pos (Nat.mul_pos (Nat.pow_pos (by omega)) h.pos)
  have dv : 5 ∣ x := by unfold x;rw [Nat.mul_assoc,Nat.mul_assoc];exact Nat.dvd_mul_right _ _
  have bound := tail_lower last.size last.last dv
  apply Nat.lt_of_not_ge
  intro few
  have high : weight u v x < threshold b c J k := by
    apply column_lt g hb h M sep big few
    intro m cap r score
    exact reads m cap (by omega) score
  rw [threshold,square,← Nat.mul_assoc] at high
  change weight u v x < D*T at high
  have lt : 2*weight u v x+1 < 5*(2*D+1)*T := by
    rw [Nat.mul_assoc 5,Nat.add_mul,Nat.mul_assoc 2,Nat.one_mul]
    omega
  have strict := Nat.mul_lt_mul_of_pos_right lt (show 0 < L by have := last.size;omega)
  rw [Nat.mul_right_comm (5*(2*D+1)) T L] at strict
  exact Nat.not_le_of_gt strict bound

end IMark.Long.OffsetGrid.WeightBase
