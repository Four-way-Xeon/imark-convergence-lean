import IMark.Research.ShiftCoverCheck
import IMark.Research.ComplexityRectangle

/-!
# Counting marks on every progression

The index range is 1 through N. To avoid overcounting, test only
the positive integers coprime to six and recover each one from its
image by removing factors of two and three. The density constant
is independent of the positive step D.
-/

namespace IMark.Long.ShiftCover

open MultipleDensity

variable {P Q : Nat → Prop} {u v c A B M D N : Nat} {s : Spec}

def Cover (P : Nat → Prop) (M : Nat) : Prop :=
  ∀ x, 0 < x → ∃ i j : Nat, 2^i*3^j ≤ M ∧ P (2^i*3^j*x)

def count (P : Nat → Prop) [DecidablePred P] (D N : Nat) : Nat :=
  ((List.range (N+1)).filter fun n => decide (0 < n ∧ P (D*n))).length

theorem Cover.mono (h : Cover P M) (inc : ∀ n, P n → Q n) : Cover Q M := by
  intro x hx
  obtain ⟨i,j,m,p⟩ := h x hx
  exact ⟨i,j,m,inc _ p⟩

/-- No assumption about a source heap is needed in this case. -/
theorem Lift.direct (h : Lift s) (zero : s.source = 0) : Cover (Marked s) s.cap :=
  fun x hx => h x hx (by omega)

private def unit (i : Nat) := 3*i+1+i%2

private theorem coprime (i : Nat) : (unit i).Coprime 6 := by
  have e : unit i % 6 = 1 ∨ unit i % 6 = 5 := by unfold unit; omega
  unfold Nat.Coprime
  rw [Nat.gcd_comm,Nat.gcd_rec]
  rcases e with h|h <;> rw [h] <;> decide

private theorem cancel {i j a b : Nat} (ha : a ∣ 6^M) (hb : b ∣ 6^M)
    (e : unit i*a = unit j*b) : i = j := by
  have p : unit i ∣ unit j := by
    apply (Nat.Coprime.coprime_dvd_right hb ((coprime i).pow_right M)).dvd_of_dvd_mul_right
    rw [← e]
    exact Nat.dvd_mul_right _ _
  have q : unit j ∣ unit i := by
    apply (Nat.Coprime.coprime_dvd_right ha ((coprime j).pow_right M)).dvd_of_dvd_mul_right
    rw [e]
    exact Nat.dvd_mul_right _ _
  have := Nat.dvd_antisymm p q
  unfold unit at this
  omega

theorem exponents {i j : Nat} (h : 2^i*3^j ≤ M) : i ≤ M ∧ j ≤ M := by
  have a := Nat.lt_pow_self (n := i) (a := 2) (by decide)
  have b := Nat.lt_pow_self (n := j) (a := 3) (by decide)
  have p := Nat.le_mul_of_pos_left (3^j) (Nat.pow_pos (n := i) (by decide : 0 < 2))
  have q := Nat.le_mul_of_pos_right (2^i) (Nat.pow_pos (n := j) (by decide : 0 < 3))
  omega

theorem Cover.count_lower [DecidablePred P] (h : Cover P M) (hd : 0 < D) (N : Nat) :
    (N/M+1)/3 ≤ count P D N := by
  have pick (r : Nat) : ∃ a, 0 < a ∧ a ≤ M ∧ a ∣ 6^M ∧ P (D*(unit r*a)) := by
    obtain ⟨i,j,le,p⟩ := h (D*unit r) (Nat.mul_pos hd (by unfold unit; omega))
    obtain ⟨hi,hj⟩ := exponents le
    refine ⟨2^i*3^j,Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide)),le,?_,?_⟩
    · rw [show 6^M = 2^M*3^M by rw [← Nat.mul_pow]]
      exact Nat.mul_dvd_mul (Nat.pow_dvd_pow _ hi) (Nat.pow_dvd_pow _ hj)
    rw [← Nat.mul_assoc,Nat.mul_comm]
    exact p
  obtain ⟨a,ha⟩ := Classical.skolem.mp pick
  let L := (N/M+1)/3
  let f := fun r => unit r*a r
  have nd : ((List.range L).map f).Nodup := by
    rw [List.nodup_iff_pairwise_ne,List.pairwise_iff_getElem]
    intro i j _ _ hij
    simp only [List.getElem_map,List.getElem_range]
    exact fun e => Nat.ne_of_lt hij (cancel (ha i).2.2.1 (ha j).2.2.1 e)
  have sub : (List.range L).map f ⊆
      (List.range (N+1)).filter (fun n => decide (0 < n ∧ P (D*n))) := by
    intro m hm
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hm
    have ix := List.mem_range.mp hr
    have le : unit r ≤ N/M := by unfold L at ix; unfold unit; omega
    have upper := Nat.le_trans (Nat.mul_le_mul le (ha r).2.1) (Nat.div_mul_le_self N M)
    exact List.mem_filter.mpr ⟨List.mem_range.mpr (Nat.lt_succ_of_le upper),
      decide_eq_true ⟨Nat.mul_pos (by unfold unit; omega) (ha r).1,(ha r).2.2.2⟩⟩
  simpa only [count,L,List.length_map,List.length_range] using nd.length_le_of_subset sub

theorem Cover.count [DecidablePred P] (h : Cover P M) (hd : 0 < D) (N : Nat) :
    N/(M*3) ≤ ShiftCover.count P D N := by
  rw [← Nat.div_div_eq_div_mul]
  exact Nat.le_trans (Nat.div_le_div_right (Nat.le_succ _)) (h.count_lower hd N)

/-- Lift the finite rectangle of unshifted zeros to exact shifts. -/
theorem Lift.rectangle (h : Lift s) (hp : 0 < s.source)
    (box : RectCover s.u s.v A B) : Cover (Marked s) (s.cap * (2^A*3^B)) := by
  intro x hx
  obtain ⟨i,hi,j,hj,z⟩ := box (s.source*x) (Nat.mul_pos hp hx)
  have pos : 0 < 2^i*3^j := Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))
  obtain ⟨a,b,ab,p⟩ := h (2^i*3^j*x) (Nat.mul_pos pos hx)
    (fun _ => by rw [Nat.mul_comm (2^i*3^j),← Nat.mul_assoc]; exact z)
  refine ⟨a+i,b+j,?_⟩
  rw [Nat.pow_add,Nat.pow_add,show 2^a*2^i*(3^b*3^j) = 2^a*3^b*(2^i*3^j) by ac_rfl]
  exact ⟨Nat.mul_le_mul ab (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hi)
    (Nat.pow_le_pow_right (by decide) hj)),by rwa [Nat.mul_assoc]⟩

theorem Lift.uniform (h : Lift s) (g : Rank.Star s.u s.v) (hp : 0 < s.source)
    (hc : PaperBound s.u s.v c) : Cover (Marked s) (s.cap * (2*(scale s.v c)^2)) := by
  obtain ⟨a,b,up,rect⟩ := small_rectangle g.pos.1 g.pos.2 (by unfold Rank.Star at g; omega) hc
  intro x hx
  obtain ⟨i,j,le,z⟩ := h.rectangle hp rect x hx
  exact ⟨i,j,Nat.le_trans le (Nat.mul_le_mul_left _ up),z⟩

end IMark.Long.ShiftCover
