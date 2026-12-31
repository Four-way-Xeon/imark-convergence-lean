import IMark.Research.LinearStop
import IMark.Research.OutcomeDichotomy

/-!
# The second outcome pattern after a permanent split

For either starred game, an outcome guess that does not settle has a
zero at every sufficiently large multiple of five. The two ordinary
zero residues are then unavailable to the guess. The two remaining
residues alternate between an odd and an even subtraction.

Away from exceptions in the two true quotient rows, every available
division on these last two residues blocks a zero. This leaves a fixed
word of period 30. It has nine zeros, all disjoint from the twelve zeros
of the ordinary word.
-/

namespace IMark.Long.Wrong

open Rank Stars Matching Density PhaseDensity

variable {u v x y n a T d : Nat} {f : Nat → Nat}

/-- The alternative outcome. The second possible residue is present
only on one of the two classes coprime to six. -/
def Alternative (u n : Nat) : Prop :=
  n%5 = 0 ∨
    (n%5 = u+2 ∧ (n%6 = 1 ∨ n%6 = 5)) ∨
    (n%5 = 3-u ∧ n%6 = (if u = 1 then 1 else 5))

instance (u n : Nat) : Decidable (Alternative u n) := by unfold Alternative; infer_instance

theorem disjoint (g : Star u v) (h : Alternative u n) : ¬ Ideal u v n := by
  unfold Ideal Alternative at *
  unfold Star at g
  omega

/-- At a clean position the true position itself and the two quotient
rows for each of the last six positions have their ordinary outcomes. -/
def Clean (u v n : Nat) : Prop :=
  (value u v n = 0 ↔ Ideal u v n) ∧
  ∀ x, n ≤ x+5 → x ≤ n → ∀ d, d = 2 ∨ d = 3 →
    (value u v (x/d) = 0 ↔ Ideal u v (x/d))

private def Free (x : Nat) := ¬ 2 ∣ x ∧ ¬ 3 ∣ x

private theorem quotient (g : Star u v) (h : Clean u v n) (hl : n ≤ x+5) (hr : x ≤ n)
    (hx : x%5 = u+2 ∨ x%5 = 3-u) (hp : 0 < x) :
    0 ∉ divValues u v x ↔ Free x := by
  constructor
  · intro no
    have stop (d : Nat) (hd : d = 2 ∨ d = 3) (he : d ∣ x) : False := by
      have hi : Ideal u v (x/d) := by
        unfold Ideal
        rcases g with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rcases hd with rfl|rfl <;> omega
      apply no
      exact List.mem_map.mpr ⟨x/d,mem_divisions.mpr
        ⟨d,by simp [hd],by omega,hp,he,rfl⟩,(h.2 x hl hr d hd).mpr hi⟩
    exact ⟨stop 2 (.inl rfl),stop 3 (.inr rfl)⟩
  rintro ⟨h₂,h₃⟩ e
  exact (Tracks.gate_dvd e).elim h₂ h₃

private theorem flank (g : Star u v) (hf : Follows u v a f)
    (hz : ∀ m, T ≤ m → 5 ∣ m → f m = 0)
    (hl : a+T+4 ≤ x) (hi : Ideal u v x) : f x ≠ 0 := by
  intro h
  have bounds : v ≤ 4 ∧ u ≤ 2 := by unfold Star at g; omega
  obtain ⟨hv,hu,_⟩ := (Tracks.zero_iff hf (by omega)).mp h
  rcases hi with h|h
  · exact hu (hz _ (by omega) (by omega))
  exact hv (hz _ (by omega) (by omega))

private theorem blocked (g : Star u v) (hf : Follows u v a f)
    (h : Clean u v n) (hl : n ≤ x+5) (hr : x ≤ n)
    (hx : x%5 = u+2 ∨ x%5 = 3-u) (ha : a+4 ≤ x) (he : 2 ∣ x) : f x ≠ 0 := by
  intro hz
  have hv : v ≤ 4 := by unfold Star at g; omega
  exact ((quotient g h hl hr hx (by omega)).mp
    ((Tracks.zero_iff hf (by omega)).mp hz).2.2).1 he

private theorem first (g : Star u v) (hf : Follows u v a f)
    (hz : ∀ m, T ≤ m → 5 ∣ m → f m = 0)
    (h : Clean u v n) (hl : n ≤ x+(6-2*u)) (hr : x ≤ n)
    (ha : a+T+8 ≤ x) (hx : x%5 = u+2) :
    f x = 0 ↔ Free x := by
  have hu := g.pos.1
  have hv : v ≤ 4 := by unfold Star at g; omega
  rw [Tracks.zero_iff hf (by omega), quotient g h (by omega) hr (.inl hx) (by omega)]
  refine ⟨fun e => e.2.2, fun e => ⟨?_,?_,e⟩⟩
  · rcases g with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact flank (.inl ⟨rfl,rfl⟩) hf hz (by omega) (by unfold Ideal;omega)
    · exact blocked (.inr ⟨rfl,rfl⟩) hf h (by omega) (by omega) (by omega)
        (by omega) (by unfold Free at e;omega)
  rcases g with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact blocked (.inl ⟨rfl,rfl⟩) hf h (by omega) (by omega) (by omega)
      (by omega) (by unfold Free at e;omega)
  exact flank (.inr ⟨rfl,rfl⟩) hf hz (by omega) (by unfold Ideal;omega)

/-- At most one preceding residual symbol must be evaluated, because
the odd subtraction from a free heap lands on an even heap. -/
theorem local_pattern (g : Star u v) (hf : Follows u v a f)
    (hz : ∀ m, T ≤ m → 5 ∣ m → f m = 0)
    (h : Clean u v n) (ha : a+T+12 ≤ n) :
    f n = 0 ↔ Alternative u n := by
  by_cases hc : n%5 = 0
  · exact iff_of_true (hz _ (by omega) (by omega)) (Or.inl hc)
  by_cases hi : Ideal u v n
  · exact iff_of_false (flank g hf hz (by omega) hi) (fun he => disjoint g he hi)
  by_cases he : n%5 = u+2
  · rw [first g hf hz h (by omega) (by omega) (by omega) he]
    unfold Alternative Free
    unfold Star at g
    omega
  have hrem : n%5 = 3-u := by unfold Star at g;unfold Ideal at hi;omega
  have hv : v ≤ 4 := by unfold Star at g; omega
  rw [Tracks.zero_iff hf (by omega),
    quotient g h (by omega) (by omega) (.inr hrem) (by omega)]
  rcases g with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · have prev := first (.inl ⟨rfl,rfl⟩ : Star 1 4) hf hz h
      (x := n-4) (by omega) (by omega) (by omega) (by omega)
    have good := flank (.inl ⟨rfl,rfl⟩ : Star 1 4) hf hz
      (x := n-1) (by omega) (by unfold Ideal;omega)
    rw [ne_eq,prev,and_iff_right good]
    unfold Alternative Free
    simp only [ite_true]
    omega
  have prev := first (.inr ⟨rfl,rfl⟩ : Star 2 3) hf hz h
    (x := n-2) (by omega) (by omega) (by omega) (by omega)
  have good := flank (.inr ⟨rfl,rfl⟩ : Star 2 3) hf hz
    (x := n-3) (by omega) (by unfold Ideal;omega)
  rw [and_iff_right good,ne_eq,prev]
  unfold Alternative Free
  simp only [ite_eq_right (by decide : ¬ (2 : Nat) = 1)]
  omega

/-- A wrong outcome trajectory puts a zero on every late centre. -/
theorem centers (g : Star u v) (hf : Follows u v a f) (he : ¬ Settles u v f) :
    ∀ m, limit u a ≤ m → 5 ∣ m → f m = 0 :=
  fun _ h d => (permanent_if_wrong g hf (mt (test_one_heap g hf).mpr he) h d).1

theorem sparse (g : Star u v) (hf : Follows u v a f) (he : ¬ Settles u v f) :
    ∃ B C, Rare (mismatch u v) B C := by
  apply (failure_iff_rare g).mp
  rintro hp
  obtain ⟨t,ht⟩ := hp a
  exact he ⟨t,fun n hn => by rw [ht _ hf n hn]⟩

/-- The false flag counts guessed zeros, the true flag counts errors. -/
def observed (u v : Nat) (f : Nat → Nat) (errors : Bool) (n : Nat) :=
  if errors then
    if (f n = 0 ↔ value u v n = 0) then 0 else 1
  else if f n = 0 then 1 else 0

def template (u v : Nat) (errors : Bool) (n : Nat) : Nat :=
  if Alternative u n then 1
  else if errors && (n%5 == u || n%5 == v) then 1 else 0

def perTen (errors : Bool) := if errors then 7 else 3

theorem match_counts (g : Star u v) (hf : Follows u v a f) (he : ¬ Settles u v f)
    (h : Clean u v n) (ha : a+limit u a+12 ≤ n) (errors : Bool) :
    observed u v f errors n = template u v errors n := by
  have hx := local_pattern g hf (centers g hf he) h ha
  by_cases hl : Alternative u n
  · have ht := (hx.mpr hl)
    have h' := mt h.1.mp (disjoint g hl)
    cases errors <;> simp [observed,template,ht,h',hl]
  have ht := mt hx.mp hl
  cases errors <;> simp [observed,template,ht,hl,h.1,Ideal]
  split <;> split <;> omega

theorem thirty (g : Star u v) (errors : Bool) (n : Nat) :
    total (template u v errors) n 30 = 3*perTen errors := by
  have check : ∀ i : Fin 30, total (template u v errors) i.val 30 = 3*perTen errors := by
    rcases g with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> cases errors <;> decide +kernel
  have same (i : Nat) : template u v errors (n+i) = template u v errors (n%30+i) := by
    have he : Alternative u (n+i) ↔ Alternative u (n%30+i) := by
      unfold Alternative
      rw [show (n+i)%5 = (n%30+i)%5 by omega,show (n+i)%6 = (n%30+i)%6 by omega]
    simp only [template,he,show (n+i)%5 = (n%30+i)%5 by omega]
  have reduce (k t : Nat) : total (template u v errors) (n+t) k =
      total (template u v errors) (n%30+t) k := by
    induction k generalizing t with
    | zero => rfl
    | succ k ih => rw [total,total,same,Nat.add_assoc,Nat.add_assoc _ t 1,ih]
  exact (reduce 30 0).trans (check ⟨_,by omega⟩)

end IMark.Long.Wrong
