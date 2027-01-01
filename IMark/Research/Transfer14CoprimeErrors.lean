import IMark.Research.Transfer14Coprime
import IMark.Research.SmoothStride

/-!
# Positive error density or repeated changes on a zero digit

Take an arbitrary predictor f. If f predicts zero at a genuine zero
of the game, then at the double (or triple) it must change its answer
or make an error. Both endpoints belong to the same progression.
Different genuine zeros give disjoint pairs, so the finite-prefix
bound on losing multiples also bounds the sum of the two counts.
-/

namespace IMark.Long.CoprimeSteps

open Rank (Star)
open Complexity

variable {u v D b k N : Nat} {f : Nat → Nat}

def Error (u v : Nat) (f : Nat → Nat) (x : Nat) : Prop :=
  ¬ (f x = 0 ↔ value u v x = 0)

def Exit (b : Nat) (f : Nat → Nat) (x : Nat) : Prop := f x = 0 ∧ f (b*x) ≠ 0

instance : DecidablePred (Error u v f) := fun _ => by unfold Error; infer_instance
instance : DecidablePred (Exit b f) := fun _ => by unfold Exit; infer_instance

private def charge (D b : Nat) (f : Nat → Nat) (n : Nat) : Bool × Nat :=
  if f (D*n) = 0 then
    if f (D*(b*n)) = 0 then (false,b*n) else (true,n)
  else (false,n)

private theorem assign {n : Nat} (hd : 0 < D) (hb : b = 2 ∨ b = 3)
    (hn : 0 < n) (z : value u v (D*n) = 0) :
    let p := charge D b f n
    0 < p.2 ∧
    (if value u v (D*p.2) = 0 then p.2 else p.2/b) = n ∧
    ((p.1 = false ∧ p.2 ≤ b*n ∧ Error u v f (D*p.2)) ∨
      (p.1 = true ∧ p.2 = n ∧ Exit b f (D*p.2))) := by
  have p : 0 < b := by omega
  have no : value u v (D*(b*n)) ≠ 0 := by
    rw [Nat.mul_left_comm]
    exact fun h => Tracks.quotient_ne hb (Nat.mul_pos hd hn) h z
  have le : n ≤ b*n := Nat.le_mul_of_pos_left _ p
  unfold charge
  split
  · next e =>
    split
    · next t =>
      simp only [ite_eq_right no,Nat.mul_div_cancel_left _ p]
      exact ⟨Nat.mul_pos p hn,trivial,Or.inl ⟨trivial,Nat.le_refl _,fun ok => no (ok.mp t)⟩⟩
    · next t =>
      exact ⟨hn,ite_eq_left z,Or.inr ⟨rfl,rfl,e,by rwa [Nat.mul_left_comm]⟩⟩
  · next e =>
    exact ⟨hn,ite_eq_left z,Or.inl ⟨rfl,le,fun ok => e (ok.mpr z)⟩⟩

/-- No regularity of the predictor is assumed. Errors concern just
the zero/nonzero distinction. -/
theorem errors_or_exits (g : Star u v) (hd : ¬ 5 ∣ D) (hb : b = 2 ∨ b = 3)
    (f : Nat → Nat) (N : Nat) :
    N/(b*(15*cap D)) ≤ ShiftCover.count (Error u v f) D N +
      ShiftCover.count (Exit b f) D (N/b) := by
  rw [← Nat.div_div_eq_div_mul]
  apply Nat.le_trans (count g hd (N/b))
  let L := (List.range (N/b+1)).filter fun n => decide (0 < n ∧ value u v (D*n) = 0)
  let A := (List.range (N+1)).filter fun n => decide (0 < n ∧ Error u v f (D*n))
  let B := (List.range (N/b+1)).filter fun n => decide (0 < n ∧ Exit b f (D*n))
  have info {i : Nat} (h : i ∈ L) : i ≤ N/b ∧ 0 < i ∧ value u v (D*i) = 0 := by
    obtain ⟨a,m⟩ := List.mem_filter.mp h
    exact ⟨Nat.le_of_lt_succ (List.mem_range.mp a),of_decide_eq_true m⟩
  have pos : 0 < D := by omega
  have nd : (L.map (charge D b f)).Nodup := by
    rw [List.nodup_iff_pairwise_ne,List.pairwise_map]
    have base : L.Pairwise (· ≠ ·) :=
      List.Pairwise.filter _ (List.nodup_iff_pairwise_ne.mp List.nodup_range)
    apply List.Pairwise.imp_of_mem _ base
    intro i j hi hj ne eq
    have left := (assign (f := f) pos hb (info hi).2.1 (info hi).2.2).2.1
    have right := (assign (f := f) pos hb (info hj).2.1 (info hj).2.2).2.1
    rw [eq] at left
    exact ne (left.symm.trans right)
  have sub : L.map (charge D b f) ⊆
      A.map (fun n => (false,n)) ++ B.map (fun n => (true,n)) := by
    intro p hp
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hp
    obtain ⟨le,pi,z⟩ := info hi
    obtain ⟨pn,_,fate⟩ := assign (f := f) pos hb pi z
    rw [List.mem_append]
    rcases fate with ⟨e,r,t⟩|⟨e,r,t⟩
    · have lim := Nat.le_trans (Nat.le_trans r (Nat.mul_le_mul_left _ le)) (Nat.mul_div_le N b)
      exact Or.inl (List.mem_map.mpr ⟨_,List.mem_filter.mpr
        ⟨List.mem_range.mpr (by omega),decide_eq_true ⟨pn,t⟩⟩,by rw [← e]⟩)
    exact Or.inr (List.mem_map.mpr ⟨_,List.mem_filter.mpr
      ⟨List.mem_range.mpr (by omega),decide_eq_true ⟨pn,t⟩⟩,by rw [← e]⟩)
  simpa only [ShiftCover.count,A,B,L,List.length_map,List.length_append]
    using nd.length_le_of_subset sub

/-- It suffices for a predictor never to change a zero answer to a
nonzero one beyond some depth. The depth may depend on the prefix. -/
def Settles (b : Nat) (f : Nat → Nat) : Prop :=
  ∀ x, 0 < x → ∃ K, ∀ i, K ≤ i → ¬ Exit b f (b^i*x)

private theorem common (M : DigitMachine b N f) (hb : 1 < b) (s : Settles b f) :
    ∃ K, ∀ x, 0 < x → ¬ Exit b f (b^K*x) := by
  have all (n : Nat) : ∃ K, ∀ i, K ≤ i → ∀ x, 0 < x → (M.state x).val < n →
      ¬ Exit b f (b^i*x) := by
    induction n with
    | zero => exact ⟨0,fun _ _ _ _ m => False.elim (by omega)⟩
    | succ n ih =>
      obtain ⟨K,p⟩ := ih
      by_cases occupied : ∃ y, 0 < y ∧ (M.state y).val = n
      · obtain ⟨y,hy,ey⟩ := occupied
        obtain ⟨L,q⟩ := s y hy
        refine ⟨K+L,?_⟩
        intro i hi x hx e
        by_cases last : (M.state x).val = n
        · have same (t : Nat) : f (b^t*x) = f (b^t*y) := by
            have := M.aligned_blocks (k := t) hb hx hy (Fin.ext (last.trans ey.symm))
              (Nat.pow_pos (by omega : 0 < b))
            simpa using this
          have scale (u : Nat) : b*(b^i*u) = b^(i+1)*u := by rw [Nat.pow_succ',Nat.mul_assoc]
          have z := q i (by omega)
          unfold Exit at z ⊢
          rw [scale] at z
          rwa [scale,same,same]
        exact p _ (by omega) _ hx (by omega)
      refine ⟨K,?_⟩
      intro i hi x hx e
      have ne : (M.state x).val ≠ n := fun z => occupied ⟨x,hx,z⟩
      exact p _ hi _ hx (by omega)
  obtain ⟨K,h⟩ := all N
  exact ⟨K,fun x hx => h K (Nat.le_refl _) x hx (M.state x).isLt⟩

private theorem subsequence (P : Nat → Prop) [DecidablePred P] {e : Nat}
    (he : 0 < e) (D N : Nat) :
    ShiftCover.count P (D*e) (N/e) ≤ ShiftCover.count P D N := by
  let L := (List.range (N/e+1)).filter fun n => decide (0 < n ∧ P (D*e*n))
  have nd : (L.map (e*·)).Nodup := by
    rw [List.nodup_iff_pairwise_ne,List.pairwise_map]
    have base : L.Pairwise (· ≠ ·) :=
      List.Pairwise.filter _ (List.nodup_iff_pairwise_ne.mp List.nodup_range)
    exact base.imp (fun ne h => ne (Nat.eq_of_mul_eq_mul_left he h))
  have sub : L.map (e*·) ⊆ (List.range (N+1)).filter fun n => decide (0 < n ∧ P (D*n)) := by
    intro y h
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp h
    obtain ⟨hi,q⟩ := List.mem_filter.mp hi
    obtain ⟨a,b⟩ := of_decide_eq_true q
    have lim := Nat.le_trans
      (Nat.mul_le_mul_left e (Nat.le_of_lt_succ (List.mem_range.mp hi))) (Nat.mul_div_le N e)
    exact List.mem_filter.mpr ⟨List.mem_range.mpr (by omega),
      decide_eq_true ⟨Nat.mul_pos he a,by rwa [← Nat.mul_assoc]⟩⟩
  simpa only [ShiftCover.count,L,List.length_map] using nd.length_le_of_subset sub

/-- A machine whose prediction settles separately on each chain of
zero digits has positive lower error density on every progression
of multiples with step prime to five. The same K works for all D. -/
theorem machine_errors (g : Star u v) (hb : b = 2 ∨ b = 3)
    (M : DigitMachine b N f) (s : Settles b f) :
    ∃ K, ∀ D, ¬ 5 ∣ D → ∀ L,
      L/(b^K*(b*(15*cap (D*b^K)))) ≤ ShiftCover.count (Error u v f) D L := by
  obtain ⟨K,h⟩ := common M (by omega) s
  have pb : 0 < b^K := Nat.pow_pos (by omega)
  have cp : Nat.Coprime 5 b := by rcases hb with rfl|rfl <;> decide
  refine ⟨K,?_⟩
  intro D hd L
  have nd : ¬ 5 ∣ D*b^K := fun e => hd ((cp.pow_right K).dvd_of_dvd_mul_right e)
  have no : ShiftCover.count (Exit b f) (D*b^K) (L/b^K/b) = 0 := by
    unfold ShiftCover.count
    have nil : ∀ x, 0 < x → ¬ Exit b f (D*b^K*x) := by
      intro x hx
      rw [Nat.mul_assoc,Nat.mul_left_comm]
      exact h _ (Nat.mul_pos (by omega) hx)
    have none (x : Nat) : decide (0 < x ∧ Exit b f (D*b^K*x)) = false :=
      decide_eq_false (fun p => nil x p.1 p.2)
    simp [none]
  have estimate := errors_or_exits g nd hb f (L/b^K)
  rw [no,Nat.add_zero,Nat.div_div_eq_div_mul] at estimate
  exact Nat.le_trans estimate (subsequence _ pb D L)

theorem not_settled (g : Star u v) (hb : b = 2 ∨ b = 3)
    (M : DigitMachine b N f) (reads : ∀ n, value u v n = 0 ↔ f n = 0) :
    ¬ Settles b f := by
  intro s
  obtain ⟨K,h⟩ := machine_errors g hb M s
  let L := b^K*(b*(15*cap (1*b^K)))
  have hb' : 0 < b := by omega
  have p : 0 < L := Nat.mul_pos (Nat.pow_pos hb') (Nat.mul_pos hb'
    (Nat.mul_pos (by decide) (Nat.mul_pos (by decide) (Nat.pow_pos (by unfold radius; omega)))))
  have z := h 1 (by decide) L
  change L/L ≤ _ at z
  have empty (l : List Nat) : (l.filter fun _ => false) = [] := by
    induction l with
    | nil => rfl
    | cons _ _ ih => simp [ih]
  simp [Nat.div_self p,ShiftCover.count,Error,reads,empty] at z

/-- An exact recognizer yields many genuinely infinite chains with
one common exponent step, even in bases other than two or three. -/
theorem chains (g : Star u v) (hb : 1 < b) (unit : ¬ 5 ∣ b)
    (M : DigitMachine b N f) (reads : ∀ n, value u v n = 0 ↔ f n = 0) :
    ∃ e, 0 < e ∧ ∀ D, ¬ 5 ∣ D → ∀ L,
      ∃ xs : List Nat, xs.Nodup ∧ L/(15*cap (b^e*D)) ≤ xs.length ∧
        ∀ n, n ∈ xs → 0 < n ∧ n ≤ L ∧ ∀ k, 0 < k →
          value u v ((b^e)^k*(D*n)) = 0 := by
  obtain ⟨e,pe,step⟩ := SmoothPrefix.Stride.exists_power M hb reads
  have cp : Nat.Coprime 5 b := by
    unfold Nat.Coprime
    rw [Nat.gcd_rec]
    rcases (show b%5 = 1 ∨ b%5 = 2 ∨ b%5 = 3 ∨ b%5 = 4 by omega)
      with r|r|r|r <;> rw [r] <;> decide
  refine ⟨e,pe,?_⟩
  intro D hd L
  have nd : ¬ 5 ∣ b^e*D := fun h => hd ((cp.pow_right e).dvd_of_dvd_mul_left h)
  let xs := (List.range (L+1)).filter (fun n => decide (0 < n ∧ value u v (b^e*D*n) = 0))
  refine ⟨xs,?_,count g nd L,?_⟩
  · rw [List.nodup_iff_pairwise_ne]
    exact List.Pairwise.filter _ (List.nodup_iff_pairwise_ne.mp List.nodup_range)
  intro n hn
  obtain ⟨hi,yes⟩ := List.mem_filter.mp hn
  obtain ⟨a,z⟩ := of_decide_eq_true yes
  refine ⟨a,Nat.le_of_lt_succ (List.mem_range.mp hi),?_⟩
  intro k hk
  exact (step k hk (D*n)).1.mpr (by rwa [← Nat.mul_assoc])

end IMark.Long.CoprimeSteps
