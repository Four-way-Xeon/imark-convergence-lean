import IMark.Research.ProbeGenerator

/-!
# Selecting a covering table one column at a time

For each column we inspect the letters on the rows not yet hit. Repeated
bisection chooses a letter with at least the average frequency among all
q possible letters, even when q is not a power of two. A step leaves at
most a fraction (q−1)/q of the rows. Consequently the same counting
condition as in ProbeCover suffices, without enumerating q^n test words
or even allocating a list of q letters.

The input family itself can be very large. This replaces the search for
the table and does not resolve the quantifier over all starting heaps.
-/

namespace IMark.Driven.ProbeCover.Greedy

variable {q n i B H : Nat} {ys xs : List Nat} {f : Nat → Nat → Nat}

private theorem split_count (p : Nat → Bool) (ys : List Nat) :
    (ys.filter p).length + (ys.filter (fun y => !(p y))).length = ys.length := by
  induction ys with
  | nil => rfl
  | cons x ys ih =>
    cases h : p x <;> simp only [List.filter_cons,h,Bool.not_true,Bool.not_false,ite_true,
      Bool.false_eq_true,ite_false,List.length_cons] <;> omega

/-- Halve the current alphabet and keep a half whose share of the
remaining rows is at least its share of the alphabet. -/
def pick (lo q : Nat) (ys : List Nat) : Nat :=
  if q ≤ 1 then lo else
    let w := q / 2
    let left := ys.filter (fun x => decide (x < lo+w))
    if ys.length*w ≤ left.length*q then pick lo w left
    else pick (lo+w) (q-w) (ys.filter fun x => !decide (x < lo+w))
termination_by q
decreasing_by all_goals omega

private theorem transfer {a b w m s : Nat} (hw : 0 < w)
    (h₁ : a*w ≤ b*m) (h₂ : b ≤ s*w) : a ≤ s*m := by
  apply Nat.le_of_mul_le_mul_right _ hw
  rw [show s*m*w = s*w*m by ac_rfl]
  exact Nat.le_trans h₁ (Nat.mul_le_mul_right _ h₂)

theorem pick_spec (hq : 0 < q) (lo : Nat) (h : ∀ y ∈ ys, lo ≤ y ∧ y < lo+q) :
    let v := pick lo q ys
    (lo ≤ v ∧ v < lo+q) ∧ ys.length ≤ ys.count v * q := by
  induction q using Nat.strongRecOn generalizing lo ys with
  | ind q ih =>
    rw [pick]
    by_cases base : q ≤ 1
    · rw [ite_eq_left base]
      have all : ys.count lo = ys.length := List.count_eq_length.mpr fun y hy => by
        have := h y hy
        omega
      simp [show q = 1 by omega,all]
    rw [ite_eq_right base]
    let w := q/2
    have hw : 0 < w ∧ w < q := by unfold w; omega
    let p := fun x => decide (x < lo+w)
    let left := ys.filter p
    let right := ys.filter fun x => !(p x)
    by_cases hit : ys.length*w ≤ left.length*q
    · rw [ite_eq_left hit]
      have smaller (y) (hy : y ∈ left) : lo ≤ y ∧ y < lo+w := by
        obtain ⟨mem,ok⟩ := List.mem_filter.mp hy
        exact ⟨(h _ mem).1,of_decide_eq_true ok⟩
      obtain ⟨bounds,win⟩ := ih w hw.2 hw.1 lo smaller
      have eq : left.count (pick lo w left) = ys.count (pick lo w left) :=
        List.count_filter (decide_eq_true bounds.2)
      rw [eq] at win
      exact ⟨⟨bounds.1,by change pick lo w left < lo+q; omega⟩,transfer hw.1 hit win⟩
    rw [ite_eq_right hit]
    have other : ys.length*(q-w) ≤ right.length*q := by
      have total : left.length + right.length = ys.length := split_count p ys
      have mul := congrArg (· * q) total
      rw [Nat.add_mul] at mul
      rw [Nat.mul_sub]
      omega
    have smaller (y) (hy : y ∈ right) : lo+w ≤ y ∧ y < lo+w+(q-w) := by
      obtain ⟨mem,ok⟩ := List.mem_filter.mp hy
      have := h y mem
      simp [p] at ok
      omega
    obtain ⟨bounds,win⟩ := ih (q-w) (by omega) (by omega) (lo+w) smaller
    have eq : right.count (pick (lo+w) (q-w) right) = ys.count (pick (lo+w) (q-w) right) :=
      List.count_filter (by simp [p,bounds.1])
    rw [eq] at win
    refine ⟨?_,transfer (by omega) other win⟩
    change lo ≤ pick (lo+w) (q-w) right ∧ pick (lo+w) (q-w) right < lo+q
    omega

/-- Select a letter at the current column from the still uncovered rows. -/
def choice (q : Nat) (f : Nat → Nat → Nat) (i : Nat) (xs : List Nat) :=
  pick 0 q (xs.map fun x => f x i)

/-- Delete precisely the rows hit at the current column. -/
def keep (f : Nat → Nat → Nat) (i : Nat) (xs : List Nat) (v : Nat) :=
  xs.filter fun x => !(f x i == v)

theorem shrink (hq : 0 < q) (valid : ∀ x i, f x i < q) (i : Nat) (xs : List Nat) :
    let v := choice q f i xs
    v < q ∧ (keep f i xs v).length * q ≤ xs.length * (q-1) := by
  let ys := xs.map fun x => f x i
  let v := choice q f i xs
  have letters : ∀ y ∈ ys, 0 ≤ y ∧ y < 0+q := by
    intro y hy
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp hy
    exact ⟨Nat.zero_le _,by simpa using valid x i⟩
  obtain ⟨bounds,win⟩ := pick_spec hq 0 letters
  change ys.length ≤ ys.count v * q at win
  have total : ys.count v + (keep f i xs v).length = xs.length := by
    rw [List.count_eq_length_filter,List.filter_map,List.length_map]
    exact split_count (fun x => f x i == v) xs
  have mul := congrArg (· * q) total
  rw [Nat.add_mul] at mul
  rw [List.length_map] at win
  refine ⟨by simpa [v,choice,ys] using bounds.2,?_⟩
  change (keep f i xs v).length * q ≤ xs.length * (q-1)
  rw [Nat.mul_sub,Nat.mul_one]
  omega

private theorem next_bound {a b : Nat} (cut : b*q ≤ a*(q-1))
    (h : a*(q-1)^(n+1) < q^(n+1)) : b*(q-1)^n < q^n := by
  apply Nat.lt_of_mul_lt_mul_right (a := q)
  calc
    _ = (b*q)*(q-1)^n := by ac_rfl
    _ ≤ a*(q-1)*(q-1)^n := Nat.mul_le_mul_right _ cut
    _ = a*(q-1)^(n+1) := by rw [Nat.pow_succ']; ac_rfl
    _ < q^n*q := by rwa [Nat.pow_succ q] at h

/-- The output has at most n entries. Once all rows have been hit, the
unused slots are filled with zero implicitly. -/
def word (q : Nat) (f : Nat → Nat → Nat) (xs : List Nat) (i : Nat) : Nat → List Nat
  | 0 => []
  | n+1 =>
    if xs.isEmpty then [] else
      let v := choice q f i xs
      v :: word q f (keep f i xs v) (i+1) n

def read (w : List Nat) (j : Nat) : Nat := w[j]?.getD 0

theorem covers (hq : 0 < q) (valid : ∀ x i, f x i < q)
    (bound : xs.length*(q-1)^n < q^n) (i : Nat) :
    ∀ x ∈ xs, ∃ j < n, read (word q f xs i n) j = f x (i+j) := by
  induction n generalizing xs i with
  | zero =>
    simp only [Nat.pow_zero,Nat.mul_one] at bound
    have emp := List.length_eq_zero_iff.mp (by omega : xs.length = 0)
    simp [emp]
  | succ n ih =>
    intro x hx
    have nonempty : xs.isEmpty = false := by
      cases xs <;> simp_all
    rw [word,nonempty]
    let v := choice q f i xs
    by_cases hit : f x i = v
    · exact ⟨0,by omega,by simp [read,hit,v]⟩
    have mem : x ∈ keep f i xs v := List.mem_filter.mpr ⟨hx,by simp [hit]⟩
    have step := (shrink hq valid i xs).2
    obtain ⟨j,hj,eq⟩ := ih (next_bound step bound) (i+1) x mem
    refine ⟨j+1,by omega,?_⟩
    rw [show i+(j+1) = i+1+j by omega]
    simpa [read] using eq

/-- A short run illustrating early completion and the implicit zero suffix. -/
example : word 3 (fun x _ => x%3) (List.range 6) 0 5 = [0,1,2] := by decide +kernel

/-- Apply the selection to blocks of H consecutive entries, then unpack
one digit per restart. The resulting table repeats every H*n starts. -/
def schedule (q B H n : Nat) (f : Nat → Nat → Nat) : Nat → Nat :=
  let groups := fun x j => block q (fun i => f x (j*H+i)) H
  let w := word (q^H) groups (List.range B) 0 n
  fun i => letter q (read w ((i/H)%n)) (i%H)

theorem schedule_ok (hq : 0 < q) (hH : 0 < H) (bound : B*(q^H-1)^n < (q^H)^n)
    (valid : ∀ x i, f x i < q) :
    let table := schedule q B H n f
    (∀ i, table i < q) ∧ Periodic table (H*n) ∧
      ∀ x < B, ∃ b, b+H ≤ H*n ∧ ∀ i < H, table (b+i) = f x (b+i) := by
  let groups := fun x j => block q (fun i => f x (j*H+i)) H
  have ok : ∀ x i, groups x i < q^H :=
    fun x i => block_lt (f := fun t => f x (i*H+t)) (fun _ => valid x _) _
  have hit := covers (xs := List.range B) (n := n) (Nat.pow_pos hq) ok
    (by rwa [List.length_range]) 0
  refine ⟨fun _ => letter_lt hq _ _,?_,?_⟩
  · intro i
    unfold schedule
    rw [Nat.add_mul_div_left _ _ hH,Nat.add_mod_right,Nat.add_mul_mod_self_left]
  intro x hx
  obtain ⟨j,hj,e⟩ := hit x (List.mem_range.mpr hx)
  rw [Nat.zero_add] at e
  refine ⟨j*H,?_,?_⟩
  · rw [← Nat.succ_mul,Nat.mul_comm H]
    exact Nat.mul_le_mul_right _ hj
  intro i hi
  unfold schedule
  rw [Nat.add_comm (j*H),Nat.add_mul_div_right _ _ hH,Nat.div_eq_of_lt hi,
    Nat.zero_add,Nat.mod_eq_of_lt hj,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt hi,e,Nat.add_comm i]
  exact letter_block (f := fun t => f x (j*H+t)) (fun _ => valid x _) _ hi

end IMark.Driven.ProbeCover.Greedy

namespace IMark.Driven.Rules

open ProbeCover ProbeDecoder

/-- A periodic table with freely chosen depth and number of slots. -/
def greedyAt (R : Rules) (H k n : Nat) :=
  Greedy.schedule R.testSize (capacity R k) H n (candidate R k)

/-- The only size requirements are that the records span a period and
the count of missed words is strictly below the number of candidates. -/
theorem greedyAt_ok (R : Rules) {H k n : Nat} (wide : R.w ≤ H)
    (hn : 0 < n) (space : H*n ≤ 2^k)
    (count : capacity R k * (R.testSize^H-1)^n < (R.testSize^H)^n) :
    R.Plan H (H*n) (R.greedyAt H k n) := by
  let P := H*n
  have hq := Nat.mul_pos R.pairSize_pos R.radix_pos
  have hH := Nat.lt_of_lt_of_le R.positive wide
  have hw := Nat.le_trans wide (Nat.le_trans (Nat.le_mul_of_pos_right H hn) space)
  obtain ⟨valid,period,hit⟩ := Greedy.schedule_ok hq hH count (candidate_lt R k)
  have hp : 0 < P := Nat.mul_pos hH hn
  refine ⟨wide,hp,period,valid,?_⟩
  intro a f g hf hg b p hplay
  obtain ⟨z,_,start,finish⟩ := aligned hp a
  let d := P*z-a
  have eq : a+d = P*z := by unfold d; omega
  obtain ⟨x,hx,pattern⟩ := ProbeDecoder.covers hw (hf.later start) (hg.later start)
    (hplay.later (Nat.le_add_right b d))
  obtain ⟨c,hc,matchAt⟩ := hit x hx
  change c+H ≤ P at hc
  change ∃ i, i+H ≤ 2*P ∧ _
  refine ⟨d+c,by omega,?_⟩
  intro j hj
  have size : P ≤ 2^k := space
  have pat := pattern (c+j) (by omega)
  have per : Periodic (R.greedyAt H k n) P := period
  rw [show a+(d+c)+j = P*z+(c+j) by omega,show b+(d+c)+j=b+d+(c+j) by omega,
    per.repeat z (c+j)]
  exact (matchAt j hj).trans pat

end IMark.Driven.Rules
