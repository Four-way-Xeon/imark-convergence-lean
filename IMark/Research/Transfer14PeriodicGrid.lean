import IMark.Research.PeriodicSync

/-!
# Finite quotient grids with periodic external inputs

A row has address 5i+j. The sixteen internal rows have 0 ≤ i,j < 4.
Every division from such a row uses the bit at the actual quotient on
the neighbouring row. Eight external rows supply the boundary values.
Their bits are arbitrary and are not asserted to be genuine game values.

The period at address 5i+j is 6480/(2^i·3^j). The final table slot
holds a second top trace for the very same blocking word.
-/

namespace IMark.Long.Rank.LocalGrid

abbrev Table := Nat → Nat

def period (r : Nat) := 6480 / (2^(r/5)*3^(r%5))
def Inner (r : Nat) : Prop := r/5 < 4 ∧ r%5 < 4
instance (r : Nat) : Decidable (Inner r) := by unfold Inner; infer_instance

def play (x : Table) (r n : Nat) : Bool := (x r).testBit (n%period r)
def alternate (x : Table) (n : Nat) : Bool := (x 24).testBit (n%6480)

def gate (x : Table) (r n : Nat) : Bool :=
  (n%2 == 0 && play x (r+5) (n/2)) || (n%3 == 0 && play x (r+1) (n/3))

def Repeats (p : Nat) (f : Nat → Bool) := ∀ n, f (n+p) = f n

def Hits (p : Nat) (f : Nat → Bool) :=
  ∀ r, r < 5 → ∃ n, n < p ∧ n%5 = r ∧ f n = true

/-- Synchronization here always refers to the Boolean zero layer. -/
structure Example (u v : Nat) (x : Table) : Prop where
  follows : ∀ r, Inner r → Tracks u v 0 (gate x r) (play x r)
  mixed : ∀ r, Inner r → Hits (period r) (play x r) ∧ Hits (period r) (gate x r)
  resets : ∀ r, Inner r → 0 < r → Sync u v 4000 (gate x r)
  other : Tracks u v 0 (gate x 0) (alternate x)
  other_hits : Hits 6480 (alternate x)
  split : ∀ j, play x 0 (6480*j) ≠ alternate x (6480*j)

variable {u v p r n : Nat} {B f : Nat → Bool} {x : Table}

theorem play_repeats (x : Table) (r : Nat) : Repeats (period r) (play x r) :=
  fun n => by simp [play]

theorem alt_repeats (x : Table) : Repeats 6480 (alternate x) :=
  fun n => by simp [alternate]

theorem periods (hr : Inner r) :
    0 < period r ∧ 5 ∣ period r ∧ period r = 2*period (r+5) ∧
    period r = 3*period (r+1) ∧ (0 < r → period r ≤ 3240) := by
  have all : ∀ k : Fin 19, Inner k.val →
      0 < period k.val ∧ 5 ∣ period k.val ∧ period k.val = 2*period (k.val+5) ∧
      period k.val = 3*period (k.val+1) ∧ (0 < k.val → period k.val ≤ 3240) := by
    decide +kernel
  exact all ⟨r,by unfold Inner at hr; omega⟩ hr

theorem gate_repeats (x : Table) (hr : Inner r) : Repeats (period r) (gate x r) := by
  obtain ⟨_,_,h₂,h₃,_⟩ := periods hr
  intro n
  unfold gate
  congr 1
  · rw [h₂,Nat.add_mul_mod_self_left,Nat.add_mul_div_left _ _ (by decide),play_repeats]
  rw [h₃,Nat.add_mul_mod_self_left,Nat.add_mul_div_left _ _ (by decide),play_repeats]

theorem Repeats.multiple (h : Repeats p f) (n k : Nat) : f (n+p*k) = f n := by
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.mul_succ,← Nat.add_assoc,h,ih]

theorem Repeats.mod (h : Repeats p f) (n : Nat) : f (n%p) = f n := by
  have t := h.multiple (n%p) (n/p)
  rwa [Nat.mod_add_div,eq_comm] at t

theorem Example.no_sync (e : Example u v x) : ¬ ∃ c, Sync u v c (gate x 0) := by
  rintro ⟨c,hc⟩
  exact e.split c (hc 0 _ _ (e.follows 0 (by decide)) e.other _ (by omega))

private def allAt (f : Nat → Bool) : Nat → Bool
  | 0 => true
  | n+1 => f n && allAt f n

private theorem all_iff : allAt f p = true ↔ ∀ i, i < p → f i = true := by
  induction p with
  | zero => simp [allAt]
  | succ p ih =>
    rw [allAt,Bool.and_eq_true,ih]
    constructor
    · rintro ⟨a,b⟩ i hi
      by_cases eq : i = p
      · exact eq.symm ▸ a
      exact b i (by omega)
    intro h
    exact ⟨h _ (by omega),fun i t => h i (by omega)⟩

private def visits (p : Nat) (f : Nat → Bool) : Bool :=
  allAt (fun r => !allAt (fun n => !(n%5 == r && f n)) p) 5

private theorem visits_ok (h : visits p f = true) : Hits p f := by
  intro r hr
  have t := all_iff.mp h r hr
  apply Classical.byContradiction
  intro no
  simp only [Bool.not_eq_true'] at t
  have y : allAt (fun n => !(n%5 == r && f n)) p = true := by
    apply all_iff.mpr
    intro n hn
    simp
    by_cases eq : n%5 = r
    · exact .inr (Bool.eq_false_iff.mpr (fun e => no ⟨n,hn,eq,e⟩))
    exact .inl eq
  rw [y] at t
  contradiction

def rule (u v p : Nat) (B f : Nat → Bool) : Bool :=
  allAt (fun i => f (i+v) == !(B (i+v) || f (i+v-u) || f i)) p

private theorem rule_ok (hp : 0 < p) (hv : u < v) (hb : Repeats p B) (hf : Repeats p f)
    (h : rule u v p B f = true) : Tracks u v 0 B f := by
  intro m hm
  induction m using Nat.strongRecOn with
  | ind m ih =>
    by_cases small : m < p+v
    · have a := all_iff.mp h (m-v) (by omega)
      rw [beq_iff_eq,Nat.sub_add_cancel (by omega)] at a
      exact a
    have old := ih (m-p) (by omega) (by omega)
    rw [show m = m-p+p by omega, hf, hb, show m-p+p-u = m-p-u+p by omega,
      show m-p+p-v = m-p-v+p by omega,hf,hf]
    exact old

def cell (u v : Nat) (x : Table) (r d : Nat) : Bool :=
  rule u v (period r) (gate x r) (play x r) &&
  visits (period r) (play x r) && visits (period r) (gate x r) &&
  (r == 0 || (decide (d ≤ 760) &&
    Periodic.ready u v (period r) d (fun n => [gate x r n])))

def second (u v : Nat) (x : Table) : Bool :=
  rule u v 6480 (gate x 0) (alternate x) && visits 6480 (alternate x) &&
    !(play x 0 0 == alternate x 0)

theorem sound (hu : 0 < u) (hv : u < v) (d : Nat → Nat)
    (cells : ∀ r, Inner r → cell u v x r (d r) = true)
    (other : second u v x = true) : Example u v x := by
  simp only [cell,second,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq,
    Bool.not_eq_true',beq_eq_false_iff_ne] at cells other
  refine ⟨?_,?_,?_,?_,visits_ok other.1.2,?_⟩
  · intro r hr
    exact rule_ok (periods hr).1 hv (gate_repeats x hr) (play_repeats x r) (cells r hr).1.1.1
  · intro r hr
    exact ⟨visits_ok (cells r hr).1.1.2,visits_ok (cells r hr).1.2⟩
  · intro r hr pos
    obtain ⟨le,ready⟩ := (cells r hr).2.resolve_left (by omega)
    have cap := (periods hr).2.2.2.2 pos
    have reset := Periodic.sync_of_ready (B := gate x r) hu hv (periods hr).1
      (Nat.le_refl _) (Nat.dvd_refl _) (fun m _ => by
        simp [(gate_repeats x hr).mod]) ready
    exact fun a p q h g m hm => reset a p q h g m (by omega)
  · exact rule_ok (by decide : 0 < 6480) hv (gate_repeats x (by decide : Inner 0))
      (alt_repeats x) other.1.1
  · intro j
    simpa [play,alternate,period] using other.2

theorem Hits.window (hp : 0 < p) (hd : 5 ∣ p) (rep : Repeats p f) (h : Hits p f)
    (a r : Nat) (hr : r < 5) :
    ∃ n, a ≤ n ∧ n < a+p ∧ n%5 = r ∧ f n = true := by
  obtain ⟨b,hb,res,z⟩ := h r hr
  let k := if a%p ≤ b then a/p else a/p+1
  have dv := Nat.div_add_mod a p
  have small := Nat.mod_lt a hp
  have span : a ≤ b+p*k ∧ b+p*k < a+p := by
    unfold k
    split
    · omega
    rw [Nat.mul_add,Nat.mul_one]
    omega
  have eq : (b+p*k)%5 = b%5 := by
    rw [Nat.add_mod,Nat.mod_eq_zero_of_dvd (Nat.dvd_mul_right_of_dvd hd k)]
    simp
  exact ⟨_,span.1,span.2,eq.trans res,(rep.multiple b k).trans z⟩

/-- Every phase sees both an actual zero and an actual blocked
nonzero in every complete period, including periods crossing time 0
in the cyclic interpretation. -/
def Both (p : Nat) (B f : Nat → Bool) : Prop :=
  ∀ a r, r < 5 → (∃ n, a ≤ n ∧ n < a+p ∧ n%5 = r ∧ f n = true) ∧
    ∃ n, a ≤ n ∧ n < a+p ∧ n%5 = r ∧ B n = true ∧ f n = false

private theorem both_of_hits (hp : 0 < p) (hd : 5 ∣ p)
    (hb : Repeats p B) (hf : Repeats p f) (b : Hits p B) (z : Hits p f)
    (rule : Tracks u v 0 B f) : Both p B f := by
  intro a r hr
  obtain ⟨n,l,h,rn,t⟩ := b.window hp hd hb a r hr
  refine ⟨z.window hp hd hf a r hr,n,l,h,rn,t,?_⟩
  have size := Nat.le_mul_of_pos_left v hp
  rw [← hf.multiple n v,rule _ (by omega),hb.multiple n v,t]
  rfl

theorem Example.both (e : Example u v x) (hr : Inner r) :
    Both (period r) (gate x r) (play x r) :=
  both_of_hits (periods hr).1 (periods hr).2.1 (gate_repeats x hr) (play_repeats x r)
    (e.mixed r hr).2 (e.mixed r hr).1 (e.follows r hr)

theorem Example.other_both (e : Example u v x) : Both 6480 (gate x 0) (alternate x) :=
  both_of_hits (by decide) (by decide) (gate_repeats x (by decide : Inner 0)) (alt_repeats x)
    (e.mixed 0 (by decide)).2 e.other_hits e.other

/-- A window of v equal bits would give equality forever. -/
theorem Example.permanent (e : Example u v x) (hu : 0 < u) (hv : u < v) (a : Nat) :
    ∃ m, a ≤ m ∧ m < a+v ∧ play x 0 m ≠ alternate x m := by
  apply Classical.byContradiction
  intro no
  have same (m : Nat) (hm : a ≤ m) : play x 0 m = alternate x m := by
    induction m using Nat.strongRecOn with
    | ind m ih =>
      by_cases early : m < a+v
      · exact Classical.byContradiction (fun ne => no ⟨m,hm,early,ne⟩)
      rw [e.follows 0 (by decide) _ (by omega),e.other _ (by omega),
        ih (m-u) (by omega) (by omega),ih (m-v) (by omega) (by omega)]
  exact e.split a (same _ (by omega))

end IMark.Long.Rank.LocalGrid
