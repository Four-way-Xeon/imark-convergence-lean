import IMark.Research.Transfer14PeriodicGrid
import IMark.Research.RankCuts

/-!
# Two complete progressions can coexist with local synchronization

As in Transfer14PeriodicGrid the eight exterior rows are free inputs.
Now every one of the sixteen interior rows synchronizes. The top row
is always zero at multiples of five. Its half row is always zero at
residue u modulo five. Every other residue allowed by the immediate
move exclusions occurs in each period.

This example separates finite-grid synchronization from any assertion
that all individual residues return. It does not decide whether such
a configuration can extend to further rows of the actual game.
-/

namespace IMark.Long.Rank.LocalGrid.Paired

def full (u r j : Nat) : Bool :=
  (r == 0 && j == 0) || (r == 5 && j == u)

/-- The two full lanes erase their subtraction neighbours and the
corresponding residues on their two parents. -/
def missing (u r j : Nat) : Bool :=
  (r == 0 && (j == u || j == 5-u)) ||
  (r == 5 && (j == 0 || j == (2*u)%5)) ||
  (r == 1 && j == 0) || (r == 10 && j == (3*u)%5) || (r == 6 && j == (2*u)%5)

def Occurs (x : Table) (r j : Nat) : Prop :=
  ∃ n, n%5 = j ∧ play x r n = true

def Always (x : Table) (r j : Nat) : Prop :=
  ∀ n, n%5 = j → play x r n = true

structure Model (u v : Nat) (x : Table) : Prop where
  plays : ∀ r, Inner r → Tracks u v 0 (gate x r) (play x r)
  resets : ∀ r, Inner r → Sync u v 6700 (gate x r)
  support : ∀ r, Inner r → ∀ j, j < 5 → (Occurs x r j ↔ missing u r j = false)
  complete : ∀ r, Inner r → ∀ j, j < 5 → (Always x r j ↔ full u r j = true)

variable {u v r j n : Nat} {x : Table}

private def scan (f : Nat → Bool) : Nat → Bool
  | 0 => true
  | n+1 => f n && scan f n

private theorem scan_iff {f : Nat → Bool} :
    scan f n = true ↔ ∀ m, m < n → f m = true := by
  induction n with
  | zero => simp [scan]
  | succ n ih =>
    rw [scan,Bool.and_eq_true,ih]
    constructor
    · rintro ⟨a,b⟩ i hi
      by_cases eq : i = n
      · exact eq.symm ▸ a
      exact b i (by omega)
    intro h
    exact ⟨h _ (by omega),fun i t => h i (by omega)⟩

private def sample (x : Table) (r j : Nat) (b : Bool) :=
  !scan (fun n => !(n%5 == j && play x r n == b)) (period r)

private theorem sample_iff {b : Bool} (hr : Inner r) :
    sample x r j b = true ↔ ∃ n, n%5 = j ∧ play x r n = b := by
  unfold sample
  rw [Bool.not_eq_true',← Bool.not_eq_true,scan_iff]
  constructor
  · intro no
    apply Classical.byContradiction
    intro bad
    apply no
    intro n _
    simp only [Bool.not_eq_true',Bool.and_eq_false_iff,beq_eq_false_iff_ne]
    by_cases eq : n%5 = j
    · exact .inr (fun e => bad ⟨n,eq,e⟩)
    exact .inl eq
  rintro ⟨n,e,h⟩ no
  have a := no (n%period r) (Nat.mod_lt _ (periods hr).1)
  rw [(play_repeats x r).mod,Nat.mod_mod_of_dvd _ (periods hr).2.1,e,h] at a
  simp at a

def test (u v : Nat) (x : Table) (r d : Nat) : Bool :=
  scan (fun i => play x r (i+v) ==
    !(gate x r (i+v) || play x r (i+v-u) || play x r i)) (period r) &&
  scan (fun j =>
    (sample x r j true == !missing u r j) && (sample x r j false == !full u r j)) 5 &&
  decide (d ≤ 220) && Periodic.ready u v (period r) d (fun n => [gate x r n])

theorem sound (hu : 0 < u) (hv : u < v) (d : Nat → Nat)
    (h : ∀ r, Inner r → test u v x r (d r) = true) : Model u v x := by
  simp only [test,Bool.and_eq_true,scan_iff,beq_iff_eq,decide_eq_true_eq] at h
  constructor
  · intro r hr m hm
    have p := (periods hr).1
    induction m using Nat.strongRecOn with
    | ind m ih =>
      by_cases small : m < period r+v
      · have a := (h r hr).1.1.1 (m-v) (by omega)
        rwa [Nat.sub_add_cancel (by omega)] at a
      have old := ih (m-period r) (by omega) (by omega)
      rw [show m = m-period r+period r by omega,play_repeats,gate_repeats x hr,
        show m-period r+period r-u = m-period r-u+period r by omega,
        show m-period r+period r-v = m-period r-v+period r by omega,
        play_repeats,play_repeats]
      exact old
  · intro r hr
    have cap : period r ≤ 6480 := Nat.div_le_self _ _
    have le := (h r hr).1.2
    have reset := Periodic.sync_of_ready (B := gate x r) hu hv (periods hr).1
      (Nat.le_refl _) (Nat.dvd_refl _) (fun m _ => by
        simp [(gate_repeats x hr).mod]) (h r hr).2
    exact fun a p q f g m hm => reset a p q f g m (by omega)
  · intro r hr j hj
    unfold Occurs
    rw [← sample_iff hr,((h r hr).1.1.2 j hj).1,Bool.not_eq_true']
  · intro r hr j hj
    have eq : ¬ Always x r j ↔ ∃ n, n%5 = j ∧ play x r n = false := by
      simp [Always]
    rw [← Classical.not_not (a := Always x r j),eq,← sample_iff hr,
      ((h r hr).1.1.2 j hj).2]
    simp

theorem Model.pair (h : Model u v x) (g : Star u v) (hr : Inner r) (j : Nat) :
    Occurs x r (j%5) ∨ Occurs x r ((j+u)%5) := by
  rw [h.support r hr _ (by omega),h.support r hr _ (by omega)]
  have all : ∀ i : Fin 19, ∀ k : Fin 5, missing u i k = false ∨
      missing u i ((k.val+u)%5) = false := by
    rcases g with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide +kernel
  have t := all ⟨r,by unfold Inner at hr; omega⟩ ⟨j%5,by omega⟩
  change missing u r (j%5) = false ∨ missing u r ((j%5+u)%5) = false at t
  rwa [show (j%5+u)%5 = (j+u)%5 by omega] at t

end IMark.Long.Rank.LocalGrid.Paired
