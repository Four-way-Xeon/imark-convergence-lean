import IMark.Research.RankLayers

/-!
# A finite sufficient condition for synchronizing a Boolean layer

The true blocking sequence need not be periodic. It suffices to give
a periodic list of allowed bits that contains every sufficiently late
blocking bit. The certificate starts from unknown pairs and propagates
what can be established about both traces for all allowed choices.
-/

namespace IMark.Long.Rank.Periodic

variable {u v P t d a b : Nat} {p q B : Nat → Bool} {L : Nat → List Bool}

private inductive Status where
  | unknown | off | on | same
deriving DecidableEq

private def Covers (s : Status) (x y : Bool) : Prop :=
  match s with
  | .unknown => True
  | .off => x = false ∧ y = false
  | .on => x = true ∧ y = true
  | .same => x = y

private theorem Covers.eq {s : Status} {x y : Bool} (h : Covers s x y)
    (hs : s ≠ .unknown) : x = y := by
  cases s <;> simp_all [Covers]

/-- The two traces see the same letter, even when its value is unknown. -/
private def step (bs : List Bool) (x y : Status) : Status :=
  if x = .on ∨ y = .on ∨ bs.all id = true then .off
  else if x = .off ∧ y = .off ∧ bs.all Bool.not = true then .on
  else if x = .unknown ∨ y = .unknown then .unknown
  else .same

private theorem step_sound {bs : List Bool} {d p q r s : Bool} {x y : Status}
    (hd : d ∈ bs) (hx : Covers x p q) (hy : Covers y r s) :
    Covers (step bs x y) (!(d || p || r)) (!(d || q || s)) := by
  unfold step
  split
  · rename_i he
    rcases he with rfl | rfl | he
    · simp [Covers] at hx
      simp [Covers, hx]
    · simp [Covers] at hy
      simp [Covers, hy]
    · have h : d = true := List.all_eq_true.mp he d hd
      simp [Covers, h]
  split
  · rename_i he
    obtain ⟨rfl, rfl, he⟩ := he
    have h : (!d) = true := List.all_eq_true.mp he d hd
    simp [Covers] at hx hy h
    simp [Covers, hx, hy, h]
  split
  · trivial
  rename_i he
  rw [hx.eq (fun h => he (Or.inl h)), hy.eq (fun h => he (Or.inr h))]
  rfl

private def read (xs : List Status) (i : Nat) := xs[i]?.getD .unknown

private theorem read_cons (s : Status) (xs : List Status) (i : Nat) :
    read (s :: xs) (i+1) = read xs i := rfl

/-- Store the newest position first. Only the initial window is seeded. -/
private def trace (u v P : Nat) (L : Nat → List Bool) : Nat → List Status
  | 0 => []
  | t+1 =>
    let xs := trace u v P L t
    let z := if t < v then Status.unknown
      else step (L (t%P)) (read xs (u-1)) (read xs (v-1))
    z :: xs

/-- The final window of length `v` must exclude unknown pairs. -/
def ready (u v P d : Nat) (L : Nat → List Bool) : Bool :=
  (List.range v).all fun i => decide (read (trace u v P L (d+v)) i ≠ .unknown)

private theorem trace_sound (hu : 0 < u) (hv : u < v)
    (ha : a ≤ b) (hd : P ∣ b) (hl : ∀ m, b ≤ m → B m ∈ L (m%P))
    (hp : Tracks u v a B p)
    (hq : Tracks u v a B q) (n : Nat) :
    ∀ t, t < n → Covers (read (trace u v P L n) (n-(t+1))) (p (b+t)) (q (b+t)) := by
  induction n with
  | zero => intro t ht; omega
  | succ n ih =>
    intro t ht
    rw [trace]
    by_cases he : t = n
    · subst t
      rw [Nat.sub_self]
      simp only [read, List.getElem?_cons_zero, Option.getD_some]
      split
      · trivial
      have h₁ := ih (n-u) (by omega)
      have h₂ := ih (n-v) (by omega)
      rw [show n-(n-u+1) = u-1 by omega] at h₁
      rw [show n-(n-v+1) = v-1 by omega] at h₂
      have hletter := hl (b+n) (by omega)
      rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd hd, Nat.zero_add, Nat.mod_mod] at hletter
      rw [hp (b+n) (by omega), hq (b+n) (by omega),
        show b+n-u = b+(n-u) by omega, show b+n-v = b+(n-v) by omega]
      exact step_sound hletter h₁ h₂
    rw [show n+1-(t+1) = n-(t+1)+1 by omega, read_cons]
    exact ih t (by omega)

/-- An aligned starting point at or after `t` can be chosen within `t`
steps of any seed. The certificate then supplies a common window. -/
theorem sync_of_ready (hu : 0 < u) (hv : u < v)
    (hP : 0 < P) (ht : P ≤ t) (hd : P ∣ t)
    (hl : ∀ m, t ≤ m → B m ∈ L (m%P)) (hr : ready u v P d L = true) :
    Sync u v (t+d) B := by
  intro a p q hp hq m hm
  let b := t + P * (a/P)
  have he := Nat.div_add_mod a P
  have hmod := Nat.mod_lt a hP
  have hlo : a ≤ b := by unfold b; omega
  have hhi : b ≤ a+t := by unfold b; omega
  have hb : t ≤ b := by unfold b; omega
  have hb' : P ∣ b := Nat.dvd_add hd ⟨a/P, rfl⟩
  have hwin := trace_sound hu hv hlo hb' (fun m h => hl m (by omega)) hp hq (d+v)
  suffices ∀ x, b+d ≤ x → p x = q x from this m (by omega)
  intro x hx
  induction x using Nat.strongRecOn with
  | ind x ih =>
    by_cases hend : x < b+d+v
    · have h := hwin (x-b) (by omega)
      rw [Nat.add_sub_of_le (by omega : b ≤ x)] at h
      simp only [ready, List.all_eq_true, List.mem_range, decide_eq_true_eq] at hr
      exact h.eq (hr _ (by omega))
    rw [hp x (by omega), hq x (by omega), ih (x-u) (by omega) (by omega),
      ih (x-v) (by omega) (by omega)]

/-- A finite certificate for each of the four Boolean layers suffices for
convergence of all Grundy values. -/
theorem bound_of_ready {letters : Nat → Nat → List Bool}
    (hu : 0 < u) (hv : u < v) (hP : 0 < P) (ht : P ≤ t) (hd : P ∣ t)
    (hw : v ≤ t+d)
    (hl : ∀ j, j < 4 → ∀ m, t ≤ m → block u v j m ∈ letters j (m%P))
    (hr : ∀ j, j < 4 → ready u v P d (letters j) = true) :
    PaperBound u v (4*(t+d)) :=
  of_layers hu hv hw fun j hj => sync_of_ready hu hv hP ht hd (hl j hj) (hr j hj)

end IMark.Long.Rank.Periodic
