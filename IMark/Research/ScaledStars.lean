import IMark.Research.Scaling
import IMark.Research.SingleTrack

/-!
# Nonunit dilations of both starred games

Suppose exactly one divisor divides the scaling factor `k`. Call the
other divisor `d`. On heaps `d + k*m` the only possible division is by
`d`, and at `m = d*j` it leads to `1 + k*j`. This lower row can itself
be blocked only once per `d` steps. Hence the two-row invariant of
`SingleTrack` applies. If both divisors divide `k` we use a pair of
progressions on which neither exact division is possible.
-/

namespace IMark.Long.Scaling

variable {u v k x d m a c : Nat} {B p q : Nat → Bool}

private theorem affine_sub (x k : Nat) (hm : u ≤ m) :
    x+k*m-k*u = x+k*(m-u) := by
  rw [Nat.add_sub_assoc (Nat.mul_le_mul_left k hm), Nat.mul_sub_left_distrib]

private def padded (u v k x a : Nat) (B p : Nat → Bool) (m : Nat) : Bool :=
  if 0 < k*u ∧ k*u < k*v ∧ x+k*a+k*v ≤ m then
    !(B m || padded u v k x a B p (m-k*u) || padded u v k x a B p (m-k*v))
  else p ((m-x)/k)
termination_by m

private theorem padded_tracks (hu : 0 < u) (hv : u < v) (hk : 0 < k)
    (x a : Nat) (B p : Nat → Bool) :
    Rank.Tracks (k*u) (k*v) (x+k*a) B (padded u v k x a B p) := by
  intro n hn
  rw [padded, ite_eq_left ⟨Nat.mul_pos hk hu, Nat.mul_lt_mul_of_pos_left hv hk, hn⟩]

private theorem padded_at (hu : 0 < u) (hv : u < v) (hk : 0 < k)
    (hp : Rank.Tracks u v a (fun i => B (x+k*i)) p) (hm : a ≤ m) :
    padded u v k x a B p (x+k*m) = p m := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    by_cases h : m < a+v
    · have := Nat.mul_lt_mul_of_pos_left h hk
      rw [Nat.mul_add] at this
      rw [padded, ite_eq_right (by omega), Nat.add_sub_cancel_left, Nat.mul_div_cancel_left _ hk]
    have ht := Nat.mul_le_mul_left k (show a+v ≤ m by omega)
    rw [Nat.mul_add] at ht
    rw [padded_tracks hu hv hk x a B p _ (by omega), hp m (by omega),
      affine_sub x k (by omega : u ≤ m), affine_sub x k (by omega : v ≤ m),
      ih (m-u) (by omega) (by omega), ih (m-v) (by omega) (by omega)]

/-- Every arithmetic subrow of a synchronized Boolean recurrence must
itself synchronize with the corresponding sampled blocking sequence. -/
theorem sync_stride (hu : 0 < u) (hv : u < v) (hk : 0 < k) (x : Nat)
    (hs : Rank.Sync (k*u) (k*v) c B) : Rank.Sync u v c (fun i => B (x+k*i)) := by
  intro a p q hp hq m hm
  have ht := Nat.mul_le_mul_left k hm
  rw [Nat.mul_add] at ht
  have hl : c ≤ k*c := by simpa using Nat.mul_le_mul_right c hk
  have he := hs _ _ _ (padded_tracks hu hv hk x a B p) (padded_tracks hu hv hk x a B q)
    (x+k*m) (by omega)
  rwa [padded_at hu hv hk hp (by omega), padded_at hu hv hk hq (by omega)] at he

/-- Exactly one divisor can act on each of the two selected rows. -/
def Solo (k d : Nat) : Prop :=
  (d = 2 ∧ 3 ∣ k ∧ ¬ 2 ∣ k) ∨ (d = 3 ∧ 2 ∣ k ∧ ¬ 3 ∣ k)

private theorem sample_true (hu : 0 < u) (hv : u < v) (hk : 0 < k) :
    Rank.Tracks u v 0 (fun i => Rank.block (k*u) (k*v) 0 (1+k*i))
      (fun i => decide (value (k*u) (k*v) (1+k*i) = 0)) := by
  intro i hi
  have h := Nat.mul_le_mul_left k (show v ≤ i by omega)
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq, Tracks.real_zero_iff (Nat.mul_pos hk hu)
    (Nat.mul_lt_mul_of_pos_left hv hk) (by omega),
    affine_sub 1 k (by omega : v ≤ i), affine_sub 1 k (by omega : u ≤ i)]
  simp [Rank.block, and_comm, and_assoc]

theorem solo_arithmetic (h : Solo k d) (m : Nat) :
    ((2 ∣ 1+k*m ∨ 3 ∣ 1+k*m) → (m+k)%d = 0) ∧
    ((2 ∣ d+k*m ∨ 3 ∣ d+k*m) → d ∣ m) := by
  have e₂ : (k*m)%2 = k%2 * (m%2) % 2 := Nat.mul_mod _ _ _
  have e₃ : (k*m)%3 = k%3 * (m%3) % 3 := Nat.mul_mod _ _ _
  rcases h with ⟨rfl, he, hn⟩ | ⟨rfl, he, hn⟩
  · rw [show k%2 = 1 by omega] at e₂
    rw [show k%3 = 0 by omega] at e₃
    omega
  · rw [show k%2 = 0 by omega] at e₂
    have h₃ : k%3 = 1 ∨ k%3 = 2 := by omega
    rcases h₃ with h | h <;> rw [h] at e₃ <;> omega

theorem solo_letter (h : Solo k d) (u v m : Nat) :
    Rank.block (k*u) (k*v) 0 (d+k*(d*m)) =
      decide (value (k*u) (k*v) (1+k*m) = 0) := by
  have he : d+k*(d*m) = d*(1+k*m) := by rw [Nat.mul_add, Nat.mul_one, Nat.mul_left_comm k]
  rw [he]
  rcases h with ⟨rfl, hd, _⟩ | ⟨rfl, hd, _⟩
  · have := Nat.dvd_mul_right_of_dvd hd m
    simp [Rank.block, divValues, divisions, show 0 < 2*(1+k*m) by omega,
      show ¬ 3 ∣ 2*(1+k*m) by omega, show 2 ∣ 2*(1+k*m) by omega, eq_comm]
  · have := Nat.dvd_mul_right_of_dvd hd m
    simp [Rank.block, divValues, divisions, show 0 < 3*(1+k*m) by omega,
      show ¬ 2 ∣ 3*(1+k*m) by omega, show 3 ∣ 3*(1+k*m) by omega, eq_comm]

/-- A uniform bound must synchronize the row in which only division by
`d` survives, even though the blocking row is itself subject to division. -/
theorem to_solo (hu : 0 < u) (hv : u < v) (hk : 0 < k) (h : Solo k d)
    (hc : PaperBound (k*u) (k*v) c) :
    ∃ L z U, Rank.Tracks u v 0 L z ∧ (∀ i, L i = true → (i+k)%d = 0) ∧
      (∀ i, U (d*i) = z i) ∧ (∀ i, ¬ d ∣ i → U i = false) ∧
      Rank.Sync u v (2*(k*v)+c) U := by
  have ht := Rank.to_layer (Nat.mul_pos hk hu) (Nat.mul_lt_mul_of_pos_left hv hk) hc 0
  have hs := sync_stride hu hv hk d ht
  refine ⟨_, _, _, sample_true hu hv hk, ?_, solo_letter h u v, ?_, hs⟩
  · intro i hi
    simp [Rank.block] at hi
    exact (solo_arithmetic h i).1 (Tracks.gate_dvd hi)
  · intro i hi
    simp [Rank.block]
    exact fun hg => hi ((solo_arithmetic h i).2 (Tracks.gate_dvd hg))

private theorem solo_no_bound (g : Rank.Star u v) (hk : 0 < k) (h : Solo k d)
    (c : Nat) : ¬ PaperBound (k*u) (k*v) c := by
  intro hc
  obtain ⟨_, _, _, hl, hm, hu, hf, hs⟩ := to_solo g.pos.1 g.pos.2 hk h hc
  exact Rank.SingleTrack.no_sync g (h.imp And.left And.left) hl hm hu hf _ hs

/-- This case needs no restriction on the original subtraction pair. -/
theorem no_bound_six (hu : 0 < u) (hv : u < v) (hk : 0 < k) (hd : 6 ∣ k)
    (c : Nat) : ¬ PaperBound (k*u) (k*v) c := by
  intro hc
  have hfree (n : Nat) (hn : 6 ∣ n) : 0 ∉ divValues (k*u) (k*v) (n+1) := by
    intro h
    have := Tracks.gate_dvd h
    omega
  have he : 6 ∣ k*u := Nat.dvd_mul_right_of_dvd hd u
  have he' : 6 ∣ k*v := Nat.dvd_mul_right_of_dvd hd v
  have hstep (j : Nat) : 6 ∣ j*(k*u+k*v) := Nat.dvd_mul_left_of_dvd (Nat.dvd_add he he') j
  have h := Tracks.twin_bound (Nat.mul_pos hk hu) (Nat.mul_lt_mul_of_pos_left hv hk) hc
    (n := k*v+1) (k := c) (s := k*u) (by omega) (Or.inl rfl)
    (fun j _ _ => by
      rw [Nat.add_right_comm]
      exact hfree _ (Nat.dvd_add he' (hstep j)))
    (fun j _ _ => by
      rw [Nat.add_right_comm (k*v) 1, Nat.add_right_comm _ 1]
      exact hfree _ (Nat.dvd_add (Nat.dvd_add he' he) (hstep j)))
  have hpos := Nat.mul_pos hk hu
  have hpos' := Nat.mul_pos hk (show 0 < v by omega)
  have : c ≤ c*(k*u+k*v) := by
    simpa using Nat.mul_le_mul_left c (show 1 ≤ k*u+k*v by omega)
  omega

/-- Any positive dilation of a starred pair by a multiple of two or
three destroys uniform convergence, independently of the unscaled game. -/
theorem nonunit_star (hu : 0 < u) (hv : u < v) (hs : u+v = 5)
    (hk : 0 < k) (hd : 2 ∣ k ∨ 3 ∣ k) (c : Nat) :
    ¬ PaperBound (k*u) (k*v) c := by
  have g : Rank.Star u v := by unfold Rank.Star; omega
  by_cases h₂ : 2 ∣ k
  · by_cases h₃ : 3 ∣ k
    · exact no_bound_six hu hv hk (by omega) c
    exact solo_no_bound g hk (d := 3) (Or.inr ⟨rfl, h₂, h₃⟩) c
  exact solo_no_bound g hk (d := 2) (Or.inl ⟨rfl, hd.resolve_left h₂, h₂⟩) c

end IMark.Long.Scaling
