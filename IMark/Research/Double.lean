import IMark.Research.DoublePositive
import IMark.Research.ScaledStars

/-!
# Exact convergence classification for subtractions k and 2k

For `k > 0` and exact division by 2 and 3, there is a finite uniform
bound exactly when `k` is coprime to six. A sufficient bound then is
`496*k`. For even `k` two progressions avoid both divisions. For odd
multiples of three, a nine-state invariant separates two Boolean traces.
-/

namespace IMark.Long.Double

variable {k c m a : Nat} {p B U L z : Nat → Bool}

private theorem even_case (hk : 0 < k) (he : 2 ∣ k) (c : Nat) :
    ¬ PaperBound k (2*k) c := by
  intro hc
  have hstart : ∃ n, 2*k ≤ n ∧ ¬ 2 ∣ n ∧ ¬ 3 ∣ n ∧ ¬ 3 ∣ n+k := by
    by_cases h : 3 ∣ 1+k
    · exact ⟨6*k+5, by omega, by omega, by omega, by omega⟩
    exact ⟨6*k+1, by omega, by omega, by omega, by omega⟩
  obtain ⟨n, hn, h₂, h₃, h₃'⟩ := hstart
  have hd (i : Nat) : 6 ∣ i*(k+2*k) := Nat.dvd_mul_left_of_dvd (by omega) _
  have ht := Tracks.twin_bound hk (by omega : k < 2*k) hc
    (n := n) (k := c) (s := k) (by omega) (Or.inl rfl)
    (fun i _ _ g => by have := Tracks.gate_dvd g; have := hd i; omega)
    (fun i _ _ g => by have := Tracks.gate_dvd g; have := hd i; omega)
  have : c ≤ c*(k+2*k) := by simpa using Nat.mul_le_mul_left c (show 1 ≤ k+2*k by omega)
  omega

private def next (x : Nat) (b : Bool) := ageStep x (hit x b)
private def two (x : Nat) (b : Bool) := next (next x b) false

private abbrev Safe (t l x y : Nat) : Prop :=
  x < 3 ∧ y < 3 ∧ x ≠ y ∧ (t, l, hole x y) ∈
    [(0,0,0), (0,0,1), (0,1,0), (0,2,1), (0,2,2),
     (1,0,1), (1,1,0), (1,1,2), (1,2,2)]

private theorem first (l : Nat) (hl : l < 3) : ∃ x y, Safe 0 l x y := by
  have hc : l = 0 ∨ l = 1 ∨ l = 2 := by omega
  rcases hc with rfl | rfl | rfl
  · exact ⟨1, 2, by decide⟩
  · exact ⟨1, 2, by decide⟩
  · exact ⟨0, 2, by decide⟩

set_option synthInstance.maxSize 4096 in
private theorem closure {t l x y : Nat} {b : Bool} (ht : t < 2) (hl : l < 3)
    (hs : Safe t l x y) (hb : t = 0 → b = false) :
    Safe ((t+1)%2) (next l b) (two x (hit l b)) (two y (hit l b)) := by
  have h : ∀ t : Fin 2, ∀ l x y : Fin 3, ∀ b : Bool,
      Safe t.val l.val x.val y.val → (t.val = 0 → b = false) →
      Safe ((t.val+1)%2) (next l.val b) (two x.val (hit l.val b)) (two y.val (hit l.val b)) :=
    by unfold Safe; decide +kernel
  exact h ⟨t, ht⟩ ⟨l, hl⟩ ⟨x, hs.1⟩ ⟨y, hs.2.1⟩ b hs hb

private def play (U : Nat → Bool) (x m : Nat) : Bool :=
  if 4 ≤ m then !(U m || play U x (m-1) || play U x (m-2))
  else decide ((m = 3 ∧ x = 0) ∨ (m = 2 ∧ x = 1))
termination_by m

private theorem play_tracks (U : Nat → Bool) (x : Nat) :
    Rank.Tracks 1 2 2 U (play U x) := by
  intro n hn
  rw [play, ite_eq_left hn]

private theorem play_age (U : Nat → Bool) {x : Nat} (hx : x < 3) :
    age 1 (play U x) 4 = x := by
  have hc : x = 0 ∨ x = 1 ∨ x = 2 := by omega
  rw [age, play, ite_eq_right (by decide : ¬ 4 ≤ 4-1), play,
    ite_eq_right (by decide : ¬ 4 ≤ 4-2*1)]
  rcases hc with rfl | rfl | rfl <;> simp

private theorem advance_one (hp : Rank.Tracks 1 2 a B p) (hm : a+2 ≤ m) :
    age 1 p (m+1) = next (age 1 p m) (B m) := by
  rw [age_add, track_hit hp hm]
  rfl

private theorem advance_two (hp : Rank.Tracks 1 2 2 U p) (h : 2 ≤ m)
    (hu : ∀ i, U (2*i) = z i) (hf : ∀ i, ¬ 2 ∣ i → U i = false) :
    age 1 p (2*(m+1)) = two (age 1 p (2*m)) (z m) := by
  rw [show 2*(m+1) = 2*m+1+1 by omega, advance_one hp (by omega),
    advance_one hp (by omega), hu, hf _ (by omega)]
  rfl

private theorem solitary (hl : Rank.Tracks 1 2 0 L z)
    (hm : ∀ i, i%2 = 0 → L i = false) (hu : ∀ i, U (2*i) = z i)
    (hf : ∀ i, ¬ 2 ∣ i → U i = false) (c : Nat) : ¬ Rank.Sync 1 2 c U := by
  intro hs
  obtain ⟨x, y, hxy⟩ := first _ (age_lt 1 z 2)
  have hp := play_tracks U x
  have hq := play_tracks U y
  have hall (i : Nat) : Safe ((2+i)%2) (age 1 z (2+i))
      (age 1 (play U x) (2*(2+i))) (age 1 (play U y) (2*(2+i))) := by
    induction i with
    | zero =>
      rw [play_age U hxy.1, play_age U hxy.2.1]
      exact hxy
    | succ i ih =>
      have he := closure (by omega) (age_lt 1 z (2+i)) ih (hm _)
      rw [← Nat.add_assoc, advance_one hl (by omega), advance_two hp (by omega) hu hf,
        advance_two hq (by omega) hu hf, track_hit hl (m := 2+i) (by omega)]
      rwa [Nat.mod_add_mod] at he
  have hne := (hall c).2.2.1
  apply hne
  rw [age, age, hs _ _ _ hp hq _ (by omega), hs _ _ _ hp hq _ (by omega)]

private theorem triple_case (hk : 0 < k) (h₂ : ¬ 2 ∣ k) (h₃ : 3 ∣ k) (c : Nat) :
    ¬ PaperBound k (2*k) c := by
  intro hc
  have hc' : PaperBound (k*1) (k*2) c := by simpa [Nat.mul_comm 2 k] using hc
  have h : Scaling.Solo k 2 := Or.inl ⟨rfl, h₃, h₂⟩
  obtain ⟨_, _, _, hl, hm, hu, hf, hs⟩ :=
    Scaling.to_solo (by decide : 0 < 1) (by decide : 1 < 2) hk h hc'
  apply solitary hl _ hu hf _ hs
  intro i hi
  apply Bool.eq_false_iff.mpr
  intro he
  have := hm i he
  omega

theorem no_bound (hk : 0 < k) (hd : 2 ∣ k ∨ 3 ∣ k) (c : Nat) :
    ¬ PaperBound k (2*k) c := by
  by_cases he : 2 ∣ k
  · exact even_case hk he c
  exact triple_case hk he (hd.resolve_left he) c

/-- Complete classification for the entire ratio-two family. -/
theorem classification (hk : 0 < k) :
    (∃ c, PaperBound k (2*k) c) ↔ Nat.Coprime k 6 := by
  constructor
  · rintro ⟨c, hc⟩
    have h : ¬ (2 ∣ k ∨ 3 ∣ k) := fun he => no_bound hk he c hc
    have hr : k%6 = 1 ∨ k%6 = 5 := by omega
    unfold Nat.Coprime
    rw [Nat.gcd_comm, Nat.gcd_rec]
    rcases hr with h | h <;> rw [h] <;> decide
  exact fun h => ⟨496*k, bound hk h⟩

end IMark.Long.Double
