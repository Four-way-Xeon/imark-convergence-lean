import IMark.Research.DoubleMachine
import IMark.Research.RankLayers

/-!
# Arithmetic and Boolean sampling for subtractions k and 2k

At time `t` the main heap is `s+k*t`, with `s` divisible by 36. The
cursor of divisor `d` points at the next exact quotient. It moves by
`k` precisely when `d` divides `t`. In particular the same cursor of
divisor six is used for both orders of exact division.
-/

namespace IMark.Long.Double

variable {k s t j a m d e : Nat} {p q B : Nat → Bool}

def age (k : Nat) (p : Nat → Bool) (m : Nat) : Nat :=
  if p (m-k) then 0 else if p (m-2*k) then 1 else 2

theorem age_lt (k : Nat) (p : Nat → Bool) (m : Nat) : age k p m < 3 := by
  unfold age
  split <;> try split
  all_goals decide

theorem age_add (k : Nat) (p : Nat → Bool) (m : Nat) :
    age k p (m+k) = ageStep (age k p m) (p m) := by
  rw [age, show m+k-k = m by omega, show m+k-2*k = m-k by omega]
  unfold ageStep age
  cases p m <;> cases p (m-k) <;> cases p (m-2*k) <;> decide

theorem track_hit (hp : Rank.Tracks k (2*k) a B p) (hm : a+2*k ≤ m) :
    p m = hit (age k p m) (B m) := by
  rw [hp _ hm]
  unfold age hit
  cases B m <;> cases p (m-k) <;> cases p (m-2*k) <;> decide

def truth (k j m : Nat) := decide (value k (2*k) m = j)
def gate (k j m : Nat) := decide (j ∈ divValues k (2*k) m)

theorem truth_hit (hk : 0 < k) (hm : 2*k ≤ m) (j : Nat) :
    truth k j m = hit (age k (truth k j) m) (Rank.block k (2*k) j m) := by
  let xs := value k (2*k) (m-2*k) :: value k (2*k) (m-k) :: divValues k (2*k) m
  have he : value k (2*k) m = mex xs := real_follows hk (by omega) 0 _ (by omega)
  have hmex : value k (2*k) m = j ↔ ¬ value k (2*k) m < j ∧ j ∉ xs := by
    rw [he]
    constructor
    · intro h
      exact ⟨by omega, by rw [← h]; exact mex_not_mem _⟩
    rintro ⟨h, hh⟩
    have : ¬ j < mex xs := fun hi => hh (mem_of_lt_mex hi)
    omega
  apply Bool.eq_iff_iff.mpr
  simp only [truth, hit, age, Rank.block, Bool.and_eq_true, Bool.not_eq_true',
    decide_eq_true_eq, decide_eq_false_iff_not, beq_iff_eq, hmex, xs, List.mem_cons]
  grind

theorem block_zero (k m : Nat) : Rank.block k (2*k) 0 m = gate k 0 m := by
  simp [Rank.block, gate]

theorem block_one (k m : Nat) : Rank.block k (2*k) 1 m = (truth k 0 m || gate k 1 m) := by
  apply Bool.eq_iff_iff.mpr
  simp [Rank.block, truth, gate, Nat.lt_one_iff]

structure Aligned (k s : Nat) : Prop where
  positive : 0 < k
  unit : Nat.Coprime k 6
  big : 12*k ≤ s
  mult : 36 ∣ s

def pos (k s d t : Nat) := s/d + k*((t+(d-1))/d)
def reg (k s j d t : Nat) := age k (truth k j) (pos k s d t)
def pulse (k s j d t : Nat) := slot d t (truth k j (pos k s d t))

theorem pos_one (k s t : Nat) : pos k s 1 t = s+k*t := by simp [pos]

theorem Aligned.dvd (h : Aligned k s) (hd : d ∣ 36) (t : Nat) :
    d ∣ s+k*t ↔ d ∣ t := by
  have hc : Nat.Coprime k 36 := h.unit.pow_right 2
  have hk : Nat.Coprime k d := by
    apply Nat.eq_one_of_dvd_one
    have hg := Nat.dvd_gcd (Nat.gcd_dvd_left k d) (Nat.dvd_trans (Nat.gcd_dvd_right k d) hd)
    rw [show Nat.gcd k 36 = 1 from hc] at hg
    exact hg
  rw [← Nat.dvd_add_iff_right (Nat.dvd_trans hd h.mult)]
  exact ⟨hk.symm.dvd_of_dvd_mul_left, fun he => Nat.dvd_mul_left_of_dvd he k⟩

theorem Aligned.exact_pos (h : Aligned k s) (hd : d ∣ 36) (ht : d ∣ t) :
    pos k s d t = (s+k*t)/d := by
  have hd' : 0 < d := Nat.pos_of_dvd_of_pos hd (by decide)
  have he : (t+(d-1))/d = t/d := by
    apply Nat.div_eq_of_lt_le
    have hm := Nat.div_mul_cancel ht
    · omega
    · rw [Nat.add_mul, Nat.div_mul_cancel ht, Nat.one_mul]
      omega
  apply (Nat.eq_of_mul_eq_mul_left hd')
  rw [pos, he, Nat.mul_add, Nat.mul_div_cancel' (Nat.dvd_trans hd h.mult),
    Nat.mul_left_comm d k, Nat.mul_div_cancel' ht, Nat.mul_div_cancel' ((h.dvd hd t).mpr ht)]

theorem Aligned.lower (h : Aligned k s) (hd : d ∣ 6) (t : Nat) :
    2*k ≤ pos k s d t := by
  have h₁ := h.big
  have h₂ : d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 6 := by
    have h₃ := Nat.le_of_dvd (by decide : 0 < 6) hd
    have h₄ := Nat.pos_of_dvd_of_pos hd (by decide)
    have : d ≠ 4 ∧ d ≠ 5 := by
      constructor <;> intro he <;> subst d <;> omega
    omega
  unfold pos
  rcases h₂ with rfl | rfl | rfl | rfl <;> omega

theorem reg_step (k s j t : Nat) (hd : d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 6) :
    reg k s j d (t+1) = refresh d t (reg k s j d t) (pulse k s j d t) := by
  unfold reg refresh pulse slot
  by_cases he : d ∣ t
  · have e : pos k s d (t+1) = pos k s d t+k := by
      have hq : (t+1+(d-1))/d = (t+(d-1))/d+1 := by
        rcases hd with rfl | rfl | rfl | rfl <;> omega
      rw [pos, pos, hq, Nat.mul_succ, Nat.add_assoc]
    simp [e, age_add, he]
  have e : pos k s d (t+1) = pos k s d t := by
    have hq : (t+1+(d-1))/d = (t+(d-1))/d := by
      rcases hd with rfl | rfl | rfl | rfl <;> omega
    rw [pos, pos, hq]
  simp [e, he]

private theorem Aligned.pulse_eq (h : Aligned k s) (hd : d ∣ 36)
    (he : e*d ∣ 36) (ht : d ∣ t) (j : Nat) :
    pulse k s j (e*d) t =
      (decide (e ∣ pos k s d t) && truth k j (pos k s d t/e)) := by
  have hd' := Nat.pos_of_dvd_of_pos hd (by decide)
  have hm := (h.dvd hd t).mpr ht
  have hiff : e ∣ pos k s d t ↔ e*d ∣ t := by
    rw [h.exact_pos hd ht, ← Nat.mul_dvd_mul_iff_left hd', Nat.mul_div_cancel' hm,
      Nat.mul_comm d e, h.dvd he]
  unfold pulse slot
  by_cases hg : e*d ∣ t
  · rw [h.exact_pos he hg, h.exact_pos hd ht, Nat.div_div_eq_div_mul, Nat.mul_comm d e]
    have he' := hiff.mpr hg
    rw [h.exact_pos hd ht] at he'
    simp [he', hg]
  simp [hiff, hg]

theorem Aligned.gate_at (h : Aligned k s) (hd : d ∣ 6) (ht : d ∣ t) (j : Nat) :
    gate k j (pos k s d t) = (pulse k s j (2*d) t || pulse k s j (3*d) t) := by
  have hd' := Nat.dvd_trans hd (by decide : 6 ∣ 36)
  have h₂ : 2*d ∣ 36 := Nat.dvd_trans (Nat.mul_dvd_mul_left 2 hd) (by decide)
  have h₃ : 3*d ∣ 36 := Nat.dvd_trans (Nat.mul_dvd_mul_left 3 hd) (by decide)
  rw [h.pulse_eq hd' h₂ ht, h.pulse_eq hd' h₃ ht]
  have hp : 0 < pos k s d t := Nat.lt_of_lt_of_le (by have := h.positive; omega) (h.lower hd t)
  apply Bool.eq_iff_iff.mpr
  simp only [gate, truth, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · intro hg
    obtain ⟨q, hq, hz⟩ := List.mem_map.mp hg
    obtain ⟨e, he, _, _, hdiv, rfl⟩ := mem_divisions.mp hq
    simp at he
    rcases he with rfl | rfl
    · exact Or.inl ⟨hdiv, hz⟩
    · exact Or.inr ⟨hdiv, hz⟩
  rintro (⟨he, hz⟩ | ⟨he, hz⟩)
  · exact List.mem_map.mpr ⟨_, mem_divisions.mpr ⟨2, by decide, by decide, hp, he, rfl⟩, hz⟩
  · exact List.mem_map.mpr ⟨_, mem_divisions.mpr ⟨3, by decide, by decide, hp, he, rfl⟩, hz⟩

end IMark.Long.Double
