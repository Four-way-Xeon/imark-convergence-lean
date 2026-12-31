import IMark.Research.Tracks

/-!
# Rigidity of overlapping zero patterns in the two starred games

Compare the zero indicators near a multiple n of six and near n/2 and
n/3, using the same additive offsets. Agreement forces a five-periodic
pattern to the right of n. An unexpected zero in a quotient window need
only imply an earlier unexpected zero in the top window.

The two games differ in their initial four offsets. Their initialization
proofs are in Matching14 and Matching23. Everything beyond those offsets
is proved here for both games, including the rigidity of finite and
eventual periods.
-/

namespace IMark.Long.Matching

open Tracks

variable {u v n L t a p c : Nat}

/-- Offsets where the five-periodic pattern has a zero. -/
def Ideal (u v t : Nat) : Prop := t%5 = u ∨ t%5 = v

/-- Exact matching compares indicators, so positive values may differ.
Only the first half or third of the positive offsets is needed. -/
structure Match (u v n L : Nat) : Prop where
  large : 12 ≤ n
  dvd : 6 ∣ n
  left : ∀ d, d = 2 ∨ d = 3 → ∀ i, i ≤ 4 →
    (value u v (n/d-i) = 0 ↔ value u v (n-i) = 0)
  right : ∀ d, d = 2 ∨ d = 3 → ∀ i, 0 < i → d*i ≤ L →
    (value u v (n/d+i) = 0 ↔ value u v (n+i) = 0)

/-- A sufficient one-sided condition. An unexpected zero at offset i
in a quotient window must have an unexpected zero at some offset j
strictly before d*i in the top window. -/
structure Dominated (u v n L : Nat) : Prop where
  large : 12 ≤ n
  dvd : 6 ∣ n
  half : value u v (n/2) = 0 ↔ value u v n = 0
  third : value u v (n/3) = 0 → value u v n = 0
  halfOne : u = 2 → (value u v (n/2-1) = 0 ↔ value u v (n-1) = 0)
  thirdOne : value u v (n-1) = 0 → value u v (n/3-1) = 0
  halfFour : u = 2 → value u v (n-4) = 0 → value u v (n/2-4) = 0
  plusOne : u = 1 → 3 ≤ L → value u v (n+1) = 0 → value u v (n/3+1) = 0
  earlier : ∀ d, d = 2 ∨ d = 3 → ∀ i, 0 < i → d*i ≤ L → ¬ Ideal u v i →
    value u v (n/d+i) = 0 → ∃ j, j < d*i ∧ ¬ Ideal u v j ∧ value u v (n+j) = 0

theorem Match.dominated (h : Match u v n L) : Dominated u v n L := by
  refine ⟨h.large, h.dvd, h.left 2 (.inl rfl) 0 (by decide),
    (h.left 3 (.inr rfl) 0 (by decide)).mp, fun _ => h.left 2 (.inl rfl) 1 (by decide),
    (h.left 3 (.inr rfl) 1 (by decide)).mpr, fun _ => (h.left 2 (.inl rfl) 4 (by decide)).mpr,
    fun _ hi => (h.right 3 (.inr rfl) 1 (by decide) (by omega)).mpr, ?_⟩
  intro d hd i hi bound off z
  exact ⟨i, by rcases hd with rfl|rfl <;> omega, off, (h.right d hd i hi bound).mp z⟩

/-- Row-specific initial conditions for the common induction. -/
class Rigid (u v : Nat) : Prop where
  pair : (u = 1 ∧ v = 4) ∨ (u = 2 ∧ v = 3)
  initial : ∀ {n L t}, Dominated u v n L → t ≤ L → t < 4 →
    (value u v (n+t) = 0 ↔ Ideal u v t)

theorem Dominated.center (h : Dominated u v n L) : value u v n ≠ 0 := by
  have hl := h.large
  have hd := h.dvd
  intro z
  apply quotient_ne (Or.inl rfl) (by omega) _ (h.half.mpr z)
  rwa [show 2*(n/2) = n by omega]

theorem Dominated.no_gate (h : Dominated u v n L) : 0 ∉ divValues u v n := by
  intro g
  rcases gate_cases g with ⟨_,z⟩ | ⟨_,z⟩
  · exact h.center (h.half.mp z)
  · exact h.center (h.third z)

private theorem ideal_div [r : Rigid u v] {d : Nat}
    (hd : d = 2 ∨ d = 3) (ht : d ∣ t) (good : t%5 = 0 ∨ Ideal u v t) :
    ¬ Ideal u v (t/d) := by
  unfold Ideal at *
  rcases r.pair with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rcases hd with rfl|rfl <;> omega

private theorem Dominated.free [r : Rigid u v] (h : Dominated u v n L)
    (ht : 0 < t) (hb : t ≤ L) (hr : t%5 = 0 ∨ Ideal u v t)
    (ih : ∀ j, j < t → (value u v (n+j) = 0 ↔ Ideal u v j)) :
    0 ∉ divValues u v (n+t) := by
  have hd := h.dvd
  intro g
  rcases gate_cases g with ⟨_,z⟩ | ⟨_,z⟩
  · obtain ⟨j,hj,notIdeal,hz⟩ := h.earlier 2 (.inl rfl) (t/2)
      (by omega) (by omega) (ideal_div (.inl rfl) (by omega) hr)
      (by rwa [show n/2+t/2 = (n+t)/2 by omega])
    exact notIdeal ((ih j (by omega)).mp hz)
  · obtain ⟨j,hj,notIdeal,hz⟩ := h.earlier 3 (.inr rfl) (t/3)
      (by omega) (by omega) (ideal_div (.inr rfl) (by omega) hr)
      (by rwa [show n/3+t/3 = (n+t)/3 by omega])
    exact notIdeal ((ih j (by omega)).mp hz)

/-- The full zero indicator throughout the specified window. -/
theorem Dominated.pattern [r : Rigid u v] (h : Dominated u v n L) (ht : t ≤ L) :
    value u v (n+t) = 0 ↔ Ideal u v t := by
  have pair := r.pair
  induction t using Nat.strongRecOn with
  | ind t ih =>
    by_cases small : t < 4
    · exact r.initial h ht small
    have recs : ∀ j, j < t → (value u v (n+j) = 0 ↔ Ideal u v j) :=
      fun j hj => ih j hj (by omega)
    have pu := recs (t-u) (by omega)
    have pv := recs (t-v) (by omega)
    rw [real_zero_iff (by omega) (by omega) (by omega),
      show n+t-u = n+(t-u) by omega, show n+t-v = n+(t-v) by omega]
    constructor
    · rintro ⟨hv,hu,_⟩
      have nu : ¬ Ideal u v (t-u) := fun g => hu (pu.mpr g)
      have nv : ¬ Ideal u v (t-v) := fun g => hv (pv.mpr g)
      unfold Ideal at *
      omega
    · intro good
      refine ⟨fun z => ?_, fun z => ?_, h.free (by omega) ht (.inr good) recs⟩
      · have := pv.mp z
        unfold Ideal at *
        omega
      · have := pu.mp z
        unfold Ideal at *
        omega

theorem Match.pattern [Rigid u v] (h : Match u v n L) (ht : t ≤ L) :
    value u v (n+t) = 0 ↔ Ideal u v t :=
  h.dominated.pattern ht

/-- Each multiple of five in the window can keep a false trace alive. -/
theorem Dominated.bound [r : Rigid u v] (h : Dominated u v n L) (hc : PaperBound u v c) :
    L / 5 * 5 + 5 + v ≤ c := by
  have pair := r.pair
  have sum : u+v = 5 := by omega
  have hl := h.large
  have hfree : ∀ j, 0 < j → j ≤ L/5+1 → 0 ∉ divValues u v (n-5+j*(u+v)) := by
    intro j hj hb
    rw [sum]
    by_cases e : j = 1
    · rw [show n-5+j*5 = n by omega]
      exact h.no_gate
    rw [show n-5+j*5 = n+(j*5-5) by omega]
    exact h.free (by omega) (by omega) (.inl (by omega)) (fun i hi => h.pattern (by omega))
  have hlast : value u v (n-5+(L/5+1)*(u+v)) ≠ 0 := by
    rw [sum, show n-5+(L/5+1)*5 = n+(L/5*5) by omega]
    intro z
    have := (h.pattern (by omega)).mp z
    unfold Ideal at this
    omega
  have := track_bound (by omega) (by omega) hc (by omega) hfree hlast
  rw [sum] at this
  omega

theorem Match.bound [Rigid u v] (h : Match u v n L) (hc : PaperBound u v c) :
    L / 5 * 5 + 5 + v ≤ c :=
  h.dominated.bound hc

/-- A period for the zero indicator, starting at heap a. -/
def Period (u v a p : Nat) : Prop :=
  ∀ m, a ≤ m → (value u v m = 0 ↔ value u v (m+p) = 0)

private theorem Period.shift (h : Period u v a p) (m : Nat) (hm : a ≤ m) (k : Nat) :
    value u v m = 0 ↔ value u v (m+k*p) = 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul, ← Nat.add_assoc]
    exact ih.trans (h (m+k*p) (by omega))

/-- A periodic tail supplies matching windows of arbitrary length.
The same centre works for every length. -/
theorem Period.match_all (h : Period u v a p) (hp : 0 < p) (L : Nat) :
    Match u v (30*((a+12)*p)) L := by
  let b := (a+12)*p
  have hb : a+12 ≤ b := Nat.le_mul_of_pos_right _ hp
  have hh : ∀ m, a ≤ m → (value u v m = 0 ↔ value u v (m+15*b) = 0) := by
    intro m hm
    unfold b
    rw [← Nat.mul_assoc]
    exact h.shift m hm _
  have ht : ∀ m, a ≤ m → (value u v m = 0 ↔ value u v (m+20*b) = 0) := by
    intro m hm
    unfold b
    rw [← Nat.mul_assoc]
    exact h.shift m hm _
  change Match u v (30*b) L
  refine ⟨by omega, by omega, ?_, ?_⟩
  · intro d hd i hi
    rcases hd with rfl | rfl
    · have := hh (30*b/2-i) (by omega)
      rwa [show 30*b/2-i+15*b = 30*b-i by omega] at this
    · have := ht (30*b/3-i) (by omega)
      rwa [show 30*b/3-i+20*b = 30*b-i by omega] at this
  · intro d hd i _ _
    rcases hd with rfl | rfl
    · have := hh (30*b/2+i) (by omega)
      rwa [show 30*b/2+i+15*b = 30*b+i by omega] at this
    · have := ht (30*b/3+i) (by omega)
      rwa [show 30*b/3+i+20*b = 30*b+i by omega] at this

/-- Any periodic tail must agree with the subtraction residues modulo 5
throughout the tail, even if the given period is much larger. -/
theorem Period.rigid [r : Rigid u v] (h : Period u v a p) (hp : 0 < p) (m : Nat) (hm : a ≤ m) :
    value u v m = 0 ↔ Ideal u v m := by
  have pat := (h.match_all hp m).pattern (Nat.le_refl m)
  rw [Nat.add_comm, ← Nat.mul_assoc] at pat
  exact (h.shift m hm _).trans pat

theorem Period.five_dvd [r : Rigid u v] (h : Period u v a p) (hp : 0 < p) : 5 ∣ p := by
  have pair := r.pair
  have h1 := ((h.rigid hp (5*a+1) (by omega)).symm.trans (h _ (by omega))).trans
    (h.rigid hp (5*a+1+p) (by omega))
  have h2 := ((h.rigid hp (5*a+2) (by omega)).symm.trans (h _ (by omega))).trans
    (h.rigid hp (5*a+2+p) (by omega))
  have h3 := ((h.rigid hp (5*a+3) (by omega)).symm.trans (h _ (by omega))).trans
    (h.rigid hp (5*a+3+p) (by omega))
  unfold Ideal at h1 h2 h3
  omega

theorem Period.five [r : Rigid u v] (h : Period u v a p) (hp : 0 < p) : Period u v a 5 := by
  intro m hm
  rw [h.rigid hp m hm, h.rigid hp (m+5) (by omega)]
  unfold Ideal
  omega

/-- A uniform bound would imply that the true zero indicator has
no eventual period. -/
theorem Period.no_bound [r : Rigid u v] (h : Period u v a p) (hp : 0 < p) (c : Nat) :
    ¬ PaperBound u v c := by
  intro hc
  have := (h.match_all hp c).bound hc
  omega

/-! ## Finite repetitions -/

variable {b : Nat}

/-- The interval [a,b] has period p in its zero indicator. -/
def Segment (u v a b p : Nat) : Prop :=
  ∀ m, a ≤ m → m+p ≤ b → (value u v m = 0 ↔ value u v (m+p) = 0)

private theorem Segment.shift (h : Segment u v a b p) (m k : Nat)
    (hm : a ≤ m) (hb : m+k*p ≤ b) :
    value u v m = 0 ↔ value u v (m+k*p) = 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul, ← Nat.add_assoc] at hb ⊢
    exact (ih (by omega)).trans (h (m+k*p) (by omega) hb)

private theorem Segment.same {x y i j r : Nat} (h : Segment u v a b p)
    (hx : a ≤ x ∧ x ≤ b) (hy : a ≤ y ∧ y ≤ b)
    (ex : x = r+i*p) (ey : y = r+j*p) :
    value u v x = 0 ↔ value u v y = 0 := by
  by_cases hij : i ≤ j
  · have e : y = x + (j-i)*p := by
      have := Nat.mul_le_mul_right p hij
      rw [Nat.mul_sub_right_distrib]
      omega
    rw [e] at hy ⊢
    exact h.shift _ _ hx.1 hy.2
  · have e : x = y + (i-j)*p := by
      have := Nat.mul_le_mul_right p (show j ≤ i by omega)
      rw [Nat.mul_sub_right_distrib]
      omega
    rw [e] at hx ⊢
    exact (h.shift _ _ hy.1 hx.2).symm

private theorem anchor (a : Nat) (hp : 0 < p) :
    ∃ k, a+4 ≤ 2*(k*p) ∧ 2*(k*p) ≤ a+3+2*p := by
  have h₁ := Nat.div_add_mod (a+3) (2*p)
  have h₂ := Nat.mod_lt (a+3) (show 0 < 2*p by omega)
  refine ⟨(a+3)/(2*p)+1, ?_⟩
  rw [Nat.succ_mul ((a+3)/(2*p)) p, Nat.mul_add, ← Nat.mul_assoc, Nat.mul_right_comm 2 ((a+3)/(2*p)) p]
  omega

private theorem Segment.match_at (h : Segment u v a b p) (k : Nat)
    (lo : a+4 ≤ 2*(k*p)) (hi : 6*(k*p)+L ≤ b) :
    Match u v (6*(k*p)) L := by
  refine ⟨by omega, by omega, ?_, ?_⟩
  · intro d hd i hi'
    rcases hd with rfl | rfl
    · have := h.shift (6*(k*p)/2-i) (3*k) (by omega)
      rw [Nat.mul_assoc] at this
      have e : 6*(k*p)/2-i+3*(k*p) = 6*(k*p)-i := by omega
      rw [e] at this
      exact this (by omega)
    · have := h.shift (6*(k*p)/3-i) (4*k) (by omega)
      rw [Nat.mul_assoc] at this
      have e : 6*(k*p)/3-i+4*(k*p) = 6*(k*p)-i := by omega
      rw [e] at this
      exact this (by omega)
  · intro d hd i _ hi'
    rcases hd with rfl | rfl
    · have := h.shift (6*(k*p)/2+i) (3*k) (by omega)
      rw [Nat.mul_assoc] at this
      have e : 6*(k*p)/2+i+3*(k*p) = 6*(k*p)+i := by omega
      rw [e] at this
      exact this (by omega)
    · have := h.shift (6*(k*p)/3+i) (4*k) (by omega)
      rw [Nat.mul_assoc] at this
      have e : 6*(k*p)/3+i+4*(k*p) = 6*(k*p)+i := by omega
      rw [e] at this
      exact this (by omega)

/-- A sufficiently long finite repetition forces the period to be a
multiple of five and fixes its phase, including both interval ends. -/
theorem Segment.rigid [r : Rigid u v] (h : Segment u v a b p) (hp : 0 < p) (hb : 3*a+7*p+12 ≤ b) :
    5 ∣ p ∧ ∀ m, a ≤ m → m ≤ b → (value u v m = 0 ↔ Ideal u v m) := by
  obtain ⟨k, lo, hi⟩ := anchor a hp
  have w := h.match_at (L := p+3) k lo (by omega)
  have d5 : 5 ∣ p := by
    have pair := r.pair
    have h1 := ((w.pattern (t := 1) (by omega)).symm.trans
      (h _ (by omega) (by omega))).trans (by
        rw [Nat.add_assoc]
        exact w.pattern (by omega) : value u v (6*(k*p)+1+p) = 0 ↔ Ideal u v (1+p))
    have h2 := ((w.pattern (t := 2) (by omega)).symm.trans
      (h _ (by omega) (by omega))).trans (by
        rw [Nat.add_assoc]
        exact w.pattern (by omega) : value u v (6*(k*p)+2+p) = 0 ↔ Ideal u v (2+p))
    have h3 := ((w.pattern (t := 3) (by omega)).symm.trans
      (h _ (by omega) (by omega))).trans (by
        rw [Nat.add_assoc]
        exact w.pattern (by omega) : value u v (6*(k*p)+3+p) = 0 ↔ Ideal u v (3+p))
    unfold Ideal at h1 h2 h3
    omega
  refine ⟨d5, ?_⟩
  intro m hm hm'
  have r := Nat.mod_lt m hp
  have q : m = m%p + (m/p)*p := by
    rw [Nat.mul_comm (m/p)]
    exact (Nat.mod_add_div _ _).symm
  have eq := h.same ⟨hm,hm'⟩
    (y := 6*(k*p) + m%p) ⟨by omega, by omega⟩ q (j := 6*k)
    (by rw [Nat.mul_assoc, Nat.add_comm])
  rw [eq, w.pattern (by omega)]
  have dm : 5 ∣ (m/p)*p := Nat.dvd_mul_left_of_dvd d5 _
  unfold Ideal
  omega

/-- The canonical phase reproduces itself. The longest division
is by three, so recurrence past b only needs the interval from a on. -/
theorem lock [r : Rigid u v] (h : ∀ m, a ≤ m → m ≤ b → (value u v m = 0 ↔ Ideal u v m))
    (hb : 3*a ≤ b) (m : Nat) (hm : a ≤ m) : value u v m = 0 ↔ Ideal u v m := by
  have pair := r.pair
  have ha : 2 ≤ a := by
    by_cases he : a = 0
    · have h0 := h 0 (by omega) (by omega)
      rcases pair with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
        exact (False.elim ((by unfold Ideal; decide +kernel : ¬ _) h0))
    by_cases he1 : a = 1
    · have h1 := h 1 (by omega) (by omega)
      rcases pair with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
        exact (False.elim ((by unfold Ideal; decide +kernel : ¬ _) h1))
    omega
  induction m using Nat.strongRecOn with
  | ind m ih =>
    by_cases endHere : m ≤ b
    · exact h m hm endHere
    have p := ih (m-u) (by omega) (by omega)
    have q := ih (m-v) (by omega) (by omega)
    rw [real_zero_iff (by omega) (by omega) (by omega)]
    constructor
    · rintro ⟨hv,hu,_⟩
      have nu : ¬ Ideal u v (m-v) := fun t => hv (q.mpr t)
      have nv : ¬ Ideal u v (m-u) := fun t => hu (p.mpr t)
      unfold Ideal at *
      omega
    · intro good
      refine ⟨fun z => ?_, fun z => ?_, ?_⟩
      · have := q.mp z
        unfold Ideal at *
        omega
      · have := p.mp z
        unfold Ideal at *
        omega
      · intro g
        rcases gate_cases g with ⟨hd,z⟩ | ⟨hd,z⟩
        · exact ideal_div (.inl rfl) hd (.inr good)
            ((ih (m/2) (by omega) (by omega)).mp z)
        · exact ideal_div (.inr rfl) hd (.inr good)
            ((ih (m/3) (by omega) (by omega)).mp z)

/-- A finite certificate for a permanent periodic tail. -/
theorem Segment.permanent [r : Rigid u v] (h : Segment u v a b p) (hp : 0 < p) (hb : 3*a+7*p+12 ≤ b) :
    Period u v a 5 := by
  have tail := lock (h.rigid hp hb).2 (by omega)
  intro m hm
  rw [tail _ hm, tail _ (by omega)]
  unfold Ideal
  omega

theorem Segment.no_bound [r : Rigid u v] (h : Segment u v a b p) (hp : 0 < p)
    (hb : 3*a+7*p+12 ≤ b) (c : Nat) : ¬ PaperBound u v c :=
  (h.permanent hp hb).no_bound (by decide) c

end IMark.Long.Matching
