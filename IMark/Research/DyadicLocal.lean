import IMark.Research.Tracks

/-!
# Ordinary third inputs and the dyadic rows

The ordinary period-five word has zeros at the two subtraction
residues. We use three rows of heaps centred at 5m, 5⌊m/2⌋ and
5⌊m/4⌋. If their exact thirds are ordinary, a new run of losing
centres cannot start. If the rows also have no losing centres,
neither exceptional residue can occur at the root.

The finite implications use only the displayed recurrence instances.
-/

namespace IMark.Dyadic

open Long Long.Tracks

variable {u m d i n : Nat}

def Ordinary (u n : Nat) : Prop :=
  value u (5-u) n = 0 ↔ n%5 = u ∨ n%5 = 5-u

def Center (u n : Nat) : Prop := 5 ∣ n ∧ value u (5-u) n = 0

def Extra (u n : Nat) : Prop :=
  value u (5-u) n = 0 ∧ n%5 ≠ u ∧ n%5 ≠ 5-u

private theorem gates (hn : 4 ≤ n) :
    0 ∈ Long.divValues u (5-u) n ↔
      (2 ∣ n ∧ value u (5-u) (n/2) = 0) ∨ (3 ∣ n ∧ value u (5-u) (n/3) = 0) := by
  constructor
  · intro h
    obtain ⟨q,hq,z⟩ := List.mem_map.mp h
    obtain ⟨r,hr,_,_,he,rfl⟩ := mem_divisions.mp hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl | rfl
    · exact .inl ⟨he,z⟩
    · exact .inr ⟨he,z⟩
  · rintro (⟨hd,hz⟩|⟨hd,hz⟩)
    · exact List.mem_map.mpr ⟨_,mem_divisions.mpr ⟨2,by simp,by decide,by omega,hd,rfl⟩,hz⟩
    · exact List.mem_map.mpr ⟨_,mem_divisions.mpr ⟨3,by simp,by decide,by omega,hd,rfl⟩,hz⟩

/-- A window around a centre at a dyadic quotient. -/
def Around (m d n : Nat) : Prop :=
  (d = 1 ∨ d = 2 ∨ d = 4) ∧ 5*(m/d) ≤ n+60 ∧ n ≤ 5*(m/d)+60

def Thirds (u m : Nat) : Prop :=
  ∀ d n, Around m d n → 3 ∣ n → Ordinary u (n/3)

def Clear (u m : Nat) : Prop :=
  ∀ d n, Around m d n → ¬ Center u n

private def slot (u m d i : Nat) := value u (5-u) (5*(m/d)+i-60) = 0

private theorem clear_slot (h : Clear u m) (d i : Nat)
    (hd : d = 1 ∨ d = 2 ∨ d = 4) (hi : i ≤ 120 ∧ i%5 = 0) : ¬ slot u m d i := by
  intro hit
  exact h d (5*(m/d)+i-60) ⟨hd,by omega,by omega⟩ ⟨by omega,hit⟩

set_option maxHeartbeats 1500000 in
private theorem row (hu : u = 1 ∨ u = 2) (hm : 100 ≤ m) (h : Thirds u m)
    (d i : Nat) (hd : d = 1 ∨ d = 2 ∨ d = 4) (hi : 20 ≤ i ∧ i ≤ 100) :
    slot u m d i ↔ ¬ slot u m d (i-(5-u)) ∧ ¬ slot u m d (i-u) ∧
      ¬ (m/d%2 = i%2 ∧ slot u m (d*2) ((i+60+5*(i%2))/2)) ∧
      ¬ (m/d%3 = i%3 ∧ (i%5 = 3-u ∨ i%5 = 2+u)) := by
  have big : 25 ≤ m/d := by rcases hd with rfl|rfl|rfl <;> omega
  let n := 5*(m/d)+i-60
  have hn : 4 ≤ n := by unfold n; omega
  have half : (2 ∣ n ∧ value u (5-u) (n/2) = 0) ↔
      m/d%2 = i%2 ∧ slot u m (d*2) ((i+60+5*(i%2))/2) := by
    have iff : 2 ∣ n ↔ m/d%2 = i%2 := by unfold n; omega
    by_cases e : 2 ∣ n
    · have eq : n/2 = 5*(m/(d*2))+(i+60+5*(i%2))/2-60 := by
        rw [← Nat.div_div_eq_div_mul]
        unfold n at *
        omega
      unfold slot
      rw [iff,eq]
    · simp [e,← iff]
  have third : (3 ∣ n ∧ value u (5-u) (n/3) = 0) ↔
      m/d%3 = i%3 ∧ (i%5 = 3-u ∨ i%5 = 2+u) := by
    have iff : 3 ∣ n ↔ m/d%3 = i%3 := by unfold n; omega
    by_cases e : 3 ∣ n
    · have pure := h d n ⟨hd,by unfold n; omega,by unfold n; omega⟩ e
      rw [iff,show (value u (5-u) (n/3) = 0) ↔ _ from pure]
      unfold n at *
      rcases hu with rfl|rfl <;> omega
    · simp [e,← iff]
  have law := real_zero_iff (by omega : 0 < u) (by omega : u < 5-u) (by omega : 5-u ≤ n)
  rw [gates hn,half,third,not_or] at law
  rw [show n-(5-u) = 5*(m/d)+(i-(5-u))-60 by unfold n; omega,
    show n-u = 5*(m/d)+(i-u)-60 by unfold n; omega] at law
  exact law

set_option maxHeartbeats 6000000 in
private theorem left1 (hm : 100 ≤ m) (h : Thirds 1 m) (c : Clear 1 m) :
    slot 1 m 1 58 → False := by
  intro now
  have h1_46 := row (by decide) hm h 1 46 (by decide) (by decide)
  have h1_48 := row (by decide) hm h 1 48 (by decide) (by decide)
  have h1_49 := row (by decide) hm h 1 49 (by decide) (by decide)
  have h1_50 := row (by decide) hm h 1 50 (by decide) (by decide)
  have h1_50c := clear_slot c 1 50 (by decide) (by decide)
  have h1_53 := row (by decide) hm h 1 53 (by decide) (by decide)
  have h1_54 := row (by decide) hm h 1 54 (by decide) (by decide)
  have h1_58 := row (by decide) hm h 1 58 (by decide) (by decide)
  have h2_56 := row (by decide) hm h 2 56 (by decide) (by decide)
  have h2_57 := row (by decide) hm h 2 57 (by decide) (by decide)
  have h2_60 := row (by decide) hm h 2 60 (by decide) (by decide)
  have h2_60c := clear_slot c 2 60 (by decide) (by decide)
  have h4_60c := clear_slot c 4 60 (by decide) (by decide)
  simp at *
  grind only

set_option maxHeartbeats 6000000 in
private theorem onset1 (hm : 100 ≤ m) (h : Thirds 1 m) :
    slot 1 m 1 60 → slot 1 m 1 55 := by
  intro now
  apply Classical.byContradiction
  intro before
  have h1_27 := row (by decide) hm h 1 27 (by decide) (by decide)
  have h1_30 := row (by decide) hm h 1 30 (by decide) (by decide)
  have h1_31 := row (by decide) hm h 1 31 (by decide) (by decide)
  have h1_35 := row (by decide) hm h 1 35 (by decide) (by decide)
  have h1_38 := row (by decide) hm h 1 38 (by decide) (by decide)
  have h1_39 := row (by decide) hm h 1 39 (by decide) (by decide)
  have h1_40 := row (by decide) hm h 1 40 (by decide) (by decide)
  have h1_41 := row (by decide) hm h 1 41 (by decide) (by decide)
  have h1_42 := row (by decide) hm h 1 42 (by decide) (by decide)
  have h1_43 := row (by decide) hm h 1 43 (by decide) (by decide)
  have h1_45 := row (by decide) hm h 1 45 (by decide) (by decide)
  have h1_46 := row (by decide) hm h 1 46 (by decide) (by decide)
  have h1_47 := row (by decide) hm h 1 47 (by decide) (by decide)
  have h1_48 := row (by decide) hm h 1 48 (by decide) (by decide)
  have h1_49 := row (by decide) hm h 1 49 (by decide) (by decide)
  have h1_50 := row (by decide) hm h 1 50 (by decide) (by decide)
  have h1_51 := row (by decide) hm h 1 51 (by decide) (by decide)
  have h1_52 := row (by decide) hm h 1 52 (by decide) (by decide)
  have h1_53 := row (by decide) hm h 1 53 (by decide) (by decide)
  have h1_54 := row (by decide) hm h 1 54 (by decide) (by decide)
  have h1_55 := row (by decide) hm h 1 55 (by decide) (by decide)
  have h1_56 := row (by decide) hm h 1 56 (by decide) (by decide)
  have h1_57 := row (by decide) hm h 1 57 (by decide) (by decide)
  have h1_58 := row (by decide) hm h 1 58 (by decide) (by decide)
  have h1_59 := row (by decide) hm h 1 59 (by decide) (by decide)
  have h1_60 := row (by decide) hm h 1 60 (by decide) (by decide)
  have h2_48 := row (by decide) hm h 2 48 (by decide) (by decide)
  have h2_49 := row (by decide) hm h 2 49 (by decide) (by decide)
  have h2_50 := row (by decide) hm h 2 50 (by decide) (by decide)
  have h2_52 := row (by decide) hm h 2 52 (by decide) (by decide)
  have h2_53 := row (by decide) hm h 2 53 (by decide) (by decide)
  have h2_54 := row (by decide) hm h 2 54 (by decide) (by decide)
  have h2_55 := row (by decide) hm h 2 55 (by decide) (by decide)
  have h2_56 := row (by decide) hm h 2 56 (by decide) (by decide)
  have h2_58 := row (by decide) hm h 2 58 (by decide) (by decide)
  have h2_59 := row (by decide) hm h 2 59 (by decide) (by decide)
  have h2_60 := row (by decide) hm h 2 60 (by decide) (by decide)
  have h2_61 := row (by decide) hm h 2 61 (by decide) (by decide)
  have h2_62 := row (by decide) hm h 2 62 (by decide) (by decide)
  have h4_57 := row (by decide) hm h 4 57 (by decide) (by decide)
  have h4_60 := row (by decide) hm h 4 60 (by decide) (by decide)
  simp at *
  rcases (show m%3 = 0 ∨ m%3 = 1 ∨ m%3 = 2 by omega) with hd|hd|hd <;>
    grind (branches := 4096) only

set_option maxHeartbeats 6000000 in
private theorem right1 (hm : 100 ≤ m) (h : Thirds 1 m) (c : Clear 1 m) :
    slot 1 m 1 62 → False := by
  intro now
  have h1_52 := row (by decide) hm h 1 52 (by decide) (by decide)
  have h1_56 := row (by decide) hm h 1 56 (by decide) (by decide)
  have h1_57 := row (by decide) hm h 1 57 (by decide) (by decide)
  have h1_59 := row (by decide) hm h 1 59 (by decide) (by decide)
  have h1_60 := row (by decide) hm h 1 60 (by decide) (by decide)
  have h1_60c := clear_slot c 1 60 (by decide) (by decide)
  have h1_61 := row (by decide) hm h 1 61 (by decide) (by decide)
  have h1_62 := row (by decide) hm h 1 62 (by decide) (by decide)
  have h2_55c := clear_slot c 2 55 (by decide) (by decide)
  have h2_58 := row (by decide) hm h 2 58 (by decide) (by decide)
  have h2_59 := row (by decide) hm h 2 59 (by decide) (by decide)
  have h2_61 := row (by decide) hm h 2 61 (by decide) (by decide)
  have h2_62 := row (by decide) hm h 2 62 (by decide) (by decide)
  have h2_63 := row (by decide) hm h 2 63 (by decide) (by decide)
  have h2_64 := row (by decide) hm h 2 64 (by decide) (by decide)
  have h2_65 := row (by decide) hm h 2 65 (by decide) (by decide)
  have h2_65c := clear_slot c 2 65 (by decide) (by decide)
  have h4_60c := clear_slot c 4 60 (by decide) (by decide)
  have h4_62 := row (by decide) hm h 4 62 (by decide) (by decide)
  have h4_64 := row (by decide) hm h 4 64 (by decide) (by decide)
  have h4_65 := row (by decide) hm h 4 65 (by decide) (by decide)
  have h4_65c := clear_slot c 4 65 (by decide) (by decide)
  simp at *
  grind only

set_option maxHeartbeats 6000000 in
private theorem onset2 (hm : 100 ≤ m) (h : Thirds 2 m) :
    slot 2 m 1 60 → slot 2 m 1 55 := by
  intro now
  apply Classical.byContradiction
  intro before
  have h1_44 := row (by decide) hm h 1 44 (by decide) (by decide)
  have h1_45 := row (by decide) hm h 1 45 (by decide) (by decide)
  have h1_46 := row (by decide) hm h 1 46 (by decide) (by decide)
  have h1_47 := row (by decide) hm h 1 47 (by decide) (by decide)
  have h1_48 := row (by decide) hm h 1 48 (by decide) (by decide)
  have h1_49 := row (by decide) hm h 1 49 (by decide) (by decide)
  have h1_50 := row (by decide) hm h 1 50 (by decide) (by decide)
  have h1_51 := row (by decide) hm h 1 51 (by decide) (by decide)
  have h1_52 := row (by decide) hm h 1 52 (by decide) (by decide)
  have h1_53 := row (by decide) hm h 1 53 (by decide) (by decide)
  have h1_54 := row (by decide) hm h 1 54 (by decide) (by decide)
  have h1_55 := row (by decide) hm h 1 55 (by decide) (by decide)
  have h1_56 := row (by decide) hm h 1 56 (by decide) (by decide)
  have h1_57 := row (by decide) hm h 1 57 (by decide) (by decide)
  have h1_58 := row (by decide) hm h 1 58 (by decide) (by decide)
  have h1_60 := row (by decide) hm h 1 60 (by decide) (by decide)
  have h2_55 := row (by decide) hm h 2 55 (by decide) (by decide)
  have h2_56 := row (by decide) hm h 2 56 (by decide) (by decide)
  have h2_57 := row (by decide) hm h 2 57 (by decide) (by decide)
  have h2_58 := row (by decide) hm h 2 58 (by decide) (by decide)
  have h2_59 := row (by decide) hm h 2 59 (by decide) (by decide)
  have h2_60 := row (by decide) hm h 2 60 (by decide) (by decide)
  have h2_61 := row (by decide) hm h 2 61 (by decide) (by decide)
  have h4_61 := row (by decide) hm h 4 61 (by decide) (by decide)
  simp at *
  grind only

set_option maxHeartbeats 6000000 in
private theorem left2 (hm : 100 ≤ m) (h : Thirds 2 m) (c : Clear 2 m) :
    slot 2 m 1 59 → False := by
  intro now
  have h1_49 := row (by decide) hm h 1 49 (by decide) (by decide)
  have h1_52 := row (by decide) hm h 1 52 (by decide) (by decide)
  have h1_53 := row (by decide) hm h 1 53 (by decide) (by decide)
  have h1_54 := row (by decide) hm h 1 54 (by decide) (by decide)
  have h1_55 := row (by decide) hm h 1 55 (by decide) (by decide)
  have h1_55c := clear_slot c 1 55 (by decide) (by decide)
  have h1_56 := row (by decide) hm h 1 56 (by decide) (by decide)
  have h1_57 := row (by decide) hm h 1 57 (by decide) (by decide)
  have h1_59 := row (by decide) hm h 1 59 (by decide) (by decide)
  have h2_58 := row (by decide) hm h 2 58 (by decide) (by decide)
  have h2_60 := row (by decide) hm h 2 60 (by decide) (by decide)
  have h2_60c := clear_slot c 2 60 (by decide) (by decide)
  have h2_62 := row (by decide) hm h 2 62 (by decide) (by decide)
  have h2_63 := row (by decide) hm h 2 63 (by decide) (by decide)
  have h2_65 := row (by decide) hm h 2 65 (by decide) (by decide)
  have h2_65c := clear_slot c 2 65 (by decide) (by decide)
  have h4_60c := clear_slot c 4 60 (by decide) (by decide)
  simp at *
  grind only

set_option maxHeartbeats 6000000 in
private theorem right2 (hm : 100 ≤ m) (h : Thirds 2 m) (c : Clear 2 m) :
    slot 2 m 1 61 → False := by
  intro now
  have h1_51 := row (by decide) hm h 1 51 (by decide) (by decide)
  have h1_52 := row (by decide) hm h 1 52 (by decide) (by decide)
  have h1_53 := row (by decide) hm h 1 53 (by decide) (by decide)
  have h1_55 := row (by decide) hm h 1 55 (by decide) (by decide)
  have h1_56 := row (by decide) hm h 1 56 (by decide) (by decide)
  have h1_57 := row (by decide) hm h 1 57 (by decide) (by decide)
  have h1_58 := row (by decide) hm h 1 58 (by decide) (by decide)
  have h1_60 := row (by decide) hm h 1 60 (by decide) (by decide)
  have h1_60c := clear_slot c 1 60 (by decide) (by decide)
  have h1_61 := row (by decide) hm h 1 61 (by decide) (by decide)
  have h2_49 := row (by decide) hm h 2 49 (by decide) (by decide)
  have h2_52 := row (by decide) hm h 2 52 (by decide) (by decide)
  have h2_53 := row (by decide) hm h 2 53 (by decide) (by decide)
  have h2_54 := row (by decide) hm h 2 54 (by decide) (by decide)
  have h2_55 := row (by decide) hm h 2 55 (by decide) (by decide)
  have h2_55c := clear_slot c 2 55 (by decide) (by decide)
  have h2_57 := row (by decide) hm h 2 57 (by decide) (by decide)
  have h2_59 := row (by decide) hm h 2 59 (by decide) (by decide)
  have h2_60c := clear_slot c 2 60 (by decide) (by decide)
  have h4_56 := row (by decide) hm h 4 56 (by decide) (by decide)
  have h4_60c := clear_slot c 4 60 (by decide) (by decide)
  have h4_61 := row (by decide) hm h 4 61 (by decide) (by decide)
  have h4_62 := row (by decide) hm h 4 62 (by decide) (by decide)
  have h4_63 := row (by decide) hm h 4 63 (by decide) (by decide)
  have h4_65 := row (by decide) hm h 4 65 (by decide) (by decide)
  have h4_65c := clear_slot c 4 65 (by decide) (by decide)
  simp at *
  grind only

/-- With ordinary thirds a losing multiple of five must continue a run. -/
theorem previous (hu : u = 1 ∨ u = 2) (hm : 100 ≤ m) (h : Thirds u m)
    (now : value u (5-u) (5*m) = 0) : value u (5-u) (5*m-5) = 0 := by
  have hs : slot u m 1 60 := by simpa [slot] using now
  have before : slot u m 1 55 := by
    rcases hu with rfl|rfl
    · exact onset1 hm h hs
    · exact onset2 hm h hs
  simpa [slot,show 5*m+55-60 = 5*m-5 by omega] using before

/-- The two exceptional residues cannot occur if all three rows
have no losing centre and the exact thirds are ordinary. -/
theorem no_side (hu : u = 1 ∨ u = 2) (hm : 100 ≤ m) (h : Thirds u m) (c : Clear u m) :
    value u (5-u) (5*m-(3-u)) ≠ 0 ∧ value u (5-u) (5*m+(3-u)) ≠ 0 := by
  rcases hu with rfl | rfl
  · constructor
    · intro e
      apply left1 hm h c
      simpa [slot,show 5*m+58-60 = 5*m-2 by omega] using e
    · intro e
      apply right1 hm h c
      simpa [slot,show 5*m+62-60 = 5*m+2 by omega] using e
  · constructor
    · intro e
      apply left2 hm h c
      simpa [slot,show 5*m+59-60 = 5*m-1 by omega] using e
    · intro e
      apply right2 hm h c
      simpa [slot,show 5*m+61-60 = 5*m+1 by omega] using e

theorem no_extra (hu : u = 1 ∨ u = 2) (hn : 505 ≤ n)
    (around : ∀ m, n ≤ 5*m+2 → 5*m ≤ n+2 → Thirds u m ∧ Clear u m) : ¬ Extra u n := by
  rintro ⟨now,h₁,h₂⟩
  let m := (n+2)/5
  obtain ⟨h,c⟩ := around m (by unfold m; omega) (by unfold m; omega)
  have hm : 100 ≤ m := by unfold m; omega
  have side := no_side hu hm h c
  have cases : n = 5*m ∨ n = 5*m-(3-u) ∨ n = 5*m+(3-u) := by
    unfold m
    rcases hu with rfl | rfl <;> omega
  rcases cases with e|e|e
  · exact c 1 n ⟨by decide,by omega,by omega⟩ ⟨by omega,now⟩
  · exact side.1 (e ▸ now)
  · exact side.2 (e ▸ now)

/-- The only causes for a missing ordinary zero are exceptional zeros
at one of the subtraction or division followers. -/
theorem ordinary (hu : u = 1 ∨ u = 2) (hn : 5 ≤ n)
    (near : ∀ t, t ≤ n → n ≤ t+4 → ¬ Extra u t)
    (half : 2 ∣ n → ¬ Extra u (n/2)) (third : 3 ∣ n → ¬ Extra u (n/3)) :
    Ordinary u n := by
  constructor
  · intro hz
    by_cases e : n%5 = u
    · exact .inl e
    · exact .inr (Classical.byContradiction fun he =>
        near n (by omega) (by omega) ⟨hz,e,he⟩)
  · intro want
    rw [real_zero_iff (by omega) (by omega) (by omega),gates (by omega)]
    refine ⟨?_,?_,?_⟩
    · intro h
      exact near (n-(5-u)) (by omega) (by omega) ⟨h,by rcases hu with rfl|rfl <;> omega,
        by rcases hu with rfl|rfl <;> omega⟩
    · intro h
      exact near (n-u) (by omega) (by omega) ⟨h,by rcases hu with rfl|rfl <;> omega,
        by rcases hu with rfl|rfl <;> omega⟩
    · rintro (⟨d,z⟩|⟨d,z⟩)
      · exact half d ⟨z,by rcases hu with rfl|rfl <;> omega,by rcases hu with rfl|rfl <;> omega⟩
      · exact third d ⟨z,by rcases hu with rfl|rfl <;> omega,by rcases hu with rfl|rfl <;> omega⟩

end IMark.Dyadic
