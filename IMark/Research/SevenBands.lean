import IMark.Research.RankLayers

/-!
# Finite sets of possible Grundy values for subtraction pairs of sum seven

All three games use exact division by 2 and 3. From heap ten on, the
true value lies in the entry indexed by the heap modulo 42. To check the
induction, we allow every possible combination of follower values in
their respective sets, without needing to know which ones really occur.
-/

namespace IMark.Long.Seven

variable {u m n j : Nat}

private def table : Nat → Array (List Nat)
  | 1 => #[[0,2,3,4], [1], [0], [2,3], [1], [0], [1,2,3],
           [0], [1,2], [0], [2], [1], [0], [1],
           [0,2,3], [1], [0], [2], [1,3], [0], [1,2,3],
           [0,2,3], [1,2,3], [0], [1,2,3], [1,2], [0], [1],
           [0,2,3], [1], [0], [1,2], [1,2], [0], [1,2,3],
           [0], [1,2], [0], [1,2], [2,3], [0], [1]]
  | 2 => #[[0,2,3,4], [1,2], [1,2,3], [0], [0], [1], [1,2,3],
           [0], [1,2], [1], [0], [0], [1,2], [1,2],
           [0,2,3], [2,3], [1,2,3], [0], [0], [1], [1],
           [0,2,3], [2], [1], [0], [0], [1,2,3], [1,3],
           [0,2,3], [1,2], [1,2,3], [0], [0], [1], [1,2],
           [0], [1,2,3], [1], [0], [0], [1,2], [1,2]]
  | 3 => #[[0,2,3,4], [0], [1], [1], [1,2,3], [2], [0],
           [0], [0], [3], [1,2], [1], [1,2], [0],
           [0,2,3], [0], [1,2], [1], [1,2,3], [1,2], [0],
           [0,2,3], [0], [1,2], [1,2,3], [1], [1,2], [0],
           [0,2,3], [0], [1,2,3], [1], [1,2,3], [2,3], [0],
           [0], [0], [1], [1,2], [1], [2], [0]]
  | _ => #[]

/-- An overestimate of the possible values in one residue class. -/
def band (u m : Nat) : List Nat := (table u)[m%42]?.getD []

private theorem band_eq (u : Nat) (h : m%42 = n%42) : band u m = band u n := by
  unfold band
  rw [h]

private def halves (u r : Nat) : List (List Nat) :=
  if 2 ∣ r then (band u (r/2) ++ band u (r/2+21)).map fun x => [x]
  else [[]]

private def thirds (u r : Nat) : List (List Nat) :=
  if 3 ∣ r then (band u (r/3) ++ band u (r/3+14) ++ band u (r/3+28)).map fun x => [x]
  else [[]]

/-- The residue of an exact half is determined up to two choices, that
of an exact third up to three. -/
def options (u r : Nat) : List (List Nat) :=
  (halves u r).flatMap fun xs => (thirds u r).map fun ys => xs ++ ys

private theorem options_of_bands (hm : 0 < m)
    (hh : value u (7-u) (m/2) ∈ band u (m/2))
    (ht : value u (7-u) (m/3) ∈ band u (m/3)) :
    divValues u (7-u) m ∈ options u (m%42) := by
  let f := value u (7-u)
  have hal : (if 2 ∣ m then [f (m/2)] else []) ∈ halves u (m%42) := by
    by_cases he : 2 ∣ m
    · simp [halves, he, show 2 ∣ m%42 by omega]
      have hc : (m/2)%42 = (m%42/2)%42 ∨ (m/2)%42 = (m%42/2+21)%42 := by omega
      rcases hc with h | h
      · exact Or.inl (by rw [← band_eq u h]; exact hh)
      · exact Or.inr (by rw [← band_eq u h]; exact hh)
    simp [halves, he, show ¬ 2 ∣ m%42 by omega]
  have tri : (if 3 ∣ m then [f (m/3)] else []) ∈ thirds u (m%42) := by
    by_cases he : 3 ∣ m
    · simp [thirds, he, show 3 ∣ m%42 by omega]
      have hc : (m/3)%42 = (m%42/3)%42 ∨ (m/3)%42 = (m%42/3+14)%42 ∨
          (m/3)%42 = (m%42/3+28)%42 := by omega
      rcases hc with h | h | h
      · left; rw [← band_eq u h]; exact ht
      · right; left; rw [← band_eq u h]; exact ht
      · right; right; rw [← band_eq u h]; exact ht
    simp [thirds, he, show ¬ 3 ∣ m%42 by omega]
  apply List.mem_flatMap.mpr
  refine ⟨_, hal, List.mem_map.mpr ⟨_, tri, ?_⟩⟩
  by_cases h₂ : 2 ∣ m <;> by_cases h₃ : 3 ∣ m <;>
    simp [divValues, divisions, f, hm, h₂, h₃]

private def closed (u r : Nat) : Bool :=
  (band u (42+r-(7-u))).all fun x =>
    (band u (42+r-u)).all fun y =>
      (options u r).all fun d => (band u r).contains (mex (x :: y :: d))

private theorem closure : ∀ u : Fin 4, 0 < u.val →
    ∀ r : Fin 42, closed u.val r.val = true := by
  decide +kernel

private def prefixTable : Nat → Array Nat
  | 1 => #[0,1,0,2,1,0,1,0,2,0,2,1,0,1,3,1,0,2,3,0,1,2,3,0,1,2,0,1,0,1,0]
  | 2 => #[0,0,1,1,0,2,2,0,3,2,0,0,1,1,3,3,1,0,0,1,1,2,2,1,0,0,3,1,0,2,1]
  | 3 => #[0,0,1,1,2,2,0,0,0,3,1,1,1,0,2,0,2,1,1,1,0,2,0,2,3,1,1,0,0,0,2]
  | _ => #[]

private def entry (u m : Nat) := (prefixTable u)[m]?.getD 0

private theorem initial : ∀ u : Fin 4, 0 < u.val → ∀ m : Fin 31,
    entry u.val m.val = mex ((moves u.val (7-u.val) m.val).map (entry u.val)) ∧
    (10 ≤ m.val → entry u.val m.val ∈ band u.val m.val) := by
  decide +kernel

private theorem small (hu : 0 < u) (hv : u < 7-u) (hm : m < 31) :
    value u (7-u) m = entry u m := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    have hc : entry u m = mex ((moves u (7-u) m).map (entry u)) :=
      (initial ⟨u, by omega⟩ hu ⟨m, hm⟩).1
    rw [value_eq, hc]
    apply congrArg mex
    apply List.map_congr_left
    intro q hq
    exact ih q (smaller hq) (Nat.lt_trans (smaller hq) hm)

theorem value_mem (hu : 0 < u) (hv : u < 7-u) (hm : 10 ≤ m) :
    value u (7-u) m ∈ band u m := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    by_cases hs : m < 31
    · rw [small hu hv hs]
      exact (initial ⟨u, by omega⟩ hu ⟨m, hs⟩).2 hm
    have h₁ := ih (m-(7-u)) (by omega) (by omega)
    have h₂ := ih (m-u) (by omega) (by omega)
    have hd := options_of_bands (m := m) (u := u) (by omega)
      (ih (m/2) (by omega) (by omega)) (ih (m/3) (by omega) (by omega))
    have hc : closed u (m%42) = true :=
      closure ⟨u, by omega⟩ hu ⟨m%42, by omega⟩
    simp only [closed, List.all_eq_true, List.contains_iff_mem] at hc
    rw [band_eq u (m := 42+m%42-(7-u)) (n := m-(7-u)) (by omega),
      band_eq u (m := 42+m%42-u) (n := m-u) (by omega),
      band_eq u (m := m%42) (n := m) (by omega)] at hc
    rw [real_follows hu hv 0 m (by omega)]
    exact hc _ h₁ _ h₂ _ hd

theorem options_mem (hu : 0 < u) (hv : u < 7-u) (hm : 30 ≤ m) :
    divValues u (7-u) m ∈ options u (m%42) :=
  options_of_bands (by omega) (value_mem hu hv (by omega)) (value_mem hu hv (by omega))

private theorem early16 (m : Nat) : value 1 6 m ∈ band 1 m := by
  by_cases hm : m < 10
  · have he : value 1 6 m = entry 1 m :=
      small (by decide) (by decide) (by omega)
    rw [he]
    exact (by decide +kernel : ∀ x : Fin 10, entry 1 x.val ∈ band 1 x.val) ⟨m, hm⟩
  exact value_mem (by decide : 0 < 1) (by decide) (by omega)

theorem options16 (hm : 0 < m) : divValues 1 6 m ∈ options 1 (m%42) :=
  options_of_bands (u := 1) hm (early16 _) (early16 _)

theorem early25 : value 2 5 12 = 1 ∧ value 2 5 30 = 1 := by
  have h (x : Nat) (hx : x < 31) : value 2 5 x = entry 2 x :=
    small (u := 2) (by decide) (by decide) hx
  rw [h 12 (by decide), h 30 (by decide)]
  decide +kernel

def letters (u j r : Nat) : List Bool :=
  (band u r).flatMap fun z =>
    (options u r).map fun xs => decide (z < j ∨ j ∈ xs)

theorem letter_mem (hu : 0 < u) (hv : u < 7-u) (hm : 30 ≤ m) :
    Rank.block u (7-u) j m ∈ letters u j (m%42) := by
  apply List.mem_flatMap.mpr
  have hz := value_mem hu hv (m := m) (by omega)
  rw [band_eq u (m := m) (n := m%42) (by omega)] at hz
  exact ⟨_, hz, List.mem_map.mpr ⟨_, options_mem hu hv hm, rfl⟩⟩

end IMark.Long.Seven
