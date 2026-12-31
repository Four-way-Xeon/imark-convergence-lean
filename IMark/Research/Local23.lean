import IMark.LongGame

/-!
# A local obstruction for the game with subtractions 2 and 3

If the two classes adjacent to a heap modulo 5 contain no true zero on the
window from 26 places before to 31 places after, neither exact division of
that heap can lead to a true zero. The proof uses the recurrence at the
heap, its two possible parents and the next level of division followers.
-/

namespace IMark.Long.Local23

private def Z (n : Nat) : Prop := value 2 3 n = 0
private def H (d n : Nat) : Prop := d ∣ n ∧ Z (n/d)

/-- Neither of the residues next to `n` modulo 5 has a zero in the window. -/
def Quiet (n : Nat) : Prop :=
  ∀ j, n ≤ j + 26 → j ≤ n + 31 →
    ((j+1)%5 = n%5 ∨ j%5 = (n+1)%5) → value 2 3 j ≠ 0

private theorem excluded {j n : Nat} (h : Z n) (hj : j ∈ moves 2 3 n) : ¬ Z j := by
  intro hz
  unfold Z at *
  rw [value_eq] at h
  exact (mex_eq_zero_iff _).mp h (List.mem_map.mpr ⟨j, hj, hz⟩)

private theorem s2 (n : Nat) : Z (n+2) → ¬ Z n := by
  intro h
  exact excluded h (by simp [moves, IMark.moves]; split <;> simp <;> omega)

private theorem s3 (n : Nat) : Z (n+3) → ¬ Z n := by
  intro h
  exact excluded h (by simp [moves])

private theorem divides {d q : Nat} (hd : d = 2 ∨ d = 3) (hq : 0 < q) (z : Z q) :
    ¬ Z (d*q) := by
  intro h
  apply excluded h _ z
  have hm : q ∈ divisions [2,3] (d*q) :=
    mem_divisions.mpr ⟨d, by simp [hd], by omega, by rcases hd with rfl|rfl <;> omega,
      Nat.dvd_mul_right d q, by rcases hd with rfl|rfl <;> omega⟩
  simp only [moves, IMark.moves]
  split <;> split <;> simp [hm]

private theorem step (r : Nat) :
    Z (r+3) ∨ Z r ∨ Z (r+1) ∨ H 2 (r+3) ∨ H 3 (r+3) := by
  by_cases z : Z (r+3)
  · exact .inl z
  by_cases a : Z r
  · exact .inr (.inl a)
  by_cases b : Z (r+1)
  · exact .inr (.inr (.inl b))
  have gate : 0 ∈ divValues 2 3 (r+3) := by
    apply Classical.byContradiction
    intro absent
    apply z
    unfold Z
    rw [real_follows (u := 2) (v := 3) (by decide) (by decide) 0 (r+3) (by omega),
      mex_eq_zero_iff]
    simp [absent]
    exact ⟨fun he => a he.symm, fun he => b he.symm⟩
  obtain ⟨q, hq, hz⟩ := List.mem_map.mp gate
  obtain ⟨d, hd, _, _, hv, rfl⟩ := mem_divisions.mp hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  refine .inr (.inr (.inr ?_))
  rcases hd with rfl|rfl
  · exact .inl ⟨hv, hz⟩
  · exact .inr ⟨hv, hz⟩

private theorem noDiv {d n : Nat} (h : ¬ d ∣ n) : ¬ H d n := fun v => h v.1

private theorem gateAt {a b n : Nat} (x : a + 3 = n) (y : b + 2 = n)
    (hn : ¬ Z n) (ha : ¬ Z a) (hb : ¬ Z b) : H 2 n ∨ H 3 n := by
  have hb' : b = a + 1 := by omega
  subst b n
  exact (((step a).resolve_left hn).resolve_left ha).resolve_left hb

/- Fix the putative zero quotient q = k + 12. For x = k + i,
the A rules exclude a zero at x ≡ q−1 when the other divisor does
not divide x. The B rules propagate a zero from x ≡ q+1 to x+1
when the other divisor cannot supply the required division move.
B3 allows one further case by checking the common grandparent. -/
private theorem A2 {k i : Nat} (h : Quiet (2*(k+12))) (hi : 1 ≤ i ∧ i ≤ 26)
    (hr : i%5 = 1) (hd : ¬ 3 ∣ (k+i)) : ¬ Z (k+i) := by
  intro z
  have g := gateAt (n := 2*(k+i)+3) (a := 2*(k+i)) (b := 2*(k+i)+1)
    rfl rfl (h _ (by omega) (by omega) (by omega)) (divides (.inl rfl) (by omega) z)
    (h _ (by omega) (by omega) (by omega))
  exact noDiv (by omega : ¬ 3 ∣ 2*(k+i)+3) (g.resolve_left (noDiv (by omega)))

private theorem B2 {k i : Nat} (h : Quiet (2*(k+12))) (hi : 3 ≤ i ∧ i ≤ 23)
    (hr : i%5 = 3) (hd : ¬ 3 ∣ (k+i+1)) : Z (k+i) → Z (k+i+1) := by
  intro z
  have g := gateAt (n := 2*(k+i)+2) (a := 2*(k+i)-1) (b := 2*(k+i))
    (by omega) rfl (h _ (by omega) (by omega) (by omega))
    (h _ (by omega) (by omega) (by omega)) (divides (.inl rfl) (by omega) z)
  have gz := (g.resolve_right (noDiv (by omega))).2
  rwa [show (2*(k+i)+2)/2 = k+i+1 by omega] at gz

private theorem A3 {k i : Nat} (h : Quiet (3*(k+12))) (hi : 6 ≤ i ∧ i ≤ 21)
    (hr : i%5 = 1) (hd : ¬ 2 ∣ (k+i)) : ¬ Z (k+i) := by
  intro z
  have g := gateAt (n := 3*(k+i)+2) (a := 3*(k+i)-1) (b := 3*(k+i))
    (by omega) rfl (h _ (by omega) (by omega) (by omega))
    (h _ (by omega) (by omega) (by omega)) (divides (.inr rfl) (by omega) z)
  exact noDiv (by omega : ¬ 3 ∣ 3*(k+i)+2) (g.resolve_left (noDiv (by omega)))

private theorem B3 {k i : Nat} (h : Quiet (3*(k+12))) (hi : 3 ≤ i ∧ i ≤ 18)
    (hr : i%5 = 3) (hd : ¬ 2 ∣ (k+i+1) ∨ H 2 (k+i+1)) :
    Z (k+i) → Z (k+i+1) := by
  intro z
  have g := gateAt (n := 3*(k+i)+3) (a := 3*(k+i)) (b := 3*(k+i)+1)
    rfl rfl (h _ (by omega) (by omega) (by omega)) (divides (.inr rfl) (by omega) z)
    (h _ (by omega) (by omega) (by omega))
  have noHalf : ¬ H 2 (3*(k+i)+3) := by
    rintro ⟨dv, zero⟩
    rcases hd with hd | ⟨_, zm⟩
    · omega
    rw [show (3*(k+i)+3)/2 = 3*((k+i+1)/2) by omega] at zero
    exact divides (.inr rfl) (by omega) zm zero
  have gz := (g.resolve_left noHalf).2
  rwa [show (3*(k+i)+3)/3 = k+i+1 by omega] at gz

private theorem free (r : Nat) (hd : ¬ 2 ∣ r+3 ∧ ¬ 3 ∣ r+3) :
    Z (r+3) ∨ Z r ∨ Z (r+1) := by
  rcases step r with h | h | h | h | h
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr h)
  · exact False.elim (hd.1 h.1)
  · exact False.elim (hd.2 h.1)

private theorem half (r : Nat) (hd : ¬ 3 ∣ r+3) :
    Z (r+3) ∨ Z r ∨ Z (r+1) ∨ H 2 (r+3) := by
  rcases step r with h | h | h | h
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr (.inl h))
  · exact .inr (.inr (.inr (h.resolve_right (noDiv hd))))

private theorem third (r : Nat) (hd : ¬ 2 ∣ r+3) :
    Z (r+3) ∨ Z r ∨ Z (r+1) ∨ H 3 (r+3) := by
  rcases step r with h | h | h | h
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr (.inl h))
  · exact .inr (.inr (.inr (h.resolve_left (noDiv hd))))

private theorem halfExcl {x y : Nat} (h : x+4 = y ∨ x+6 = y) :
    H 2 x → ¬ H 2 y := by
  rintro ⟨_, hx⟩ ⟨_, hy⟩
  rcases h with h | h
  · rw [show y/2 = x/2 + 2 by omega] at hy
    exact s2 _ hy hx
  · rw [show y/2 = x/2 + 3 by omega] at hy
    exact s3 _ hy hx

private theorem thirdExcl {x y : Nat} (h : x+6 = y ∨ x+9 = y) :
    H 3 x → ¬ H 3 y := by
  rintro ⟨_, hx⟩ ⟨_, hy⟩
  rcases h with h | h
  · rw [show y/3 = x/3 + 2 by omega] at hy
    exact s2 _ hy hx
  · rw [show y/3 = x/3 + 3 by omega] at hy
    exact s3 _ hy hx

/- In the residue cases, a and b are the rules above, s excludes
a pair of zeros a subtraction apart, x excludes such a pair of
quotients, and u records the zero recurrence at the indicated offset.
The indices refer to k, so the putative zero is at offset 12. -/
private theorem rule2_0 {k : Nat} (h : Quiet (2*(k+12)))
    (hr : k%6 = 0) (hz : Z (k+12)) : False := by
  have a11 := A2 (i := 11) h (by decide) (by decide) (by omega)
  have s10_12 := s2 (k+10)
  have u13 := free (k+10) (by omega)
  have b13 := B2 (i := 13) h (by decide) (by decide) (by omega)
  have s12_14 := s2 (k+12)
  grind only

private theorem rule2_1 {k : Nat} (h : Quiet (2*(k+12)))
    (hr : k%6 = 1) (hz : Z (k+12)) : False := by
  have b3 := B2 (i := 3) h (by decide) (by decide) (by omega)
  have u6 := free (k+3) (by omega)
  have a6 := A2 (i := 6) h (by decide) (by decide) (by omega)
  have s4_7 := s3 (k+4)
  have b8 := B2 (i := 8) h (by decide) (by decide) (by omega)
  have u10 := free (k+7) (by omega)
  have s10_12 := s2 (k+10)
  have s9_12 := s3 (k+9)
  grind only

private theorem rule2_2 {k : Nat} (h : Quiet (2*(k+12)))
    (hr : k%6 = 2) (hz : Z (k+12)) : False := by
  have b8 := B2 (i := 8) h (by decide) (by decide) (by omega)
  have u11 := free (k+8) (by omega)
  have a11 := A2 (i := 11) h (by decide) (by decide) (by omega)
  have s9_12 := s3 (k+9)
  grind only

private theorem rule2_3 {k : Nat} (h : Quiet (2*(k+12)))
    (hr : k%6 = 3) (hz : Z (k+12)) : False := by
  have b13 := B2 (i := 13) h (by decide) (by decide) (by omega)
  have s12_14 := s2 (k+12)
  have u16 := free (k+13) (by omega)
  have a16 := A2 (i := 16) h (by decide) (by decide) (by omega)
  grind only

private theorem rule2_4 {k : Nat} (h : Quiet (2*(k+12)))
    (hr : k%6 = 4) (hz : Z (k+12)) : False := by
  have a1 := A2 (i := 1) h (by decide) (by decide) (by omega)
  have s0_2 := s2 (k+0)
  have u3 := free (k+0) (by omega)
  have b3 := B2 (i := 3) h (by decide) (by decide) (by omega)
  have u4 := half (k+1) (by omega)
  have a6 := A2 (i := 6) h (by decide) (by decide) (by omega)
  have s5_7 := s2 (k+5)
  have s4_7 := s3 (k+4)
  have u8 := step (k+5)
  have b8 := B2 (i := 8) h (by decide) (by decide) (by omega)
  have x4_8 := halfExcl (x := k+4) (y := k+8) (by omega)
  have u9 := free (k+6) (by omega)
  have s9_12 := s3 (k+9)
  have s12_14 := s2 (k+12)
  have s12_15 := s3 (k+12)
  have u17 := third (k+14) (by omega)
  have x8_17 := thirdExcl (x := k+8) (y := k+17) (by omega)
  have b18 := B2 (i := 18) h (by decide) (by decide) (by omega)
  have s17_19 := s2 (k+17)
  have u21 := free (k+18) (by omega)
  have a21 := A2 (i := 21) h (by decide) (by decide) (by omega)
  grind only

private theorem rule2_5 {k : Nat} (h : Quiet (2*(k+12)))
    (hr : k%6 = 5) (hz : Z (k+12)) : False := by
  have a6 := A2 (i := 6) h (by decide) (by decide) (by omega)
  have s5_7 := s2 (k+5)
  have u8 := free (k+5) (by omega)
  have b8 := B2 (i := 8) h (by decide) (by decide) (by omega)
  have u9 := half (k+6) (by omega)
  have u11 := half (k+8) (by omega)
  have a11 := A2 (i := 11) h (by decide) (by decide) (by omega)
  have s10_12 := s2 (k+10)
  have s9_12 := s3 (k+9)
  have u13 := step (k+10)
  have b13 := B2 (i := 13) h (by decide) (by decide) (by omega)
  have x9_13 := halfExcl (x := k+9) (y := k+13) (by omega)
  have s12_14 := s2 (k+12)
  have s12_15 := s3 (k+12)
  have u17 := half (k+14) (by omega)
  have x11_17 := halfExcl (x := k+11) (y := k+17) (by omega)
  have s17_19 := s2 (k+17)
  have s17_20 := s3 (k+17)
  have u22 := third (k+19) (by omega)
  have x13_22 := thirdExcl (x := k+13) (y := k+22) (by omega)
  have b23 := B2 (i := 23) h (by decide) (by decide) (by omega)
  have s22_24 := s2 (k+22)
  have u26 := free (k+23) (by omega)
  have a26 := A2 (i := 26) h (by decide) (by decide) (by omega)
  grind only

private theorem rule3_0 {k : Nat} (h : Quiet (3*(k+12)))
    (hr : k%6 = 0) (hz : Z (k+12)) : False := by
  have b8 := B3 (i := 8) h (by decide) (by decide) (.inl (by omega))
  have u11 := free (k+8) (by omega)
  have a11 := A3 (i := 11) h (by decide) (by decide) (by omega)
  have s9_12 := s3 (k+9)
  grind only

private theorem rule3_1 {k : Nat} (h : Quiet (3*(k+12)))
    (hr : k%6 = 1) (hz : Z (k+12)) : False := by
  have b13 := B3 (i := 13) h (by decide) (by decide) (.inl (by omega))
  have s12_14 := s2 (k+12)
  have u16 := free (k+13) (by omega)
  have a16 := A3 (i := 16) h (by decide) (by decide) (by omega)
  grind only

private theorem rule3_2 {k : Nat} (h : Quiet (3*(k+12)))
    (hr : k%6 = 2) (hz : Z (k+12)) : False := by
  have b8 := B3 (i := 8) h (by decide) (by decide) (.inl (by omega))
  have u11 := free (k+8) (by omega)
  have a11 := A3 (i := 11) h (by decide) (by decide) (by omega)
  have s9_12 := s3 (k+9)
  grind only

private theorem rule3_3 {k : Nat} (h : Quiet (3*(k+12)))
    (hr : k%6 = 3) (hz : Z (k+12)) : False := by
  have b13 := B3 (i := 13) h (by decide) (by decide) (.inl (by omega))
  have s12_14 := s2 (k+12)
  have u16 := free (k+13) (by omega)
  have a16 := A3 (i := 16) h (by decide) (by decide) (by omega)
  grind only

private theorem rule3_4 {k : Nat} (h : Quiet (3*(k+12)))
    (hr : k%6 = 4) (hz : Z (k+12)) : False := by
  have b8 := B3 (i := 8) h (by decide) (by decide) (.inl (by omega))
  have u11 := third (k+8) (by omega)
  have a11 := A3 (i := 11) h (by decide) (by decide) (by omega)
  have s10_12 := s2 (k+10)
  have s9_12 := s3 (k+9)
  have u13 := free (k+10) (by omega)
  have s12_14 := s2 (k+12)
  have s13_15 := s2 (k+13)
  have u17 := third (k+14) (by omega)
  have x11_17 := thirdExcl (x := k+11) (y := k+17) (by omega)
  have b18 := B3 (i := 18) h (by decide) (by decide) (.inl (by omega))
  have s17_19 := s2 (k+17)
  have u21 := free (k+18) (by omega)
  have a21 := A3 (i := 21) h (by decide) (by decide) (by omega)
  grind only

private theorem rule3_5 {k : Nat} (h : Quiet (3*(k+12)))
    (hr : k%6 = 5) (hz : Z (k+12)) : False := by
  have a6 := A3 (i := 6) h (by decide) (by decide) (by omega)
  have e8 : H 2 (k+9) → Z (k+8) → Z (k+9) :=
      fun hh => B3 (i := 8) h (by decide) (by decide) (.inr hh)
  have u9 := half (k+6) (by omega)
  have u10 := third (k+7) (by omega)
  have s10_12 := s2 (k+10)
  have s9_12 := s3 (k+9)
  have b13 := B3 (i := 13) h (by decide) (by decide) (.inl (by omega))
  have s12_14 := s2 (k+12)
  have u16 := third (k+13) (by omega)
  have a16 := A3 (i := 16) h (by decide) (by decide) (by omega)
  have x10_16 := thirdExcl (x := k+10) (y := k+16) (by omega)
  have b3 := B3 (i := 3) h (by decide) (by decide) (.inl (by omega))
  have u6 := free (k+3) (by omega)
  have s4_7 := s3 (k+4)
  grind only

private theorem large {n : Nat} (h : Quiet n) : 36 ≤ n := by
  by_cases hn : 36 ≤ n
  · exact hn
  have z16 : value 2 3 16 = 0 := by decide +kernel
  have z17 : value 2 3 17 = 0 := by decide +kernel
  have z25 : value 2 3 25 = 0 := by decide +kernel
  have a := mt (h 16 (by omega) (by omega)) (fun hn => hn z16)
  have b := mt (h 17 (by omega) (by omega)) (fun hn => hn z17)
  have c := mt (h 25 (by omega) (by omega)) (fun hn => hn z25)
  omega

/-- In the 58-heap window, exclusion of the two neighboring classes
forces every legal division of the center to have nonzero value. -/
theorem no_gate {n : Nat} (h : Quiet n) : 0 ∉ divValues 2 3 n := by
  have hn := large h
  intro gate
  obtain ⟨q, hq, hz⟩ := List.mem_map.mp gate
  obtain ⟨d, hd, _, _, hv, he⟩ := mem_divisions.mp hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  have hq' : 12 ≤ q := by rcases hd with rfl | rfl <;> omega
  obtain ⟨k, rfl⟩ : ∃ k, q = k+12 := ⟨q-12, by omega⟩
  have cases_k : k%6 = 0 ∨ k%6 = 1 ∨ k%6 = 2 ∨ k%6 = 3 ∨ k%6 = 4 ∨ k%6 = 5 := by omega
  rcases hd with rfl | rfl
  · rw [show n = 2*(k+12) by omega] at h
    rcases cases_k with hr | hr | hr | hr | hr | hr
    · exact rule2_0 h hr hz
    · exact rule2_1 h hr hz
    · exact rule2_2 h hr hz
    · exact rule2_3 h hr hz
    · exact rule2_4 h hr hz
    · exact rule2_5 h hr hz
  · rw [show n = 3*(k+12) by omega] at h
    rcases cases_k with hr | hr | hr | hr | hr | hr
    · exact rule3_0 h hr hz
    · exact rule3_1 h hr hz
    · exact rule3_2 h hr hz
    · exact rule3_3 h hr hz
    · exact rule3_4 h hr hz
    · exact rule3_5 h hr hz

private theorem multiple {n : Nat} (h : H 2 n ∨ H 3 n) : 2 ∣ n ∨ 3 ∣ n :=
  h.imp (fun v => v.1) (fun v => v.1)

/-- The center itself has nonzero true value. Only nine positions
past the center are needed in this part of the argument. -/
theorem nonzero {n : Nat} (h : Quiet n) : value 2 3 n ≠ 0 := by
  intro z
  have hn := large h
  have s : ¬ Z (n-2) := by
    have z' : Z (n-2+2) := by rwa [show n-2+2 = n by omega]
    exact s2 _ z'
  have t : ¬ Z (n+2) := fun y => s2 _ y z
  have u : ¬ Z (n+3) := fun y => s3 _ y z
  have g1 := multiple (gateAt (n := n+1) (a := n-2) (b := n-1)
    (by omega) (by omega) (h _ (by omega) (by omega) (by omega)) s
    (h _ (by omega) (by omega) (by omega)))
  have g4 := multiple (gateAt (n := n+4) (a := n+1) (b := n+2)
    rfl rfl (h _ (by omega) (by omega) (by omega))
    (h _ (by omega) (by omega) (by omega)) t)
  have g6 := multiple (gateAt (n := n+6) (a := n+3) (b := n+4)
    rfl rfl (h _ (by omega) (by omega) (by omega)) u
    (h _ (by omega) (by omega) (by omega)))
  have p : Z (n+5) := by
    rcases free (n+2) (by omega) with v|v|v
    · exact v
    · exact False.elim (t v)
    · exact False.elim (u v)
  have v : ¬ Z (n+7) := fun y => s2 _ y p
  have g9 := multiple (gateAt (n := n+9) (a := n+6) (b := n+7)
    rfl rfl (h _ (by omega) (by omega) (by omega))
    (h _ (by omega) (by omega) (by omega)) v)
  omega

private theorem real_legal (a : Nat) : Legal 2 3 a (value 2 3) := by
  refine ⟨real_follows (by decide) (by decide) _, ?_⟩
  intro m _ _
  have sub : List.range (value 2 3 m) ⊆ (moves 2 3 m).map (value 2 3) := by
    intro i hi
    apply mem_of_lt_mex
    have h := List.mem_range.mp hi
    rwa [value_eq] at h
  have h := List.Nodup.length_le_of_subset List.nodup_range sub
  simpa using h

private theorem carry {a m : Nat} {f : Nat → Nat} (hf : Follows 2 3 a f)
    (hm : a+1 ≤ m) (hz : f m = 0) (hg : 0 ∉ divValues 2 3 (m+5)) : f (m+5) = 0 := by
  have s : f (m+2) ≠ 0 := by
    rw [hf (m+2) (by omega)]
    simp [mex_eq_zero_iff, hz]
  have t : f (m+3) ≠ 0 := by
    rw [hf (m+3) (by omega)]
    simp [mex_eq_zero_iff, hz]
  rw [hf (m+5) (by omega), mex_eq_zero_iff]
  simp [hg]
  exact ⟨fun he => s he.symm, fun he => t he.symm⟩

/-- A run of k+1 quiet centers spaced five heaps apart forces a
disagreement at offset 5k+7. The two legal traces are the true game
and a constant zero seed ending five heaps before the first center. -/
theorem quiet_bound {n k c : Nat} (h : PaperBound 2 3 c)
    (hq : ∀ i, i ≤ k → Quiet (n+5*i)) : 5*k+8 ≤ c := by
  have hn : 36 ≤ n := by simpa using large (hq 0 (by omega))
  let f := guess 2 3 (n-7) 0
  have hf : Legal 2 3 (n-7) f :=
    guess_legal (by decide) (by decide) (by omega) (by decide)
  have seed : f (n-5) = 0 := by
    unfold f
    rw [guess, ite_eq_right (by omega)]
  have z : ∀ i, i ≤ k → f (n+5*i) = 0 := by
    intro i hi
    induction i with
    | zero =>
      have q : Quiet (n-5+5) := by
        rw [show n-5+5 = n+5*0 by omega]
        exact hq 0 hi
      rw [show n+5*0 = n-5+5 by omega]
      exact carry hf.1 (by omega) seed (no_gate q)
    | succ i ih =>
      rw [show n+5*(i+1) = n+5*i+5 by omega]
      exact carry hf.1 (by omega) (ih (by omega)) (no_gate (by
        rw [show n+5*i+5 = n+5*(i+1) by omega]
        exact hq _ hi))
  by_cases hc : n-7+c ≤ n+5*k
  · have he := h.tail (by decide) (by decide) hf (real_legal _) hc
    exact False.elim (nonzero (hq k (by omega)) (he.symm.trans (z k (by omega))))
  omega

/-- In every interval of c+59 heaps, the true zeros meet at least
one of the two neighboring residue classes of every residue r modulo 5. -/
theorem window {c : Nat} (h : PaperBound 2 3 c) (a r : Nat) :
    ∃ j, a ≤ j ∧ j ≤ a+c+58 ∧
      ((j+1)%5 = r%5 ∨ j%5 = (r+1)%5) ∧ value 2 3 j = 0 := by
  let n := a+26 + (r%5 + 5 - ((a+26)%5))%5
  have lo : a+26 ≤ n := by unfold n; omega
  have hi : n ≤ a+30 := by unfold n; omega
  have hr : n%5 = r%5 := by unfold n; omega
  have hc := h.1
  apply Classical.byContradiction
  intro bad
  have hq : ∀ i, i ≤ (c-3)/5 → Quiet (n+5*i) := by
    intro i bound j left right near zero
    exact bad ⟨j, by omega, by omega, by omega, zero⟩
  have := quiet_bound h hq
  omega

end IMark.Long.Local23
