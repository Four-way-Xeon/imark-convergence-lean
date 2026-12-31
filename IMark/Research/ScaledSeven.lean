import IMark.Research.SevenScaleData
import IMark.Research.TowerArithmetic
import IMark.Research.SevenSharp

/-!
# Scaling the three positive pairs of sum seven

Each original game has a sharp finite bound. Every positive dilation
by a multiple of two or three, however, has no uniform bound. The
coprime case inherits the scaled lower witnesses; convergence on the
other residue rows is not assumed.
-/

namespace IMark.Long.Scaling

variable {u v k c : Nat}

private theorem seven_two (hu : 0 < u) (hv : u < v) (hp : u+v = 7)
    (hk : 1 < k) (h₂ : ¬ 2 ∣ k) (h₃ : 3 ∣ k) (c : Nat) :
    ¬ PaperBound (k*u) (k*v) c := by
  have h : Solo k 2 := Or.inl ⟨rfl, h₃, h₂⟩
  have hr : ∀ i, (i+k)%2 = 0 → i%2 = 1 := by intro i hi; omega
  have hc : (u = 1 ∧ v = 6) ∨ (u = 2 ∧ v = 5) ∨ (u = 3 ∧ v = 4) := by omega
  rcases hc with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · by_cases he : 4 ∣ 1+k
    · exact Tower.no_bound hu hv h (a := 1) (by unfold Tower.Avoid; decide)
        (by decide) hk (by decide) (by omega) Seven.valid121 c
    exact Tower.no_bound hu hv h (a := 7) (by unfold Tower.Avoid; decide)
      (by decide) (by omega) (by decide) (by omega) Seven.valid121 c
  · exact Machine.no_bound hu hv hk h hr Seven.single221 c
  exact Machine.no_bound hu hv hk h hr Seven.single321 c

private theorem tower25 (hk : 1 < k) (h₂ : 2 ∣ k) (h₃ : ¬ 3 ∣ k) (c : Nat) :
    ¬ PaperBound (k*2) (k*5) c := by
  have h : Solo k 3 := Or.inr ⟨rfl, h₂, h₃⟩
  have hphase : (∃ a, 0 < a ∧ a < k ∧ ¬ 2 ∣ a ∧ 9 ∣ a+k*4) ∨
      (∃ a, 0 < a ∧ a < k ∧ ¬ 2 ∣ a ∧ 9 ∣ a+k*2) ∨ 9 ∣ 1+k := by
    have he : k%18 = 2 ∨ k%18 = 4 ∨ k%18 = 8 ∨ k%18 = 10 ∨ k%18 = 14 ∨ k%18 = 16 := by
      omega
    rcases he with h | h | h | h | h | h
    · exact Or.inl ⟨1, by omega⟩
    · exact Or.inr (Or.inl ⟨1, by omega⟩)
    · exact Or.inr (Or.inr (by omega))
    · exact Or.inl ⟨5, by omega⟩
    · exact Or.inl ⟨7, by omega⟩
    exact Or.inr (Or.inl ⟨13, by omega⟩)
  rcases hphase with ⟨a,ha,ha',hn,he⟩ | ⟨a,ha,ha',hn,he⟩ | he
  · exact Tower.no_bound (by decide) (by decide) h (a := a)
      (by unfold Tower.Avoid; omega) ha ha' (by decide) he Seven.valid234 c
  · exact Tower.no_bound (by decide) (by decide) h (a := a)
      (by unfold Tower.Avoid; omega) ha ha' (by decide) he Seven.valid232 c
  exact Tower.no_bound (by decide) (by decide) h (a := 1)
    (by unfold Tower.Avoid; decide) (by decide) hk (by decide) (by omega) Seven.valid231 c

private theorem seven_three (hu : 0 < u) (hv : u < v) (hp : u+v = 7)
    (hk : 1 < k) (h₂ : 2 ∣ k) (h₃ : ¬ 3 ∣ k) (c : Nat) :
    ¬ PaperBound (k*u) (k*v) c := by
  have h : Solo k 3 := Or.inr ⟨rfl, h₂, h₃⟩
  have hr : (∀ i, (i+k)%3 = 0 → i%3 = 1) ∨ (∀ i, (i+k)%3 = 0 → i%3 = 2) := by
    by_cases he : k%3 = 2
    · exact Or.inl (by intro i hi; omega)
    exact Or.inr (by intro i hi; omega)
  have hc : (u = 1 ∧ v = 6) ∨ (u = 2 ∧ v = 5) ∨ (u = 3 ∧ v = 4) := by omega
  rcases hc with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · rcases hr with h₁ | h₂'
    · exact Machine.no_bound hu hv hk h h₁ Seven.single131 c
    exact Machine.no_bound hu hv hk h h₂' Seven.single132 c
  · exact tower25 hk h₂ h₃ c
  rcases hr with h₁ | h₂'
  · exact Machine.no_bound hu hv hk h h₁ Seven.single331 c
  exact Machine.no_bound hu hv hk h h₂' Seven.single332 c

theorem nonunit_seven (hu : 0 < u) (hv : u < v) (hs : u+v = 7)
    (hk : 0 < k) (hd : 2 ∣ k ∨ 3 ∣ k) (c : Nat) :
    ¬ PaperBound (k*u) (k*v) c := by
  by_cases h₂ : 2 ∣ k
  · by_cases h₃ : 3 ∣ k
    · exact no_bound_six hu hv hk (by omega) c
    exact seven_three hu hv hs (by omega) h₂ h₃ c
  exact seven_two hu hv hs (by omega) h₂ (hd.resolve_left h₂) c

theorem seven_unit (hu : 0 < u) (hv : u < v) (hs : u+v = 7) (hk : 0 < k)
    (hc : PaperBound (k*u) (k*v) c) : Nat.Coprime k 6 := by
  have hn : ¬ (2 ∣ k ∨ 3 ∣ k) := fun hd => nonunit_seven hu hv hs hk hd c hc
  have hr : k%6 = 1 ∨ k%6 = 5 := by omega
  unfold Nat.Coprime
  rw [Nat.gcd_comm, Nat.gcd_rec]
  rcases hr with h | h <;> rw [h] <;> decide

theorem lower16 (hk : 0 < k) (hc : PaperBound (k*1) (k*6) c) : 72*k ≤ c := by
  have hg := seven_unit (by decide) (by decide) (by decide) hk hc
  have hw := IMark.Long.Seven.witness16
  have hl := lift_witness (a := 89) (m := 160) hg (by decide) (by decide)
    (by decide) (by decide) (guess_legal (by decide) (by decide) (by decide) (by decide : 0 ≤ 1))
    (Tracks.real_legal (by decide) (by decide) _) (by rw [hw.1, hw.2]; decide) hc
  omega

theorem lower25 (hk : 0 < k) (hc : PaperBound (k*2) (k*5) c) : 62*k ≤ c := by
  have hg := seven_unit (by decide) (by decide) (by decide) hk hc
  have hw := IMark.Long.Seven.witness25
  have hl := lift_witness (a := 29) (m := 90) hg (by decide) (by decide)
    (by decide) (by decide) (guess_legal (by decide) (by decide) (by decide) (by decide : 0 ≤ 1))
    (Tracks.real_legal (by decide) (by decide) _) (by rw [hw.1, hw.2]; decide) hc
  omega

theorem lower34 (hk : 0 < k) (hc : PaperBound (k*3) (k*4) c) : 56*k ≤ c := by
  have hg := seven_unit (by decide) (by decide) (by decide) hk hc
  have hw := IMark.Long.Seven.witness34
  have hl := lift_witness (a := 41) (m := 96) hg (by decide) (by decide)
    (by decide) (by decide) (guess_legal (by decide) (by decide) (by decide) (by decide : 0 ≤ 1))
    (Tracks.real_legal (by decide) (by decide) _) (by rw [hw.1, hw.2]; decide) hc
  omega

end IMark.Long.Scaling
