import IMark.Research.UniformMultiples

/-!
# Joint recurrence of finite families of zero constraints

The rectangular cover applies to any positive input, so the inputs can
be arbitrary functions of a common parameter. For each input we fix a
multiplier and a colour. The two recurrence conclusions hold for the
same joint solution set. For example, the inputs may be Tᵢ*m+sᵢ, and
the colour may record the residue of m together with any bounded local
observations around the selected heap.
-/

namespace IMark.Long.MultipleDensity

open PebbleScale

variable {u v c I K a b : Nat}

/-- Encode a finite tuple of choices. The table only needs to contain
all the tuples selected by some positive parameter. -/
private theorem table (hK : 0 < K) (A : Nat → Nat → Nat → Prop)
    (h : ∀ m, 0 < m → ∀ i, i < I → ∃ z, z < K ∧ A i z m) :
    ∃ W : Nat, ∃ f : Nat → Nat → Nat, ∀ m, 0 < m → ∃ w, w < W ∧
      ∀ i, i < I → A i (f w i) m := by
  induction I with
  | zero =>
    exact ⟨1,fun _ _ => 0,fun _ _ => ⟨0,by decide,fun _ hi => by omega⟩⟩
  | succ I ih =>
    obtain ⟨W,f,hf⟩ := ih (fun m hm i hi => h m hm i (by omega))
    refine ⟨W*K,fun w i => if i = I then w%K else f (w/K) i,?_⟩
    intro m hm
    obtain ⟨w,hw,good⟩ := hf m hm
    obtain ⟨z,hz,ok⟩ := h m hm I (Nat.lt_succ_self I)
    have div : (z+K*w)/K = w := by
      rw [Nat.add_mul_div_left z w hK,Nat.div_eq_of_lt hz,Nat.zero_add]
    refine ⟨z+K*w,(Nat.div_lt_iff_lt_mul hK).mp (by rwa [div]),?_⟩
    intro i hi
    dsimp only
    by_cases he : i = I
    · subst i
      rwa [ite_eq_left rfl,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hz]
    · rw [ite_eq_right he,div]
      exact good i (by omega)

/-- All constraints use the same parameter m. The colour may depend
on the index i, the parameter m, and the selected multiplier d(i). -/
def Joint (u v I : Nat) (X : Nat → Nat → Nat) (colour : Nat → Nat → Nat → Nat)
    (d z : Nat → Nat) (m : Nat) : Prop :=
  ∀ i, i < I → value u v (X i m * d i) = 0 ∧ colour i m (d i) = z i

/-- Each multiplier is chosen in the rectangle and is independent of m. -/
theorem RectCover.joint (h : RectCover u v a b) (hK : 0 < K)
    (X : Nat → Nat → Nat) (pos : ∀ i, i < I → ∀ m, 0 < m → 0 < X i m)
    (colour : Nat → Nat → Nat → Nat) (small : ∀ i m d, colour i m d < K) :
    ∃ d z : Nat → Nat, ∃ L : Nat,
      (∀ i, i < I → (∃ s ≤ a, ∃ t ≤ b, d i = 2^s*3^t) ∧ z i < K) ∧
      Stretches (Joint u v I X colour d z) L ∧ CommonScales (Joint u v I X colour d z) := by
  let D := 2^a*3^b
  let A (i k m : Nat) :=
    (∃ s ≤ a, ∃ t ≤ b, k/K = 2^s*3^t) ∧
      value u v (X i m * (k/K)) = 0 ∧ colour i m (k/K) = k%K
  have choices (m : Nat) (hm : 0 < m) (i : Nat) (hi : i < I) :
      ∃ k, k < (D+1)*K ∧ A i k m := by
    obtain ⟨s,hs,t,ht,hz⟩ := h _ (pos i hi m hm)
    let d := 2^s*3^t
    let z := colour i m d
    have hd : d ≤ D := Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hs)
      (Nat.pow_le_pow_right (by decide) ht)
    have div : (z+K*d)/K = d := by
      rw [Nat.add_mul_div_left z d hK,Nat.div_eq_of_lt (small _ _ _),Nat.zero_add]
    refine ⟨z+K*d,(Nat.div_lt_iff_lt_mul hK).mp (by rw [div]; omega),?_⟩
    unfold A
    rw [div,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (small _ _ _)]
    exact ⟨⟨s,hs,t,ht,rfl⟩,hz,rfl⟩
  obtain ⟨W,f,hf⟩ := table (Nat.mul_pos (Nat.succ_pos D) hK) A choices
  let F (w m : Nat) := ∀ i, i < I → A i (f w i) m
  obtain ⟨w,L,_,st,com⟩ := common_piece (K := W) F hf
  let d := fun i => f w i / K
  let z := fun i => f w i % K
  obtain ⟨_,_,s⟩ := st 1 0
  obtain ⟨_,_,_,atOne⟩ := s 0 (by decide)
  have eq : F w = Joint u v I X colour d z := by
    funext m
    apply propext
    exact ⟨fun hm i hi => (hm i hi).2,fun hm i hi => ⟨(atOne i hi).1,hm i hi⟩⟩
  rw [eq] at st com
  exact ⟨d,z,L,fun i hi => ⟨(atOne i hi).1,Nat.mod_lt _ hK⟩,st,com⟩

/-- A uniform bound supplies the same rectangle for every finite
family and every choice of finitely many colours. -/
theorem joint_multiples (g : Rank.Star u v) (hc : PaperBound u v c) :
    ∃ a b, 2^a*3^b ≤ 2*(scale v c)^2 ∧ ∀ I K : Nat, 0 < K →
      ∀ X : Nat → Nat → Nat, (∀ i, i < I → ∀ m, 0 < m → 0 < X i m) →
      ∀ colour : Nat → Nat → Nat → Nat, (∀ i m d, colour i m d < K) →
      ∃ d z : Nat → Nat, ∃ L : Nat,
        (∀ i, i < I → (∃ s ≤ a, ∃ t ≤ b, d i = 2^s*3^t) ∧ z i < K) ∧
        Stretches (Joint u v I X colour d z) L ∧ CommonScales (Joint u v I X colour d z) := by
  have h5 : u+v = 5 := by rcases g with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> rfl
  obtain ⟨a,b,size,h⟩ := small_rectangle g.pos.1 g.pos.2 h5 hc
  exact ⟨a,b,size,fun _ _ hK X pos colour small => h.joint hK X pos colour small⟩

end IMark.Long.MultipleDensity
