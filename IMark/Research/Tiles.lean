import IMark.Research.TilesBridge

/-!
# Characterizing sharp lower density by thirty-heap words

Every word has nine zeros. Conversely, a long string of tight count
comparisons has a nondecreasing grade between zero and three. One of
four consecutive equal-length parts has a constant grade. There the
phase advances without error, so one can read off consecutive words.
-/

namespace IMark.Long.Tiles

open Floor Density

variable {u v a b n i j k L : Nat} {p s g h r : Nat → Nat}

private def entry (f : Nat → Nat) (u z : Nat) : Nat :=
  match kind u z with
  | .free => f z
  | .present => 1
  | .absent => 0
  | .opposite d => 1-f (z-d)

private theorem entry_sum (hr : Row u v) (f : Nat → Nat) (hf : ∀ z, f z ≤ 1) :
    total (entry f u) 0 30 = 9 := by
  have := hf 3
  have := hf 22
  have := hf 9
  rcases hr with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
    simp [total,entry,kind] <;> omega

private theorem entry_eq (hp : Piece u p a) (hz : i < 30) :
    flag p (a+i) = entry (fun z => flag p (a+z)) u i := by
  have h := hp i hz
  unfold entry
  cases he : kind u i with
  | free => rfl
  | present =>
    rw [he,Kind.allows] at h
    exact flag_iff.mpr h
  | absent =>
    rw [he,Kind.allows] at h
    rw [flag,ite_eq_right h]
  | opposite d =>
    have hd : d ≤ i := by
      unfold kind at he
      repeat' split at he
      all_goals cases he <;> omega
    rw [he,Kind.allows] at h
    rw [Nat.add_sub_assoc hd] at h
    change flag p (a+i) = 1-flag p (a+(i-d))
    unfold flag
    by_cases ht : p (a+(i-d)) = 0
    · rw [ite_eq_right (fun q => (h.mp q) ht),ite_eq_left ht]
    rw [ite_eq_left (h.mpr ht),ite_eq_right ht]

theorem Piece.nine (hp : Piece u p a) (hr : Row u v) : zeros p a 30 = 9 := by
  let f := fun z => flag p (a+z)
  have sum_eq (i n : Nat) (hn : i+n ≤ 30) :
      total (flag p) (a+i) n = total (entry f u) i n := by
    induction n generalizing i with
    | zero => rfl
    | succ n ih =>
      rw [total,total,Nat.add_assoc,ih (i+1) (by omega),entry_eq hp (by omega)]
  exact (sum_eq 0 30 (by decide)).trans
    (entry_sum hr f (fun z => by unfold f flag;split <;> decide))

/-- In each tile the six multiples of five are zero. -/
theorem Piece.center (hp : Piece u p a) (hi : i < 6) : p (a+5*i) = 0 := by
  have h := hp (5*i) (by omega)
  rwa [kind,ite_eq_left (by omega : 5*i%5=0),Kind.allows] at h

theorem number (hr : Row u v) (hp : ∀ i, i < k → Piece u (value u v) (a+30*i)) :
    count u v a (30*k) = 9*k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hl := ih (fun i hi => hp _ (by omega))
    have ht := (hp k (by omega)).nine hr
    unfold count at hl ⊢
    rw [Nat.mul_succ 30,total_add,hl]
    change 9*k+zeros (value u v) (a+30*k) 30 = _
    rw [ht,Nat.mul_succ]

theorem sharp_of_long (hr : Row u v) (hp : Long u v) : Sharp u v := by
  intro K M _
  obtain ⟨a,_,ha⟩ := hp M
  exact ⟨a,30*M,by omega,by rw [number hr ha];exact Nat.le_trans (by omega) (Nat.le_add_right _ _)⟩

private def level (u v : Nat) (s : Nat → Nat) (j : Nat) :=
  5*count u v 0 (72*j) + s (72*j)

private theorem grow (hp : Profile u v s) (hj : 2 ≤ j) (hk : j ≤ k) :
    108*(k-j)+level u v s j ≤ level u v s k := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases h : j=k+1
    · rw [h];simp
    have hh := hp.step k (by omega)
    have he := total_add (mark u v) 0 (72*k) 72
    rw [Nat.zero_add] at he
    specialize ih (by omega)
    unfold level count at ih ⊢
    unfold count at hh
    rw [Nat.mul_succ]
    omega

private theorem each (hp : Separation u v s g h) (hj : 2 ≤ j)
    (he : Tight u v s g j k) (hl : j ≤ i) (hu : i < j+k) :
    108+s (72*i) = 5*count u v (72*i) 72+s (72*i+72) := by
  have hs := hp.tiny (72*j)
  have ht := hp.tiny (72*(j+k))
  have h₁ := grow hp.profile hj hl
  have h₂ := grow hp.profile (by omega : 2 ≤ i+1) (by omega : i+1 ≤ j+k)
  have h₃ := hp.profile.step i (by omega)
  have hjk := total_add (mark u v) 0 (72*j) (72*k)
  have hi := total_add (mark u v) 0 (72*i) 72
  rw [Nat.zero_add,← Nat.mul_add] at hjk
  rw [Nat.zero_add,← Nat.mul_succ] at hi
  unfold Tight weighted count at he
  unfold level count at h₁ h₂
  unfold count at h₃ ⊢
  rw [Nat.mul_succ 72] at h₂ hi
  omega

private theorem plateau (f : Nat → Nat) (hf : ∀ i, f i ≤ 3)
    (hg : ∀ i, j ≤ i → i < j+4*k → f i ≤ f (i+1)) :
    ∃ b, j ≤ b ∧ b+k ≤ j+4*k ∧ ∀ i, b ≤ i → i < b+k → f i = f (i+1) := by
  have mono (a b : Nat) (hl : j ≤ a) (hm : a ≤ b) (hr : b ≤ j+4*k) : f a ≤ f b := by
    induction b with
    | zero => rw [show a=0 by omega];exact Nat.le_refl _
    | succ b ih =>
      by_cases h : a = b+1
      · rw [h];exact Nat.le_refl _
      exact Nat.le_trans (ih (by omega) (by omega)) (hg _ (by omega) (by omega))
  have e : ∃ b, j ≤ b ∧ b+k ≤ j+4*k ∧ f b = f (b+k) := by
    apply Classical.byContradiction
    intro bad
    have up (b : Nat) (hl : j ≤ b) (hr : b+k ≤ j+4*k) : f b < f (b+k) :=
      Nat.lt_of_le_of_ne (mono _ _ hl (by omega) hr) fun he => bad ⟨b,hl,hr,he⟩
    have := up j (by omega) (by omega)
    have := up (j+k) (by omega) (by omega)
    have := up (j+k+k) (by omega) (by omega)
    have := up (j+k+k+k) (by omega) (by omega)
    have := hf (j+k+k+k+k)
    omega
  obtain ⟨b,hl,hr,he⟩ := e
  exact ⟨b,hl,hr,fun i h₁ h₂ => Nat.le_antisymm (hg _ (by omega) (by omega))
    (Nat.le_trans (mono (i+1) _ (by omega) (by omega) hr)
      (by rw [← he];exact mono b i hl h₁ (by omega)))⟩

private theorem join_segments (hf : ∀ n, r n < 5)
    (hs : ∀ i, b ≤ i → i < b+k →
      Segment u p (72*i) (r i) (r (i+1))) :
    ∃ a, 6 ∣ a ∧ ∀ i, i < k → Piece u p (a+30*i) := by
  have phase (q : Nat) (hq : q ≤ k) : r (b+q) = (r b + 3*q)%5 := by
    induction q with
    | zero => simp [Nat.mod_eq_of_lt (hf b)]
    | succ q ih =>
      have h := (hs (b+q) (by omega) (by omega)).1
      rw [ih (by omega)] at h
      rw [← Nat.add_assoc b q,h]
      omega
  refine ⟨72*b+6*r b,by omega,?_⟩
  intro i hi z hz
  let q := (6*r b + 30*i + z)/72
  let t := (6*r b + 30*i + z)%72
  have hr := hf b
  have hq : q < k := by unfold q;omega
  have he : residue (r (b+q)) t = z := by
    rw [residue,phase _ (by omega)]
    unfold q t
    omega
  have hm := (hs (b+q) (by omega) (by omega)).2 t (by unfold t;omega)
  rw [he,show 72*(b+q)+t=72*b+6*r b+30*i+z by unfold q t;omega] at hm
  exact hm

theorem long_of_sharp {d : Nat → Nat} (hp : Separation u v s g h)
    (hRule : Rule u v s d r) (hd : ∀ n, d n ≤ 3) (hr : ∀ n, r n < 5)
    (hs : Sharp u v) : Long u v := by
  intro k
  by_cases h₀ : k=0
  · exact ⟨0,by decide,by intro i hi;omega⟩
  obtain ⟨j,hj,he⟩ := hp.sharp_iff.mp hs (4*k) (by omega)
  have rules (i : Nat) (hl : j ≤ i) (hu : i < j+4*k) :=
    hRule i (by omega) (each hp hj he hl hu)
  let f := fun i => d (72*i)
  have mono (i : Nat) (hl : j ≤ i) (hu : i < j+4*k) : f i ≤ f (i+1) := by
    unfold f
    rw [Nat.mul_succ]
    exact (rules _ hl hu).1
  obtain ⟨b,hl,hu,hb⟩ := plateau f (fun _ => hd _) mono
  apply join_segments (b := b) (r := fun i => r (72*i)) (fun _ => hr _)
  intro i h₁ h₂
  have hy := hb i h₁ h₂
  unfold f at hy
  rw [Nat.mul_succ] at hy ⊢
  exact (rules _ (by omega) (by omega)).2 hy

end IMark.Long.Tiles
