import IMark.Research.Transfer14ObservationProfile

/-!
# One fixed 182-bit history on a line of ratio 3/2

Along i+j=2k the same left history is imposed at every 2^i·3^j·x.
Every move into the upper triangle then alternates between two known
histories. Conversely, a large alternating opening square already
forces this history in the interior, starting from just three bits.
-/

namespace IMark.Long.Rank.Observation.Left.History

open GrowthSquare (place up_two up_three pos)

variable {x k n i j a b p r s L R T v w : Nat}

/-- The condition samples exactly 2k+1 histories. -/
structure Cross (x k : Nat) : Prop where
  large : 705 ≤ x
  row : ∀ i j, i+j = 2*k → Known (place x i j) 182 oddWord

private theorem both (hx : 705 ≤ x) (i j : Nat) :
    705 ≤ place x (i+1) (j+1) ∧ 6 ∣ place x (i+1) (j+1) := by
  have p := GrowthSquare.aligned (by omega : 0 < x) i j
  exact ⟨Nat.le_trans hx (Nat.le_mul_of_pos_left _
    (Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide)))),p.1⟩

private theorem half (x i j : Nat) : place x (i+1) j / 2 = place x i j := by
  rw [up_two]
  omega

private theorem third (x i j : Nat) : place x i (j+1) / 3 = place x i j := by
  rw [up_three]
  omega

private theorem shift (x i j r s : Nat) :
    place (place x i j) r s = place x (i+r) (j+s) := by
  unfold place
  rw [Nat.pow_add,Nat.pow_add]
  ac_rfl

private def Field (x n a p L w : Nat) : Prop :=
  ∀ i j, a ≤ i → a ≤ j → i ≤ n → j ≤ n → (i+j)%2 = p → Known (place x i j) L w

private theorem Field.trim (h : Field x n a p L w) (le : R ≤ L) :
    Field x n a p R w := fun _ _ i j u v z => (h _ _ i j u v z).trim le

private theorem Field.extend (h : Field x n a p L v) (hx : 705 ≤ x)
    (q : Field x n 0 b R w) (hp : p+b = 1) (c : Check L v R T w)
    (cap : L ≤ 350) (hr : R ≤ 2*L+1) (ht : T ≤ 2*L+1) :
    Field x n (a+1) b T w := by
  rintro (_|i) (_|j) hi hj f g e <;> try omega
  obtain ⟨l,d⟩ := both hx i j
  apply c.apply d (by omega) hr ht _ _ (q _ _ (by omega) (by omega) f g e)
  · rw [half]
    exact h _ _ (by omega) (by omega) (by omega) g (by omega)
  rw [third]
  exact h _ _ (by omega) (by omega) f (by omega) (by omega)

/-- In a sufficiently large checkerboard, the centre and its immediate
left neighbour determine the whole 259-bit history on the indicated colour. -/
private theorem recover (hx : 705 ≤ x) (c : Field x n 0 1 1 evenWord)
    (d : Field x n 0 0 3 oddWord) : Field x n 8 0 259 oddWord := by
  have s₁ := d.extend hx c (by decide) extend6 (by decide) (by decide) (by decide)
  have s₂ := s₁.extend hx d (by decide) extend10 (by decide) (by decide) (by decide)
  have s₃ := s₂.extend hx (c.trim (by decide)) (by decide) extend9 (by decide) (by decide) (by decide)
  have s₄ := s₃.extend hx (d.trim (by decide)) (by decide) extend19 (by decide) (by decide) (by decide)
  have s₅ := s₄.extend hx (c.trim (by decide)) (by decide) extend36 (by decide) (by decide) (by decide)
  have s₆ := s₅.extend hx (d.trim (by decide)) (by decide) extend67 (by decide) (by decide) (by decide)
  have s₇ := s₆.extend hx (c.trim (by decide)) (by decide) extend129 (by decide) (by decide) (by decide)
  exact s₇.extend hx (d.trim (by decide)) (by decide) extend259 (by decide) (by decide) (by decide)

private theorem small (h : Sample true x (n+10)) :
    Field (place x 10 10) n 0 1 1 evenWord ∧ Field (place x 10 10) n 0 0 3 oddWord := by
  have info (i j : Nat) (hi : i ≤ n+10) (hj : j ≤ n+10) :
      A (place x i j) ∧ (D (place x i j) ↔ (i+j)%2 = 0) := by
    obtain ⟨f,g⟩ := h.2 i j hi hj
    exact ⟨(f 2 (by decide) (by omega)).mpr (by decide +kernel),
      (show _ ∧ _ from g).1⟩
  constructor
  · intro i j _ _ hi hj e t ht
    have : t = 0 := by omega
    subst t
    rw [shift]
    refine iff_of_false (fun l => ?_) (by decide +kernel)
    have := (info (10+i) (10+j) (by omega) (by omega)).2.mp l
    omega
  intro i j _ _ hi hj e
  rw [shift]
  have a := info (10+i) (10+j) (by omega) (by omega)
  have b := info (9+i) (10+j) (by omega) (by omega)
  have c := info (8+i) (10+j) (by omega) (by omega)
  have d := info (10+i) (9+j) (by omega) (by omega)
  have high : 24 ≤ place x (10+i) (10+j) ∧ 24 ∣ place x (10+i) (10+j) := by
    rw [show 10+i = 7+i+1+1+1 by omega,show 10+j = 9+j+1 by omega,
      up_two,up_two,up_two,up_three]
    have := pos (Nat.lt_of_le_of_lt (Nat.zero_le _) h.1) (7+i) (9+j)
    omega
  have m := margin high.1 high.2 a.1
    (by rw [show 10+i = 9+i+1 by omega,half]; exact b.1)
    (by rw [show ∀ y : Nat, y/4 = y/2/2 by omega,show 10+i = 8+i+1+1 by omega,half,half]; exact c.1)
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 by omega) with rfl|rfl|rfl
  · exact iff_of_true (a.2.mpr (by omega)) (by decide +kernel)
  · exact iff_of_false m.1 (by decide +kernel)
  apply iff_of_true _ (by decide +kernel)
  apply m.2.1.mpr
  rw [show 10+j = 9+j+1 by omega,third]
  exact fun z => by have := d.2.mp z; omega

theorem from_sample (h : Sample true x (2*k+8+10)) :
    Cross (place (place x 10 10) 8 8) k := by
  have hx : 705 ≤ place x 10 10 := by
    have : 1 ≤ x := Nat.lt_of_le_of_lt (Nat.zero_le _) h.1
    change 705 ≤ 60466176*x
    omega
  have fields := small h
  have forced := recover hx fields.1 fields.2
  refine ⟨Nat.le_trans hx (Nat.le_mul_of_pos_left _
    (Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide)))),?_⟩
  intro i j e
  rw [shift]
  exact (forced _ _ (by omega) (by omega) (by omega) (by omega) (by omega)).trim (by decide)

/-- Above the initial line the two incoming rows are one layer closer
to the line. No assumption on the starting histories is needed. -/
theorem Cross.fill (h : Cross x k) (hi : i ≤ 2*k) (hj : j ≤ 2*k) (lo : 2*k ≤ i+j) :
    ((i+j)%2 = 0 → Known (place x i j) 182 oddWord) ∧
    ((i+j)%2 = 1 → Known (place x i j) 350 evenWord) := by
  generalize e : i+j = t
  induction t generalizing i j with
  | zero =>
    exact ⟨fun _ => h.row _ _ (by omega),fun bad => False.elim (by omega)⟩
  | succ t rec =>
    by_cases base : i+j = 2*k
    · exact ⟨fun _ => h.row _ _ base,fun bad => False.elim (by omega)⟩
    obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show i ≠ 0 by omega)
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show j ≠ 0 by omega)
    have a := rec (i := i) (j := j+1) (by omega) (by omega) (by omega) (by omega)
    have b := rec (i := i+1) (j := j) (by omega) (by omega) (by omega) (by omega)
    have d := both h.large i j
    constructor
    · intro par
      exact toOdd.apply d.2 d.1 (by decide) (by decide)
        (by rw [half]; exact a.2 (by omega)) (by rw [third]; exact b.2 (by omega))
        (fun _ n => False.elim (by omega))
    intro par
    exact toEven.apply d.2 (Nat.le_trans (by decide) d.1) (by decide) (by decide)
      (by rw [half]; exact a.1 (by omega)) (by rw [third]; exact b.1 (by omega))
      (fun _ n => False.elim (by omega))

private theorem Cross.left (h : Cross x k) (hi : i ≤ 2*k) (hj : j ≤ 2*k)
    (lo : 2*k ≤ i+j) : D (place x i j) ↔ (i+j)%2 = 0 := by
  have z := h.fill hi hj lo
  by_cases p : (i+j)%2 = 0
  · exact iff_of_true ((z.1 p 0 (by decide)).mpr (by decide +kernel)) p
  exact iff_of_false (fun t => (by decide +kernel : evenWord.testBit 0 ≠ true)
    ((z.2 (by omega) 0 (by decide)).mp t)) p

private theorem Cross.central (h : Cross x k) (hi : i ≤ 2*k) (hj : j ≤ 2*k)
    (lo : 2*k+1 ≤ i+j) : Z (place x i j) ↔ (i+j)%2 = 1 := by
  have z := h.fill hi hj (by omega)
  have l := h.left hi hj (by omega)
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show i ≠ 0 by omega)
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show j ≠ 0 by omega)
  have d := both h.large i j
  constructor
  · intro c
    have ne : ¬ D (place x (i+1) (j+1)) := IMark.Long.Tracks.sub_u_ne
      (by decide) (Nat.le_trans (by decide) d.1) c
    have := mt l.mpr ne
    omega
  intro par
  apply (IMark.Long.Tracks.real_zero_iff (by decide : 0 < 1) (by decide : 1 < 4)
    (Nat.le_trans (by decide) d.1)).mpr
  refine ⟨fun w => (by decide +kernel : evenWord.testBit 3 ≠ true)
    ((z.2 par 3 (by decide)).mp w),fun w => by have := l.mp w; omega,?_⟩
  intro t
  rcases IMark.Long.Tracks.gate_cases t with ⟨_,w⟩|⟨_,w⟩
  · rw [half] at w
    have a := (h.left (i := i) (j := j+1) (by omega) (by omega) (by omega)).mpr (by omega)
    exact IMark.Long.Tracks.sub_u_ne (by decide)
      (pos (by have := h.large; omega) i (j+1)) w a
  rw [third] at w
  have a := (h.left (i := i+1) (j := j) (by omega) (by omega) (by omega)).mpr (by omega)
  exact IMark.Long.Tracks.sub_u_ne (by decide)
    (pos (by have := h.large; omega) (i+1) j) w a

private theorem Cross.one (h : Cross x k) (hi : i ≤ 2*k) (hj : j ≤ 2*k)
    (lo : 2*k+1 ≤ i+j) : ¬ Z (place x i j+1) := by
  by_cases p : (i+j)%2 = 1
  · exact IMark.Long.Tracks.add_u_ne (by decide) ((h.central hi hj lo).mpr p)
  have z := ((h.fill hi hj (by omega)).1 (by omega) 2 (by decide)).mpr (by decide +kernel)
  intro t
  have a : 4 ≤ place x i j := by
    have := Nat.le_mul_of_pos_left x
      (show 0 < 2^i*3^j from Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide)))
    unfold place
    have := h.large
    omega
  exact IMark.Long.Tracks.sub_v_ne (by decide) (by omega) t
    (by rwa [show place x i j+1-4 = place x i j-(2+1) by omega])

theorem Cross.mark (h : Cross x k) (hi : i ≤ 2*k) (hj : j ≤ 2*k)
    (lo : 2*k+2 ≤ i+j) : A (place x i j) := by
  have z := h.fill hi hj (by omega)
  have o := h.one hi hj (by omega)
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show i ≠ 0 by omega)
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show j ≠ 0 by omega)
  have d := both h.large i j
  let y := place x (i+1) (j+1)
  change A y
  have a : 705 ≤ y := d.1
  have b : 6 ∣ y := d.2
  change Z (y+2)
  apply (IMark.Long.Tracks.real_zero_iff (by decide : 0 < 1) (by decide : 1 < 4) (by omega)).mpr
  refine ⟨?_,by rw [show y+2-1 = y+1 by omega]; exact o,?_⟩
  · rw [show y+2-4 = y-(1+1) by omega]
    by_cases p : (i.succ+j.succ)%2 = 0
    · exact fun t => (by decide +kernel : oddWord.testBit 1 ≠ true) ((z.1 p 1 (by decide)).mp t)
    exact fun t => (by decide +kernel : evenWord.testBit 1 ≠ true)
      ((z.2 (by omega) 1 (by decide)).mp t)
  intro t
  rcases IMark.Long.Tracks.gate_cases t with ⟨_,w⟩|⟨_,_⟩
  · rw [show (y+2)/2 = place x i (j+1)+1 by unfold y; rw [up_two]; omega] at w
    exact h.one (by omega) (by omega) (by omega) w
  omega

/-- A triangle of height 4k+8 has room for a checkerboard of side
k+1 and for the smaller rectangles generating the opening behind it. -/
theorem Cross.sample (h : Cross x (2*k+4)) :
    Sample true (place x (3*k+8) (3*k+8)) k := by
  have px : 0 < x := by have := h.large; omega
  refine ⟨?_,?_⟩
  · have q := Nat.lt_pow_self (n := 3*k+8) (by decide : 1 < 2)
    have z : 0 < 3^(3*k+8) := Nat.pow_pos (by decide)
    exact Nat.lt_of_lt_of_le (by omega : k < 2^(3*k+8))
      (Nat.le_trans (Nat.le_mul_of_pos_right _ z) (Nat.le_mul_of_pos_right _ px))
  intro i j hi hj
  simp only [Pattern,ite_true,shift]
  refine ⟨?_,?_,?_⟩
  · have rect : Rectangle 1 4 (place x (2*k+6+i) (2*k+7+j)) (k+1) := by
      intro a b ha hb
      change A (place (place x (2*k+6+i) (2*k+7+j)) a b)
      rw [shift]
      exact h.mark (by omega) (by omega) (by omega)
    have copy := rect.copy (.inl ⟨rfl,rfl⟩)
    change Prefix 1 4 (place (place x (2*k+6+i) (2*k+7+j)) (k+2) (k+1)) (2^(k+1)*4) at copy
    rw [shift,show 2*k+6+i+(k+2) = 3*k+8+i by omega,
      show 2*k+7+j+(k+1) = 3*k+8+j by omega] at copy
    have := Nat.lt_pow_self (n := k+1) (by decide : 1 < 2)
    exact fun t a b => copy t a (by omega)
  · rw [h.left (by omega) (by omega) (by omega)]
    omega
  rw [h.central (by omega) (by omega) (by omega)]
  omega

theorem cross_iff : (∀ k, ∃ x, Cross x k) ↔ Family true := by
  constructor
  · intro h k
    obtain ⟨x,p⟩ := h (2*k+4)
    exact ⟨_,p.sample⟩
  intro h k
  obtain ⟨x,p⟩ := h (2*k+8+10)
  exact ⟨_,from_sample p⟩

/-- One of two fixed one-dimensional tests works at all lengths.
The ternary test uses two bits per point. The other uses the same
182-bit word at each point on a line of ratio 3/2. -/
theorem deep_iff_lines :
    Deep 1 4 ↔ (∀ k, ∃ x, Line x k) ∨ (∀ k, ∃ x, Cross x k) := by
  rw [line_iff,cross_iff,alternatives]

theorem pointwise_of_lines
    (h : (∀ k, ∃ x, Line x k) ∨ (∀ k, ∃ x, Cross x k)) : Pointwise 1 4 :=
  (deep_iff_lines.mpr h).pointwise (.inl ⟨rfl,rfl⟩)

end IMark.Long.Rank.Observation.Left.History
