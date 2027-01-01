import IMark.Research.OddZeroSync

/-!
# A recurrent error for all sufficiently late starts

A parity seed assigns zero to one parity and one to the other.
When a split odd pair fails the finite-window criterion, one fixed
choice of parity makes mistakes on even heaps in every interval
of length 2v, for *every* sufficiently late start. All those
mistakes have the same direction.
-/

namespace IMark.Long.OddPulse

open Tracks EvenScaleParity

variable {u v a b c n L : Nat} {f : Nat → Nat}

/-- Seed r is zero at positions congruent to r modulo two. -/
def RecurrentError (u v : Nat) : Prop :=
  ∃ r, r < 2 ∧ ∃ A, v ≤ A ∧ ∀ a, A ≤ a → ∀ L, a ≤ L →
    ∃ n, L ≤ n ∧ n < L+2*v ∧ 2 ∣ n ∧
      (value u v n = 0 ↔ r = 1) ∧ (trace u v 1 a r n = 0 ↔ r = 0)

/-- All predictions are sandwiched between the two parity seeds in
the order that reverses on odd heaps. This half of the comparison
is sufficient for false positives at even heaps. -/
private theorem envelope (g : Split u v) (ha : v ≤ a) (hf : Follows u v b f)
    (ba : b ≤ a) (hn : a ≤ n) :
    (2 ∣ n → f n = 0 → trace u v 1 a 0 n = 0) ∧
    (¬ 2 ∣ n → trace u v 1 a 0 n = 0 → f n = 0) := by
  obtain ⟨hu,hv,ou,ov,_⟩ := g
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h : a+v ≤ n
    · have ht := (legal hu hv ha 1 0).1
      have lu := ih (n-u) (by omega) (by omega)
      have lv := ih (n-v) (by omega) (by omega)
      constructor
      · intro e z
        obtain ⟨zv,zu,d⟩ := (zero_iff hf (by omega)).mp z
        exact (zero_iff ht h).mpr ⟨fun w => zv (lv.2 (by omega) w),
          fun w => zu (lu.2 (by omega) w),d⟩
      intro odd z
      obtain ⟨zv,zu,d⟩ := (zero_iff ht h).mp z
      exact (zero_iff hf (by omega)).mpr ⟨fun w => zv (lv.1 (by omega) w),
        fun w => zu (lu.1 (by omega) w),d⟩
    rw [trace,ite_eq_right (by omega),Nat.div_one]
    split <;> simp_all <;> omega

private theorem profile_of_extinct (g : Split u v) (h : Extinct u v L) :
    Profile u v L := by
  intro n hn
  refine ⟨h n (by omega),?_⟩
  intro odd nd
  have ⟨hu,hv,ou,ov,_⟩ := g
  exact (real_zero_iff hu hv (by omega)).mpr
    ⟨h _ (by omega) (by omega),h _ (by omega) (by omega),
      fun gate => by have := gate_dvd gate; omega⟩

private def Orbit (u v : Nat) : Prop :=
  ∃ b n d, v ≤ b ∧ 2 ∣ n ∧ 0 < d ∧ 2 ∣ d ∧ ∀ j, guess u v b 0 (n+j*d) = 0

private theorem straight (g : Split u v) (h : Profile u v c)
    (bad : 4 ∣ u+v ∨ 9 ∣ u+v) : Orbit u v := by
  have ⟨hu,hv,ou,ov,_⟩ := g
  let n := 36*(v+c)+6
  let m := if 4 ∣ u+v then 36*(v+c) else n
  have large : 6*(v+c) ≤ m := by unfold m n; split <;> omega
  have even : 2 ∣ m := by unfold m n; split <;> omega
  let b := m+1-v
  have hb : b+v = m+1 := by unfold b; omega
  have hf := (guess_legal hu hv (show v ≤ b by omega) (by decide : 0 ≤ 1)).1
  refine ⟨b,m,u+v,by omega,even,by omega,by omega,?_⟩
  intro j
  apply propagate hu hv hf (by omega)
  · rw [guess,ite_eq_right (by omega)]
  intro i _ _
  have two := Nat.dvd_mul_left_of_dvd (show 2 ∣ u+v by omega) i
  apply h.free g (by omega) (by omega)
  unfold m n
  split
  · next four =>
    have := Nat.dvd_mul_left_of_dvd four i
    omega
  have := Nat.dvd_mul_left_of_dvd (show 9 ∣ u+v by omega) i
  omega

private theorem alternating (g : Split u v) (h : Profile u v c) {s t : Nat}
    (choice : (s = u ∧ t = v) ∨ (s = v ∧ t = u))
    (hs : 36 ∣ 3*s+t) : Orbit u v := by
  obtain ⟨a,n,ha,_,_,even,orbit⟩ := h.pulseTrack g choice hs
  have := g.pos
  have := g.lt
  exact ⟨a,n,3*s+t,ha,even,by omega,by omega,orbit⟩

private theorem orbit (g : Split u v) (h : Extinct u v L) (bad : ¬ Good u v) :
    Orbit u v := by
  have pro := profile_of_extinct g h
  by_cases straightLine : 4 ∣ u+v ∨ 9 ∣ u+v
  · exact straight g pro straightLine
  have ou := g.odd₁
  have ov := g.odd₂
  unfold Good at bad
  by_cases e : 9 ∣ 3*u+v
  · exact alternating g pro (.inl ⟨rfl,rfl⟩) (by omega)
  exact alternating g pro (.inr ⟨rfl,rfl⟩) (by omega)

/-- With no dry window, the odd-zero seed misses a true zero in
every window. When there is a dry window but the arithmetic test
fails, the even-zero seed predicts a false zero in every window. -/
theorem recurrent (g : Split u v) (fail : ¬ (Good u v ∧ ∃ L, Dry u v L)) :
    RecurrentError u v := by
  by_cases existsDry : ∃ L, Dry u v L
  · have bad : ¬ Good u v := fun good => fail ⟨good,existsDry⟩
    obtain ⟨B,dry⟩ := existsDry
    have h := (dry_iff g).mp dry
    obtain ⟨b,m,d,hb,even,pos,ed,all⟩ := orbit g h bad
    have hf := (guess_legal g.pos g.lt hb (by decide : 0 ≤ 1)).1
    refine ⟨0,by decide,b+B,by omega,?_⟩
    intro a ha L hL
    have ht := (legal g.pos g.lt (show v ≤ a by omega) 1 0).1
    apply Classical.byContradiction
    intro no
    have silent : ∀ n, L ≤ n → n < L+2*v → 2 ∣ n → trace u v 1 a 0 n ≠ 0 := by
      intro n lo hi e z
      exact no ⟨n,lo,hi,e,iff_of_false (h _ (by omega) e) (by decide),iff_of_true z rfl⟩
    have late := Nat.le_mul_of_pos_right L pos
    have even' : 2 ∣ m+L*d := Nat.dvd_add even (Nat.dvd_mul_left_of_dvd ed L)
    exact dry_tail g ht hL silent _ (by omega) even'
      ((envelope g (by omega) hf (by omega) (by omega)).1 even' (all L))
  refine ⟨1,by decide,v,Nat.le_refl _,?_⟩
  intro a ha L hL
  apply Classical.byContradiction
  intro no
  apply existsDry
  refine ⟨L,?_⟩
  intro n lo hi even z
  have ne := (OddPulse.pattern g ha (n := n) (by omega)).1 even
  exact no ⟨n,lo,hi,even,iff_of_true z rfl,iff_of_false ne (by decide)⟩

theorem RecurrentError.mistake (h : RecurrentError u v) :
    ∃ A, v ≤ A ∧ ∀ a, A ≤ a → ∃ r, r < 2 ∧ ∀ L, a ≤ L →
      ∃ n, L ≤ n ∧ n < L+2*v ∧ 2 ∣ n ∧
        ¬ (trace u v 1 a r n = 0 ↔ value u v n = 0) := by
  obtain ⟨r,hr,A,ha,all⟩ := h
  refine ⟨A,ha,?_⟩
  intro a hA
  refine ⟨r,hr,?_⟩
  intro L hL
  obtain ⟨n,lo,hi,even,real,seed⟩ := all a hA L hL
  refine ⟨n,lo,hi,even,?_⟩
  rw [real,seed]
  omega

theorem RecurrentError.no_bound (h : RecurrentError u v) (g : Split u v)
    (c : Nat) : ¬ PaperBound u v c := by
  intro hc
  obtain ⟨A,hA,all⟩ := h.mistake
  obtain ⟨r,_,bad⟩ := all A (Nat.le_refl _)
  obtain ⟨n,lo,_,_,diff⟩ := bad (A+c) (by omega)
  exact diff (by rw [hc.tail g.pos g.lt (legal g.pos g.lt hA 1 r)
    (real_legal g.pos g.lt A) lo])

/-- A single predetermined binary probe, on a cofinal set of starts.
The window can be arbitrarily far from its start. -/
def Probe (u v : Nat) : Prop :=
  ∀ A, ∃ a L, A ≤ a ∧ a ≤ L ∧
    ∀ n, L ≤ n → n < L+2*v → 2 ∣ n → trace u v 1 a 0 n ≠ 0

theorem Probe.criterion (p : Probe u v) (g : Split u v) :
    Good u v ∧ ∃ L, Dry u v L := by
  apply Classical.byContradiction
  intro fail
  obtain ⟨r,hr,A,hA,all⟩ := recurrent g fail
  obtain ⟨a,L,ha,hL,silent⟩ := p A
  obtain ⟨n,lo,hi,even,real,seed⟩ := all a ha L hL
  apply silent _ lo hi even
  by_cases e : r = 0
  · subst r
    exact seed.mpr rfl
  exact (envelope g (by omega) (real_follows g.pos g.lt a)
    (Nat.le_refl _) (by omega)).1 even (real.mpr (by omega))

end IMark.Long.OddPulse
