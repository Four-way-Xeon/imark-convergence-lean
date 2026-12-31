import IMark.Research.LaneData

/-!
# Eight arbitrary zero progressions suffice

Use one complete residue of actual zeros on each of the rows
1, 2, 3, 4, 6, 9, 12 and 18. The residues need not be prescribed
or satisfy any compatibility condition.

Under a uniform bound the two parent projections must have offsets
on opposite sides of the child's residue. The checked local test
then forces both possible extra residues to occur on the child.
Consequently a complete residue on the next larger row must be
protected by this child. Four uses of that conclusion around the
square 1, 2, 3, 6 give a contradiction.
-/

namespace IMark.Long.LaneGrid

open Tracks

variable {u v A B c a b d e n r p q x y z t : Nat}

/-- A single progression expressed in the coordinates of row d. -/
def Row (u v A B d r : Nat) :=
  ∀ m, A ≤ d*m → d*m ≤ B → m%5 = r%5 → value u v m = 0

/-- The common interval is expressed in the coordinates of the top row. -/
def Eight (u v A B : Nat) : Prop :=
  ∃ f : Nat → Nat, ∀ d ∈ [1,2,3,4,6,9,12,18], Row u v A B d (f d)

/-- Enough room both for the disagreement test and for the finite
implications about the two possible extra residues. -/
def width (c : Nat) := max 1560 (c+22)

private theorem distinct (hd : d = 2 ∨ d = 3) (hw : A+15 ≤ B)
    (root : Bands.Full u v 1 A B r) (up : Bands.Full u v d A B a) :
    r%5 ≠ a%5 := by
  intro eq
  let m := A/d+1+((if d = 2 then 3 else 2)*r+5-(A/d+1)%5)%5
  have hm : 0 < m ∧ A ≤ d*m ∧ d*m ≤ B ∧ (d*m)%5 = r%5 := by
    rcases hd with rfl|rfl <;> simp [m] <;> omega
  have hz := root _ hm.2.1 hm.2.2.1 hm.2.2.2 (by omega)
  have hq := up _ hm.2.1 hm.2.2.1 (hm.2.2.2.trans eq) (Nat.dvd_mul_right _ _)
  rw [Nat.div_one] at hz
  rw [Nat.mul_div_cancel_left _ (by omega : 0 < d)] at hq
  exact quotient_ne hd hm.1 hz hq

private theorem cannot (g : Rank.Star u v) (hc : PaperBound u v c) (hw : A+c+22 ≤ B)
    (root : Bands.Full u v 1 A B r)
    (half : Bands.Full u v 2 A B a)
    (third : Bands.Full u v 3 A B b)
    (he : e = u ∨ e = v) (ha : flank (2*u) (r+e) a) (hb : flank (2*u) (r+e) b) :
    False := by
  let m := A+c+18+(r+e+5-(A+c+18)%5)%5
  have h : A+c+18 ≤ m ∧ m ≤ B ∧ m%5 = (r+e)%5 := by unfold m; omega
  have hz := (Bands.common g half third ha hb).after g hc (x := m) (by omega) h.2.1 h.2.2
  have herr : e ≤ 4 := by unfold Rank.Star at g; omega
  have hp := root (m-e) (by omega) (by omega) (by omega) (by omega)
  rw [Nat.div_one] at hp
  rcases he with rfl|rfl
  · exact sub_u_ne g.pos.1 (by omega) hz hp
  exact sub_v_ne (by have := g.pos; omega) (by omega) hz hp

/-- If the two offsets were both positive, or both negative, they
would protect a common neighbour of the root progression. -/
theorem opposite (g : Rank.Star u v) (hc : PaperBound u v c) (hw : A+c+22 ≤ B)
    (root : Bands.Full u v 1 A B r)
    (half : Bands.Full u v 2 A B a)
    (third : Bands.Full u v 3 A B b)
    (hx : (r+x)%5 = a%5) (hy : (r+y)%5 = b%5) (lx : x < 5) (ly : y < 5) :
    Opposite u x y := by
  have ha := distinct (.inl rfl) (by omega) root half
  have hb := distinct (.inr rfl) (by omega) root third
  have table : ∀ i j : Fin 5, i.val ≠ 0 → j.val ≠ 0 →
      Opposite u i j ∨
      (flank (2*u) u i ∧ flank (2*u) u j) ∨
      (flank (2*u) v i ∧ flank (2*u) v j) := by
    unfold Opposite flank
    rcases g with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide +kernel
  have c := table ⟨x,lx⟩ ⟨y,ly⟩ (by simp only; omega) (by simp only; omega)
  change Opposite u x y ∨ (flank (2*u) u x ∧ flank (2*u) u y) ∨
    (flank (2*u) v x ∧ flank (2*u) v y) at c
  rcases c with h|h|h
  · exact h
  · apply False.elim
    apply cannot g hc hw root half third (.inl rfl) <;> unfold flank at * <;> omega
  apply False.elim
  apply cannot g hc hw root half third (.inr rfl) <;> unfold flank at * <;> omega

/-- Each of the two residues compatible with the root must also
occur inside every subinterval of the stated length. -/
theorem extra (g : Rank.Star u v) (hc : PaperBound u v c) (hw : A+width c ≤ B)
    (root : Bands.Full u v 1 A B r)
    (half : Bands.Full u v 2 A B a)
    (third : Bands.Full u v 3 A B b)
    (hz : z = 2*u ∨ z = 5-2*u) :
    ∃ m, A ≤ m ∧ m ≤ B ∧ m%5 = (r+z)%5 ∧ value u v m = 0 := by
  unfold width at hw
  let i := (a+5-r%5)%5
  let j := (b+5-r%5)%5
  have hi : (r+i)%5 = a%5 := by unfold i; omega
  have hj : (r+j)%5 = b%5 := by unfold j; omega
  have h := opposite g hc (by omega) root half third hi hj
    (by unfold i; omega) (by unfold j; omega)
  obtain ⟨hints,ok⟩ := Check.verified (x := i) (y := j) (z := z) g ⟨h,hz⟩
  apply Classical.byContradiction
  intro no
  exact Check.sound (s := ⟨u,v,i,j,z⟩) g (by omega) root half third hi hj
    (fun m lo hi eq hp => no ⟨m,lo,hi,eq,hp⟩) ok

private theorem Row.project (he : e = 1 ∨ e = 2 ∨ e = 3)
    (h : Row u v A B (d*e) r) (lo : A ≤ d*x) (hi : d*y ≤ B) :
    Bands.Full u v e x y (e*r) := by
  intro m l h' eq hd
  have ed : d*e*(m/e) = d*m := by rw [Nat.mul_assoc,Nat.mul_div_cancel' hd]
  apply h
  · rw [ed]
    exact Nat.le_trans lo (Nat.mul_le_mul_left _ l)
  · rw [ed]
    exact Nat.le_trans (Nat.mul_le_mul_left _ h') hi
  rcases he with rfl|rfl|rfl <;> omega

private theorem Row.root (h : Row u v A B d r) (lo : A ≤ d*x) (hi : d*y ≤ B) :
    Bands.Full u v 1 x y r := by
  simpa using Row.project (d := d) (e := 1) (by decide) (by simpa using h : Row u v A B (d*1) r) lo hi

/-- Once the lower row and both of its parents have a complete
progression, this lower row must protect the top progression. -/
theorem protect (g : Rank.Star u v) (hc : PaperBound u v c) (hd : 0 < d)
    (he : e = 2 ∨ e = 3) (hw : A+d*e*(width c+1) ≤ B)
    (top : Row u v A B d t) (root : Row u v A B (d*e) r)
    (half : Row u v A B (d*e*2) a) (third : Row u v A B (d*e*3) b) :
    flank (2*u) t (e*r) := by
  let D := d*e
  let L := A/D+1
  have hD : 0 < D := Nat.mul_pos hd (by omega)
  have lo : A ≤ d*e*L := Nat.le_of_lt (Nat.lt_mul_div_succ A hD)
  have hi : d*e*(L+width c) ≤ B := by
    change A+D*(width c+1) ≤ B at hw
    change D*(A/D+1+width c) ≤ B
    have := Nat.mul_div_le A D
    rw [Nat.mul_add D, Nat.mul_succ D] at *
    omega
  have hr := root.root lo hi
  have ha := half.project (.inr (.inl rfl)) lo hi
  have hb := third.project (.inr (.inr rfl)) lo hi
  have nz (m : Nat) (ml : L ≤ m) (mh : m ≤ L+width c) (hz : value u v m = 0) :
      (e*m)%5 ≠ t%5 := by
    intro eq
    apply quotient_ne he (Nat.lt_of_lt_of_le (Nat.succ_pos _) ml) _ hz
    apply top _ _ _ eq
    · rw [← Nat.mul_assoc]
      exact Nat.le_trans lo (Nat.mul_le_mul_left _ ml)
    · rw [← Nat.mul_assoc]
      exact Nat.le_trans (Nat.mul_le_mul_left _ mh) hi
  have notRoot : (e*r)%5 ≠ t%5 := by
    let m := L+(r+5-L%5)%5
    have hm : L ≤ m ∧ m ≤ L+width c ∧ m%5 = r%5 := by unfold m width; omega
    have p := hr _ hm.1 hm.2.1 hm.2.2 (by omega)
    rw [Nat.div_one] at p
    intro eq
    apply nz m hm.1 hm.2.1 p
    rcases he with rfl|rfl <;> omega
  have notExtra (z : Nat) (h : z = 2*u ∨ z = 5-2*u) : (e*(r+z))%5 ≠ t%5 := by
    obtain ⟨m,ml,mh,eq,hz⟩ := extra g hc (Nat.le_refl _) hr ha hb h
    intro bad
    apply nz m ml mh hz
    rcases he with rfl|rfl <;> omega
  have h₁ := notExtra _ (.inl rfl)
  have h₂ := notExtra _ (.inr rfl)
  have table : ∀ i j : Fin 5, (e*i.val)%5 ≠ j.val →
      (e*(i.val+2*u))%5 ≠ j.val → (e*(i.val+(5-2*u)))%5 ≠ j.val →
      flank (2*u) j.val (e*i.val) := by
    unfold flank
    rcases he with rfl|rfl <;> rcases g with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide +kernel
  have reduce (z : Nat) : (e*(r%5+z))%5 = (e*(r+z))%5 := by
    rw [Nat.mul_mod, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, ← Nat.mul_mod]
  have eq : (e*(r%5))%5 = (e*r)%5 := by simp
  have h := table ⟨r%5,by omega⟩ ⟨t%5,by omega⟩
    (by simpa only [eq] using notRoot) (by simpa only [reduce] using h₁)
    (by simpa only [reduce] using h₂)
  change flank (2*u) (t%5) (e*(r%5)) at h
  unfold flank at h ⊢
  omega

theorem Eight.bound (h : Eight u v A B) (g : Rank.Star u v) (hc : PaperBound u v c) :
    B < A+6*(width c+1) := by
  obtain ⟨f,hf⟩ := h
  apply Nat.lt_of_not_ge
  intro hw
  have fa : flank (2*u) (f 1) (2*f 2) :=
    protect (d := 1) g hc (by decide) (.inl rfl) (by omega)
      (hf 1 (by decide)) (hf 2 (by decide)) (hf 4 (by decide)) (hf 6 (by decide))
  have fb : flank (2*u) (f 1) (3*f 3) :=
    protect (d := 1) g hc (by decide) (.inr rfl) (by omega)
      (hf 1 (by decide)) (hf 3 (by decide)) (hf 6 (by decide)) (hf 9 (by decide))
  have fp : flank (2*u) (f 2) (3*f 6) :=
    protect (d := 2) g hc (by decide) (.inr rfl) (by omega)
      (hf 2 (by decide)) (hf 6 (by decide)) (hf 12 (by decide)) (hf 18 (by decide))
  have fq : flank (2*u) (f 3) (2*f 6) :=
    protect (d := 3) g hc (by decide) (.inl rfl) (by omega)
      (hf 3 (by decide)) (hf 6 (by decide)) (hf 12 (by decide)) (hf 18 (by decide))
  have eq := (ProtectedGrid.diamond g fa fb fp fq).resolve_right (by simp)
  have h₂ := Row.project (d := 1) (e := 2) (by decide) (hf 2 (by decide))
    (x := A) (y := B) (by omega) (by omega)
  have h₃ := Row.project (d := 1) (e := 3) (by decide) (hf 3 (by decide))
    (x := A) (y := B) (by omega) (by omega)
  have h₃' : Bands.Full u v 3 A B (2*f 2) :=
    fun m lo hi hr hd => h₃ m lo hi (hr.trans eq) hd
  have := Bands.bound g h₂ h₃' hc
  unfold width at hw
  omega

theorem no_bound (g : Rank.Star u v)
    (h : ∀ w, ∃ A B, A+w ≤ B ∧ Eight u v A B) :
    ¬ ∃ c, PaperBound u v c := by
  rintro ⟨c,hc⟩
  obtain ⟨A,B,le,w⟩ := h (6*(width c+1))
  exact Nat.not_lt_of_ge le (w.bound g hc)

end IMark.Long.LaneGrid
