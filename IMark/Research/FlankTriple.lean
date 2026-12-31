import IMark.Research.FlankHalf

/-!
# Three complete progressions force a short interval in both games

If the original word and one quotient each carry a complete progression
of zeros, a long interval leaves only two possible relative residues.
Indeed, the quotient loses the residue under the complete progression
above it and the two neighbours of its own progression. Three distinct
exclusions would omit one of the mandatory pairs.

For two parents, identical projected residues contradict the bound on
common progressions. Opposite projected residues remove a mandatory
pair from the common sixth row.
-/

namespace IMark.Long.FlankTriple

open Tracks

variable {u v d A B c r a b : Nat}

def margin (u : Nat) := if u = 1 then 256 else 149

def span (u c : Nat) := 6*(c+margin u+1)

/-- The pair distance in quotient coordinates is 3-u on either row. -/
theorem pair (g : Rank.Star u v) (hc : PaperBound u v c)
    (hw : A+c+margin u ≤ B) (r : Nat) :
    ∃ x, A ≤ x ∧ x ≤ B ∧ flank (3-u) x r ∧ value u v x = 0 := by
  rcases g with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact FlankHalf.pair14 hc hw r
  · have e : margin 2 = 149 := rfl
    exact FlankGap.pair23 hc (by omega) r

private theorem choose_pair (g : Rank.Star u v) (hd : d = 2 ∨ d = 3)
    (no : ¬ flank (2*u) a r) :
    ∃ t, ∀ n, flank (3-u) n t →
      (d*n)%5 = r%5 ∨ (d*n)%5 = (a+d*u)%5 ∨ (d*n)%5 = (a+d*v)%5 := by
  have table : ∀ i j : Fin 5, ¬ flank (2*u) i j → ∃ t : Fin 5, ∀ n : Fin 5,
      flank (3-u) n t →
      (d*n.val)%5 = j.val ∨ (d*n.val)%5 = (i.val+d*u)%5 ∨ (d*n.val)%5 = (i.val+d*v)%5 := by
    unfold flank
    rcases g with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rcases hd with rfl|rfl <;> decide +kernel
  have forbid : ¬ flank (2*u) (a%5) (r%5) := by unfold flank at *; omega
  obtain ⟨t,f⟩ := table ⟨a%5,by omega⟩ ⟨r%5,by omega⟩ forbid
  refine ⟨t.val,?_⟩
  intro n hn
  have h := f ⟨n%5,by omega⟩ (by change flank _ (n%5) _; unfold flank at *; omega)
  simpa only [Nat.mul_mod_mod,Nat.mod_add_mod] using h

/-- The allowed offsets in the coordinates of the original row. -/
theorem direction (g : Rank.Star u v) (hc : PaperBound u v c)
    (hd : d = 2 ∨ d = 3) (hw : A+d*(c+margin u+5) ≤ B)
    (top : Bands.Full u v 1 A B r) (parent : Bands.Full u v d A B a) :
    flank (2*u) a r := by
  apply Classical.byContradiction
  intro bad
  obtain ⟨t,h⟩ := choose_pair g hd bad
  let L := A/d+5
  obtain ⟨x,lo,hi,hx,z⟩ := pair g hc (A := L) (B := L+c+margin u) (by omega) t
  have sx : 5 ≤ x := Nat.le_trans (Nat.le_add_left 5 (A/d)) lo
  have low : A+4*d ≤ d*x := by
    unfold L at lo
    rcases hd with rfl|rfl <;> omega
  have high : d*x ≤ B := by
    unfold L at hi
    rcases hd with rfl|rfl <;> omega
  have p : 0 < d := by omega
  have exclude (j : Nat) (le : j ≤ 4) (eq : (d*x)%5 = (a+d*j)%5) :
      value u v (x-j) = 0 := by
    have dx : d*(x-j) = d*x-d*j := Nat.mul_sub _ _ _
    have dj := Nat.mul_le_mul_left d le
    rw [Nat.mul_comm 4] at low
    have z' := parent (d*(x-j)) (by omega)
      (by omega) (by omega) (Nat.dvd_mul_right _ _)
    rwa [Nat.mul_div_cancel_left _ p] at z'
  rcases h x hx with e|e|e
  · have zz := top (d*x) (by omega) high e (by omega)
    rw [Nat.div_one] at zz
    exact quotient_ne hd (by omega) zz z
  · unfold Rank.Star at g
    exact sub_u_ne (by omega) (by omega) z (exclude u (by omega) e)
  · unfold Rank.Star at g
    exact sub_v_ne (by omega) (by omega) z (exclude v (by omega) e)

/-- The three residues are chosen independently. -/
def Three (u v A B : Nat) : Prop :=
  ∃ r a b, Bands.Full u v 1 A B r ∧ Bands.Full u v 2 A B a ∧ Bands.Full u v 3 A B b

theorem Three.bound (h : Three u v A B) (g : Rank.Star u v) (hc : PaperBound u v c) :
    B < A + span u c := by
  obtain ⟨r,a,b,top,half,third⟩ := h
  apply Nat.lt_of_not_ge
  intro hw
  unfold span at hw
  have hm : 149 ≤ margin u := by unfold margin; split <;> decide
  have ha := direction g hc (.inl rfl) (by omega) top half
  have hb := direction g hc (.inr rfl) (by omega) top third
  by_cases eq : a%5 = b%5
  · have third' : Bands.Full u v 3 A B a := fun m l h e => third m l h (e.trans eq)
    have := Bands.bound g half third' hc
    omega
  rcases g with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · have no := FlankHalf.parents14 hc half third (by unfold flank at *; omega)
    rw [show margin 1 = 256 by rfl] at hw
    omega
  · have no := FlankGap.parents23 hc half third (by unfold flank at *; omega)
    omega

theorem no_bound (g : Rank.Star u v) (h : ∀ w, ∃ A B, A+w ≤ B ∧ Three u v A B) :
    ¬ ∃ c, PaperBound u v c := by
  rintro ⟨c,hc⟩
  obtain ⟨A,B,le,full⟩ := h (span u c)
  exact Nat.not_lt_of_ge le (full.bound g hc)

end IMark.Long.FlankTriple
