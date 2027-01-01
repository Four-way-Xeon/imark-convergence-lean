import IMark.Research.Transfer14BandRowBook14
import IMark.Research.Transfer14BandRowBook23
import IMark.Research.Transfer14BandRowModel
import IMark.Research.TurnsBands

/-!
# A single-row obstruction with a different choice in every block

Assume A is a sufficiently large multiple of six. In consecutive
blocks starting at A+30j the first game requires zeros at slot 14
and at one of 6, 11, 21. The second game requires zeros at slots 2
and 3 and at one of 12, 17, 22. All offsets are zero based. There
are no assumptions about any other position or any quotient row.

A strip of L such blocks forces 30(L−75)+v ≤ c for every uniform
bound c. Here subtraction on naturals truncates at zero.
-/

namespace IMark.Long.Train.SingleRow

open Tracks

variable {u v A B h L k c : Nat}

private theorem impossible (x : Fault) : False := by
  have model := x.models
  rcases x.game with ⟨a,b⟩|⟨a,b⟩
  · rw [a,b] at model
    exact Game14.impossible model
  rw [a,b] at model
  exact Game23.impossible model

theorem frame (g : Rank.Star u v) (hh : 12 ≤ h)
    (s : Strip u v (216*h-60) 40) (hk : k < 216) :
    value u v (216*h+5*k) ≠ 0 ∧ 0 ∉ divValues u v (216*h+5*k) := by
  exact ⟨fun z => impossible ⟨u,v,g,h,hh,s,k,hk,.inl z⟩,
    fun z => impossible ⟨u,v,g,h,hh,s,k,hk,.inr z⟩⟩

theorem Strip.move (s : Strip u v A L) {j n : Nat} (h : j+n ≤ L) :
    Strip u v (A+30*j) n := by
  intro i hi
  rw [show A+30*j+30*i = A+30*(j+i) by omega]
  exact s _ (by omega)

theorem quiet (g : Rank.Star u v) (hh : 12 ≤ h) (s : Strip u v (216*h-60) L)
    (hk : k+240 ≤ 6*L) :
    value u v (216*h+5*k) ≠ 0 ∧ 0 ∉ divValues u v (216*h+5*k) := by
  let q := k/216
  have cut := s.move (j := 36*q) (n := 40) (by unfold q; omega)
  rw [show 216*h-60+30*(36*q) = 216*(h+5*q)-60 by omega] at cut
  have out := frame g (by omega) cut (Nat.mod_lt k (by decide : 0 < 216))
  rwa [show 216*(h+5*q)+5*(k%216) = 216*h+5*k by unfold q; omega] at out

theorem aligned_bound (g : Rank.Star u v) (hc : PaperBound u v c) (hh : 12 ≤ h)
    (s : Strip u v (216*h-60) L) : 30*(L-40)+v ≤ c := by
  by_cases short : L < 40
  · have := hc.1
    omega
  have sum : u+v = 5 := by unfold Rank.Star at g; omega
  have free (j : Nat) (_ : 0 < j) (hj : j ≤ 6*(L-40)) :
      0 ∉ divValues u v (216*h+j*(u+v)) := by
    rw [sum,Nat.mul_comm j 5]
    exact (quiet g hh s (by omega)).2
  have last : value u v (216*h+6*(L-40)*(u+v)) ≠ 0 := by
    rw [sum,Nat.mul_comm _ 5]
    exact (quiet g hh s (by omega)).1
  have b := track_bound g.pos.1 g.pos.2 hc (by omega) free last
  rw [sum] at b
  omega

/-- A shift of at most 35 blocks places the origin on the grid. -/
theorem bound (g : Rank.Star u v) (hc : PaperBound u v c) (ha : 2592 ≤ A)
    (a : 6 ∣ A) (s : Strip u v A L) : 30*(L-75)+v ≤ c := by
  by_cases short : L < 75
  · have := hc.1
    omega
  let j := (7*(A/6+10))%36
  let h := (A+60+30*j)/216
  have eq : A+30*j = 216*h-60 := by unfold h j; omega
  have cut := s.move (j := j) (n := L-35) (by unfold j; omega)
  rw [eq] at cut
  have := aligned_bound g hc (by omega) cut
  omega

theorem no_bound (g : Rank.Star u v)
    (wide : ∀ N, ∃ A L, 2592 ≤ A ∧ 6 ∣ A ∧ N ≤ L ∧ Strip u v A L) :
    ¬ ∃ c, PaperBound u v c := by
  rintro ⟨c,hc⟩
  obtain ⟨_,_,ha,a,_,s⟩ := wide (c+76)
  have := bound g hc ha a s
  omega

/-- Each possible aligned phase has a missing slot pattern in
every sufficiently long interval. -/
theorem defect (g : Rank.Star u v) (hc : PaperBound u v c)
    (ha : 2592 ≤ A) (hw : A+c+2302 ≤ B) (r : Nat) :
    ∃ n, A ≤ n ∧ n+22 ≤ B ∧ 6 ∣ n ∧ n%5 = r%5 ∧ ¬ Tile u v n := by
  let b := (A+60)/216+1
  let h := b+(r+5-b%5)%5
  have lo : A ≤ 216*h-60 := by unfold h b; omega
  have hi : 216*h-60 ≤ A+1080 := by unfold h b; omega
  have res : (216*h-60)%5 = r%5 := by unfold h b; omega
  apply Classical.byContradiction
  intro no
  have strip : Strip u v (216*h-60) (c/30+41) := by
    intro j hj
    apply Classical.byContradiction
    intro fail
    exact no ⟨_,by omega,by omega,by omega,by omega,fail⟩
  have := aligned_bound g hc (by omega) strip
  omega

/-- A full lane in the first game forces three holes on a second
lane. The offsets of the holes relative to the full position
are −8, −3, +7. All three have residue r+2. -/
theorem three_holes14 (hc : PaperBound 1 4 c) (ha : 2592 ≤ A) (hw : A+c+2302 ≤ B)
    (r : Nat) (lane : Bands.Full 1 4 1 A B r) :
    ∃ n, A ≤ n ∧ n+22 ≤ B ∧ 6 ∣ n ∧ (n+14)%5 = r%5 ∧
      value 1 4 (n+6) ≠ 0 ∧ value 1 4 (n+11) ≠ 0 ∧ value 1 4 (n+21) ≠ 0 := by
  obtain ⟨n,l,h,d,res,miss⟩ := defect (Or.inl ⟨rfl,rfl⟩) hc ha hw (r+1)
  have z := lane (n+14) (by omega) (by omega) (by omega) (Nat.one_dvd _)
  simp only [Nat.div_one] at z
  refine ⟨n,l,h,d,by omega,?_,?_,?_⟩
  · exact fun x => miss ⟨z,.inl x⟩
  · exact fun x => miss ⟨z,.inr (.inl x)⟩
  exact fun x => miss ⟨z,.inr (.inr x)⟩

end IMark.Long.Train.SingleRow
