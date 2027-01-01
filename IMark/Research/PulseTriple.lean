import IMark.Research.PulseTripleChain

/-!
# Ternary chains, marked rectangles and simultaneous exact copies

For the first game, all three one-dimensional tests are equivalent
to arbitrarily large squares of marked samples. At the cost of taking
a larger square one may require a simultaneous copy of any prescribed
positive opening, immediately after each marked centre.
-/

namespace IMark.Long.Pulse.Left

open GrowthSquare Tracks
open ScaleChange (Rare)

variable {x i j N W : Nat}

private theorem scale (c x i j : Nat) : place (c*x) i j = c*place x i j := by
  unfold place
  ac_rfl

theorem to_rare (hx : 0 < x) (all : Everywhere V x (N+2)) :
    Everywhere (Rare 1) (4*x) N := by
  intro i j hi hj
  have a := all i j (by omega) (by omega)
  have b := all (i+1) j (by omega) (by omega)
  have c := all (i+1+1) j (by omega) (by omega)
  rw [up_two] at b
  rw [up_two,up_two] at c
  rw [scale]
  let y := place x i j
  have posy : 0 < y := pos hx i j
  change Z 1 (30*(4*y)-13)
  rw [show 30*(4*y) = 12*(10*y) by omega]
  apply thirteen (by omega)
  · rw [show 3*(10*y) = 30*y by omega]
    exact a
  · rw [show 6*(10*y) = 30*(2*y) by omega]
    exact b
  rw [show 12*(10*y) = 30*(2*(2*y)) by omega]
  exact c

theorem of_rare (hx : 0 < x) (all : Everywhere (Rare 1) x (N+2)) :
    Everywhere V (12*x) N := by
  intro i j hi hj
  have get (a b : Nat) (ha : a ≤ 2) (hb : b ≤ 2) :
      Rare 1 ((2^a*3^b)*place x i j) := by
    change Rare 1 (place (place x i j) a b)
    rw [move]
    exact all _ _ (by omega) (by omega)
  rw [scale,V,show 30*(12*place x i j) = 360*place x i j by omega]
  apply from_five (pos hx i j)
  intro a ha
  simp at ha
  rcases ha with rfl|rfl|rfl|rfl|rfl
  · exact get 2 0 (by decide) (by decide)
  · exact get 1 1 (by decide) (by decide)
  · exact get 0 2 (by decide) (by decide)
  · exact get 2 1 (by decide) (by decide)
  exact get 1 2 (by decide) (by decide)

theorem rare_iff : Thick (Rare 1) ↔ Thick V := by
  constructor
  · intro h N
    obtain ⟨x,hx,all⟩ := h (N+2)
    exact ⟨12*x,by omega,of_rare hx all⟩
  intro h N
  obtain ⟨x,hx,all⟩ := h (N+2)
  exact ⟨4*x,by omega,to_rare hx all⟩

private theorem seed_pair (hx : 0 < x) (a : V x) (b : V (2*x)) :
    Seed 1 (60*x) := by
  change Z 1 (30*x-3) at a
  change Z 1 (30*(2*x)-3) at b
  rw [show 30*(2*x) = 60*x by omega] at b
  change Z 1 (60*x+2)
  apply (real_zero_iff (by decide : 0 < 1) (by decide : 1 < 4)
    (by omega : 4 ≤ 60*x+2)).mpr
  refine ⟨?_,?_,?_⟩
  · rw [show 60*x+2-4 = 60*x-3+1 by omega]
    exact add_u_ne (by decide) b
  · rw [show 60*x+2-1 = 60*x-3+4 by omega]
    exact add_v_ne (by decide) b
  intro gate
  rcases gate_cases gate with ⟨_,z⟩|⟨_,_⟩
  · rw [show (60*x+2)/2 = 30*x-3+4 by omega] at z
    exact add_v_ne (by decide) a z
  omega

theorem to_seeds (hx : 0 < x) (all : Everywhere V x (N+1)) :
    Everywhere (Seed 1) (60*x) N := by
  intro i j hi hj
  have b := all (i+1) j (by omega) (by omega)
  rw [up_two] at b
  rw [scale]
  exact seed_pair (pos hx i j) (all i j (by omega) (by omega)) b

def Anchor (W m : Nat) := Rare 1 m ∧ Copy 1 W (30*m)

theorem simultaneous (hx : 0 < x) (all : Everywhere V x (N+W+3)) :
    Everywhere (Anchor W) (place x (W+2) (W+1)) N := by
  intro i j hi hj
  rw [move]
  have box := to_rare (N := N+W+1) hx all
  have seedBox := to_seeds (N := N+W+2) hx all
  have left : place x (i+(W+2)) (j+(W+1)) =
      4*place x (i+W) (j+(W+1)) := by
    rw [← Nat.add_assoc,up_two,up_two]
    omega
  constructor
  · rw [left,← scale]
    exact box _ _ (by omega) (by omega)
  have right : 30*place x (i+(W+2)) (j+(W+1)) =
      place (60*x) (i+W+1) (j+(W+1)) := by
    rw [left,scale,up_two]
    omega
  rw [right]
  have big : W < 2^W := Nat.lt_pow_self (by decide)
  exact (grow (K := W) (Or.inl rfl) (by omega : 0 < 60*x) seedBox
    (by omega) (by omega) (by omega) (by omega)).shorter (by omega)

theorem copies_iff : (∀ W, Thick (Anchor W)) ↔ Thick (Rare 1) := by
  constructor
  · intro h
    exact (h 1).mono (fun _ hit => hit.1)
  intro h W N
  obtain ⟨x,hx,all⟩ := rare_iff.mp h (N+W+3)
  exact ⟨_,pos hx _ _,simultaneous hx all⟩

theorem adjacent_iff : Chains Adjacent ↔ Thick (Rare 1) := by
  refine ⟨fun h => rare_iff.mpr (thick_iff_chains.mpr (chains_of_adjacent h)),?_⟩
  intro h
  apply chains_of_thick
  apply (copies_iff.mpr h 17).mono
  intro n a
  refine ⟨a.1,?_⟩
  apply (ScaleChange.first n).mpr
  exact (a.2 17 (by decide) (by decide)).mpr (by decide +kernel)

theorem paired_iff : Chains Paired ↔ Thick (Rare 1) := by
  refine ⟨fun h => rare_iff.mpr (thick_iff_chains.mpr (chains_of_paired h)),?_⟩
  intro h
  apply chains_of_thick
  intro N
  obtain ⟨x,hx,all⟩ := h (N+1)
  refine ⟨x,hx,?_⟩
  intro i j hi hj
  exact ⟨all i j (by omega) (by omega),by rw [← up_two]; exact all _ _ (by omega) (by omega)⟩

theorem vertical_iff : Chains V ↔ Thick (Rare 1) :=
  thick_iff_chains.symm.trans rare_iff.symm

theorem pointwise (h : Thick (Rare 1)) : Rank.Pointwise 1 4 := by
  apply Pulse.pointwise (by unfold Rank.Star; omega)
  apply mark_of_seeds (Or.inl rfl)
  intro N
  obtain ⟨x,hx,all⟩ := rare_iff.mp h (N+1)
  exact ⟨60*x,by omega,to_seeds hx all⟩

end IMark.Long.Pulse.Left
