import IMark.Research.Cascade14Packing
import IMark.Research.Ternary14

/-!
# Two nearby run starts must coincide after scaling

Each start of a run, preceded by four empty positions, descends through
its half-scale exception. The same argument starts one level lower at
the position blocking the end of the upper run. Their projected starts
are both divisible by 3^T, with distance less than 3^T. Equality would
give a pair of losing heaps connected by division by three.
-/

namespace IMark.Long.Cascade.Packing14

open Mantissa FirstEvent14 Waves14

abbrev P := center 1 4

def Clear (n k T : Nat) :=
  ∀ h, h ≤ T → ∀ p, Near (3^h*p) n (3*width k) → ClearHalf 1 4 36003 p

variable {n k T h p s B : Nat}

private theorem zone (hc : ClearHalf 1 4 36003 p) :
    Zone (5*(p/2)) 36003 := by
  have := hc.1
  refine ⟨by omega,?_⟩
  intro y lo hi same
  have : 5 ∣ y := by omega
  obtain ⟨z,rfl⟩ := this
  exact hc.2 z (by omega) (by omega)

private theorem descend (clear : Clear n k T) (room : h+s ≤ T)
    (loc : Near (3^h*p) n (3*width k)) (even : 2 ∣ p)
    (hit : value 1 4 (5*(p/2)-2) = 0) : 3^s ∣ p := by
  induction s generalizing h p with
  | zero => simp
  | succ s ih =>
    have hz := zone (clear h (by omega) p loc)
    obtain ⟨div,prev⟩ := from_event (hz.trim (by decide)) hit
    have h₃ : 3 ∣ p := by omega
    have loc' : Near (3^(h+1)*(p/3)) n (3*width k) := by
      rwa [Nat.pow_succ,Nat.mul_assoc,Nat.mul_div_cancel' h₃]
    have next := ih (h := h+1) (p := p/3) (by omega) loc' (by omega)
      (by rwa [show p/3/2 = p/2/3 by omega])
    rw [Nat.pow_succ,Nat.mul_comm]
    have := Nat.mul_dvd_mul (Nat.dvd_refl 3) next
    rwa [Nat.mul_div_cancel' h₃] at this

private theorem aligned (clear : Clear n k T) (room : h+s = T)
    (loc : Near (3^h*p) n (3*width k)) (onset : Start P p) :
    3^T ∣ 3^h*p := by
  have cl := clear h (by omega) p loc
  have := cl.1
  obtain ⟨even,event⟩ := first (k := p) (by omega) (of_zone (zone cl)) onset.2 onset.1
  have dvd := descend clear (Nat.le_of_eq room) loc (by omega) event
  rw [← room,Nat.pow_add]
  exact Nat.mul_dvd_mul (Nat.dvd_refl _) dvd

private theorem coincide {q x y : Nat} (dx : q ∣ x) (dy : q ∣ y)
    (l : x < y+q) (r : y < x+q) : x = y := by
  obtain ⟨a,rfl⟩ := dx
  obtain ⟨b,rfl⟩ := dy
  rcases Nat.lt_trichotomy a b with h|h|h
  · have := Nat.mul_le_mul_left q h
    rw [Nat.mul_succ] at this
    omega
  · rw [h]
  have := Nat.mul_le_mul_left q h
  rw [Nat.mul_succ] at this
  omega

theorem many (clear : Clear n k (s+1)) (gap : 4*width k < 3^(s+1))
    (space : 4*width k ≤ B) (big : 3 ≤ B) (large : B ≤ n) (hit : P n) :
    Crowd P n k B := by
  apply Classical.byContradiction
  intro no
  obtain ⟨p,left,right,z⟩ := start (h := 0) no (by simp; omega) (by omega) hit
    (fun y a b => by unfold Near; simp; omega)
  have dp : 3^(s+1) ∣ p := by
    have := aligned (h := 0) (s := s+1) clear (by omega)
      (p := p) (by unfold Near; simp; omega) z
    simpa using this
  obtain ⟨e,lo,hi,yes,miss⟩ := stop no (by omega) (by omega) hit
  have localHalf := clear 0 (by omega) (e+1) (by unfold Near; simp; omega)
  obtain ⟨div,lower⟩ := end_of_run (Or.inl ⟨rfl,rfl⟩ : Rank.Star 1 4) (by decide)
    localHalf yes miss
  obtain ⟨r,l,u,qr⟩ := start (h := 1) no big (by omega) lower
    (fun y a b => by unfold Near; simp only [Nat.pow_one]; omega)
  have dr : 3^(s+1) ∣ 3*r := aligned (h := 1) (s := s) clear (by omega)
    (p := r) (by unfold Near; simp only [Nat.pow_one]; omega) qr
  have eq := coincide dp dr (by omega) (by omega)
  have clash := no_triple 1 4 r (by omega) qr.1
  exact clash (eq ▸ z.1)

end IMark.Long.Cascade.Packing14
