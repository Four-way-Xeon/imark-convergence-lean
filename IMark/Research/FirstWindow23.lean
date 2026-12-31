import IMark.Research.FirstEvent23
import IMark.Research.Waves23
import IMark.Research.PairedDefs23

/-!
# Locating the first central zero in the {2,3} game

In a high-weight region on the half row, an absent ordinary zero has
a nearby source divisible by a prescribed power of three. We keep the
source on the original residue class modulo five. Two preceding nonzero
centres therefore place the new hit at most 17 centres past an anchor.
-/

namespace IMark.Long.FirstEvent23

open Tracks OffsetGrid Waves23

variable {k x y s : Nat}

/-- The source of any missing ordinary zero is an even left exception
on one of five nearby quotient rows. -/
def Source (x : Nat) : Prop :=
  ∃ y, (y = x ∨ 2*y = x ∨ 3*y = x ∨ 4*y = x ∨ 6*y = x) ∧ 2 ∣ y ∧ L y

private theorem left (h : Zone x 2000) (he : L x) :
    (2 ∣ x ∧ L x) ∨ (2 ∣ x-5 ∧ L (x-5)) := by
  have hx := h.left
  by_cases hd : 2 ∣ x
  · exact Or.inl ⟨hd,he⟩
  have hn := odd_excluded (h.trim (by decide)) he hd
  rcases originL (h.trim (by decide)) he with ⟨ht,_⟩ | ⟨hl,_⟩
  · exact False.elim (hn ht)
  · exact Or.inr ⟨by omega,hl⟩

private theorem right (h : Zone x 4000) (he : R x) :
    2 ∣ x ∧ ((2 ∣ x/2 ∧ L (x/2)) ∨ (2 ∣ x/2-5 ∧ L (x/2-5))) := by
  obtain ⟨hd,hl⟩ := originR (h.trim (by decide)) he
  exact ⟨hd,left (h.half (by omega) (by decide)) hl⟩

/-- A source on the same residue class as the centre. -/
private def NearFive (x : Nat) : Prop :=
  ∃ z, Source z ∧ 5 ∣ z ∧ z ≤ x+5 ∧ x ≤ z+30

private theorem pair (h : Zone x 13000) (hf : 5 ∣ x) (hn : ¬NearFive x) :
    value 2 3 (x+2) = 0 ∧ value 2 3 (x+3) = 0 := by
  have hx := h.left
  have hs : Zone (x+5) 12999 := h.sub (by omega) (by omega) (by omega)
  have hnz : value 2 3 x ≠ 0 :=
    weight_pos.mp (Nat.lt_of_lt_of_le (by omega) (h.high x (by omega) (by omega) rfl))
  have hl : ¬L x := by
    intro he
    rcases left (h.trim (by decide)) he with a | a
    · exact hn ⟨x, ⟨_,Or.inl rfl,a⟩, by omega, by omega, by omega⟩
    · exact hn ⟨x-5, ⟨_,Or.inl rfl,a⟩, by omega, by omega, by omega⟩
  have hr : ¬R x := by
    intro he
    obtain ⟨hd,a|a⟩ := right (h.trim (by decide)) he
    · exact hn ⟨x, ⟨x/2,by omega,a⟩, by omega, by omega, by omega⟩
    · exact hn ⟨x-10, ⟨x/2-5,by omega,a⟩, by omega, by omega, by omega⟩
  constructor
  · apply (real_zero_iff (by decide) (by decide) (by omega)).mpr
    refine ⟨by rw [show x+2-3 = x-1 by omega]; exact hl,
      by rw [show x+2-2 = x by omega]; exact hnz, ?_⟩
    intro g
    rcases gate_cases g with ⟨hd, hz⟩ | ⟨hd, hz⟩
    · have hq : Zone (x/2) 4000 := h.half (by omega) (by omega)
      have hb : R (x/2) := by unfold R; rwa [show x/2+1 = (x+2)/2 by omega]
      obtain ⟨hd',a|a⟩ := right hq hb
      · exact hn ⟨x, ⟨x/2/2,by omega,a⟩, by omega, by omega, by omega⟩
      · exact hn ⟨x-20, ⟨x/2/2-5,by omega,a⟩, by omega, by omega, by omega⟩
    · have hq : Zone ((x+5)/3) 2000 := hs.third (by omega) (by omega)
      have hb : L ((x+5)/3) := by
        change value 2 3 ((x+5)/3-1) = 0
        rwa [show (x+5)/3-1 = (x+2)/3 by omega]
      rcases left hq hb with a | a
      · exact hn ⟨x+5, ⟨(x+5)/3,by omega,a⟩, by omega, by omega, by omega⟩
      · exact hn ⟨x-10, ⟨(x+5)/3-5,by omega,a⟩, by omega, by omega, by omega⟩
  · apply (real_zero_iff (by decide) (by decide) (by omega)).mpr
    refine ⟨by rw [show x+3-3 = x by omega]; exact hnz,
      by rw [show x+3-2 = x+1 by omega]; exact hr, ?_⟩
    intro g
    rcases gate_cases g with ⟨hd, hz⟩ | ⟨hd, hz⟩
    · have hq : Zone ((x+5)/2) 2000 := hs.half (by omega) (by omega)
      have hb : L ((x+5)/2) := by
        change value 2 3 ((x+5)/2-1) = 0
        rwa [show (x+5)/2-1 = (x+3)/2 by omega]
      rcases left hq hb with a | a
      · exact hn ⟨x+5, ⟨(x+5)/2,by omega,a⟩, by omega, by omega, by omega⟩
      · exact hn ⟨x-5, ⟨(x+5)/2-5,by omega,a⟩, by omega, by omega, by omega⟩
    · have hq : Zone (x/3) 4000 := h.third (by omega) (by omega)
      have hb : R (x/3) := by unfold R; rwa [show x/3+1 = (x+3)/3 by omega]
      obtain ⟨hd',a|a⟩ := right hq hb
      · exact hn ⟨x, ⟨x/3/2,by omega,a⟩, by omega, by omega, by omega⟩
      · exact hn ⟨x-30, ⟨x/3/2-5,by omega,a⟩, by omega, by omega, by omega⟩

private theorem down (h : Zone x 12000)
    (he : y = x ∨ 2*y = x ∨ 3*y = x ∨ 4*y = x ∨ 6*y = x) : Zone y 2000 := by
  rcases he with e | e | e | e | e
  · rw [e]
    exact h.trim (by decide)
  · exact h.half e (by decide)
  · exact h.third e (by decide)
  · have h₂ : Zone (2*y) 4000 := h.half (by omega) (by decide)
    exact h₂.half rfl (by decide)
  · have h₂ : Zone (3*y) 6000 := h.half (by omega) (by decide)
    exact h₂.third rfl (by decide)

/-- Division by three carries a source to another source on exactly
the same quotient row relative to the new centre. -/
theorem Source.inherit (p : Source x) (h : Zone x 12000) :
    3 ∣ x ∧ Source (x/3) := by
  obtain ⟨y,e,hd,hl⟩ := p
  obtain ⟨ht,hq⟩ := even_source (down h e) hl hd
  exact ⟨by omega,y/3,by omega,by omega,hq⟩

theorem Source.power (p : Source x) (h : Zone x (12000 * 3^s)) : 3^s ∣ x := by
  induction s generalizing x with
  | zero => simp
  | succ s ih =>
    have hp : 0 < 3^s := Nat.pow_pos (by decide)
    rw [Nat.pow_succ] at h ⊢
    obtain ⟨hd,hq⟩ := p.inherit (h.trim (by omega))
    have he := ih hq (h.third (by omega) (by omega))
    rw [Nat.mul_comm, ← Nat.mul_div_cancel' hd]
    exact Nat.mul_dvd_mul (Nat.dvd_refl 3) he

/-- The half row contains a source for the first new zero. -/
theorem source (h : Zone (5*(k/2)) 13002)
    (prev : ∀ j : Nat, 1 ≤ j → j ≤ 2 → value 2 3 (5*(k-j)) ≠ 0)
    (hz : value 2 3 (5*k) = 0) : ∃ m, Source (5*m) ∧ 2*m ≤ k ∧ k ≤ 2*m+17 := by
  have hx := h.left
  apply Classical.byContradiction
  intro no
  have both (x : Nat) (hl : 5*(k/2) ≤ x+10) (hr : x+5 ≤ 5*(k/2)) (hf : 5 ∣ x) :
      value 2 3 (x+2) = 0 ∧ value 2 3 (x+3) = 0 := by
    apply pair (h.sub (by omega) (by omega) (by omega)) hf
    rintro ⟨z,hd,⟨a,rfl⟩,ha,hb⟩
    exact no ⟨a,hd,by omega,by omega⟩
  obtain ⟨h₃,h₂⟩ := both (5*(k/2)-5) (by omega) (by omega) (by omega)
  have h₇ := (both (5*(k/2)-10) (by omega) (by omega) (by omega)).2
  apply first (by omega) (prev 1 (by decide) (by decide)) (prev 2 (by decide) (by decide))
    _ _ _ hz
  · rwa [show 5*(k/2)-3 = 5*(k/2)-5+2 by omega]
  · rwa [show 5*(k/2)-2 = 5*(k/2)-5+3 by omega]
  · intro _
    rwa [show 5*(k/2)-7 = 5*(k/2)-10+3 by omega]

/-- The index of the first new zero is within 17 places after an
even anchor divisible by an arbitrary specified power of three. -/
theorem locate (h : Zone (5*(k/2)) (13002 * 3^s))
    (prev : ∀ j : Nat, 1 ≤ j → j ≤ 2 → value 2 3 (5*(k-j)) ≠ 0)
    (hz : value 2 3 (5*k) = 0) : ∃ H, 2 * 3^s ∣ H ∧ H ≤ k ∧ k ≤ H+17 := by
  have hp : 0 < 3^s := Nat.pow_pos (by decide)
  obtain ⟨m,p,lo,hi⟩ := source (h.trim (by omega)) prev hz
  have hd := p.power (s := s) (h.sub (by omega) (by omega) (by omega))
  have ht : 3^s ∣ m := ((show Nat.Coprime 3 5 by decide).pow_left s).dvd_of_dvd_mul_left hd
  exact ⟨2*m,Nat.mul_dvd_mul (Nat.dvd_refl 2) ht,lo,hi⟩

/-- A preceding empty window of 37 centres places the left endpoint
of the paired-profile test strictly inside the empty window. -/
theorem active (h : Zone (5*(k/2)) (13002 * 3^s))
    (prev : ∀ j : Nat, 1 ≤ j → j ≤ 37 → value 2 3 (5*(k-j)) ≠ 0)
    (hz : value 2 3 (5*k) = 0) :
    ∃ H, 2 * 3^s ∣ H ∧ H ≤ k ∧ k ≤ H+17 ∧ Paired23.Active (5*H) := by
  have hp : 0 < 3^s := Nat.pow_pos (by decide)
  have hx := h.left
  obtain ⟨H,hd,hl,hr⟩ := locate h (fun j a b => prev j a (by omega)) hz
  refine ⟨H,hd,hl,hr,?_,k-H+20,by omega,by omega,?_⟩
  · rw [show 5*H-100 = 5*(k-(k-H+20)) by omega]
    exact prev _ (by omega) (by omega)
  · rwa [show 5*H+5*(k-H+20)-100 = 5*k by omega]

end IMark.Long.FirstEvent23
