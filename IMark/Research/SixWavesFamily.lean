import IMark.Research.SixWavesPower
import IMark.Research.ExactThirdSync

/-!
# Infinitely many games with pointwise but not uniform convergence

For every odd exponent k, take A = 3^k and steps A and 5A.
Arbitrary prediction histories from a agree at all absolute heaps
n ≥ max(3900A,9a+228A). A sequence of legal all-one guesses needs
time at least proportional to its start. Thus the dependence on
the start cannot be eliminated.
-/

namespace IMark.Long.SixWaves

open Tracks

variable {A j n a z t : Nat} {f : Nat → Nat}

private theorem multiply (A z b : Nat) : A*(z+b) = A*z+b*A := by
  rw [Nat.mul_add,Nat.mul_comm A b]

theorem Power.guess (p : Power A j) (ha : 5 ≤ a) (n : Nat) :
    Long.guess A (5*A) (A*a) 1 (A*n) = 0 ↔ Long.guess 3 15 (3*a) 1 (3*n) = 0 := by
  have ha' : 5*A ≤ A*a := by rw [Nat.mul_comm 5]; exact Nat.mul_le_mul_left _ ha
  have h := (guess_legal p.pos p.cone.lt ha' (by decide : 1 ≤ 1)).1
  have h' := (guess_legal (by decide : 0 < 3) (by decide : 3 < 15)
    (by omega : 15 ≤ 3*a) (by decide : 1 ≤ 1)).1
  induction n using Nat.strongRecOn with
  | ind n ih =>
    have eq : A*a+5*A ≤ A*n ↔ a+5 ≤ n := by rw [← multiply,Nat.mul_le_mul_left_iff p.pos]
    by_cases late : a+5 ≤ n
    · rw [p.update h (eq.mpr late),scaled_update h' (by omega)]
      simp only [ne_eq,ih (n-1) (by omega),ih (n-5) (by omega)]
    rw [Long.guess,ite_eq_right (by omega),Long.guess,ite_eq_right (by omega)]

theorem Power.witness (p : Power A j) (h : Band z)
    (lo : 9*z ≤ n) (hi : n ≤ 11*z) (r : n%6 = 3) :
    value A (5*A) (A*n) = 0 ∧ Long.guess A (5*A) (A*(9*z-7)) 1 (A*n) ≠ 0 := by
  obtain ⟨hit,miss⟩ := h.disagrees lo hi r
  have := h.large
  rw [show beginAt z = 3*(9*z-7) by unfold beginAt; omega] at miss
  exact ⟨(p.zeros _).mpr hit,fun e => miss ((p.guess (by omega) n).mp e)⟩

theorem Power.no_bound (p : Power A j) (c : Nat) : ¬ PaperBound A (5*A) c := by
  intro hc
  let z := 6^c*216
  have big : c < 6^c := Nat.lt_of_lt_of_le Nat.lt_two_pow_self
    (Nat.pow_le_pow_left (by decide : 2 ≤ 6) c)
  have h : Band z := powers c
  have := h.large
  have := h.mult
  let a := 9*z-7
  let n := 11*z-3
  have ha : 5 ≤ a := by unfold a; omega
  have la : 5*A ≤ A*a := by rw [Nat.mul_comm 5]; exact Nat.mul_le_mul_left _ ha
  have l : a+c ≤ n := by unfold a n z; omega
  have d := Nat.mul_le_mul_left A l
  rw [Nat.mul_add] at d
  have := Nat.le_mul_of_pos_left c p.pos
  have same := hc.tail p.pos p.cone.lt (guess_legal p.pos p.cone.lt la (by decide : 1 ≤ 1))
    (real_legal p.pos p.cone.lt _) (m := A*n) (by omega)
  obtain ⟨hit,miss⟩ := p.witness h (n := n) (by unfold n; omega)
    (by unfold n; omega) (by unfold n; omega)
  exact miss (same.trans hit)

private def fill (A a : Nat) (f : Nat → Nat) (n : Nat) :=
  if a+5*A ≤ A*n then f (A*n) else value 3 15 (3*n)

private theorem Power.plays (p : Power A j) (hf : Follows A (5*A) a f)
    (early : a+10*A ≤ A*t) : Plays t (fill A a f) := by
  constructor
  · intro n hn
    have late := Nat.mul_le_mul_left A hn
    unfold fill
    rw [ite_eq_left (by omega),ite_eq_left (by rw [Nat.mul_sub_left_distrib,Nat.mul_one]; omega),
      ite_eq_left (by rw [Nat.mul_sub_left_distrib,Nat.mul_comm A 5]; omega),
      p.update hf (by omega)]
  intro n odd unit
  unfold fill
  split
  · next h =>
    intro hit
    exact ((p.update hf h).mp hit).2.2.1
      ((Planes.Triple.parity (by decide) (by decide) (by decide) unit).mpr odd)
  exact no_odd odd unit

theorem Power.window (p : Power A j) (h : Band z) (hf : Follows A (5*A) a f)
    (early : a+24*A ≤ 12*(A*z)) (lo : 18*z+12 ≤ n) (hi : n ≤ 18*z+16) :
    f (A*n) = value A (5*A) (A*n) := by
  have ht := p.plays hf (t := 12*z-14) (by
    rw [Nat.mul_sub_left_distrib,Nat.mul_left_comm A 12,Nat.mul_comm A 14]
    omega)
  have big := h.large
  have both (i : Nat) (l : 18*z+8 ≤ i) (r : i ≤ 18*z+16) (e : 2 ∣ i) :
      f (A*i) = value A (5*A) (A*i) := by
    have bound := Nat.mul_le_mul_left A l
    rw [multiply,Nat.mul_left_comm A 18] at bound
    have step := h.evens ht (by omega) l r e
    rw [fill,ite_eq_left (by omega)] at step
    have hit : value A (5*A) (A*i) = 0 :=
      (p.zeros i).mpr (h.evens (n := i) real (by omega) l r e)
    exact step.trans hit.symm
  by_cases e : 2 ∣ n
  · exact both _ (by omega) hi e
  have bound := Nat.mul_le_mul_left A lo
  rw [multiply,Nat.mul_left_comm A 18] at bound
  rw [hf _ (by omega),real_follows p.pos p.cone.lt a _ (by omega),
    show A*n-5*A=A*(n-5) by rw [Nat.mul_sub_left_distrib,Nat.mul_comm A 5],
    show A*n-A=A*(n-1) by rw [Nat.mul_sub_left_distrib,Nat.mul_one],
    both _ (by omega) (by omega) (by omega),both _ (by omega) (by omega) (by omega)]

theorem Power.tail (p : Power A j) (h : Band z) (hf : Follows A (5*A) a f)
    (early : a+24*A ≤ 12*(A*z)) (late : 18*(A*z)+12*A ≤ n) :
    f n = value A (5*A) n := by
  have pos := p.pos
  have sz := Nat.mul_le_mul_left A h.large
  rw [Nat.mul_comm A 216] at sz
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases first : n < 18*(A*z)+17*A
    · by_cases d : A ∣ n
      · obtain ⟨q,eq⟩ := d
        rw [eq] at first late ⊢
        apply p.window h hf early
        · apply Nat.le_of_mul_le_mul_left _ pos
          rw [multiply,Nat.mul_left_comm A 18]
          exact late
        have : q < 18*z+17 := by
          apply Nat.lt_of_mul_lt_mul_left
          rw [multiply A (18*z),Nat.mul_left_comm A 18]
          exact first
        omega
      exact ExactThird.outside p.cone (k := j+1)
        (by rw [← p.eq];exact Nat.dvd_refl _) (by rw [← p.eq];exact Nat.dvd_mul_left _ _)
        hf (by rwa [← p.eq]) (by omega)
    rw [hf n (by omega),real_follows p.pos p.cone.lt a n (by omega),
      ih (n-5*A) (by omega) (by omega),ih (n-A) (by omega) (by omega)]

private theorem Power.locate (p : Power A j) (a : Nat) :
    ∃ z, Band z ∧ a+24*A ≤ 12*(A*z) ∧ 18*(A*z)+12*A ≤ max (3900*A) (9*a+228*A) := by
  have search (k : Nat) (h : a+24*A ≤ 12*(A*(6^k*216))) :
      ∃ z, Band z ∧ a+24*A ≤ 12*(A*z) ∧
        18*(A*z)+12*A ≤ max (3900*A) (9*a+228*A) := by
    induction k with
    | zero =>
      refine ⟨216,initial,by simpa using h,?_⟩
      rw [Nat.mul_comm A 216]
      omega
    | succ k ih =>
      by_cases l : a+24*A ≤ 12*(A*(6^k*216))
      · exact ih l
      rw [Nat.pow_succ',Nat.mul_assoc,Nat.mul_left_comm A 6] at h
      refine ⟨6*(6^k*216),(powers k).grow,?_,?_⟩ <;> rw [Nat.mul_left_comm A 6] <;> omega
  let k := a+24*A
  have big : k < 6^k := Nat.lt_of_lt_of_le Nat.lt_two_pow_self
    (Nat.pow_le_pow_left (by decide : 2 ≤ 6) _)
  have := Nat.le_mul_of_pos_left (6^k*216) p.pos
  exact search k (by omega)

theorem Power.linear (p : Power A j) (hf : Follows A (5*A) a f)
    (late : max (3900*A) (9*a+228*A) ≤ n) : f n = value A (5*A) n := by
  obtain ⟨z,h,early,le⟩ := p.locate a
  exact p.tail h hf early (by omega)

theorem Power.pointwise (p : Power A j) : Rank.Pointwise A (5*A) :=
  fun a => ⟨max (3900*A) (9*a+228*A),fun _ hf _ => p.linear hf⟩

theorem family (k : Nat) :
    let A := 3^(2*k+1)
    Rank.Pointwise A (5*A) ∧ ¬∃ c, PaperBound A (5*A) c := by
  have p : Power (3^(2*k+1)) (2*k) := ⟨rfl,by omega⟩
  exact ⟨p.pointwise,fun ⟨c,hc⟩ => p.no_bound c hc⟩

theorem scaled_family (k : Nat) {d : Nat} (hd : Nat.gcd d 6 = 1) (c : Nat) :
    let A := 3^(2*k+1)
    ¬ PaperBound (d*A) (d*(5*A)) c := by
  have p : Power (3^(2*k+1)) (2*k) := ⟨rfl,by omega⟩
  exact Scaling.no_bound hd p.pos p.cone.lt p.no_bound c

end IMark.Long.SixWaves
