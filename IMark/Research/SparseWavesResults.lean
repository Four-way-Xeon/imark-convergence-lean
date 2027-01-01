import IMark.Research.SparseWavesFamily

/-!
# Exact rates after a bounded edit of the genuine prefix

The value at every heap below a is the genuine one. A finite interval
starting at a is filled with zeros and ones. From 3a on every heap
obeys genuine mex with its own smaller division values. Neither this
modified sequence nor the comparison sequence is a paper guess.
-/

namespace IMark.Long.SparseWaves

open Density

variable {u v a m N k r : Nat} {f : Nat → Nat} {P B : Nat → Prop}

theorem Loss.transfer (h : Loss P r) (matchFrom : ∀ n, a ≤ n → (f n = 0 ↔ P n)) :
    Loss (fun n => f n = 0) r := by
  obtain ⟨K,c⟩ := h
  refine ⟨K+a+1,?_⟩
  intro m hm
  rw [← c m (by omega)]
  apply congrArg (·+r)
  apply total_same
  intro x lo _
  simp only [matchFrom x (by omega)]

/-- A nonzero exact loss cannot come from an eventually periodic word. -/
theorem Loss.not_periodic (h : Loss P r) (hr : 0 < r) :
    ¬ ∃ d t, 0 < d ∧ ∀ n, t ≤ n → (P (n+d) ↔ P n) := by
  obtain ⟨K,hK⟩ := h
  rintro ⟨d,t,hd,per⟩
  have periodic (x i : Nat) (hx : t ≤ x) : P (x+i*d) ↔ P x := by
    induction i with
    | zero => simp
    | succ i ih => rw [Nat.succ_mul,← Nat.add_assoc,per _ (by omega),ih]
  let b := K+t+1
  let m := b*d
  have big : b ≤ m := Nat.le_mul_of_pos_right _ hd
  have low : K ≤ m := by unfold b at big; omega
  have old : t ≤ 30*m-6 := by unfold b at big; omega
  have shift (z i : Nat) (hz : t ≤ z) :
      tally P (z+i*d) (60*m) = tally P z (60*m) := by
    suffices ∀ L z, t ≤ z → tally P (z+i*d) L = tally P z L from this _ z hz
    intro L
    induction L with
    | zero => intros; rfl
    | succ L ih =>
      intro y hy
      unfold tally at ih ⊢
      rw [total,total,show y+i*d+1 = y+1+i*d by omega,ih _ (by omega)]
      simp only [periodic _ _ hy]
  have first := shift (30*m-6) (30*b) old
  have second := shift (30*m-6) (90*b) old
  rw [Nat.mul_assoc,show 30*m-6+30*(b*d) = 30*(2*m)-6 by unfold m; omega] at first
  rw [Nat.mul_assoc,show 30*m-6+90*(b*d) = 30*(2*m)-6+60*m by unfold m; omega] at second
  have p := hK m low
  have q := hK (2*m) (by omega)
  unfold tally at first second p q
  rw [show 60*(2*m) = 60*m+60*m by omega,total_add,first,second] at q
  omega

structure Edited (u v a r : Nat) (f : Nat → Nat) : Prop where
  original : ∀ n, n < a → f n = value u v n
  binary : ∀ n, a ≤ n → n < 3*a → f n ≤ 1
  resume : SelfTail u v (3*a) f
  no_five : ∀ n, a ≤ n → 5 ∣ n → f n ≠ 0
  loss : Loss (fun n => f n = 0) r

theorem Response.edit (h : Response u v P B) (hu : 0 < u) (hv : u < v)
    (ha : v ≤ a) (stop : ∀ n, 3*a ≤ n → ¬ B n)
    (free : ∀ n, n%5 = 0 → ¬ P n) (count : Loss P r) :
    ∃ f, Edited u v a r f := by
  obtain ⟨f,e,l,t,z⟩ := h.restart_exists hu hv a (3*a) (by omega) (by omega) stop
  exact ⟨f,e,l,t,fun n hn d w => free n (Nat.mod_eq_zero_of_dvd d) ((z n hn).mp w),
    count.transfer z⟩

namespace Four

/-- Exactly the k ordinary mex values at 180i+159 are changed. -/
theorem injections (k : Nat) :
    ∃ f, altered 1 4 (hit (centres k)) (fun x => ∃ i, i < k ∧ x = 180*i+159) f ∧
      (∀ n, f n = 0 ↔ hit (centres k) n) ∧ Loss (fun n => f n = 0) (2*k) := by
  obtain ⟨f,p,q⟩ := (rays (allowed k)).response.intervene (by decide) (by decide)
  have eq : dropAt (centres k) = (fun x => ∃ i, i < k ∧ x = 180*i+159) := by
    funext x
    apply propext
    rw [drops (allowed k)]
    simp only [Origins,factor]
    constructor <;> rintro ⟨i,hi,ex⟩ <;> exact ⟨i,hi,by omega⟩
  rw [eq] at p
  exact ⟨f,p,q,(loss k).transfer (a := 0) (fun n _ => q n)⟩

theorem edit (k a : Nat) (hk : 60*k+4 ≤ a) : ∃ f, Edited 1 4 a (2*k) f := by
  apply (rays (allowed k)).response.edit (by decide) (by decide) (by omega)
    _ (fun _ => no_five _) (loss k)
  intro n hn p
  obtain ⟨i,hi,he⟩ := (drops (allowed k) n).mp p
  unfold factor at he
  omega

end Four

namespace Triple

/-- The base chain uses exactly k interventions, plus the optional one at 207. -/
def inject (k : Nat) (b : Bool) (x : Nat) :=
  (∃ i, i < k ∧ x+3 = 30*4^i) ∨ (b = true ∧ x = 207)

theorem inject_iff (k : Nat) (b : Bool) (x : Nat) :
    dropAt (centres k b) x ↔ inject k b x := by
  rw [drops,starts,inject]
  simp only [Origins,power]
  grind

theorem injections (hk : 0 < k) (b : Bool) :
    ∃ f, altered 2 3 (hit (centres k b)) (inject k b) f ∧
      (∀ n, f n = 0 ↔ hit (centres k b) n) ∧
      Loss (fun n => f n = 0) (2*k+1+3*b.toNat) := by
  obtain ⟨f,p,q⟩ := (family k b).response.intervene (by decide) (by decide)
  have eq : dropAt (centres k b) = inject k b := by
    funext x
    exact propext (inject_iff k b x)
  rw [eq] at p
  exact ⟨f,p,q,(loss hk b).transfer (a := 0) (fun n _ => q n)⟩

theorem edit (hk : 0 < k) (b : Bool) (a : Nat) (ha : 70+10*4^k ≤ a) :
    ∃ f, Edited 2 3 a (2*k+1+3*b.toNat) f := by
  apply (family k b).response.edit (by decide) (by decide) (by omega)
    _ (fun _ => no_five _) (loss hk b)
  intro n hn p
  rcases (inject_iff k b n).mp p with ⟨i,hi,he⟩|⟨_,he⟩
  · have := Nat.pow_le_pow_right (by decide : 0 < 4) (Nat.le_of_lt hi)
    omega
  omega

theorem realize (hr : r = 3 ∨ 5 ≤ r) :
    ∃ A, ∀ a, A ≤ a → ∃ f, Edited 2 3 a r f := by
  by_cases odd : r%2 = 1
  · refine ⟨70+10*4^(r/2),fun a ha => ?_⟩
    have h := edit (k := r/2) (by omega) false a ha
    simpa only [show 2*(r/2)+1+3*false.toNat = r by
      rw [show false.toNat = 0 by rfl]; omega] using h
  · refine ⟨70+10*4^(r/2-2),fun a ha => ?_⟩
    have h := edit (k := r/2-2) (by omega) true a ha
    simpa only [show 2*(r/2-2)+1+3*true.toNat = r by
      rw [show true.toNat = 1 by rfl]; omega] using h

end Triple

end IMark.Long.SparseWaves
