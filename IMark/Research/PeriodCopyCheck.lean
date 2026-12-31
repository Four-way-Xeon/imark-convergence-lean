import IMark.Research.Tracks
import IMark.Research.UnitProof

/-!
# Checking periodic copies of a zero word

A copy with residue r starts at M * k(r) + r. We use the affine point
a * k(r) + b on that copy. The top slope a = M is identified with
offset b - r in the shared word, within the prescribed 433 positions.

A primary hint encodes 256*a+r and b with the point encoding from
UnitProof. Its final three bits select the recurrence, one of the four
move exclusions, or a hypothesis about a missing zero in the shared
word. Learned clauses are checked by reverse unit propagation.
-/

namespace IMark.Long.PeriodCopy

open Tracks ResidueHits

structure Spec where
  u : Nat
  v : Nat
  M : Nat
  e : Nat
  t : Nat

def Copies (s : Spec) (x : Nat) (k : Nat → Nat) : Prop :=
  ∀ r, r < s.M → r%s.e = s.t → ∀ b, b ≤ 432 →
    (value s.u s.v (x+b) = 0 ↔ value s.u s.v (s.M*k r+r+b) = 0)

def Miss (s : Spec) (x : Nat) : Prop :=
  ∀ b, b = 216 ∨ b = 216-s.u ∨ b = 216-s.v → value s.u s.v (x+b) ≠ 0

private def atom (s : Spec) (r a b : Nat) : Point :=
  if a = s.M then ⟨0,b-r⟩ else ⟨256*a+r,b⟩

private def base (s : Spec) (r a b tag : Nat) : Option Clause :=
  let p := atom s r a b
  let sub := fun d => atom s r a (b-d)
  let div := fun d => atom s r (a/d) (b/d)
  if tag = 6 then
    if b = 216 ∨ b = 216-s.u ∨ b = 216-s.v then some [⟨⟨0,b⟩,false⟩] else none
  else if r < s.M ∧ r%s.e = s.t ∧ 0 < a ∧ a ≤ s.M ∧ s.v ≤ b ∧
      (a = s.M → r+s.v ≤ b ∧ b ≤ r+432) then
    match tag with
    | 1 => if 6 ∣ a then
        some ([⟨p,true⟩,⟨sub s.u,true⟩,⟨sub s.v,true⟩] ++
          (if 2 ∣ b then [⟨div 2,true⟩] else []) ++
          (if 3 ∣ b then [⟨div 3,true⟩] else []))
      else none
    | 2 => some [⟨p,false⟩,⟨sub s.u,false⟩]
    | 3 => some [⟨p,false⟩,⟨sub s.v,false⟩]
    | 4 => if 2 ∣ a ∧ 2 ∣ b then some [⟨p,false⟩,⟨div 2,false⟩] else none
    | 5 => if 3 ∣ a ∧ 3 ∣ b then some [⟨p,false⟩,⟨div 3,false⟩] else none
    | _ => none
  else none

def input (s : Spec) : UnitProof.Input := fun n =>
  let p := point (n/8)
  base s (p.a%256) (p.a/256) p.b (n%8)

def Certified (s : Spec) : Prop :=
  ∃ data : List Step, UnitProof.check (input s) data = true

private def heap (x : Nat) (k : Nat → Nat) (p : Point) : Nat :=
  if p.a = 0 then x+p.b else (p.a/256)*k (p.a%256) + p.b

private def truth (s : Spec) (x : Nat) (k : Nat → Nat) (l : Literal) : Prop :=
  if l.positive then value s.u s.v (heap x k l.p) = 0
  else value s.u s.v (heap x k l.p) ≠ 0

variable {s : Spec} {x r a b d tag : Nat} {k : Nat → Nat} {c : Clause}

private theorem atom_ok (size : s.M ≤ 216) (copies : Copies s x k)
    (hr : r < s.M) (he : r%s.e = s.t) (ha : 0 < a)
    (hb : a = s.M → r ≤ b ∧ b ≤ r+432) :
    value s.u s.v (heap x k (atom s r a b)) = 0 ↔ value s.u s.v (a*k r+b) = 0 := by
  by_cases top : a = s.M
  · subst a
    have := hb rfl
    have eq := copies r hr he (b-r) (by omega)
    rw [show s.M*k r+r+(b-r) = s.M*k r+b by omega] at eq
    simpa [heap,atom] using eq
  · simp only [atom,ite_eq_right top,heap,ite_eq_right (by omega : 256*a+r ≠ 0),
      show (256*a+r)/256 = a by omega, show (256*a+r)%256 = r by omega]

private theorem div_eq (hd : 0 < d) (ha : d ∣ a) (b m : Nat) :
    (a/d)*m+b/d = (a*m+b)/d := by
  obtain ⟨z,rfl⟩ := ha
  rw [Nat.mul_div_cancel_left _ hd, Nat.mul_assoc, Nat.mul_add_div hd]

private theorem pos {p : Point} {m : Nat}
    (eq : value s.u s.v (heap x k p) = 0 ↔ value s.u s.v m = 0)
    (hz : value s.u s.v m = 0) (mem : (⟨p,true⟩ : Literal) ∈ c) :
    UnitProof.Holds (truth s x k) c := ⟨_,mem,eq.mpr hz⟩

private theorem pair {p q : Point} {m n : Nat}
    (eq : value s.u s.v (heap x k p) = 0 ↔ value s.u s.v m = 0)
    (eq' : value s.u s.v (heap x k q) = 0 ↔ value s.u s.v n = 0)
    (f : value s.u s.v m = 0 → value s.u s.v n ≠ 0) :
    UnitProof.Holds (truth s x k) [⟨p,false⟩,⟨q,false⟩] := by
  by_cases hm : value s.u s.v m = 0
  · exact ⟨⟨q,false⟩,by simp,mt eq'.mp (f hm)⟩
  · exact ⟨⟨p,false⟩,by simp,mt eq.mp hm⟩

private theorem base_ok (hu : 0 < s.u) (hv : s.u < s.v)
    (size : s.M ≤ 216) (copies : Copies s x k) (miss : Miss s x)
    (h : base s r a b tag = some c) : UnitProof.Holds (truth s x k) c := by
  unfold base at h
  dsimp only at h
  split at h
  · split at h
    · rename_i hb
      cases h
      exact ⟨⟨⟨0,b⟩,false⟩,by simp,miss b hb⟩
    · contradiction
  split at h
  · rename_i guard
    obtain ⟨hr,he,ha,hi,hb,top⟩ := guard
    let m := a*k r+b
    have hm : s.v ≤ m := by unfold m; omega
    have eq : value s.u s.v (heap x k (atom s r a b)) = 0 ↔ value s.u s.v m = 0 :=
      atom_ok size copies hr he ha (by intro h; have := top h; omega)
    have sub (d : Nat) (hd : d ≤ s.v) :
        value s.u s.v (heap x k (atom s r a (b-d))) = 0 ↔
          value s.u s.v (m-d) = 0 := by
      rw [atom_ok size copies hr he ha (by intro h; have := top h; omega),
        show a*k r+(b-d) = m-d by unfold m; omega]
    have div (d : Nat) (hd : d = 2 ∨ d = 3) (ha' : d ∣ a) :
        value s.u s.v (heap x k (atom s r (a/d) (b/d))) = 0 ↔
          value s.u s.v (m/d) = 0 := by
      have pos : 0 < a/d := by rcases hd with rfl | rfl <;> omega
      have less : a/d < s.M := by rcases hd with rfl | rfl <;> omega
      rw [atom_ok size copies hr he pos (by omega),div_eq (by omega) ha']
    have gate (d : Nat) (hd : d = 2 ∨ d = 3) (ha' : d ∣ a) (hb' : d ∣ b) :
        value s.u s.v m = 0 → value s.u s.v (m/d) ≠ 0 := by
      have hm' : d ∣ m := Nat.dvd_add (Nat.dvd_mul_right_of_dvd ha' _) hb'
      have pos : 0 < m/d := by rcases hd with rfl | rfl <;> omega
      exact fun hz => quotient_ne hd pos (by rwa [Nat.mul_div_cancel' hm'])
    split at h
    · split at h
      · rename_i hd
        cases h
        by_cases hz : value s.u s.v m = 0
        · exact pos eq hz (by simp)
        by_cases hs : value s.u s.v (m-s.u) = 0
        · exact pos (sub _ (by omega)) hs (by simp)
        by_cases ht : value s.u s.v (m-s.v) = 0
        · exact pos (sub _ (by omega)) ht (by simp)
        rcases gate_cases (gate_of_ne hu hv hm hz ht hs) with ⟨dm,hp⟩ | ⟨dm,hp⟩
        · have h₂ : 2 ∣ a := by omega
          have db := (Nat.dvd_add_right (Nat.dvd_mul_right_of_dvd h₂ (k r))).mp dm
          exact pos (div 2 (.inl rfl) h₂) hp (by simp [db])
        · have h₃ : 3 ∣ a := by omega
          have db := (Nat.dvd_add_right (Nat.dvd_mul_right_of_dvd h₃ (k r))).mp dm
          exact pos (div 3 (.inr rfl) h₃) hp (by simp [db])
      · contradiction
    · cases h
      exact pair eq (sub _ (by omega)) (sub_u_ne hu (by omega))
    · cases h
      exact pair eq (sub _ (by omega)) (sub_v_ne (by omega) hm)
    · split at h
      · rename_i hd
        cases h
        exact pair eq (div _ (.inl rfl) hd.1) (gate _ (.inl rfl) hd.1 hd.2)
      · contradiction
    · split at h
      · rename_i hd
        cases h
        exact pair eq (div _ (.inr rfl) hd.1) (gate _ (.inr rfl) hd.1 hd.2)
      · contradiction
    · contradiction
  · contradiction

/-- A certified family of copies cannot simultaneously have nonzero
values at offset 216 and at both its subtraction followers. -/
theorem Certified.excludes (h : Certified s) (hu : 0 < s.u) (hv : s.u < s.v)
    (size : s.M ≤ 216) (copies : Copies s x k) : ¬ Miss s x := by
  intro miss
  obtain ⟨steps,check⟩ := h
  apply UnitProof.sound (truth := truth s x k) _ _ check
  · exact fun _ _ h => base_ok hu hv size copies miss h
  · intro l hl
    unfold truth Literal.flip at *
    cases he : l.positive <;> simp_all

end IMark.Long.PeriodCopy
