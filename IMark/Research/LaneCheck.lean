import IMark.Research.ProtectedGrid
import IMark.Research.ResidueHits

/-!
# A local test for three complete zero progressions

Work in top-row coordinates. A point (a,b) stands for the heap a*k+b,
where k is arbitrary. The reference heap 216*k has the prescribed
root residue. The two parent progressions are specified by their
offsets x,y from this residue after projection to the top row.

The only hypotheses used by the unit propagation checker are the
three complete progressions and a gap on one further residue z.
-/

namespace IMark.Long.LaneGrid

open Tracks ResidueHits

/-- The offsets are on opposite sides in the cyclic order of step u. -/
def Opposite (u x y : Nat) : Prop :=
  ((x = u ∨ x = 2*u) ∧ (y = 5-u ∨ y = 5-2*u)) ∨
  ((y = u ∨ y = 2*u) ∧ (x = 5-u ∨ x = 5-2*u))

namespace Check

structure Spec where
  u : Nat
  v : Nat
  x : Nat
  y : Nat
  z : Nat

def Valid (s : Spec) :=
  Opposite s.u s.x s.y ∧ (s.z = 2*s.u ∨ s.z = 5-2*s.u)

instance (s : Spec) : Decidable (Valid s) := by unfold Valid Opposite; infer_instance

private def unit (s : Spec) (p : Point) : Option Clause :=
  if p.a = 216 ∧ p.b ≤ 480 ∧ p.b%5 = s.z then some [⟨p,false⟩]
  else if (p.a = 216 ∧ p.b ≤ 480 ∧ p.b%5 = 0) ∨
      (p.a = 108 ∧ 2*p.b ≤ 480 ∧ (2*p.b)%5 = s.x) ∨
      (p.a = 72 ∧ 3*p.b ≤ 480 ∧ (3*p.b)%5 = s.y) then some [⟨p,true⟩]
  else none

private def options (s : Spec) (p : Point) : Clause :=
  [⟨p,true⟩,⟨p.sub s.u,true⟩,⟨p.sub s.v,true⟩] ++
    (if 2 ∣ p.b then [⟨p.div 2,true⟩] else []) ++
    (if 3 ∣ p.b then [⟨p.div 3,true⟩] else [])

private def rule (s : Spec) (p : Point) (t : Nat) : Option Clause :=
  if t = 1 then unit s p
  else if s.v < p.b then
    match t with
    | 2 => some [⟨p,false⟩,⟨p.sub s.u,false⟩]
    | 3 => some [⟨p,false⟩,⟨p.sub s.v,false⟩]
    | 4 => if 2 ∣ p.a ∧ 2 ∣ p.b then some [⟨p,false⟩,⟨p.div 2,false⟩] else none
    | 5 => if 3 ∣ p.a ∧ 3 ∣ p.b then some [⟨p,false⟩,⟨p.div 3,false⟩] else none
    | 6 => if 6 ∣ p.a then some (options s p) else none
    | _ => none
  else none

private def input (s : Spec) (r : Nat) := rule s ⟨r/8/4096,r/8%4096⟩ (r%8)

def check (s : Spec) (hints : List Nat) := UnitProof.check (input s) [([],hints)]

def truth (s : Spec) (k : Nat) (l : Literal) : Prop :=
  if l.positive then value s.u s.v (l.p.atIndex k) = 0
  else value s.u s.v (l.p.atIndex k) ≠ 0

variable {s : Spec} {p q : Point} {k d A B t a b r : Nat} {c : Clause}

private theorem pos (h : value s.u s.v (p.atIndex k) = 0) (hl : ⟨p,true⟩ ∈ c) :
    UnitProof.Holds (truth s k) c := ⟨_,hl,by simpa [truth] using h⟩

private theorem edge (h : value s.u s.v (p.atIndex k) = 0 →
    value s.u s.v (q.atIndex k) ≠ 0) :
    UnitProof.Holds (truth s k) [⟨p,false⟩,⟨q,false⟩] := by
  by_cases e : value s.u s.v (p.atIndex k) = 0
  · exact ⟨⟨q,false⟩,by simp,by simpa [truth] using h e⟩
  exact ⟨⟨p,false⟩,by simp,by simpa [truth] using e⟩

private theorem sub (h : d ≤ p.b) : (p.sub d).atIndex k = p.atIndex k-d := by
  unfold Point.atIndex Point.sub
  simp only
  omega

private theorem div (ha : d ∣ p.a) (hd : 0 < d) : (p.div d).atIndex k = p.atIndex k/d := by
  change p.a/d*k+p.b/d = (p.a*k+p.b)/d
  obtain ⟨m,hm⟩ := ha
  rw [hm,Nat.mul_div_cancel_left _ hd,Nat.mul_assoc,Nat.mul_add_div hd]

private theorem quotient (ha : d ∣ p.a) (hb : d ∣ p.b)
    (hd : d = 2 ∨ d = 3) (hp : 0 < p.b) :
    UnitProof.Holds (truth s k) [⟨p,false⟩,⟨p.div d,false⟩] := by
  have hm : d ∣ p.atIndex k := Nat.dvd_add (Nat.dvd_mul_right_of_dvd ha k) hb
  have he := Nat.mul_div_cancel' hm
  have hlo : 0 < p.atIndex k := by unfold Point.atIndex; omega
  have ht : 0 < p.atIndex k / d := by rcases hd with rfl|rfl <;> omega
  apply edge
  intro hz
  rw [div ha (by omega)]
  exact quotient_ne hd ht (by rwa [he])

private theorem options_ok (hu : 0 < s.u) (hv : s.u < s.v) (ha : 6 ∣ p.a)
    (hb : s.v < p.b) : UnitProof.Holds (truth s k) (options s p) := by
  have hm : s.v ≤ p.atIndex k := by unfold Point.atIndex; omega
  by_cases h : value s.u s.v (p.atIndex k) = 0
  · exact pos h (by simp [options])
  by_cases h₁ : value s.u s.v (p.atIndex k-s.u) = 0
  · apply pos (p := p.sub s.u)
    · rwa [sub (by omega)]
    · simp [options]
  by_cases h₂ : value s.u s.v (p.atIndex k-s.v) = 0
  · apply pos (p := p.sub s.v)
    · rwa [sub (by omega)]
    · simp [options]
  rcases gate_cases (gate_of_ne hu hv hm h h₂ h₁) with ⟨hd,hz⟩ | ⟨hd,hz⟩
  · have ht := (Nat.dvd_add_right
      (Nat.dvd_mul_right_of_dvd (show 2 ∣ p.a by omega) k)).mp hd
    apply pos (p := p.div 2)
    · rwa [div (by omega) (by decide)]
    · simp [options,ht]
  · have ht := (Nat.dvd_add_right
      (Nat.dvd_mul_right_of_dvd (show 3 ∣ p.a by omega) k)).mp hd
    apply pos (p := p.div 3)
    · rwa [div (by omega) (by decide)]
    · simp [options,ht]

private theorem primary (g : Rank.Star s.u s.v)
    (first : t = 1 → ∀ p c, unit s p = some c → UnitProof.Holds (truth s k) c)
    (he : rule s p t = some c) : UnitProof.Holds (truth s k) c := by
  obtain ⟨hu,hv⟩ := g.pos
  unfold rule at he
  split at he
  · exact first (by assumption) _ _ he
  split at he <;> try contradiction
  rename_i hb
  have hm : s.v ≤ p.atIndex k := by unfold Point.atIndex; omega
  split at he
  · cases he
    apply edge
    rw [sub (by omega)]
    exact sub_u_ne hu (by omega)
  · cases he
    apply edge
    rw [sub (by omega)]
    exact sub_v_ne (by omega) hm
  · split at he <;> try contradiction
    rename_i hd
    cases he
    exact quotient hd.1 hd.2 (.inl rfl) (by omega)
  · split at he <;> try contradiction
    rename_i hd
    cases he
    exact quotient hd.1 hd.2 (.inr rfl) (by omega)
  · split at he <;> try contradiction
    rename_i hd
    cases he
    exact options_ok hu hv hd hb
  · contradiction

/-- Game clauses alone, independent of any prescribed progressions. -/
def standard (s : Spec) (p : Point) (t : Nat) :=
  if t = 1 then none else rule s p t

theorem standard_sound (g : Rank.Star s.u s.v) (he : standard s p t = some c) :
    UnitProof.Holds (truth s k) c := by
  unfold standard at he
  split at he <;> try contradiction
  exact primary g (fun h => by contradiction) he

theorem sound (g : Rank.Star s.u s.v) (hw : A+1560 ≤ B)
    (root : Bands.Full s.u s.v 1 A B r)
    (half : Bands.Full s.u s.v 2 A B a)
    (third : Bands.Full s.u s.v 3 A B b)
    (hx : (r+s.x)%5 = a%5) (hy : (r+s.y)%5 = b%5)
    (gap : ∀ m, A ≤ m → m ≤ B → m%5 = (r+s.z)%5 → value s.u s.v m ≠ 0)
    {hints : List Nat} (ok : check s hints = true) : False := by
  let k := A/216+1+(r+5-(A/216+1)%5)%5
  have lo : A ≤ 216*k := by unfold k; omega
  have hi : 216*k+480 ≤ B := by unfold k; omega
  have eq : (216*k)%5 = r%5 := by unfold k; omega
  have initial : ∀ p c, unit s p = some c → UnitProof.Holds (truth s k) c := by
    intro p c he
    unfold unit at he
    split at he
    · rename_i hp
      cases he
      refine ⟨⟨p,false⟩,by simp,?_⟩
      simp only [truth, Point.atIndex, hp.1, Bool.false_eq_true, ite_false]
      exact gap _ (by omega) (by omega) (by omega)
    split at he <;> try contradiction
    rename_i hp
    cases he
    apply pos (p := p) _ (by simp)
    unfold Point.atIndex
    rcases hp with hp | hp | hp
    · rw [hp.1]
      simpa only [Nat.div_one] using root (216*k+p.b) (by omega) (by omega) (by omega) (by omega)
    · rw [hp.1]
      have h := half (216*k+2*p.b) (by omega) (by omega) (by omega) (by omega)
      rwa [show (216*k+2*p.b)/2 = 108*k+p.b by omega] at h
    · rw [hp.1]
      have h := third (216*k+3*p.b) (by omega) (by omega) (by omega) (by omega)
      rwa [show (216*k+3*p.b)/3 = 72*k+p.b by omega] at h
  exact UnitProof.sound (base := input s) (truth := truth s k)
    (fun _ _ he => primary g (fun _ => initial) he)
    (by intro l; unfold truth Literal.flip; cases e : l.positive <;> simp_all) ok

end Check
end IMark.Long.LaneGrid
