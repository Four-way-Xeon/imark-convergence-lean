import IMark.Research.ResidueHits

/-!
# From absent pairs to absent residues

The clauses use true zeros at affine heaps a*k+b with k arbitrary.
The first kind of certificate excludes a lone zero on a residue
when neither of the pairs through that residue occurs. The second
kind transfers absence of a residue to absence of multiples of five.
Each check includes all possible offsets in a complete block.
-/

namespace IMark.Long.PhaseConfinement

open Tracks ResidueHits

def Missing (u v r : Nat) : Prop :=
  ∃ B, ∀ x, B ≤ x → x%5 = r → value u v x ≠ 0

/-- Exclude the two possible endpoints of pairs through residue r. -/
def Avoid (u v r : Nat) : Prop :=
  ∃ B, ∀ x, B ≤ x → (x%5 = r ∨ x%5 = (r+(3-u))%5) →
    value u v x = 0 → value u v (x-(3-u)) ≠ 0

namespace Check

structure Spec where
  u : Nat
  v : Nat
  r : Nat
  width : Nat
  single : Bool

def Spec.target (s : Spec) : Nat := if s.single then 0 else s.r

def Spec.premise (s : Spec) : Prop :=
  if s.single then Missing s.u s.v s.r else Avoid s.u s.v s.r

private def root (s : Spec) (i : Nat) : Point :=
  ⟨5*s.width,30*(5*s.width)+5*i+s.target⟩

private def start (s : Spec) : Clause :=
  (List.range s.width).map fun i => ⟨root s i,true⟩

private def ban (s : Spec) (p : Point) : Option Clause :=
  if s.single then
    if p.b%5 = s.r then some [⟨p,false⟩] else none
  else if p.b%5 = s.r ∨ p.b%5 = (s.r+(3-s.u))%5 then
    some [⟨p,false⟩,⟨p.sub (3-s.u),false⟩]
  else none

private def options (s : Spec) (p : Point) : Clause :=
  [⟨p,true⟩,⟨p.sub s.u,true⟩,⟨p.sub s.v,true⟩] ++
    (if 2 ∣ p.b then [⟨p.div 2,true⟩] else []) ++
    (if 3 ∣ p.b then [⟨p.div 3,true⟩] else [])

private def rule (s : Spec) (p : Point) (t : Nat) : Option Clause :=
  if t = 1 then some (start s)
  else if 0 < p.a ∧ 5 ∣ p.a ∧ s.v < p.b ∧ 3 < p.b then
    match t with
    | 2 => ban s p
    | 3 => some [⟨p,false⟩,⟨p.sub s.u,false⟩]
    | 4 => some [⟨p,false⟩,⟨p.sub s.v,false⟩]
    | 5 => if 2 ∣ p.a ∧ 2 ∣ p.b then some [⟨p,false⟩,⟨p.div 2,false⟩] else none
    | 6 => if 3 ∣ p.a ∧ 3 ∣ p.b then some [⟨p,false⟩,⟨p.div 3,false⟩] else none
    | 7 => if 6 ∣ p.a then some (options s p) else none
    | _ => none
  else none

private def input (s : Spec) (r : Nat) := rule s (point (r/8)) (r%8)

def check (s : Spec) := UnitProof.check (input s)

private def truth (s : Spec) (k : Nat) (l : Literal) : Prop :=
  if l.positive then value s.u s.v (l.p.atIndex k) = 0
  else value s.u s.v (l.p.atIndex k) ≠ 0

private def restrict (s : Spec) (B : Nat) : Prop :=
  ∀ x, B ≤ x →
    if s.single then x%5 = s.r → value s.u s.v x ≠ 0
    else (x%5 = s.r ∨ x%5 = (s.r+(3-s.u))%5) →
      value s.u s.v x = 0 → value s.u s.v (x-(3-s.u)) ≠ 0

variable {s : Spec} {p q : Point} {k d B t : Nat} {c : Clause}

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

private theorem ban_ok (h : restrict s B) (hk : B ≤ k)
    (hp : 0 < p.a) (ha : 5 ∣ p.a) (hb : 3 < p.b) (he : ban s p = some c) :
    UnitProof.Holds (truth s k) c := by
  have hm : p.atIndex k % 5 = p.b%5 := by
    unfold Point.atIndex
    rw [Nat.add_mod,Nat.mod_eq_zero_of_dvd (Nat.dvd_mul_right_of_dvd ha k),
      Nat.zero_add,Nat.mod_mod]
  have lt : B ≤ p.atIndex k := by
    have := Nat.le_mul_of_pos_left k hp
    unfold Point.atIndex
    omega
  have no := h _ lt
  rw [hm] at no
  unfold ban at he
  split at he
  · rename_i e
    rw [ite_eq_left e] at no
    split at he <;> try contradiction
    rename_i hr
    cases he
    exact ⟨⟨p,false⟩,by simp,by simpa [truth] using no hr⟩
  · rename_i e
    rw [ite_eq_right e] at no
    split at he <;> try contradiction
    rename_i hr
    cases he
    apply edge
    rw [sub (by omega)]
    exact no hr

private theorem primary (hu : 0 < s.u) (hv : s.u < s.v)
    (h : restrict s B) (hk : B ≤ k)
    (start₀ : UnitProof.Holds (truth s k) (start s))
    (he : rule s p t = some c) : UnitProof.Holds (truth s k) c := by
  unfold rule at he
  split at he
  · cases he
    exact start₀
  split at he <;> try contradiction
  rename_i hp
  obtain ⟨hp,ha,hb,h₃⟩ := hp
  have hm : s.v ≤ p.atIndex k := by unfold Point.atIndex; omega
  split at he
  · exact ban_ok h hk hp ha h₃ he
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

/-- The block number k is arbitrary above a fixed threshold. -/
theorem sound (hu : 0 < s.u) (hv : s.u < s.v) (hw : 0 < s.width)
    {steps : List Step} (ok : check s steps = true) (hp : s.premise) :
    Missing s.u s.v s.target := by
  have hh : ∃ B, restrict s B := by
    cases e : s.single <;> simpa [Spec.premise,e,restrict,Missing,Avoid] using hp
  obtain ⟨B,h⟩ := hh
  refine ⟨5*(s.width*(B+30)),?_⟩
  intro x hx ht hz
  let i := (x/5)%s.width
  let k := x/5/s.width-30
  have top : B+30 ≤ x/5/s.width := (Nat.le_div_iff_mul_le hw).mpr
    (by rw [Nat.mul_comm]; omega)
  have hk : B ≤ k := by unfold k; omega
  have hi : i < s.width := Nat.mod_lt _ hw
  have eq : (root s i).atIndex k = x := by
    have ex := Nat.mod_add_div (x/5) s.width
    have em : x/5/s.width = k+30 := by unfold k; omega
    rw [em, Nat.mul_add] at ex
    change i + (s.width*k+s.width*30) = x/5 at ex
    change 5*s.width*k+(30*(5*s.width)+5*i+s.target) = x
    rw [Nat.mul_assoc 5 s.width k]
    omega
  have first : UnitProof.Holds (truth s k) (start s) :=
    pos (p := root s i) (by rwa [eq]) (List.mem_map.mpr ⟨i,List.mem_range.mpr hi,rfl⟩)
  exact UnitProof.sound (base := input s) (truth := truth s k)
    (fun _ _ he => primary hu hv h hk first he)
    (by intro l; unfold truth Literal.flip; cases e : l.positive <;> simp_all) ok

end Check
end IMark.Long.PhaseConfinement
