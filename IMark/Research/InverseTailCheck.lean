import IMark.Research.InverseQuietClass
import IMark.Research.UnitProof

/-!
# Checking finite deductions about all offsets on a progression

A point names the cell in row (i + x - 4, j + y - 4) at offset
a * k + b. The two low digits of the first coordinate are x and y.
The undetermined k is shared by all premises and remains arbitrary.
-/

namespace IMark.Long.Inverse.TailCheck

open ResidueHits

structure Spec where
  m : Nat
  r : Nat
  min : Nat
  last : Nat
  radius : Nat
  accept : Nat → Bool

/-- The two sets of certificates use different upper dilation factors. -/
def scale (u : Nat) := if u = 1 then 9 else 6

def Reached (u : Nat) (s : Spec) (X : Plane) (i j : Int) (k : Nat) :=
  ∃ x y t, (x-i).natAbs ≤ s.radius ∧ (y-j).natAbs ≤ s.radius ∧
    (s.m ≠ 0 → 2*i+3*j < 2*x+3*y) ∧ s.min ≤ t ∧ 4*(s.m*k+s.r) ≤ 3*t ∧
    t ≤ scale u*s.m*k+s.last ∧ s.accept (t%30) = true ∧
    X x y t = true

/-- Only the updates in this box are assumed. Its boundary inputs can be arbitrary. -/
def Patch (u v : Nat) (X : Plane) (i j : Int) (R T : Nat) :=
  ∀ x y t, (x-i).natAbs ≤ R → (y-j).natAbs ≤ R → t ≤ T →
    Rule u v (gate X x y) (X x y) t

theorem Patch.of_law {u v : Nat} {X : Plane} {i j : Int} {R T : Nat}
    (h : Law u v X) : Patch u v X i j R T := fun x y t _ _ _ => h x y t

theorem Patch.shrink {u v : Nat} {X : Plane} {i j x y : Int} {R T r t : Nat}
    (h : Patch u v X i j R T) (dx : (x-i).natAbs+r ≤ R)
    (dy : (y-j).natAbs+r ≤ R) (dt : t ≤ T) : Patch u v X x y r t := by
  intro a b n ha hb hn
  exact h a b n (by omega) (by omega) (by omega)

def Valid (u v : Nat) (s : Spec) :=
  ∀ (X : Plane) (i j : Int) (k : Nat),
    Patch u v X i j 3 (scale u*s.m*k+s.last+45) → X i j (s.m*k+s.r) = true →
    Reached u s X i j k

private def add (p : Point) (d : Nat) : Point := ⟨p.a,p.b+d⟩

private def half (p : Point) : Point :=
  ⟨p.a/100/2*100+(p.a%100-10),p.b/2⟩

private def third (p : Point) : Point :=
  ⟨p.a/100/3*100+(p.a%100-1),p.b/3⟩

private def offset (p : Point) (k : Nat) := p.a/100*k+p.b

private def read (X : Plane) (i j : Int) (k : Nat) (p : Point) :=
  X (i + (p.a/10%10 : Nat) - 4) (j + (p.a%10 : Nat) - 4) (offset p k)

private def truth (X : Plane) (i j : Int) (k : Nat) (l : Literal) :=
  read X i j k l.p = l.positive

private def choices (u v : Nat) (p : Point) : Clause :=
  [⟨p,true⟩,⟨add p u,true⟩,⟨add p v,true⟩] ++
    (if 2 ∣ p.b then [⟨half p,true⟩] else []) ++
    (if 3 ∣ p.b then [⟨third p,true⟩] else [])

private def rule (u v : Nat) (p : Point) (tag : Nat) : Option Clause :=
  match tag with
  | 2 => some [⟨p,false⟩,⟨add p u,false⟩]
  | 3 => some [⟨p,false⟩,⟨add p v,false⟩]
  | 4 => if 0 < p.a/10%10 ∧ 2 ∣ p.a/100 ∧ 2 ∣ p.b then
      some [⟨p,false⟩,⟨half p,false⟩] else none
  | 5 => if 0 < p.a%10 ∧ 3 ∣ p.a/100 ∧ 3 ∣ p.b then
      some [⟨p,false⟩,⟨third p,false⟩] else none
  | 6 => if 0 < p.a/10%10 ∧ 0 < p.a%10 ∧ 6 ∣ p.a/100 then
      some (choices u v p) else none
  | _ => none

private def missing (u : Nat) (s : Spec) (p : Point) : Option Clause :=
  if 4*s.m ≤ 3*(p.a/100) ∧ p.a/100 ≤ scale u*s.m ∧ s.min ≤ p.b ∧ 4*s.r ≤ 3*p.b ∧
      p.b ≤ s.last ∧ 30 ∣ p.a/100 ∧ s.accept (p.b%30) = true ∧
      p.a/10%10 ≤ 4+s.radius ∧ 4 ≤ p.a/10%10+s.radius ∧
      p.a%10 ≤ 4+s.radius ∧ 4 ≤ p.a%10+s.radius ∧
      (s.m = 0 ∨ 21 ≤ 2*(p.a/10%10)+3*(p.a%10)) then some [⟨p,false⟩] else none

private def localRule (u v : Nat) (s : Spec) (p : Point) (tag : Nat) : Option Clause :=
  if 1 ≤ p.a/10%10 ∧ p.a/10%10 ≤ 7 ∧ 1 ≤ p.a%10 ∧ p.a%10 ≤ 7 ∧
      p.a/100 ≤ scale u*s.m ∧ p.b ≤ s.last+45 then rule u v p tag else none

def input (u v : Nat) (s : Spec) (key : Nat) : Option Clause :=
  if key = 1 then some [⟨⟨s.m*100+44,s.r⟩,true⟩]
  else if key%8 = 7 then missing u s (point (key/8))
  else localRule u v s (point (key/8)) (key%8)

variable {u v k tag : Nat} {i j : Int} {X : Plane} {p q : Point} {c : Clause} {s : Spec}

private theorem add_eq (d : Nat) : read X i j k (add p d) =
    X (i + (p.a/10%10 : Nat) - 4) (j + (p.a%10 : Nat) - 4) (offset p k+d) := by
  simp [add,read,offset,Nat.add_assoc]

private theorem half_eq (room : 0 < p.a/10%10) (dv : 2 ∣ p.a/100) :
    read X i j k (half p) =
    X (i + (p.a/10%10 : Nat) - 4 - 1) (j + (p.a%10 : Nat) - 4) (offset p k/2) := by
  unfold read offset half
  simp only
  congr 1
  · omega
  · omega
  rw [show (p.a/100/2*100+(p.a%100-10))/100 = p.a/100/2 by omega]
  obtain ⟨a,ha⟩ := dv
  rw [ha,Nat.mul_div_cancel_left _ (by decide : 0 < 2),Nat.mul_assoc,Nat.mul_add_div (by decide : 0 < 2)]

private theorem third_eq (room : 0 < p.a%10) (dv : 3 ∣ p.a/100) :
    read X i j k (third p) =
    X (i + (p.a/10%10 : Nat) - 4) (j + (p.a%10 : Nat) - 4 - 1) (offset p k/3) := by
  unfold read offset third
  simp only
  congr 1
  · omega
  · omega
  rw [show (p.a/100/3*100+(p.a%100-1))/100 = p.a/100/3 by omega]
  obtain ⟨a,ha⟩ := dv
  rw [ha,Nat.mul_div_cancel_left _ (by decide : 0 < 3),Nat.mul_assoc,Nat.mul_add_div (by decide : 0 < 3)]

private theorem alternatives (h : Patch u v X i j 3 (scale u*s.m*k+s.last+45))
    (ok : 1 ≤ p.a/10%10 ∧ p.a/10%10 ≤ 7 ∧ 1 ≤ p.a%10 ∧ p.a%10 ≤ 7 ∧
      p.a/100 ≤ scale u*s.m ∧ p.b ≤ s.last+45) :
    read X i j k p = !(gate X (i + (p.a/10%10 : Nat) - 4)
      (j + (p.a%10 : Nat) - 4) (offset p k) ||
      read X i j k (add p u) || read X i j k (add p v)) := by
  rw [add_eq,add_eq]
  have le := Nat.mul_le_mul_right k ok.2.2.2.2.1
  exact h _ _ _ (by omega) (by omega) (by unfold offset; omega)

private theorem pair (e : read X i j k p = true → read X i j k q = false) :
    UnitProof.Holds (truth X i j k) [⟨p,false⟩,⟨q,false⟩] := by
  cases z : read X i j k p
  · exact ⟨_,List.mem_cons_self,z⟩
  exact ⟨⟨q,false⟩,by simp,e z⟩

private theorem yes (h : read X i j k p = true) (mem : ⟨p,true⟩ ∈ c) :
    UnitProof.Holds (truth X i j k) c := ⟨_,mem,h⟩

private theorem rule_ok (h : Patch u v X i j 3 (scale u*s.m*k+s.last+45))
    (e : localRule u v s p tag = some c) :
    UnitProof.Holds (truth X i j k) c := by
  unfold localRule at e
  split at e <;> try contradiction
  rename_i ok
  have law := alternatives (p := p) h ok
  simp only [gate] at law
  unfold rule at e
  split at e
  · cases e
    apply pair
    grind
  · cases e
    apply pair
    grind
  · split at e <;> try contradiction
    rename_i a
    cases e
    have div : 2 ∣ offset p k :=
      Nat.dvd_add (Nat.dvd_mul_right_of_dvd a.2.1 k) a.2.2
    apply pair
    rw [half_eq a.1 a.2.1]
    simp [div] at law
    grind
  · split at e <;> try contradiction
    rename_i a
    cases e
    have div : 3 ∣ offset p k :=
      Nat.dvd_add (Nat.dvd_mul_right_of_dvd a.2.1 k) a.2.2
    apply pair
    rw [third_eq a.1 a.2.1]
    simp [div] at law
    grind
  · split at e <;> try contradiction
    rename_i a
    cases e
    obtain ⟨r₂,r₃,dv⟩ := a
    have d₂ : 2 ∣ p.a/100 := by omega
    have d₃ : 3 ∣ p.a/100 := by omega
    have t₂ : 2 ∣ offset p k ↔ 2 ∣ p.b := Nat.dvd_add_right (Nat.dvd_mul_right_of_dvd d₂ k)
    have t₃ : 3 ∣ offset p k ↔ 3 ∣ p.b := Nat.dvd_add_right (Nat.dvd_mul_right_of_dvd d₃ k)
    rw [← half_eq (X := X) r₂ d₂,← third_eq (X := X) r₃ d₃] at law
    by_cases z : read X i j k p = true
    · exact yes z (by simp [choices])
    by_cases zu : read X i j k (add p u) = true
    · exact yes zu (by simp [choices])
    by_cases zv : read X i j k (add p v) = true
    · exact yes zv (by simp [choices])
    have someGate : (2 ∣ p.b ∧ read X i j k (half p) = true) ∨
        (3 ∣ p.b ∧ read X i j k (third p) = true) := by
      have valid : ((decide (2 ∣ offset p k) && read X i j k (half p)) ||
          (decide (3 ∣ offset p k) && read X i j k (third p))) = true := by grind
      simpa only [Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,t₂,t₃] using valid
    rcases someGate with ⟨d,hz⟩ | ⟨d,hz⟩
    · exact yes hz (by simp [choices,d])
    exact yes hz (by simp [choices,d])
  contradiction

private theorem missing_ok (h : ¬Reached u s X i j k) (e : missing u s p = some c) :
    UnitProof.Holds (truth X i j k) c := by
  unfold missing at e
  split at e <;> try contradiction
  rename_i a
  cases e
  obtain ⟨lo,hi,min,lt,last,dv,good,x₁,x₂,y₁,y₂,height⟩ := a
  have le := Nat.mul_le_mul_right k lo
  rw [Nat.mul_assoc,Nat.mul_assoc] at le
  have ge := Nat.mul_le_mul_right k hi
  have mm := Nat.dvd_mul_right_of_dvd dv k
  refine ⟨_,List.mem_singleton_self _,?_⟩
  change read X i j k p = false
  cases z : read X i j k p
  · rfl
  apply False.elim <| h ?_
  refine ⟨_,_,offset p k,?_,?_,?_,?_,?_,?_,?_,z⟩
  all_goals unfold offset at * <;> try omega
  rwa [show (p.a/100*k+p.b)%30 = p.b%30 by omega]

private theorem initial (h : Patch u v X i j 3 (scale u*s.m*k+s.last+45))
    (hit : X i j (s.m*k+s.r) = true)
    (no : ¬Reached u s X i j k) (e : input u v s tag = some c) :
    UnitProof.Holds (truth X i j k) c := by
  unfold input at e
  split at e
  · cases e
    refine ⟨_,List.mem_singleton_self _,?_⟩
    simp only [truth,read,offset]
    rw [show (s.m*100+44)/100 = s.m by omega,
      show (s.m*100+44)/10%10 = 4 by omega,show (s.m*100+44)%10 = 4 by omega]
    simpa using hit
  split at e
  · exact missing_ok no e
  exact rule_ok h e

theorem sound {data : List Step} (ok : UnitProof.check (input u v s) data = true) :
    Valid u v s := by
  intro X i j k h hit
  apply Classical.byContradiction
  intro no
  exact UnitProof.sound (fun _ _ e => initial h hit no e) (by
    intro l
    unfold truth Literal.flip
    cases l.positive <;> simp) ok

end IMark.Long.Inverse.TailCheck
