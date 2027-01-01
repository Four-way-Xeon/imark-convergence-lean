import IMark.Research.Pointwise
import IMark.Research.Transfer14Delay
import IMark.Research.Sparse

/-!
# Short resets recognized from the true outcomes alone

In the first game three division blockers cannot occur among four
successive heaps. Two would have the same divisor, and the two zero
quotients would be consecutive. The shortest reset of all Boolean
histories therefore consists of seven updates, with blockers exactly
at the first, fourth and seventh updates. In the second game the
shortest reset consists of three blocked updates.

The observable tests below use only values on the original row.
They never ask for the value of a quotient.
-/

namespace IMark.Long.Rank.Observation

variable {u v a k n c : Nat}

private theorem blocked : block u v 0 n = true ↔ 0 ∈ divValues u v n := by
  simp [block]

private abbrev Thin (a b c d : Bool) :=
  ¬ (a = true ∧ b = true ∧ c = true) ∧ ¬ (a = true ∧ b = true ∧ d = true) ∧
  ¬ (a = true ∧ c = true ∧ d = true) ∧ ¬ (b = true ∧ c = true ∧ d = true)

private theorem apart {m n : Nat} (p : value 1 4 m = 0) (q : value 1 4 n = 0) : n ≠ m+1 :=
  fun e => Tracks.add_u_ne (by decide) p (e ▸ q)

private instance (a b c d : Bool) : Decidable (Thin a b c d) := by
  unfold Thin
  infer_instance

private theorem three {m n t : Nat} (h₁ : m < n) (h₂ : n < t) (h₃ : t ≤ m+3) :
    ¬ (block 1 4 0 m = true ∧ block 1 4 0 n = true ∧ block 1 4 0 t = true) := by
  rintro ⟨a,b,c⟩
  rcases Tracks.gate_cases (blocked.mp a) with ⟨da,za⟩|⟨da,za⟩ <;>
    rcases Tracks.gate_cases (blocked.mp b) with ⟨db,zb⟩|⟨db,zb⟩ <;>
    rcases Tracks.gate_cases (blocked.mp c) with ⟨dc,zc⟩|⟨dc,zc⟩ <;>
    have h₄ := apart za zb <;> have h₅ := apart za zc <;> have h₆ := apart zb zc <;> omega

private theorem thin (n : Nat) : Thin (block 1 4 0 n) (block 1 4 0 (n+1))
    (block 1 4 0 (n+2)) (block 1 4 0 (n+3)) :=
  ⟨three (by omega) (by omega) (by omega),three (by omega) (by omega) (by omega),
    three (by omega) (by omega) (by omega),three (by omega) (by omega) (by omega)⟩

set_option synthInstance.maxSize 5000 in
private theorem table14 : ∀ a b c d e f g : Bool,
    Thin a b c d → Thin b c d e → Thin c d e f → Thin d e f g →
      (resets 1 4 [a,b,c,d,e,f,g] = true ↔ a = true ∧ d = true ∧ g = true) := by
  decide +kernel

set_option synthInstance.maxSize 5000 in
private theorem short14 : ∀ a b c d e f : Bool,
    Thin a b c d → Thin b c d e → Thin c d e f → resets 1 4 [a,b,c,d,e,f] = false := by
  decide +kernel

private theorem g14 : Star 1 4 := .inl ⟨rfl,rfl⟩
private theorem g23 : Star 2 3 := .inr ⟨rfl,rfl⟩

theorem seven (a : Nat) : Reset 1 4 (block 1 4 0) a 7 ↔
    block 1 4 0 (a+4) = true ∧ block 1 4 0 (a+7) = true ∧ block 1 4 0 (a+10) = true := by
  rw [← resets_iff g14]
  exact table14 _ _ _ _ _ _ _ (thin (a+4)) (thin (a+5)) (thin (a+6)) (thin (a+7))

theorem triple (a : Nat) : Reset 2 3 (block 2 3 0) a 3 ↔
    block 2 3 0 (a+3) = true ∧ block 2 3 0 (a+4) = true ∧ block 2 3 0 (a+5) = true := by
  have table : ∀ a b c : Bool, resets 2 3 [a,b,c] = true ↔ a = true ∧ b = true ∧ c = true :=
    by decide +kernel
  rw [← resets_iff g23]
  exact table _ _ _

def cost (u : Nat) := if u = 1 then 7 else 3

theorem minimum (g : Star u v) (h : Reset u v (block u v 0) a k) : cost u ≤ k := by
  have agg := (reset_iff g).mp h
  apply Nat.le_of_not_gt
  intro bad
  rcases g with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · have no : resets 1 4 (letters (block 1 4 0) 4 a 6) = false :=
      short14 _ _ _ _ _ _ (thin (a+4)) (thin (a+5)) (thin (a+6))
    have yes := (resets_iff g14).mpr ((reset_iff g14).mpr
      (agg.extend (Nat.le_refl _) (show a+k ≤ a+6 by simp [cost] at bad; omega)))
    rw [no] at yes
    contradiction
  have tab : ∀ a b : Bool, resets 2 3 [a,b] = false := by decide +kernel
  have no : resets 2 3 (letters (block 2 3 0) 3 a 2) = false := tab _ _
  have yes := (resets_iff g23).mpr ((reset_iff g23).mpr
    (agg.extend (Nat.le_refl _) (show a+k ≤ a+2 by simp [cost] at bad; omega)))
  rw [no] at yes
  contradiction

def Signal (u v n : Nat) : Prop :=
  if u = 1 then
    value u v n ≠ 0 ∧ value u v (n+3) ≠ 0 ∧ value u v (n+6) ≠ 0 ∧
      value u v (n+8) = 0 ∧ value u v (n+10) ≠ 0
  else ∀ i, i < 6 → value u v (n+i) ≠ 0

theorem reset (g : Star u v) (h : Signal u v a) :
    Reset u v (block u v 0) a (cost u) := by
  rcases g with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · obtain ⟨p,q,r,z,t⟩ := h
    have s := Tracks.sub_u_ne (by decide) (by omega) z
    have y := Tracks.sub_v_ne (by decide) (by omega) z
    rw [show a+8-1 = a+7 by omega] at s
    rw [show a+8-4 = a+4 by omega] at y
    apply (seven a).mpr
    rw [blocked,blocked,blocked]
    exact ⟨Tracks.gate_of_ne (by decide) (by decide) (by omega) y
      (by simpa) (by simpa using q),
      Tracks.gate_of_ne (by decide) (by decide) (by omega) s
        (by simpa using q) (by simpa using r),
      Tracks.gate_of_ne (by decide) (by decide) (by omega) t
        (by simpa using r) (by
          rw [show a+10-1 = a+8+1 by omega]
          exact Tracks.add_u_ne (by decide) z)⟩
  apply (triple a).mpr
  rw [blocked,blocked,blocked]
  have b (i : Nat) (le : i ≤ 2) : 0 ∈ divValues 2 3 (a+(i+3)) := by
    change ∀ j, j < 6 → value 2 3 (a+j) ≠ 0 at h
    apply Tracks.gate_of_ne (by decide) (by decide) (by omega) (h _ (by omega))
    · rw [show a+(i+3)-3 = a+i by omega]
      exact h i (by omega)
    rw [show a+(i+3)-2 = a+(i+1) by omega]
    exact h _ (by omega)
  exact ⟨b 0 (by decide),b 1 (by decide),b 2 (by decide)⟩

def offset (u : Nat) := if u = 1 then 50 else 47
def span (u : Nat) := if u = 1 then 60 else 52

/-- Only the positive offsets are copied. -/
def Returns (u v x : Nat) : Prop :=
  ∀ t, 0 < t → t ≤ span u → (value u v (x+t) = 0 ↔ value u v t = 0)

theorem opening (g : Star u v) : Signal u v (offset u) := by
  rcases g with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · have h := Sparse.base_sound (u := 1) (v := 4) (n := 64) (x := 0xa490a5294a4a10a5)
      (by decide) (by decide) (by decide +kernel)
    change value 1 4 50 ≠ 0 ∧ value 1 4 53 ≠ 0 ∧ value 1 4 56 ≠ 0 ∧
      value 1 4 58 = 0 ∧ value 1 4 60 ≠ 0
    exact ⟨mt (h 50 (by decide)).mpr (by decide),mt (h 53 (by decide)).mpr (by decide),
      mt (h 56 (by decide)).mpr (by decide),(h 58 (by decide)).mp (by decide),
      mt (h 60 (by decide)).mpr (by decide)⟩
  have h := Sparse.base_sound (u := 2) (v := 3) (n := 64) (x := 0xc606318c6230863)
    (by decide) (by decide) (by decide +kernel)
  change ∀ i, i < 64 → ((0xc606318c6230863 : Nat).testBit i = true ↔ value 2 3 (0+i) = 0) at h
  simp only [Nat.zero_add] at h
  change ∀ i, i < 6 → value 2 3 (47+i) ≠ 0
  intro i hi
  have t : ∀ j : Fin 6, ¬ (0xc606318c6230863 : Nat).testBit (47+j.val) = true := by decide +kernel
  exact mt (h (47+i) (by omega)).mpr (t ⟨i,hi⟩)

theorem sharp (g : Star u v) :
    Reset u v (block u v 0) (offset u) (cost u) ∧
    ∀ a k, Reset u v (block u v 0) a k → cost u ≤ k :=
  ⟨reset g (opening g),fun _ _ h => minimum g h⟩

theorem Returns.signal {x : Nat} (h : Returns u v x) (g : Star u v) :
    Signal u v (x+offset u) := by
  have sig := opening g
  rcases g with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · obtain ⟨a,b,c,d,e⟩ := sig
    unfold Signal
    rw [ite_eq_left rfl,Nat.add_assoc,Nat.add_assoc,Nat.add_assoc,Nat.add_assoc]
    exact ⟨mt (h 50 (by decide) (by decide)).mp a,mt (h 53 (by decide) (by decide)).mp b,
      mt (h 56 (by decide) (by decide)).mp c,(h 58 (by decide) (by decide)).mpr d,
      mt (h 60 (by decide) (by decide)).mp e⟩
  change ∀ i, i < 6 → value 2 3 (x+47+i) ≠ 0
  change ∀ i, i < 6 → value 2 3 (47+i) ≠ 0 at sig
  intro i hi
  rw [Nat.add_assoc]
  exact mt (h (47+i) (by omega) (by simp [span]; omega)).mp (sig i hi)

theorem pointwise (g : Star u v) (hits : ∀ a, ∃ n, a ≤ n ∧ Signal u v n) :
    Pointwise u v := by
  apply pointwise_of_late g
  intro a
  obtain ⟨n,hn,t⟩ := hits a
  have le : cost u ≤ width u := by rcases g with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide
  exact ⟨n,hn,(reset_iff g).mpr (((reset_iff g).mp (reset g t)).extend
    (Nat.le_refl _) (by omega))⟩

theorem pointwise_of_returns (g : Star u v) (hits : ∀ a, ∃ n, a ≤ n ∧ Returns u v n) :
    Pointwise u v := by
  apply pointwise g
  intro a
  obtain ⟨n,hn,t⟩ := hits a
  exact ⟨n+offset u,by omega,t.signal g⟩

def bound (u c : Nat) := if u = 1 then c+500 else 2*c+691

theorem uniform (g : Star u v) (hits : ∀ a, ∃ n, a ≤ n ∧ n ≤ a+c ∧ Signal u v n) :
    PaperBound u v (bound u c) := by
  have sync : Sync u v (c+cost u) (block u v 0) := by
    intro a
    obtain ⟨n,lo,hi,t⟩ := hits a
    exact ((reset_iff g).mp (reset g t)).extend lo (by omega)
  rcases g with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact bound_of_zero14_tight sync
  rw [show bound 2 c = 2*(c+cost 2)+685 by simp [cost,bound]; omega]
  exact bound_of_zero23 sync

theorem uniform_of_returns (g : Star u v) (hits : ∀ a, ∃ n, a ≤ n ∧ n ≤ a+c ∧ Returns u v n) :
    PaperBound u v (bound u (c+offset u)) := by
  apply uniform g
  intro a
  obtain ⟨n,lo,hi,t⟩ := hits a
  exact ⟨n+offset u,by omega,by omega,t.signal g⟩

end IMark.Long.Rank.Observation
