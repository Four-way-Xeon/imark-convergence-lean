import IMark.Research.RankLayers
import IMark.Research.Density

/-!
# Recovering synchronization from a single count per history

Consider two Boolean trajectories driven by the same sequence B.
If their counts agree on all sufficiently late length-L windows,
subtracting consecutive counts makes the signed disagreement periodic
with period L. Each disagreement has a predecessor of opposite sign.
Such an edge transports by u+v, using an unblocked copy on the same
progression modulo L. If u+v is invertible modulo L the opposite signs
would then coincide.

The conclusion recovers the original delay T exactly. There is no need
to compare outputs at individual heaps in the hypothesis.
-/

namespace IMark.Long.CountSync

open Rank Density

variable {u v a b n d T L : Nat} {p q B : Nat → Bool}

def indicator (p : Nat → Bool) (i : Nat) := if p i then 1 else 0

def tally (p : Nat → Bool) (a L : Nat) := total (indicator p) a L

def EqualCounts (u v T L : Nat) (B : Nat → Bool) : Prop :=
  ∀ a p q, Rank.Tracks u v a B p → Rank.Tracks u v a B q →
    tally p (a+T) L = tally q (a+T) L

def FreeCopies (B : Nat → Bool) (L : Nat) : Prop :=
  ∀ n, ∃ k : Nat, B (n+k*L) = false

private def Plus (p q : Nat → Bool) (n : Nat) := p n = true ∧ q n = false

private def Repeats (p q : Nat → Bool) (b L : Nat) :=
  ∀ n, b ≤ n → ∀ k : Nat, Plus p q n ↔ Plus p q (n+k*L)

theorem tally_eq (h : ∀ i, a ≤ i → p i = q i) (L : Nat) :
    tally p a L = tally q a L := by
  unfold tally
  induction L generalizing a with
  | zero => rfl
  | succ L ih =>
    rw [total,total,ih (fun _ hi => h _ (by omega)),indicator,indicator,h _ (Nat.le_refl _)]

theorem equal_of_sync (h : Sync u v T B) (L : Nat) : EqualCounts u v T L B :=
  fun a p q hp hq => tally_eq (h a p q hp hq) L

private theorem repeats_of_counts (h : EqualCounts u v T L B)
    (hp : Rank.Tracks u v a B p) (hq : Rank.Tracks u v a B q) :
    Repeats p q (a+T) L := by
  have eq (m : Nat) (hm : a+T ≤ m) : tally p m L = tally q m L := by
    have ht := h (m-T) p q (fun i hi => hp i (by omega)) (fun i hi => hq i (by omega))
    rwa [Nat.sub_add_cancel (by omega : T ≤ m)] at ht
  have step (m : Nat) (hm : a+T ≤ m) : Plus p q m ↔ Plus p q (m+L) := by
    have e₁ := eq m hm
    have e₂ := eq (m+1) (by omega)
    unfold tally at e₁ e₂
    have hs : indicator p m + indicator q (m+L) =
        indicator p (m+L) + indicator q m := by
      have := slide (indicator p) m L
      have := slide (indicator q) m L
      omega
    unfold indicator at hs
    unfold Plus
    have hb : ∀ x y z w : Bool,
        (if x then 1 else 0) + (if w then 1 else 0) =
          (if z then 1 else 0) + (if y then 1 else 0) →
        (x = true ∧ y = false ↔ z = true ∧ w = false) := by decide
    exact hb _ _ _ _ hs
  intro m hm k
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul,← Nat.add_assoc]
    exact ih.trans (step _ (by omega))

private theorem pred (hp : Rank.Tracks u v a B p) (hq : Rank.Tracks u v a B q)
    (hn : a+v ≤ n) (h : Plus p q n) :
    ∃ d, (d = u ∨ d = v) ∧ Plus q p (n-d) := by
  obtain ⟨h₁,h₂⟩ := h
  rw [hp n hn] at h₁
  rw [hq n hn] at h₂
  simp only [Bool.not_eq_true',Bool.or_eq_false_iff] at h₁
  by_cases he : q (n-u) = true
  · exact ⟨u,.inl rfl,he,h₁.1.2⟩
  refine ⟨v,.inr rfl,?_,h₁.2⟩
  have ht : q (n-u) = false := by rwa [← Bool.not_eq_true]
  simpa [h₁.1.1,ht] using h₂

private theorem blocked (hp : Rank.Tracks u v a B p) (hd : d = u ∨ d = v)
    (hn : a+v ≤ n+d) (hz : p n = true) : p (n+d) = false := by
  rw [hp _ hn]
  rcases hd with rfl|rfl <;> simp [hz]

private theorem next (hu : 0 < u) (hv : u < v) (hp : Rank.Tracks u v a B p)
    (hn : a+v ≤ n) (hz : p n = true) (hf : B (n+(u+v)) = false) :
    p (n+(u+v)) = true := by
  have h₁ := blocked hp (.inl rfl) (by omega) hz
  have h₂ := blocked hp (.inr rfl) (by omega) hz
  rw [hp _ (by omega),hf,show n+(u+v)-u=n+v by omega,show n+(u+v)-v=n+u by omega,h₁,h₂]
  rfl

private theorem edge (hu : 0 < u) (hv : u < v) (free : FreeCopies B L)
    (hp : Rank.Tracks u v a B p) (hq : Rank.Tracks u v a B q)
    (rp : Repeats p q b L) (rq : Repeats q p b L)
    (hn : a+v ≤ n) (hb : b ≤ n) (hd : d = u ∨ d = v)
    (hx : Plus p q n) (hy : Plus q p (n+d)) :
    Plus p q (n+(u+v)) := by
  obtain ⟨k,hk⟩ := free (n+(u+v))
  apply (rp _ (by omega) k).mpr
  have h₁ := ((rp _ hb k).mp hx).1
  have h₂ := ((rq _ (by omega) k).mp hy).1
  constructor
  · rw [show n+(u+v)+k*L=n+k*L+(u+v) by omega] at hk ⊢
    exact next hu hv hp (by omega) h₁ hk
  rcases hd with h|h <;> subst d
  · rw [show n+(u+v)+k*L=n+u+k*L+v by omega]
    exact blocked hq (.inr rfl) (by omega) h₂
  rw [show n+(u+v)+k*L=n+v+k*L+u by omega]
  exact blocked hq (.inl rfl) (by omega) h₂

private theorem shift (hu : 0 < u) (hv : u < v) (free : FreeCopies B L)
    (hp : Rank.Tracks u v a B p) (hq : Rank.Tracks u v a B q)
    (rp : Repeats p q b L) (rq : Repeats q p b L)
    (hn : a+2*v ≤ n) (hb : b+v ≤ n) (hx : Plus p q n) :
    Plus p q (n+(u+v)) := by
  obtain ⟨d,hd,hy⟩ := pred hp hq (by omega : a+v ≤ n) hx
  have hm : n-d+d=n := by omega
  have hz := edge hu hv free hq hp rq rp (by omega : a+v ≤ n-d) (by omega) hd hy (by rwa [hm])
  have ht : u+v-d = u ∨ u+v-d = v := by omega
  rw [show n-d+(u+v)=n+(u+v-d) by omega] at hz
  exact edge hu hv free hp hq rp rq (by omega) (by omega) ht hx hz

private theorem exclude (hu : 0 < u) (hv : u < v) (free : FreeCopies B L)
    {i j : Nat} (coprime : i*(u+v)+1 = j*L)
    (hp : Rank.Tracks u v a B p) (hq : Rank.Tracks u v a B q)
    (rp : Repeats p q b L) (rq : Repeats q p b L)
    (hn : a+2*v ≤ n) (hb : b+v ≤ n) : ¬ Plus p q n := by
  intro hx
  have all (k : Nat) : Plus p q (n+k*(u+v)) := by
    induction k with
    | zero => simpa using hx
    | succ k ih =>
      rw [Nat.succ_mul,← Nat.add_assoc]
      exact shift hu hv free hp hq rp rq (by omega) (by omega) ih
  obtain ⟨d,hd,hy⟩ := pred hp hq (by omega : a+v ≤ n) hx
  have e : n-d+d*j*L = n+d*i*(u+v) := by
    rw [Nat.mul_assoc d j,← coprime,Nat.mul_add,Nat.mul_one,← Nat.mul_assoc d i]
    omega
  have hz := (rq (n-d) (by omega) (d*j)).mp hy
  rw [e] at hz
  exact Bool.false_ne_true (hz.2.symm.trans (all (d*i)).1)

/-- Equal counts on one window per start suffice. The arithmetic equation
asks for a positive multiple of L congruent to 1 modulo u+v. -/
theorem sync_of_equal (hu : 0 < u) (hv : u < v) (free : FreeCopies B L)
    {i j : Nat} (coprime : i*(u+v)+1 = j*L) (hc : EqualCounts u v T L B) : Sync u v T B := by
  intro a p q hp hq n hn
  have rp := repeats_of_counts hc hp hq
  have rq := repeats_of_counts hc hq hp
  have hl : 0 < L := by
    by_cases e : L=0
    · rw [e,Nat.mul_zero] at coprime
      omega
    omega
  have := Nat.le_mul_of_pos_right (2*v) hl
  have hb : a+T+v ≤ n+2*v*L := by omega
  have ht : a+2*v ≤ n+2*v*L := by omega
  have h₁ := mt ((rp n hn (2*v)).mp) (exclude hu hv free coprime hp hq rp rq ht hb)
  have h₂ := mt ((rq n hn (2*v)).mp) (exclude hu hv free coprime hq hp rq rp ht hb)
  unfold Plus at h₁ h₂
  cases e : p n <;> cases f : q n <;> simp_all

theorem sync_iff_equal (hu : 0 < u) (hv : u < v) (free : FreeCopies B L)
    {i j : Nat} (coprime : i*(u+v)+1 = j*L) :
    Sync u v T B ↔ EqualCounts u v T L B :=
  ⟨fun h => equal_of_sync h L,sync_of_equal hu hv free coprime⟩

end IMark.Long.CountSync
