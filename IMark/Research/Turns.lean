import IMark.Research.RankLayers

/-!
# Directed paths for two families of subtraction rules

Expand the Boolean recurrence twice. For subtractions `k, 2*k` or
`2*k, 3*k` the only term requiring two earlier true bits vanishes.
This gives a reachability problem for *every* external blocker word.

A blocked vertex is never a destination. At an unblocked vertex the
two mixed steps have total length `u+v`. Two identical steps give a
turn of length `2*u` or `2*v` when the other option is blocked.
-/

namespace IMark.Long.Rank.Turns

variable {u v a b c s t n : Nat} {B p q : Nat → Bool}

/-- The two equal-step predecessors are separated by a legal subtraction. -/
def Family (u v : Nat) := 0 < u ∧ (v = 2*u ∨ 2*v = 3*u)

theorem Family.order (g : Family u v) : 0 < u ∧ u < v ∧ v ≤ 2*u := by
  unfold Family at g
  omega

/-- Both intermediate positions are blocked, so every trace has a true bit. -/
def Birth (u v : Nat) (B : Nat → Bool) (t : Nat) :=
  B t = false ∧ B (t-u) = true ∧ B (t-v) = true

/-- The strict test in the short turn excludes a return to the seed
itself for `v = 2*u`. -/
def Edge (u v : Nat) (B : Nat → Bool) (s t : Nat) :=
  B t = false ∧
    (t = s+(u+v) ∨
      (t = s+2*u ∧ v < 2*u ∧ B (t-v) = true) ∨
      (t = s+2*v ∧ B (t-u) = true))

inductive Path (u v : Nat) (B : Nat → Bool) (s : Nat) : Nat → Prop
  | start : Path u v B s s
  | next {m n} : Path u v B s m → Edge u v B m n → Path u v B s n

private theorem boolean_identity : ∀ h g f x y z : Bool,
    (!(h || !(g || x || y) || !(f || y || z))) = true ↔
    h = false ∧ (y = true ∨ (g = true ∧ f = true) ∨
      (x = true ∧ f = true) ∨ (z = true ∧ g = true) ∨
      (x = true ∧ z = true)) := by
  intro h g f x y z
  cases h <;> cases g <;> cases f <;> cases x <;> cases y <;> cases z <;> decide

/-- For any two subtractions, two updates leave just one possible
conjunction of earlier trace bits. -/
theorem expand (hu : 0 < u) (hv : u < v) (hp : Tracks u v a B p)
    (ht : a+2*v ≤ t) :
    p t = true ↔ B t = false ∧
      (p (t-(u+v)) = true ∨
        (B (t-u) = true ∧ B (t-v) = true) ∨
        (p (t-2*u) = true ∧ B (t-v) = true) ∨
        (p (t-2*v) = true ∧ B (t-u) = true) ∨
        (p (t-2*u) = true ∧ p (t-2*v) = true)) := by
  rw [hp t (by omega), hp (t-u) (by omega), hp (t-v) (by omega),
    show t-u-u = t-2*u by omega, show t-v-v = t-2*v by omega,
    show t-u-v = t-(u+v) by omega, show t-v-u = t-(u+v) by omega]
  exact boolean_identity _ _ _ _ _ _

private theorem conflict (g : Family u v) (hp : Tracks u v a B p)
    (ht : a+v+2*u ≤ t) (hx : p (t-2*u) = true) : p (t-2*v) = false := by
  have := g.order
  rw [hp (t-2*u) (by omega)] at hx
  simp only [Bool.not_eq_true', Bool.or_eq_false_iff] at hx
  rcases g.2 with e | e
  · rw [show t-2*v = t-2*u-v by omega]
    exact hx.2
  · rw [show t-2*v = t-2*u-u by omega]
    exact hx.1.2

/-- The linearized recurrence. Each true bit comes from a birth or
from one earlier true bit joined by a directed edge. -/
theorem linear (g : Family u v) (hp : Tracks u v a B p)
    (ht : a+v+2*u ≤ t) :
    p t = true ↔ Birth u v B t ∨ ∃ s, Edge u v B s t ∧ p s = true := by
  obtain ⟨hu,hv,hle⟩ := g.order
  rw [expand hu hv hp (by omega)]
  constructor
  · rintro ⟨hb,h|h|⟨hx,hy⟩|⟨hx,hy⟩|⟨hx,hy⟩⟩
    · exact .inr ⟨_,⟨hb,.inl (by omega : t = t-(u+v)+(u+v))⟩,h⟩
    · exact .inl ⟨hb,h⟩
    · have hs : v < 2*u := by
        by_cases he : v = 2*u
        · rw [hp (t-2*u) (by omega), ← he, hy] at hx
          simp at hx
        omega
      exact .inr ⟨t-2*u,⟨hb,.inr (.inl ⟨by omega,hs,hy⟩)⟩,hx⟩
    · exact .inr ⟨t-2*v,⟨hb,.inr (.inr ⟨by omega,hy⟩)⟩,hx⟩
    · exact False.elim (by have := conflict g hp ht hx; simp_all)
  · rintro (⟨h,e⟩ | ⟨s,⟨h,k⟩,e⟩)
    · exact ⟨h,.inr (.inl e)⟩
    refine ⟨h,?_⟩
    rcases k with r | ⟨r,_,y⟩ | ⟨r,y⟩
    · exact .inl (by rwa [show t-(u+v) = s by omega])
    · exact .inr (.inr (.inl ⟨by rwa [show t-2*u = s by omega],y⟩))
    · exact .inr (.inr (.inr (.inl ⟨by rwa [show t-2*v = s by omega],y⟩)))

theorem Edge.range (g : Family u v) (e : Edge u v B s t) :
    s < t ∧ t ≤ s+2*v := by
  have := g.order
  unfold Edge at e
  omega

/-- A path can start at the last seed bit, before the twice-expanded
recurrence becomes available. -/
theorem Edge.transmit (hu : 0 < u) (hv : u < v) (e : Edge u v B s t)
    (hp : Tracks u v a B p) (ha : a+v ≤ s+1) (hs : p s = true) :
    p t = true := by
  obtain ⟨h,d⟩ := e
  have ht : a+v ≤ t := by omega
  rw [hp t ht, h]
  rcases d with r | ⟨r,he,hb⟩ | ⟨r,hb⟩
  · rw [hp (t-u) (by omega), hp (t-v) (by omega),
      show t-u-v = s by omega, show t-v-u = s by omega, hs]
    simp
  · rw [hp (t-u) (by omega), hp (t-v) (by omega),
      show t-u-u = s by omega, hs, hb]
    simp
  · rw [hp (t-u) (by omega), hp (t-v) (by omega),
      show t-v-v = s by omega, hs, hb]
    simp

theorem Path.le (g : Family u v) (e : Path u v B s t) : s ≤ t := by
  induction e with
  | start => omega
  | next _ edge ih => have := edge.range g; omega

theorem Path.transmit (g : Family u v) (e : Path u v B s t)
    (hp : Tracks u v a B p) (ha : a+v ≤ s+1) (hs : p s = true) :
    p t = true := by
  induction e with
  | start => exact hs
  | next path edge ih =>
    have := path.le g
    exact edge.transmit g.order.1 g.order.2.1 hp (by omega) ih

/-- A path ending at a false reference bit has cost equal to its span
plus the initial window width. -/
def Cap (u v : Nat) (B p : Nat → Bool) (c : Nat) :=
  ∀ s t, v ≤ s+1 → Path u v B s t → p t = false → t+v ≤ s+c

private def plant (u v a : Nat) (B : Nat → Bool) (n : Nat) : Bool :=
  if 0 < u ∧ u < v ∧ a+v ≤ n then
    !(B n || plant u v a B (n-u) || plant u v a B (n-v))
  else true
termination_by n

theorem cap_of_sync (g : Family u v) (hp : Tracks u v 0 B p)
    (h : Sync u v c B) : Cap u v B p c := by
  intro s t hs path hn
  let a := s+1-v
  have ha : a+v = s+1 := by unfold a; omega
  have hq : Tracks u v a B (plant u v a B) := by
    intro m hm
    rw [plant, ite_eq_left ⟨g.order.1,g.order.2.1,hm⟩]
  have he : plant u v a B s = true := by
    rw [plant, ite_eq_right (by omega)]
  have ht := path.transmit g hq (by omega) he
  by_cases hl : a+c ≤ t
  · have e := h a _ _ hq (fun i hi => hp i (by omega)) t hl
    rw [ht,hn] at e
    contradiction
  omega

/-- Trace an extra true bit back to a short interval at the original
start. A birth cannot produce a disagreement. -/
theorem ancestry (g : Family u v) (hp : Tracks u v 0 B p)
    (hq : Tracks u v a B q) (ha : a+v ≤ t+1) (ht : q t = true) (hf : p t = false) :
    ∃ s, a+v ≤ s+1 ∧ s+2 ≤ a+3*v ∧ Path u v B s t := by
  have := g.order
  induction t using Nat.strongRecOn with
  | ind n ih =>
    by_cases h : n+2 ≤ a+3*v
    · exact ⟨n,ha,h,.start⟩
    rcases (linear g hq (by omega)).mp ht with hb | ⟨m,edge,hq'⟩
    · have e := (linear g hp (by omega : 0+v+2*u ≤ n)).mpr (.inl hb)
      rw [hf] at e
      contradiction
    have bound := edge.range g
    have hp' : p m = false := by
      apply Bool.eq_false_iff.mpr
      intro hm
      have e := edge.transmit g.order.1 g.order.2.1 hp (by omega) hm
      rw [hf] at e
      contradiction
    obtain ⟨s,h₁,h₂,path⟩ := ih m (by omega) (by omega) hq' hp'
    exact ⟨s,h₁,h₂,.next path edge⟩

theorem sync_of_cap (g : Family u v) (hp : Tracks u v 0 B p)
    (h : Cap u v B p c) : Sync u v (c+3*v-1) B := by
  have := g.order
  have correct (a : Nat) (q : Nat → Bool) (hq : Tracks u v a B q)
      (n : Nat) (hn : a+(c+3*v-1) ≤ n) : q n = p n := by
    have sub (m : Nat) (hm : a+c+2*v ≤ m+1) (hx : q m = true) : p m = true := by
      cases e : p m with
      | true => rfl
      | false =>
        obtain ⟨s,h₁,h₂,path⟩ := ancestry g hp hq (by omega) hx e
        have := h s m (by omega) path e
        omega
    apply Bool.eq_iff_iff.mpr
    refine ⟨sub n (by omega),?_⟩
    intro he
    rw [hp n (by omega)] at he
    rw [hq n (by omega)]
    simp only [Bool.not_eq_true',Bool.or_eq_false_iff] at he ⊢
    refine ⟨⟨he.1.1,?_⟩,?_⟩
    · apply Bool.eq_false_iff.mpr
      intro hx
      have e := sub (n-u) (by omega) hx
      rw [he.1.2] at e
      contradiction
    · apply Bool.eq_false_iff.mpr
      intro hx
      have e := sub (n-v) (by omega) hx
      rw [he.2] at e
      contradiction
  intro a q r hq hr t ht
  exact (correct a q hq t ht).trans (correct a r hr t ht).symm

/-- An arbitrary prescribed blocker sequence synchronizes all traces
exactly when paths ending outside one reference trace have bounded span. -/
theorem sync_iff (g : Family u v) (hp : Tracks u v 0 B p) :
    (∃ c, Sync u v c B) ↔ ∃ c, Cap u v B p c := by
  constructor
  · rintro ⟨c,h⟩
    exact ⟨c,cap_of_sync g hp h⟩
  · rintro ⟨c,h⟩
    exact ⟨_,sync_of_cap g hp h⟩

end IMark.Long.Rank.Turns
