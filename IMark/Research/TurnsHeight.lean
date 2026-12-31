import IMark.Research.Turns

/-!
# A scalar recurrence for the cost of the longest path

Each arrival takes a maximum over three possible predecessors. A zero
entry means no available path. Every positive entry has a witness with
exactly that cost.
-/

namespace IMark.Long.Rank.Turns

variable {u v a b c s t n d : Nat} {B p : Nat → Bool}

instance (u v : Nat) (B : Nat → Bool) (s t : Nat) : Decidable (Edge u v B s t) := by
  unfold Edge
  infer_instance

def hop (u v : Nat) (B : Nat → Bool) (t d h : Nat) :=
  if d ≤ t ∧ Edge u v B (t-d) t ∧ 0 < h then h+d else 0

def height (u v : Nat) (B p : Nat → Bool) (t : Nat) : Nat :=
  if 0 < u ∧ u < v ∧ v ≤ t+1 ∧ p t = false then
    max v (max (hop u v B t (u+v) (height u v B p (t-(u+v))))
      (max (hop u v B t (2*u) (height u v B p (t-2*u)))
        (hop u v B t (2*v) (height u v B p (t-2*v)))))
  else 0
termination_by t
decreasing_by all_goals omega

private def Witness (u v : Nat) (B p : Nat → Bool) (t h : Nat) :=
  h = 0 ∨ ∃ s, v ≤ s+1 ∧ Path u v B s t ∧ p t = false ∧ s+h = t+v

private theorem Witness.maximum (ha : Witness u v B p t a) (hb : Witness u v B p t b) :
    Witness u v B p t (max a b) := by
  by_cases e : b ≤ a
  · rwa [Nat.max_eq_left e]
  · rwa [Nat.max_eq_right (by omega)]

private theorem Witness.hop (h : Witness u v B p (t-d) a) (ht : p t = false) :
    Witness u v B p t (Turns.hop u v B t d a) := by
  unfold Turns.hop
  split
  · rename_i he
    rcases h with h | ⟨s,hs,path,_,eq⟩
    · omega
    exact .inr ⟨s,hs,.next path he.2.1,ht,by omega⟩
  exact .inl rfl

theorem attained (g : Family u v) (h : 0 < height u v B p t) :
    ∃ s, v ≤ s+1 ∧ Path u v B s t ∧ p t = false ∧ s+height u v B p t = t+v := by
  suffices ww : ∀ n, Witness u v B p n (height u v B p n) from
    (ww t).resolve_left (Nat.ne_of_gt h)
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    have := g.order
    rw [height]
    split
    · rename_i ht
      have base : Witness u v B p n v := .inr ⟨n,ht.2.2.1,.start,ht.2.2.2,rfl⟩
      exact base.maximum (((ih _ (by omega)).hop ht.2.2.2).maximum
        (((ih _ (by omega)).hop ht.2.2.2).maximum ((ih _ (by omega)).hop ht.2.2.2)))
    exact .inl rfl

private theorem cost_hop (he : Edge u v B n t) (hd : t = n+d) (hs : s ≤ n)
    (hv : 0 < v) (hb : n+v ≤ s+height u v B p n) :
    t+v ≤ s+hop u v B t d (height u v B p (t-d)) := by
  unfold hop
  rw [show t-d = n by omega, ite_eq_left ⟨by omega,he,by omega⟩]
  omega

theorem Path.cost (g : Family u v) (hp : Tracks u v 0 B p)
    (hs : v ≤ s+1) (e : Path u v B s t) (ht : p t = false) :
    t+v ≤ s+height u v B p t := by
  obtain ⟨hu,hv,_⟩ := g.order
  induction e with
  | start =>
    rw [height,ite_eq_left ⟨hu,hv,hs,ht⟩]
    omega
  | @next m n path edge ih =>
    have hlo := path.le g
    have hhi := edge.range g
    have hm : p m = false := by
      apply Bool.eq_false_iff.mpr
      intro hh
      have e := edge.transmit hu hv hp (by omega) hh
      rw [ht] at e
      contradiction
    have bound := cost_hop (p := p) edge (d := n-m) (by omega) hlo (by omega) (ih hm)
    rw [height,ite_eq_left ⟨hu,hv,by omega,ht⟩]
    rcases edge.2 with h | ⟨h,_,_⟩ | ⟨h,_⟩
    · rw [show n-m = u+v by omega] at bound
      omega
    · rw [show n-m = 2*u by omega] at bound
      omega
    · rw [show n-m = 2*v by omega] at bound
      omega

theorem cap_iff (g : Family u v) (hp : Tracks u v 0 B p) :
    Cap u v B p c ↔ ∀ t, height u v B p t ≤ c := by
  constructor
  · intro h t
    by_cases he : 0 < height u v B p t
    · obtain ⟨s,hs,path,ht,eq⟩ := attained g he
      have := h s t hs path ht
      omega
    omega
  · intro h s t hs path ht
    have := path.cost g hp hs ht
    have := h t
    omega

theorem sync_iff_height (g : Family u v) (hp : Tracks u v 0 B p) :
    (∃ c, Sync u v c B) ↔ ∃ c, ∀ t, height u v B p t ≤ c := by
  rw [sync_iff g hp]
  exact exists_congr fun _ => cap_iff g hp

end IMark.Long.Rank.Turns
