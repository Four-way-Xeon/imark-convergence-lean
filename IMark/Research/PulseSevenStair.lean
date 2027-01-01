import IMark.Research.PulseSevenCriterion
import IMark.Research.SparseRange

/-!
# Constant absolute binary deadlines on intervals of starts

A later start can reuse an earlier legal trajectory. The converse
upper bound follows by applying the later deadline to both trajectories.
Only the endpoints of a flat interval need certificates.
-/

namespace IMark.Long.Pulse.Sixth.Seven

open ResidueHits Sparse

namespace Stair

variable {n a b c r x t d m : Nat} {f g : Nat → Nat}

def At (a t : Nat) := ∀ c, LocalBound 2 3 a c ↔ t ≤ a+c

theorem interval (left : At a t) (right : At b t) (lo : a≤m) (hi : m≤b) (endpt : b≤t) : At m t := by
  intro c
  constructor
  · intro h
    have le : LocalBound 2 3 a (m-a+c) := by
      intro f g hf hg k hk
      have lift {p : Nat → Nat} (hp : Legal 2 3 a p) : Legal 2 3 m p := by
        have e := legal_later (by decide) (by decide) hp (m-a)
        rwa [Nat.add_sub_cancel' lo] at e
      exact h f g (lift hf) (lift hg) k (by omega)
    have := (left _).mp le
    omega
  intro good f g hf hg k hk
  have lift {p : Nat → Nat} (hp : Legal 2 3 m p) : Legal 2 3 b p := by
    have e := legal_later (by decide) (by decide) hp (b-m)
    rwa [Nat.add_sub_cancel' hi] at e
  exact (right (t-b)).mpr (by omega) _ _ (lift hf) (lift hg) k (by omega)

/-- The output at t-1 is the initial zero bit, possibly complemented. -/
def Echo (a t : Nat) (same : Bool) :=
  ∀ f, Follows 2 3 a f → (f (a+(t-1))=0 ↔ (f (a+2)=0 ↔ same=true))

private theorem exact_of (ha : 3≤a) (ht : 0<t) {same : Bool} (read : Echo a t same)
    (tail : LocalBound 2 3 a t) : At a (a+t) := by
  intro c
  constructor
  · intro h
    by_cases lt : c<t
    · have u := guess_legal (by decide : 0<2) (by decide : 2<3) ha (by decide : 0≤1)
      have v := guess_legal (by decide : 0<2) (by decide : 2<3) ha (by decide : 1≤1)
      have e := h _ _ u v _ (by omega : a+c≤a+(t-1))
      rw [read _ u.1,read _ v.1,guess,ite_eq_right (by omega),guess,ite_eq_right (by omega)] at e
      cases same <;> simp at e
    omega
  intro good f g hf hg i hi
  exact tail _ _ hf hg i (by omega)

def row (xs : List Nat) (s : Nat) := xs[s]?.getD 0

def Valid (t d : Nat) (same : Bool) (xs : List Nat) :=
  3≤t ∧ routeOK 2 3 (t-1) d (row xs) (xs.map fun x => x%2^(t+2)) = true ∧
    mergeOK 2 3 t d (row xs 0) xs = true ∧
    ∀ s ∈ List.range 8, (row xs s).testBit (t-1)=true ↔ (s.testBit 2=true ↔ same=true)

instance (t d : Nat) (same : Bool) (xs : List Nat) : Decidable (Valid t d same xs) := by
  unfold Valid;infer_instance

theorem trace {same : Bool} (ha : 3≤a) (hd : Gates 2 3 a (t+3) d)
    (xs : List Nat) (ok : Valid t d same xs) : At a (a+t) ∧ Echo a t same := by
  obtain ⟨lt,l,h,ends⟩ := ok
  have link : Echo a t same := by
    intro f hf
    obtain ⟨s,hs,initial,final⟩ := route_sound (by decide) (by decide) hd (by omega) l hf
    have e := final 0 (by decide)
    rw [Nat.add_zero] at e
    rw [← e,ends _ (List.mem_range.mpr hs),initial 2 (by decide)]
  refine ⟨exact_of ha (by omega) link ?_,link⟩
  intro f g hf hg
  apply propagate (by decide) (by decide) hf.1 hg.1
  intro j hj
  have z {p : Nat → Nat} (hp : Follows 2 3 a p) :=
    merge_sound (by decide) (by decide) hd (Nat.le_refl _) h hp
  exact (z hf.1 j hj).symm.trans (z hg.1 j hj)

theorem blocked (ha : 3≤a) (h : ∀ j, j<3 → 0 ∈ divValues 2 3 (a+3+j)) :
    At a (a+3) := by
  have mem : Echo a 3 true := by intro f _;simp
  apply exact_of ha (by decide) mem
  intro f g hf hg
  apply propagate (by decide) (by decide) hf.1 hg.1
  intro i hi
  have e := h _ hi
  rw [← Nat.add_assoc,Tracks.zero_iff hf.1 (by omega),Tracks.zero_iff hg.1 (by omega)]
  simp [e]

theorem shift (r : Run 2 n 7 true) (h : x+(t+3)≤102) :
    Gates 2 3 (anchor n+x) (t+3) (gates >>> x) := by
  intro i hi
  rw [Nat.testBit_shiftRight,forced r _ (by omega),Nat.add_assoc]

end Stair

end IMark.Long.Pulse.Sixth.Seven
