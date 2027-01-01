import IMark.Research.PulseDecision
import IMark.Research.PulseLeftBack
import IMark.Research.PulseModular

/-!
# One common test at the first period multiple past the threshold

For both games the selected bit is on exactly the same sample
index. It is enough to look at the first positive period multiple
strictly past N. In particular one never has to examine an index
larger than N+p. A nonempty tail requires divisibility of p by
864 or 216, respectively.
-/

namespace IMark.Long.Pulse

open Rank
open ScaleChange (Rare)

variable {u v p N n d : Nat}

theorem Pure.multiples (g : Star u v) (hp : 0 < p) (h : Pure u p)
    (hn : 0 < n) (dn : p ∣ n) : Rare u n := by
  rcases g with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · obtain ⟨m,rfl⟩ := dn
    exact Left.pure_full hp h m (Nat.pos_of_mul_pos_left hn)
  have t : Tail 2 p 1 := ⟨hp,h⟩
  have star : Star 2 3 := .inr ⟨rfl,rfl⟩
  have hit := (t.one_test star).mp ⟨_,h.uniform star hp⟩
  exact (t.at_multiples (x := p*(1+100)) (by omega) hn
    (Nat.dvd_mul_right p _) dn 0).mp hit

theorem Tail.multiple_test (h : Tail u p N) (g : Star u v)
    (hn : 0 < n) (lo : N ≤ n) (dn : p ∣ n) :
    (∃ c, PaperBound u v c) ↔ Rare u n := by
  constructor
  · exact fun b => ((h.bound_iff g).mp b).multiples g h.pos hn dn
  intro hit
  exact ⟨_,((h.decision g).resolve_right (fun dry => dry.2.2 n lo hit)).1⟩

def firstAfter (p N : Nat) := p*(N/p+1)

theorem firstAfter_bounds (hp : 0 < p) (N : Nat) :
    N < firstAfter p N ∧ firstAfter p N ≤ N+p ∧ p ∣ firstAfter p N := by
  have eq := Nat.mod_add_div N p
  have rem := Nat.mod_lt N hp
  refine ⟨?_,?_,Nat.dvd_mul_right _ _⟩ <;> unfold firstAfter <;> rw [Nat.mul_succ] <;> omega

theorem Tail.first_after (h : Tail u p N) (g : Star u v) :
    (∃ c, PaperBound u v c) ↔ Rare u (firstAfter p N) := by
  obtain ⟨lo,_,div⟩ := firstAfter_bounds h.pos N
  exact h.multiple_test g (by omega) (by omega) div

theorem Tail.first_hit (h : Tail u p N) (g : Star u v)
    (hit : Rare u (firstAfter p N)) :
    PaperBound u v (budget u p) ∧ Pure u p ∧ Modular.factor u ∣ p := by
  have b := (h.first_after g).mpr hit
  have pure := (h.bound_iff g).mp b
  exact ⟨(h.linear_iff g).mp b,pure,Modular.pure_divisor (by unfold Star at g; omega) pure⟩

theorem Tail.first_miss (h : Tail u p N) (g : Star u v)
    (no : ¬ Rare u (firstAfter p N)) :
    (¬ ∃ c, PaperBound u v c) ∧ ¬ Pointwise u v ∧ ∀ n, N ≤ n → ¬ Rare u n :=
  (h.decision g).resolve_left (fun b => no ((h.first_after g).mp ⟨_,b.1⟩))

theorem Left.Line.uniform (h : Left.Line d) (hd : 0 < d) :
    ∃ c, PaperBound 1 4 c := by
  obtain ⟨b,hb,t,o,all⟩ := h.odd_step hd
  have line : SeedLine 1 b := by
    intro x hx
    rw [show 30*(b*x) = b*(30*x) by ac_rfl]
    exact all.seed hb t o (by omega)
  exact ⟨_,line.uniform (.inl ⟨rfl,rfl⟩) hb⟩

theorem Left.Full.uniform (h : Left.Full d) (hd : 0 < d) :
    ∃ c, PaperBound 1 4 c := (h.line hd).uniform (by omega)

end IMark.Long.Pulse
