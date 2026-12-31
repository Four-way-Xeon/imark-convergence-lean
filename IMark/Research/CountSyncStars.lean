import IMark.Research.CountSync
import IMark.Research.ZeroControl

/-!
# A count-only uniform criterion for both starred games

At every a, start all-zero histories at a,a+1,…,a+s, with s = 10
or 6. Count the predicted zeros on the same interval [a+T,a+T+L).
For every fixed length L = 30k+1, existence of one uniform T at
which these counts are always equal is equivalent to existence of a
uniform bound for the complete game. The same statement holds if
the delay and window length are required to coincide.
-/

namespace IMark.Long.CountSync

open Rank

variable {u v a T L c k : Nat} {p q : Nat → Bool}

private theorem free (u v k : Nat) : FreeCopies (block u v 0) (30*k+1) := by
  intro n
  let i := (7-n%6)%6
  have h : (n+i*(30*k+1))%6 = 1 := by
    rw [Nat.add_mod,Nat.mul_mod,show (30*k+1)%6=1 by omega,Nat.mul_one]
    unfold i
    omega
  refine ⟨i,?_⟩
  rw [block,decide_eq_false_iff_not]
  rintro (lt|hd)
  · omega
  have := IMark.Long.Tracks.gate_dvd hd
  omega

/-- Counting all histories preserves the delay exactly. -/
theorem zero_iff (g : Star u v) (T k : Nat) :
    Sync u v T (block u v 0) ↔ EqualCounts u v T (30*k+1) (block u v 0) := by
  have hj : u+v=5 := by unfold Star at g;omega
  exact sync_iff_equal g.pos.1 g.pos.2 (free _ _ k)
    (i := 6*k) (j := 1) (by rw [hj];omega)

def predicted (u v a b L : Nat) := tally (bit 0 (guess u v a 0)) b L

/-- All counts are on one common absolute window. -/
def Census (u v T L : Nat) : Prop :=
  ∀ a b, a ≤ b → b ≤ a+Rank.span u →
    predicted u v b (a+T) L = predicted u v a (a+T) L

theorem census_of_bound (g : Star u v) (h : PaperBound u v c)
    (hT : Rank.span u+c ≤ T) (L : Nat) : Census u v T L := by
  intro a b ha hb
  apply tally_eq
  intro n hn
  rw [bit,bit,h.tail g.pos.1 g.pos.2 (guess_zero_legal g b)
    (IMark.Long.Tracks.real_legal g.pos.1 g.pos.2 b) (by omega : b+c ≤ n),
    h.tail g.pos.1 g.pos.2 (guess_zero_legal g a)
    (IMark.Long.Tracks.real_legal g.pos.1 g.pos.2 a) (by omega : a+c ≤ n)]

private theorem captured (g : Star u v) (hT : Rank.span u ≤ T)
    (h : Census u v T L) (hp : Rank.Tracks u v a (block u v 0) p) :
    tally p (a+T) L = predicted u v a (a+T) L := by
  have hs := Nat.sub_lt (Nat.two_pow_pos v) (by decide : 0 < 1)
  obtain ⟨b,ha,hb,he⟩ := OneSeed.captures g hs _ a _ hp
  have eq := same_of_frame g (fromBits_tracks g (block u v 0) b (2^v-1))
    (zero_tracks (guess_zero_legal g b).1) (Nat.le_refl b) (Nat.le_refl _)
    (by rw [fromBits_frame g hs,zero_guess_frame g])
  rw [← h a b ha hb]
  exact tally_eq (fun n hn => (he n (by omega)).trans (eq n (by omega))) _

theorem sync_of_census (g : Star u v) (hT : Rank.span u ≤ T)
    (h : Census u v T (30*k+1)) : Sync u v T (block u v 0) := by
  apply (zero_iff g T k).mpr
  intro a p q hp hq
  exact (captured g hT h hp).trans (captured g hT h hq).symm

theorem bound_of_census (g : Star u v) (hT : Rank.span u ≤ T)
    (h : Census u v T (30*k+1)) : PaperBound u v (if u=1 then 2*T+205 else 2*T+685) := by
  have hs := sync_of_census g hT h
  rcases g with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact bound_of_zero14 hs
  exact bound_of_zero23 hs

/-- For example, one may always count on a 31-heap window. -/
theorem uniform_iff_census (g : Star u v) (k : Nat) :
    (∃ c, PaperBound u v c) ↔ ∃ T, Rank.span u ≤ T ∧ Census u v T (30*k+1) := by
  constructor
  · rintro ⟨c,hc⟩
    exact ⟨Rank.span u+c,by omega,census_of_bound g hc (Nat.le_refl _) _⟩
  rintro ⟨T,hT,h⟩
  exact ⟨_,bound_of_census g hT h⟩

/-- Use the same number of heaps for the delay and the count. -/
theorem uniform_iff_equal_lengths (g : Star u v) :
    (∃ c, PaperBound u v c) ↔
      ∃ k, Rank.span u ≤ 30*k+1 ∧ Census u v (30*k+1) (30*k+1) := by
  constructor
  · rintro ⟨c,hc⟩
    exact ⟨Rank.span u+c,by omega,census_of_bound g hc (by omega) _⟩
  rintro ⟨k,hT,h⟩
  exact ⟨_,bound_of_census g hT h⟩

end IMark.Long.CountSync
