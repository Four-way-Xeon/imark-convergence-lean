import IMark.Research.OddRank

/-!
# From the disappearance of even zeros to synchronization of outcomes

A single interval of 2v heaps with no even zero suffices to exclude
every later even zero. Under the four arithmetic conditions in Good,
the decreasing rank bounds the time to agreement on zero status.
The agreement estimate allows arbitrary initial histories.
-/

namespace IMark.Long.OddPulse

open Tracks

variable {u v c a L n : Nat} {f : Nat → Nat}

def Extinct (u v L : Nat) : Prop := ∀ n, L ≤ n → 2 ∣ n → value u v n ≠ 0

def Dry (u v L : Nat) : Prop := ∀ n, L ≤ n → n < L+2*v → 2 ∣ n → value u v n ≠ 0

theorem dry_tail (g : Split u v) (hf : Follows u v a f) (ha : a ≤ L)
    (dry : ∀ n, L ≤ n → n < L+2*v → 2 ∣ n → f n ≠ 0) :
    ∀ n, L ≤ n → 2 ∣ n → f n ≠ 0 := by
  intro m lo even
  obtain ⟨hu,hv,ou,ov,sep⟩ := g
  induction m using Nat.strongRecOn with
  | ind m ih =>
    by_cases sm : m < L+2*v
    · exact dry m lo sm even
    intro z
    have pick : ∃ p, (p = u ∨ p = v) ∧ ¬3 ∣ m-p := by
      by_cases h : 3 ∣ m-u
      · exact ⟨v,.inr rfl,by omega⟩
      exact ⟨u,.inl rfl,h⟩
    obtain ⟨p,which,non⟩ := pick
    have win : f (m-p) ≠ 0 := by
      have ⟨zv,zu,_⟩ := (zero_iff hf (by omega)).mp z
      rcases which with rfl|rfl <;> assumption
    apply win
    exact (zero_iff hf (by omega)).mpr
      ⟨ih _ (by omega) (by omega) (by omega),ih _ (by omega) (by omega) (by omega),
       fun h => by have := gate_dvd h; omega⟩

theorem dry_iff (g : Split u v) : Dry u v L ↔ Extinct u v L :=
  ⟨dry_tail g (real_follows g.pos g.lt 0) (Nat.zero_le _),fun h n lo _ => h n lo⟩

private theorem not_four (g : Split u v) (hc : PaperBound u v c) : ¬4 ∣ u+v := by
  intro div
  let m := 8*(v+c)
  have h (j : Nat) : 0 ∉ divValues u v (m+j*(u+v)) := by
    have : 4 ∣ j*(u+v) := Nat.dvd_mul_left_of_dvd div j
    unfold m
    exact g.free hc (by omega) (by omega) (.inl (by omega))
  have endp := (g.labels hc (n := m+c*(u+v)) (by unfold m; omega)).1
    (by have := Nat.dvd_mul_left_of_dvd div c; unfold m; omega)
  have le := track_bound g.pos g.lt hc (n := m) (by unfold m; omega)
    (fun j _ _ => h j) endp
  have : c ≤ c*(u+v) := by
    have := g.pos
    simpa using Nat.mul_le_mul_left c (show 1 ≤ u+v by omega)
  have := g.lt
  omega

theorem necessary (g : Split u v) (hc : PaperBound u v c) :
    Good u v ∧ Extinct u v (v+c) := by
  have four := not_four g hc
  have ⟨hu,hv,ou,ov,sep⟩ := g
  refine ⟨⟨four,?_,?_,?_⟩,fun n hn => (g.labels hc hn).1⟩
  · intro nine
    exact SumSix.eighteen hu hv (by omega) (by omega) c hc
  · intro nine
    exact pulse g (.inl ⟨rfl,rfl⟩) (by omega) c hc
  · intro nine
    exact pulse g (.inr ⟨rfl,rfl⟩) (by omega) c hc

theorem Extinct.open_zero (h : Extinct u v L) (g : Split u v)
    (hn : 9*(L+v) ≤ n) (op : Open n) : value u v n = 0 := by
  obtain ⟨hu,hv,ou,ov,_⟩ := g
  obtain ⟨odd,lev⟩ := op
  unfold Level at lev
  apply (real_zero_iff hu hv (by omega)).mpr
  refine ⟨h _ (by omega) (by omega),h _ (by omega) (by omega),?_⟩
  intro gate
  rcases gate_cases gate with ⟨d,_⟩|⟨d,z⟩
  · contradiction
  have small : value u v (n/9) = 0 := by
    apply (real_zero_iff hu hv (by omega)).mpr
    exact ⟨h _ (by omega) (by omega),h _ (by omega) (by omega),
      fun e => by have := gate_dvd e; omega⟩
  exact quotient_ne (.inr rfl) (by omega) (by rwa [show 3*(n/9) = n/3 by omega]) small

theorem Extinct.shut_gate (h : Extinct u v L) (g : Split u v)
    (hn : 18*(L+v) ≤ n) (sh : Shut n) : 0 ∈ divValues u v n := by
  have z : value u v (n/2) = 0 := by
    apply h.open_zero g (by omega)
    unfold Open Shut Level at *
    omega
  exact List.mem_map.mpr ⟨n/2,mem_divisions.mpr
    ⟨2,by decide,by decide,by have := g.pos; have := g.lt; omega,sh.1,rfl⟩,z⟩

private theorem descend (h : Extinct u v L) (g : Split u v) (hf : Follows u v a f)
    {R : Nat → Nat} (rank : Ranking u v R)
    (late : a + 18*(L+v) + 2*v + 2*v*R n ≤ n) (even : 2 ∣ n) : f n ≠ 0 := by
  have ⟨hu,hv,ou,ov,_⟩ := g
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro z
    obtain ⟨w₁,w₂,free⟩ := (zero_iff hf (by omega)).mp z
    have ns : ¬Shut n := fun sh => free (h.shut_gate g (by omega) sh)
    obtain ⟨p,choice,op,a₁,a₂⟩ := rank.2 n (by omega) (by omega) even ns
    have win : f (n-p) ≠ 0 := by rcases choice with rfl|rfl <;> assumption
    have openGate := ((real_zero_iff hu hv (by omega)).mp
      (h.open_zero g (n := n-p) (by omega) op)).2.2
    apply win
    apply (zero_iff hf (by omega)).mpr
    have l₁ : 2*v*(R (n-p-u)+1) ≤ 2*v*R n := Nat.mul_le_mul_left _ a₁
    have l₂ : 2*v*(R (n-p-v)+1) ≤ 2*v*R n := Nat.mul_le_mul_left _ a₂
    rw [Nat.mul_succ] at l₁ l₂
    exact ⟨ih _ (by omega) (by omega) (by omega),ih _ (by omega) (by omega) (by omega),openGate⟩

def bitCost (v L : Nat) := 18*(L+v)+25*v

theorem Extinct.agree (h : Extinct u v L) (g : Split u v) (good : Good u v)
    (hf : Follows u v a f) (late : a + bitCost v L ≤ n) :
    f n = 0 ↔ value u v n = 0 := by
  obtain ⟨R,rank⟩ := ranking g good
  have ⟨hu,hv,ou,ov,_⟩ := g
  unfold bitCost at late
  have win (m : Nat) (hm : a + 18*(L+v) + 24*v ≤ m) (ev : 2 ∣ m) :
      f m ≠ 0 ∧ value u v m ≠ 0 := by
    have e := Nat.mul_le_mul_left (2*v) (rank.1 m)
    exact ⟨descend h g hf rank (by omega) ev,h _ (by omega) ev⟩
  by_cases even : 2 ∣ n
  · obtain ⟨p,q⟩ := win n (by omega) even
    exact iff_of_false p q
  obtain ⟨p₁,q₁⟩ := win (n-u) (by omega) (by omega)
  obtain ⟨p₂,q₂⟩ := win (n-v) (by omega) (by omega)
  rw [zero_iff hf (by omega),real_zero_iff hu hv (by omega)]
  simp [p₁,p₂,q₁,q₂]

end IMark.Long.OddPulse
