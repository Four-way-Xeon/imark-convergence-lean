import IMark.Research.CountSyncStars

/-!
# One parity bit per starting history

For an odd observation length L, even the parity of a prediction count
can certify uniform convergence. Sliding equal parities forces the
*support* of disagreements to repeat modulo L. The sign is unnecessary:
at distance u or v two disagreements automatically have opposite signs.
Unblocked copies transport the support by u+v and then by one. A pair
disagreeing everywhere has opposite count parities on an odd window.
-/

namespace IMark.Long.CountSync

open Rank Density

variable {u v a b n d T L c k : Nat} {p q B : Nat → Bool}

def EqualParity (u v T L : Nat) (B : Nat → Bool) : Prop :=
  ∀ a p q, Rank.Tracks u v a B p → Rank.Tracks u v a B q →
    tally p (a+T) L % 2 = tally q (a+T) L % 2

namespace Parity

private def Repeats (p q : Nat → Bool) (b L : Nat) :=
  ∀ n, b ≤ n → ∀ k : Nat, p n ≠ q n ↔ p (n+k*L) ≠ q (n+k*L)

private theorem repeats (h : EqualParity u v T L B)
    (hp : Rank.Tracks u v a B p) (hq : Rank.Tracks u v a B q) :
    Repeats p q (a+T) L := by
  have eq (m : Nat) (hm : a+T ≤ m) : tally p m L % 2 = tally q m L % 2 := by
    have ht := h (m-T) p q (fun i hi => hp i (by omega)) (fun i hi => hq i (by omega))
    rwa [Nat.sub_add_cancel (by omega : T ≤ m)] at ht
  have step (m : Nat) (hm : a+T ≤ m) : p m ≠ q m ↔ p (m+L) ≠ q (m+L) := by
    have e₁ := eq m hm
    have e₂ := eq (m+1) (by omega)
    unfold tally at e₁ e₂
    have hs : (indicator p m + indicator q (m+L))%2 =
        (indicator p (m+L) + indicator q m)%2 := by
      have := slide (indicator p) m L
      have := slide (indicator q) m L
      omega
    have hb : ∀ x y z w : Bool,
        ((if x then 1 else 0) + (if w then 1 else 0))%2 =
          ((if z then 1 else 0) + (if y then 1 else 0))%2 →
        (x ≠ y ↔ z ≠ w) := by decide
    exact hb _ _ _ _ hs
  intro m hm k
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul,← Nat.add_assoc]
    exact ih.trans (step _ (by omega))

private theorem blocked (hp : Rank.Tracks u v a B p) (hd : d = u ∨ d = v)
    (hn : a+v ≤ n+d) (hz : p n = true) : p (n+d) = false := by
  rw [hp _ hn]
  rcases hd with rfl|rfl <;> simp [hz]

private theorem passes (hu : 0 < u) (hv : u < v)
    (hp : Rank.Tracks u v a B p) (hq : Rank.Tracks u v a B q)
    (hn : a+v ≤ n) (hd : d = u ∨ d = v)
    (hx : p n = true) (hy : p (n+d) ≠ q (n+d)) (hf : B (n+(u+v)) = false) :
    p (n+(u+v)) ≠ q (n+(u+v)) := by
  have h₁ := blocked hp (.inl rfl) (by omega) hx
  have h₂ := blocked hp (.inr rfl) (by omega) hx
  have h₃ : q (n+d) = true := by
    rw [blocked hp hd (by omega) hx] at hy
    cases ht : q (n+d) <;> simp_all
  have hz : q (n+(u+v)) = false := by
    rw [hq _ (by omega)]
    rcases hd with h|h <;> subst d
    · rw [show n+(u+v)-v=n+u by omega,h₃]
      simp
    rw [show n+(u+v)-u=n+v by omega,h₃]
    simp
  rw [hz,hp _ (by omega),hf,show n+(u+v)-u=n+v by omega,
    show n+(u+v)-v=n+u by omega,h₁,h₂]
  decide

private theorem edge (hu : 0 < u) (hv : u < v) (free : FreeCopies B L)
    (hp : Rank.Tracks u v a B p) (hq : Rank.Tracks u v a B q)
    (rp : Repeats p q b L) (hn : a+v ≤ n) (hb : b ≤ n) (hd : d = u ∨ d = v)
    (hx : p n ≠ q n) (hy : p (n+d) ≠ q (n+d)) :
    p (n+(u+v)) ≠ q (n+(u+v)) := by
  obtain ⟨k,hk⟩ := free (n+(u+v))
  apply (rp _ (by omega) k).mpr
  have h₁ := (rp _ hb k).mp hx
  have h₂ := (rp _ (by omega) k).mp hy
  rw [show n+(u+v)+k*L=n+k*L+(u+v) by omega] at hk ⊢
  rw [show n+d+k*L=n+k*L+d by omega] at h₂
  by_cases h : p (n+k*L) = true
  · exact passes hu hv hp hq (by omega) hd h h₂ hk
  have hh : q (n+k*L) = true := by cases ht : q (n+k*L) <;> simp_all
  exact Ne.symm (passes hu hv hq hp (by omega) hd hh (Ne.symm h₂) hk)

private theorem shift (hu : 0 < u) (hv : u < v) (free : FreeCopies B L)
    (hp : Rank.Tracks u v a B p) (hq : Rank.Tracks u v a B q)
    (rp : Repeats p q b L) (hn : a+2*v ≤ n) (hb : b+v ≤ n)
    (hx : p n ≠ q n) : p (n+(u+v)) ≠ q (n+(u+v)) := by
  have he : ∃ d, (d = u ∨ d = v) ∧ p (n-d) ≠ q (n-d) := by
    by_cases h : p (n-u) = q (n-u)
    · refine ⟨v,.inr rfl,fun h' => hx ?_⟩
      rw [hp _ (by omega),hq _ (by omega),h,h']
    exact ⟨u,.inl rfl,h⟩
  obtain ⟨d,hd,hy⟩ := he
  have hm : n-d+d=n := by omega
  have hz := edge hu hv free hp hq rp (by omega : a+v ≤ n-d) (by omega) hd hy (by rwa [hm])
  have ht : u+v-d = u ∨ u+v-d = v := by omega
  rw [show n-d+(u+v)=n+(u+v-d) by omega] at hz
  exact edge hu hv free hp hq rp (by omega) (by omega) ht hx hz

private theorem opposite (hd : ∀ m, n ≤ m → p m ≠ q m) (L : Nat) :
    tally p n L + tally q n L = L := by
  unfold tally
  induction L generalizing n with
  | zero => rfl
  | succ L ih =>
    have := ih (n := n+1) (fun _ h => hd _ (by omega))
    have hx := hd n (Nat.le_refl _)
    have e : indicator p n + indicator q n = 1 := by
      unfold indicator
      cases h₁ : p n <;> cases h₂ : q n <;> simp_all
    simp only [total]
    omega

end Parity

/-- The delay T is unchanged by the parity test. -/
theorem sync_of_parity (hu : 0 < u) (hv : u < v) (free : FreeCopies B L)
    {i j : Nat} (coprime : i*(u+v) = j*L+1) (odd : L%2=1)
    (h : EqualParity u v T L B) : Sync u v T B := by
  intro a p q hp hq n hn
  have rp := Parity.repeats h hp hq
  have hl : 0 < L := by omega
  have := Nat.le_mul_of_pos_right (2*v) hl
  let x := n+2*v*L
  have hb : a+T+v ≤ x := by unfold x;omega
  have ht : a+2*v ≤ x := by unfold x;omega
  apply Classical.byContradiction
  intro diff
  have hx : p x ≠ q x := (rp n hn (2*v)).mp diff
  have all (m : Nat) (hm : x ≤ m) : p m ≠ q m := by
    induction m with
    | zero => omega
    | succ m ih =>
      by_cases e : m+1=x
      · rw [e];exact hx
      have later (k : Nat) : p (m+k*(u+v)) ≠ q (m+k*(u+v)) := by
        induction k with
        | zero => simpa using ih (by omega)
        | succ k ihk =>
          rw [Nat.succ_mul,← Nat.add_assoc]
          exact Parity.shift hu hv free hp hq rp (by omega) (by omega) ihk
      have h₁ := later i
      rw [coprime,show m+(j*L+1)=m+1+j*L by omega] at h₁
      exact (rp (m+1) (by omega) j).mpr h₁
  have he := h (x-T) p q (fun m hm => hp _ (by omega)) (fun m hm => hq _ (by omega))
  rw [Nat.sub_add_cancel (by omega : T ≤ x)] at he
  have := Parity.opposite all L
  omega

theorem sync_iff_parity (hu : 0 < u) (hv : u < v) (free : FreeCopies B L)
    {i j : Nat} (coprime : i*(u+v) = j*L+1) (odd : L%2=1) :
    Sync u v T B ↔ EqualParity u v T L B := by
  refine ⟨?_,sync_of_parity hu hv free coprime odd⟩
  intro h a p q hp hq
  rw [equal_of_sync h L a p q hp hq]

theorem zero_iff_parity (g : Star u v) (T k : Nat) :
    Sync u v T (block u v 0) ↔ EqualParity u v T (30*k+1) (block u v 0) := by
  have hj : u+v=5 := by unfold Star at g;omega
  refine sync_iff_parity g.pos.1 g.pos.2 ?_ (i := 24*k+1) (j := 4)
    (by rw [hj];omega) (by omega)
  intro n
  let i := (7-n%6)%6
  have hm : (n+i*(30*k+1))%6 = 1 := by
    rw [Nat.add_mod,Nat.mul_mod,show (30*k+1)%6=1 by omega,Nat.mul_one]
    unfold i
    omega
  refine ⟨i,?_⟩
  rw [block,decide_eq_false_iff_not]
  rintro (lt|hd)
  · omega
  have := IMark.Long.Tracks.gate_dvd hd
  omega

def ParityCensus (u v T L : Nat) : Prop :=
  ∀ a b, a ≤ b → b ≤ a+Rank.span u →
    predicted u v b (a+T) L % 2 = predicted u v a (a+T) L % 2

private theorem captured_parity (g : Star u v) (hT : Rank.span u ≤ T)
    (h : ParityCensus u v T L) (hp : Rank.Tracks u v a (block u v 0) p) :
    tally p (a+T) L % 2 = predicted u v a (a+T) L % 2 := by
  have hs := Nat.sub_lt (Nat.two_pow_pos v) (by decide : 0 < 1)
  obtain ⟨b,ha,hb,he⟩ := OneSeed.captures g hs _ a _ hp
  have eq := same_of_frame g (fromBits_tracks g (block u v 0) b (2^v-1))
    (zero_tracks (guess_zero_legal g b).1) (Nat.le_refl b) (Nat.le_refl _)
    (by rw [fromBits_frame g hs,zero_guess_frame g])
  rw [← h a b ha hb]
  exact congrArg (·%2) (tally_eq (fun n hn => (he n (by omega)).trans (eq n (by omega))) _)

theorem sync_of_parity_census (g : Star u v) (hT : Rank.span u ≤ T)
    (h : ParityCensus u v T (30*k+1)) : Sync u v T (block u v 0) := by
  apply (zero_iff_parity g T k).mpr
  intro a p q hp hq
  exact (captured_parity g hT h hp).trans (captured_parity g hT h hq).symm

theorem uniform_iff_parity (g : Star u v) (k : Nat) :
    (∃ c, PaperBound u v c) ↔ ∃ T, Rank.span u ≤ T ∧ ParityCensus u v T (30*k+1) := by
  constructor
  · intro h
    obtain ⟨T,hT,hc⟩ := (uniform_iff_census g k).mp h
    exact ⟨T,hT,fun a b ha hb => congrArg (·%2) (hc a b ha hb)⟩
  rintro ⟨T,hT,h⟩
  have hs := sync_of_parity_census g hT h
  rcases g with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨_,bound_of_zero14 hs⟩
  exact ⟨_,bound_of_zero23 hs⟩

end IMark.Long.CountSync
