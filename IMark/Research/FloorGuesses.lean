import IMark.Research.FloorPairBridge

/-!
# Zero density on arbitrary prediction trajectories

No legality assumption is needed on the initial values. The first
v−u positions may violate a pentagon edge, and the comparison certificate
uses only cuts at least 144 heaps after the start. Both costs are
absorbed into constants independent of the origin and the trajectory.
-/

namespace IMark.Long.Floor

open Density Tracks

variable {u v b a n j k c L : Nat} {p f : Nat → Nat}

private theorem flags (p : Nat → Nat) (a n : Nat) : zeros p a n ≤ n := by
  unfold zeros
  induction n generalizing a with
  | zero => simp [total]
  | succ n ih =>
    rw [total]
    have := ih (a+1)
    unfold flag at *
    split <;> omega

private theorem edge (r : Row u v) (hp : Follows u v b p) (ha : b+v ≤ a+u)
    {d : Nat} (hd : d = u ∨ d = v) : flag p a + flag p (a+d) ≤ 1 := by
  have := r
  unfold Row at this
  by_cases he : p (a+d) = 0
  · have hh := (zero_iff hp (by omega : b+v ≤ a+d)).mp he
    have ht : p a ≠ 0 := by
      rcases hd with rfl|rfl
      · simpa using hh.2.1
      simpa using hh.1
    simp [flag,he,ht]
  rw [flag,flag,ite_eq_right he]
  split <;> omega

private theorem five (r : Row u v) (hp : Follows u v b p) (ha : b+v ≤ a+u) :
    zeros p a 5 ≤ 2 := by
  have e (x d : Nat) (hx : a ≤ x) (hd : d = u ∨ d = v) :=
    edge r hp (show b+v ≤ x+u by omega) hd
  simp only [zeros,total,Nat.add_zero,Nat.add_assoc,Nat.reduceAdd]
  rcases r with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · have := e a 1 (by omega) (.inl rfl)
    have := e (a+1) 1 (by omega) (.inl rfl)
    have := e (a+2) 1 (by omega) (.inl rfl)
    have := e (a+3) 1 (by omega) (.inl rfl)
    have := e a 4 (by omega) (.inr rfl)
    simp only [Nat.add_assoc,Nat.reduceAdd] at *
    omega
  have := e a 2 (by omega) (.inl rfl)
  have := e (a+2) 2 (by omega) (.inl rfl)
  have := e (a+1) 3 (by omega) (.inr rfl)
  have := e (a+1) 2 (by omega) (.inl rfl)
  have := e a 3 (by omega) (.inr rfl)
  simp only [Nat.add_assoc,Nat.reduceAdd] at *
  omega

private theorem upper_late (r : Row u v) (hp : Follows u v b p)
    (ha : b+v ≤ a+u) (n : Nat) : 5*zeros p a n ≤ 2*n+6 := by
  have many (t : Nat) : zeros p a (5*t) ≤ 2*t := by
    induction t with
    | zero => simp [zeros,total]
    | succ t ih =>
      have hh := five r hp (a := a+5*t) (by omega)
      unfold zeros at hh ih ⊢
      rw [Nat.mul_succ 5,total_add]
      omega
  have h := many (n/5)
  have h' := many (n/5+1)
  have hm := flags p (a+5*(n/5)) (n%5)
  have hx := total_add (flag p) a (5*(n/5)) (n%5)
  rw [Nat.div_add_mod] at hx
  have hy := total_add (flag p) a n (5-n%5)
  rw [show n+(5-n%5)=5*(n/5+1) by omega] at hy
  unfold zeros at h h' hm ⊢
  omega

theorem guess_upper (r : Row u v) (hp : Follows u v b p)
    (ha : b ≤ a) (n : Nat) : 5*zeros p a n ≤ 2*n+3*(v-u)+6 := by
  have := flags p a n
  by_cases hn : n < v-u
  · omega
  have he := total_add (flag p) a (v-u) (n-(v-u))
  rw [Nat.add_sub_of_le (by omega : v-u ≤ n)] at he
  have h₁ := flags p a (v-u)
  have h₂ := upper_late r hp (a := a+(v-u)) (by omega) (n-(v-u))
  unfold zeros at h₁ h₂ ⊢
  omega

namespace Monitor

open Rank.Transfer.Check

variable {m : Monitor}

def weight (m : Monitor) (p : Nat → Nat) :=
  weighted (m.game.rating p) (m.grade.rating m.game p)

def history (m : Monitor) (p : Nat → Nat) := m.seed.rating m.game p

def Checked (m : Monitor) : Prop := ∀ {f}, (∀ i, Holds f (m.input i)) → False

private theorem other_start (hv : m.Valid) (hb : b+144 ≤ 72*j) (p : Nat → Nat) :
    ∃ f, Legal m.game.u m.game.v (72*j-m.game.v) f ∧
      Encodes m.game.v (m.history p) f (72*j) :=
  Separation.start hv.game.row (by omega) _

private theorem one (hv : m.Valid) (hc : m.Checked)
    (hp : Follows m.game.u m.game.v b p) (hb : b+144 ≤ 72*j) :
    432 + m.weight p (72*j) ≤ 20*zeros p (72*j) 72 + m.weight p (72*j+72) := by
  obtain ⟨f,hf,hs⟩ := other_start hv hb p
  have hr := hv.game.row
  unfold Density.Row at hr
  exact (sends_of_check hv hc hp hb (by omega) hf.1 hs).1

private theorem span (hv : m.Valid) (hc : m.Checked)
    (hp : Follows m.game.u m.game.v b p) (hb : b+144 ≤ 72*j)
    (ha : a+m.game.v ≤ 72*j) (hf : Follows m.game.u m.game.v a f)
    (hs : Encodes m.game.v (m.history p) f (72*j)) (k : Nat) :
    432*k + m.weight p (72*j) ≤ 20*zeros p (72*j) (72*k) + m.weight p (72*(j+k)) ∧
    (432*k + m.weight p (72*j) = 20*zeros p (72*j) (72*k) + m.weight p (72*(j+k)) →
      Encodes m.game.v (m.history p) f (72*(j+k)) ∧
        (0 < k → ¬ Agree m.game.v p f (72*(j+k)))) := by
  induction k with
  | zero => simp [zeros,total,hs]
  | succ k ih =>
    have h₀ := ih.1
    have h₁ := one hv hc hp (j := j+k) (by omega)
    have he : zeros p (72*j) (72*(k+1)) =
        zeros p (72*j) (72*k) + zeros p (72*(j+k)) 72 := by
      rw [zeros,Nat.mul_succ,total_add,Nat.mul_add]
      rfl
    rw [he,← Nat.add_assoc j k,Nat.mul_succ 72 (j+k)]
    refine ⟨by omega,fun ht => ?_⟩
    have hs' := (ih.2 (by omega)).1
    have next := (sends_of_check hv hc hp (j := j+k) (by omega) (by omega) hf hs').2
    change 432 + m.weight p (72*(j+k)) = 20*zeros p (72*(j+k)) 72 +
      m.weight p (72*(j+k)+72) → _ at next
    have out := next (by omega)
    exact ⟨out.1,fun _ => out.2⟩

private theorem blocks (hv : m.Valid) (hc : m.Checked)
    (hp : Follows m.game.u m.game.v b p) (hb : b+144 ≤ 72*j) (k : Nat) :
    432*k+m.weight p (72*j) ≤ 20*zeros p (72*j) (72*k)+m.weight p (72*(j+k)) := by
  obtain ⟨_,hf,hs⟩ := other_start hv hb p
  have hr := hv.game.row
  unfold Density.Row at hr
  exact (span hv hc hp hb (by omega) hf.1 hs k).1

/-- A tight interval on a possibly incorrect prediction also generates
a legal competing prediction. -/
theorem guess_witness (hv : m.Valid) (hc : m.Checked)
    (hp : Follows m.game.u m.game.v b p) (hb : b+144 ≤ 72*j) (hk : 0 < k)
    (he : 432*k+m.weight p (72*j) = 20*zeros p (72*j) (72*k)+m.weight p (72*(j+k))) :
    ∃ f, Legal m.game.u m.game.v (72*j-m.game.v) f ∧ ¬ Agree m.game.v p f (72*(j+k)) := by
  obtain ⟨f,hf,hs⟩ := other_start hv hb p
  have hr := hv.game.row
  unfold Density.Row at hr
  exact ⟨f,hf,((span hv hc hp hb (by omega) hf.1 hs k).2 he).2 hk⟩

private theorem small (hv : m.Valid) (p : Nat → Nat) (n : Nat) : m.weight p n ≤ 39 := by
  have h₁ : m.game.rating p n < 10 := hv.game.small _
  have h₂ : m.grade.rating m.game p n < 4 := hv.small _
  unfold weight weighted
  omega

private theorem crop {n : Nat} (p : Nat → Nat)
    (hl : a ≤ 72*j) (hr : 72*j+72*k ≤ a+n) : zeros p (72*j) (72*k) ≤ zeros p a n := by
  let t := 72*j-a
  have ht : a+t = 72*j := by unfold t;omega
  have e := total_add (flag p) a (t+72*k) (n-(t+72*k))
  rw [Nat.add_sub_of_le (by omega : t+72*k ≤ n),total_add (flag p) a t,ht] at e
  unfold zeros
  omega

/-- No uniformity or restriction on the initial guesses. -/
theorem guess_lower (hv : m.Valid) (hc : m.Checked)
    (hp : Follows m.game.u m.game.v b p) (ha : b ≤ a) (n : Nat) :
    3*n ≤ 10*zeros p a n + 876 := by
  by_cases hn : n < 215
  · omega
  let j := (a+215)/72
  let k := (n-215)/72
  have hj : b+144 ≤ 72*j := by unfold j;omega
  have h := blocks hv hc hp hj k
  have hl := crop (a := a) (j := j) (k := k) (n := n) p (by unfold j;omega)
    (by unfold j k;omega)
  have hg : m.grade.rating m.game p (72*(j+k)) ≤ 3 := Nat.le_of_lt_succ (hv.small _)
  have hs : m.game.rating p (72*(j+k)) ≤ 9 := Nat.le_of_lt_succ (hv.game.small _)
  have hm : 108*k ≤ 5*zeros p (72*j) (72*k) + 9 := by
    unfold weight weighted at h
    omega
  have : n ≤ 72*k+286 := by unfold k;omega
  omega

private theorem inherited (hr : Density.Row u v) (hp : Follows u v b p) (ha : b+v ≤ a) :
    Legal u v a p := by
  refine ⟨fun i hi => hp _ (by omega),?_⟩
  intro i hi _
  rw [hp _ (by omega)]
  have limited (X : List Nat) : mex X ≤ X.length := by
    have he : List.range (mex X) ⊆ X := fun _ hi => mem_of_lt_mex (List.mem_range.mp hi)
    simpa using (List.nodup_range (n := mex X)).length_le_of_subset he
  apply Nat.le_trans (limited _)
  unfold Density.Row at hr
  simp [moves,IMark.moves,show 0 < u by omega,show 0 < v by omega,
    show u ≤ i by omega,show v ≤ i by omega,divValues]

private theorem increase (hv : m.Valid) (hc : m.Checked)
    (hp : Follows m.game.u m.game.v b p) (hb : b+144 ≤ 72*j)
    (hc' : PaperBound m.game.u m.game.v c) (hL : c ≤ 72*L) :
    432*L+m.weight p (72*j)+1 ≤ 20*zeros p (72*j) (72*L)+m.weight p (72*(j+L)) := by
  have hr := hv.game.row
  unfold Density.Row at hr
  have := hc'.1
  apply Nat.succ_le_of_lt
  apply Nat.lt_of_le_of_ne (blocks hv hc hp hb L)
  intro he
  obtain ⟨f,hf,hh⟩ := guess_witness hv hc hp hb (by omega : 0 < L) he
  apply hh
  intro i hi
  have h := inherited hv.game.row hp (a := 72*j-m.game.v) (by omega)
  rw [hc'.tail (by omega) (by omega) hf h (by omega)]

private theorem several (hv : m.Valid) (hc : m.Checked)
    (hp : Follows m.game.u m.game.v b p) (hb : b+144 ≤ 72*j)
    (hc' : PaperBound m.game.u m.game.v c) (hL : c ≤ 72*L) (r q : Nat) :
    432*(r+L*q)+m.weight p (72*j)+q ≤
      20*zeros p (72*j) (72*(r+L*q))+m.weight p (72*(j+(r+L*q))) := by
  induction q with
  | zero => simpa using blocks hv hc hp hb r
  | succ q ih =>
    let z := r+L*q
    have hs := increase hv hc hp (j := j+z) (by omega) hc' hL
    have he : zeros p (72*j) (72*(z+L)) =
        zeros p (72*j) (72*z) + zeros p (72*(j+z)) (72*L) := by
      rw [zeros,Nat.mul_add 72 z L,total_add,Nat.mul_add 72 j z]
      rfl
    rw [show r+L*(q+1)=z+L by unfold z;rw [Nat.mul_succ];omega,he,← Nat.add_assoc j z]
    unfold z at *
    omega

/-- The same asymptotic gap applies even to guesses outside the legal
range, uniformly over all starts and all later intervals. -/
theorem guess_strict (hv : m.Valid) (hc : m.Checked)
    (hp : Follows m.game.u m.game.v b p) (ha : b ≤ a)
    (hc' : PaperBound m.game.u m.game.v c) (hL : c ≤ 72*L) (n : Nat) :
    6*n + (n-215)/(72*L) ≤ 20*zeros p a n + 1755 := by
  by_cases hn : n < 215
  · rw [Nat.sub_eq_zero_of_le (by omega),Nat.zero_div]
    omega
  let j := (a+215)/72
  let k := (n-215)/72
  have hj : b+144 ≤ 72*j := by unfold j;omega
  have hm := several hv hc hp hj hc' hL (k%L) (k/L)
  rw [Nat.mod_add_div] at hm
  have hl := crop (a := a) (j := j) (k := k) (n := n) p (by unfold j;omega)
    (by unfold j k;omega)
  have := small hv p (72*(j+k))
  have : n ≤ 72*k+286 := by unfold k;omega
  rw [← Nat.div_div_eq_div_mul]
  change 6*n + k/L ≤ _
  omega

end Monitor
end IMark.Long.Floor
