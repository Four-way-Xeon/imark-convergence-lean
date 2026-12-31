import IMark.Research.Density

/-!
# From 72-step scores to a lower bound on every interval

At a cut 72j the compensated count 10Z − 3N + 2s is nondecreasing.
The distance from an arbitrary position to the next cut is controlled
from one side by monotonicity of the zero count and from the other
by the upper bound of two zeros in five heaps. The first 144 heaps
are checked directly.
-/

namespace IMark.Long.Floor

open Density Tracks

variable {u v n i j a b : Nat} {s : Nat → Nat}

structure Profile (u v : Nat) (s : Nat → Nat) : Prop where
  row : Row u v
  small : ∀ n, s n ≤ 9
  step : ∀ j, 2 ≤ j → 108+s (72*j) ≤ 5*count u v (72*j) 72+s (72*j+72)

private def early (u n : Nat) : Bool :=
  (if u = 1 then (0x94250a4a149429285290a490a5294a4a10a5 : Nat)
   else 0x1862308c6118c31886230c606318c6230863).testBit n

private def tally (u n : Nat) :=
  total (fun x => if early u x then 1 else 0) 0 n

private def smallCheck (u v : Nat) : Prop :=
  ∀ x : Fin 144, v ≤ x.val →
    (early u x.val = true ↔ early u (x.val-v) = false ∧ early u (x.val-u) = false ∧
      (¬ 2 ∣ x.val ∨ early u (x.val/2) = false) ∧
      (¬ 3 ∣ x.val ∨ early u (x.val/3) = false))

private theorem checked (h : Row u v) : smallCheck u v := by
  unfold smallCheck
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide +kernel

private theorem early_ok (h : Row u v) (hi : i < 144) :
    early u i = true ↔ value u v i = 0 := by
  have hu : 0 < u := by unfold Row at h;omega
  have hv : u < v := by unfold Row at h;omega
  induction i using Nat.strongRecOn with
  | ind i ih =>
    by_cases hl : v ≤ i
    · have he := checked h ⟨i,hi⟩ hl
      dsimp only at he
      have eq (j : Nat) (hj : j < i) : early u j = false ↔ value u v j ≠ 0 := by
        rw [← Bool.not_eq_true]
        exact not_congr (ih _ hj (by omega))
      rw [he,real_zero_iff hu hv hl,eq _ (by omega),eq _ (by omega),eq _ (by omega),
        eq _ (by omega)]
      have hg : 0 ∉ divValues u v i ↔
          (¬ 2 ∣ i ∨ value u v (i/2) ≠ 0) ∧ (¬ 3 ∣ i ∨ value u v (i/3) ≠ 0) := by
        constructor
        · intro e
          have stop (d : Nat) (hd : d = 2 ∨ d = 3) :
              ¬ d ∣ i ∨ value u v (i/d) ≠ 0 := by
            by_cases dd : d ∣ i
            · right
              intro hz
              exact e (List.mem_map.mpr ⟨i/d,mem_divisions.mpr
                ⟨d,by simp [hd],by omega,by omega,dd,rfl⟩,hz⟩)
            exact .inl dd
          exact ⟨stop _ (.inl rfl),stop _ (.inr rfl)⟩
        rintro ⟨x,y⟩ g
        rcases gate_cases g with ⟨hd,hz⟩|⟨hd,hz⟩
        · exact (x.resolve_left (by exact fun e => e hd)) hz
        exact (y.resolve_left (by exact fun e => e hd)) hz
      exact and_congr_right fun _ => and_congr_right fun _ => hg.symm
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
      rcases (show i=0 ∨ i=1 ∨ i=2 ∨ i=3 by omega) with rfl|rfl|rfl|rfl <;> decide +kernel

private theorem counts (h : Row u v) (hn : n ≤ 144) : count u v 0 n = tally u n := by
  unfold tally count
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [total_add _ 0 n 1,total_add _ 0 n 1,ih (by omega)]
    simp only [total,Nat.add_zero,Nat.zero_add,mark,early_ok h (show n < 144 by omega)]

private def drift (u v n : Nat) : Int := 10*(count u v 0 n : Int)-3*(n : Int)

private theorem early_bounds (h : Row u v) (hn : n ≤ 144) :
    -1 ≤ drift u v n ∧ drift u v n ≤ 67 := by
  have th : ∀ i : Fin 145,
      3*i.val ≤ 10*tally u i.val + 1 ∧ 10*tally u i.val ≤ 3*i.val+67 := by
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide +kernel
  have hx := th ⟨n,by omega⟩
  dsimp only at hx
  unfold drift
  rw [counts h hn]
  omega

private theorem first_cut (h : Row u v) : drift u v 144 = 58 := by
  have : tally u 144 = 49 := by rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide +kernel
  rw [drift,counts h (Nat.le_refl _),this]
  decide

/-- The maximum boundary excess is at most six in units of fifths. -/
theorem upper (h : Row u v) (a n : Nat) : 5*count u v a n ≤ 2*n+6 := by
  have exact_blocks (q : Nat) : count u v a (5*q) ≤ 2*q := by
    induction q with
    | zero => simp [count,total]
    | succ q ih =>
      have hh := (window_info h (a+5*q)).1
      unfold window count at hh
      unfold count at ih ⊢
      rw [Nat.mul_succ 5,total_add];omega
  have e := count_le h a n
  by_cases hn : n%5 = 4
  · have hi := exact_blocks (n/5+1)
    have add := total_add (mark u v) a n 1
    rw [show n+1=5*(n/5+1) by omega] at add
    unfold count at hi ⊢
    omega
  omega

private theorem change (h : Row u v) (h₁ : a ≤ b) :
    drift u v b ≤ drift u v a + ((b : Int)-a)+12 ∧
      drift u v a ≤ drift u v b + 3*((b : Int)-a) := by
  have he := total_add (mark u v) 0 a (b-a)
  rw [Nat.add_sub_of_le h₁,Nat.zero_add] at he
  have ht := upper h a (b-a)
  unfold drift
  unfold count at ht ⊢
  omega

private def level (u v : Nat) (s : Nat → Nat) (j : Nat) : Int :=
  drift u v (72*j)+2*(s (72*j) : Int)

private theorem rising (h : Profile u v s) (hi : 2 ≤ i) (hj : i ≤ j) :
    level u v s i ≤ level u v s j := by
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases he : i = j+1
    · rw [he];exact Int.le_refl _
    have hs := h.step j (by omega)
    have hf := total_add (mark u v) 0 (72*j) 72
    rw [Nat.zero_add] at hf
    apply Int.le_trans (ih (by omega))
    unfold level drift
    unfold count at hs ⊢
    rw [Nat.mul_succ 72]
    omega

private theorem caps (h : Profile u v s) (hi : 2 ≤ i)
    (hl : 72*i ≤ n) (hr : n < 72*(i+1)) :
    drift u v n ≤ level u v s (i+1)+63 ∧
    level u v s i ≤ drift u v n+81 := by
  have hs := rising h hi (Nat.le_succ i)
  have := change h.row hl
  have := change h.row (Nat.le_of_lt hr)
  have := h.small (72*i)
  have := h.small (72*(i+1))
  unfold level at hs ⊢
  rw [Nat.mul_succ] at *
  omega

private theorem bound (h : Profile u v s) (hab : a ≤ b) :
    drift u v a ≤ drift u v b+144 := by
  by_cases small : b < 144
  · have := early_bounds h.row (n := a) (by omega)
    have := early_bounds h.row (n := b) (by omega)
    omega
  obtain ⟨_,right⟩ := caps h (i := b/72) (n := b) (by omega) (by omega) (by omega)
  by_cases low : a < 144
  · have := early_bounds h.row (n := a) (by omega)
    have hs := rising h (Nat.le_refl 2) (show 2 ≤ b/72 by omega)
    have hcut : 58 ≤ level u v s 2 := by
      unfold level
      rw [show 72*2=144 by decide,first_cut h.row]
      omega
    omega
  obtain ⟨left,_⟩ := caps h (i := a/72) (n := a) (by omega) (by omega) (by omega)
  by_cases different : a/72+1 ≤ b/72
  · have := rising h (by omega : 2 ≤ a/72+1) different
    omega
  let t := 72*(a/72)
  have ht : t ≤ a ∧ b ≤ t+72 := by unfold t;omega
  have hc := change h.row ht.1
  have hd := change h.row ht.2
  have hg := change h.row hab
  have hs := rising h (by omega : 2 ≤ a/72) (Nat.le_succ _)
  have hu := h.small (72*(a/72+1))
  unfold level at hs
  rw [Nat.mul_succ 72] at hs hu
  unfold t at *
  omega

/-- The bound applies even to intervals starting before heap 144. -/
theorem Profile.lower (h : Profile u v s) (a n : Nat) :
    3*n ≤ 10*count u v a n + 144 := by
  have h₁ := bound h (Nat.le_add_right a n)
  have h₂ := total_add (mark u v) 0 a n
  rw [Nat.zero_add] at h₂
  unfold drift count at h₁
  unfold count
  omega

end IMark.Long.Floor
