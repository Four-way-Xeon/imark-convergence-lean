import IMark.Research.FiniteRules

/-!
# Integer lifting on an interval

Lift the classes of consecutive marked pairs to an integer walk X,
using the representative in [−2,2] for each increment. In the part
of the interval where both projected rows are covered, the nearest
multiples of five to

* 2 X(n) + X(⌊n/2⌋),
* 2 X(n) − X(⌊n/3⌋)

are constant. Their values are fixed by their common starting point
`3*N+70`. A one-sided tail of the centred walk of sufficient finite
length would contradict a local test at a multiple of thirty.
-/

namespace IMark.Long.Rank.Phase
open Lift

variable {P : Nat → Prop} {n m a g h N M s u : Nat} {mul bias : Int}

section Walk
variable [DecidablePred P]

def last (P : Nat → Prop) [DecidablePred P] : Nat → Nat
  | 0 => 0
  | n+1 => if P (n+1) then n+1 else last P n

private theorem last_le (P : Nat → Prop) [DecidablePred P] (n : Nat) : last P n ≤ n := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ n ih => rw [last]; split <;> omega

theorem last_pair (e : P n) : last P n = n := by
  cases n with
  | zero => rfl
  | succ n => rw [last, ite_eq_left e]

private theorem last_hit (P : Nat → Prop) [DecidablePred P] (n : Nat) : last P n = 0 ∨ P (last P n) := by
  induction n with
  | zero => exact Or.inl rfl
  | succ n ih =>
    rw [last]
    split
    · exact Or.inr (by assumption)
    · exact ih

private theorem below_last (e : P m) (hn : m ≤ n) : m ≤ last P n := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [last]
    split
    · omega
    · rename_i h
      exact ih (by have : m ≠ n+1 := fun he => h (he ▸ e); omega)

theorem Recent.last_eq (h : Recent P n g) (hn : 20 ≤ n) :
    last P (n-1) = n-g := by
  have hp := h.pos
  have hlo := below_last h.hit (show n-g ≤ n-1 by omega)
  have hhi := last_le (P := P) (n-1)
  by_cases he : n-g < last P (n-1)
  · rcases last_hit (P := P) (n-1) with hz | hz
    · omega
    exact False.elim (h.clear (n-last P (n-1)) (by omega) (by omega)
      (by rwa [show n-(n-last P (n-1)) = last P (n-1) by omega]))
  omega

def walk (P : Nat → Prop) [DecidablePred P] (mul bias : Int) : Nat → Int
  | 0 => bias
  | n+1 => walk P mul bias n +
      if P (n+1) then bal (mul * ((n+1 : Nat) - (last P n : Int))) else 0

theorem congruent (n : Nat) :
    walk P mul bias n % 5 = (mul * (last P n : Int) + bias) % 5 := by
  induction n with
  | zero => simp [walk, last]
  | succ n ih =>
    rw [walk, last]
    split
    · rw [Int.mul_sub, bal]
      omega
    · simpa using ih

private theorem jump_at (hp : Recent P n g) (hn : 20 ≤ n) :
    walk P mul bias n = walk P mul bias (n-1) +
      if P n then bal (mul*g) else 0 := by
  have h := hp.last_eq hn
  have hg := hp.le
  cases n with
  | zero => omega
  | succ n =>
    rw [walk]
    simp only [Nat.add_sub_cancel] at h ⊢
    rw [h, show ((n+1 : Nat) : Int) - ((n+1-g : Nat) : Int) = (g : Int) by omega]

theorem Band.neighbor (rules : Band P u mul bias N M) (hn : 20+N ≤ n) (hu : n+1 ≤ M) :
    -1 ≤ walk P mul bias (n+1) - walk P mul bias n ∧
    walk P mul bias (n+1) - walk P mul bias n ≤ 1 := by
  obtain ⟨g, hg⟩ := rules.gap (n+1) (by omega) hu
  rw [jump_at hg (by omega), Nat.add_sub_cancel]
  split
  · have := rules.jump _ _ (by omega) hu hg (by assumption)
    omega
  · omega

def combination (P : Nat → Prop) [DecidablePred P] (mul bias : Int) (s n : Nat) :=
  2 * walk P mul bias n + sign s * walk P mul bias (n/base s)

private theorem old_eq (hm : mul = 1 ∨ mul = 2) (hs : s = 2 ∨ s = 4)
    (hn : 70 ≤ n) (hg : Recent P n g) (hh : Recent P ((n-1)/base s+1) h) :
    bal (combination P mul bias s (n-1)) = old mul bias s (n%base s) g h := by
  have hd : base s = 2 ∨ base s = 3 := by unfold base; split <;> simp
  have hg' := hg.le
  have hh' := hh.le
  have hp := congruent (P := P) (mul := mul) (bias := bias) (n-1)
  have hq := congruent (P := P) (mul := mul) (bias := bias) ((n-1)/base s)
  rw [hg.last_eq (by omega)] at hp
  have hz := hh.last_eq (by rcases hd with hd|hd <;> rw [hd] <;> omega)
  rw [Nat.add_sub_cancel] at hz
  rw [hz] at hq
  unfold combination old bal off
  rcases hs with rfl | rfl <;> rcases hm with rfl | rfl <;>
    simp only [base, sign, show ¬ 4 ≤ 3 by decide, show 2 ≤ 3 by decide,
      ↓reduceIte, Int.one_mul] at * <;> split <;> omega

private theorem constant_step (rules : Band P u mul bias N M)
    (hm : mul = 1 ∨ mul = 2) (hp : ∀ m, P m → value u (5-u) m = 0)
    (hs : s = 2 ∨ s = 4) (hn : 3*N+70 ≤ n) (hu : n ≤ M) :
    (combination P mul bias s n + 2)/5 =
      (combination P mul bias s (n-1) + 2)/5 := by
  have hd : base s = 2 ∨ base s = 3 := by unfold base; split <;> simp
  have lo : 20 + N ≤ (n-1)/base s+1 := by
    rcases hd with h|h <;> rw [h] <;> omega
  obtain ⟨g,hg⟩ := rules.gap n (by omega) hu
  obtain ⟨h,hh⟩ := rules.gap ((n-1)/base s+1) (by omega)
    (by rcases hd with h | h <;> rw [h] <;> omega)
  have hmain := jump_at (mul := mul) (bias := bias) hg (by omega)
  have hparent := jump_at (mul := mul) (bias := bias) hh (by omega)
  have same : small (bal (combination P mul bias s (n-1)) +
      (combination P mul bias s n - combination P mul bias s (n-1))) := by
    rw [old_eq hm hs (by omega) hg hh]
    by_cases hx : P n
    · have hghost : walk P mul bias (n/base s) = walk P mul bias ((n-1)/base s) := by
        by_cases he : base s ∣ n
        · have he' : (n-1)/base s+1 = n/base s := by
            rcases hd with hd | hd <;> rw [hd] at he ⊢ <;> omega
          have hno : ¬ P (n/base s) := by
            intro h0
            apply Tracks.quotient_ne hd
              (by rcases hd with hd | hd <;> rw [hd] <;> omega) _ (hp _ h0)
            rw [Nat.mul_div_cancel' he]; exact hp n hx
          rw [Nat.add_sub_cancel, he', ite_eq_right hno, Int.add_zero] at hparent
          exact hparent
        rw [show n/base s = (n-1)/base s by
          rcases hd with hd | hd <;> rw [hd] at he ⊢ <;> omega]
      have ht : topStep s = true := by rcases hs with rfl|rfl <;> rfl
      have hc := rules.link s n g h (by omega) (by omega) hu hg hh (by rw [ite_eq_left ht]; exact hx)
      rw [change, ite_eq_left ht] at hc
      unfold combination
      rw [hghost, hmain, ite_eq_left hx]
      unfold small at hc ⊢
      omega
    · rw [ite_eq_right hx, Int.add_zero] at hmain
      by_cases he : base s ∣ n
      · have he' : (n-1)/base s+1 = n/base s := by
          rcases hd with hd | hd <;> rw [hd] at he ⊢ <;> omega
        rw [Nat.add_sub_cancel, he'] at hparent
        by_cases ht : P (n/base s)
        · have hb : base (s+1) = base s := by rcases hs with rfl|rfl <;> rfl
          have ha : sign (s+1) = sign s := by rcases hs with rfl|rfl <;> rfl
          have hf : ¬ topStep (s+1) = true := by rcases hs with rfl|rfl <;> decide
          have hc := rules.link (s+1) n g h (by omega) (by omega) hu hg
            (by rwa [hb]) (by rw [ite_eq_right hf, hb]; exact ⟨he,ht⟩)
          rw [old, change, ite_eq_right hf, hb, ha] at hc
          unfold combination old
          rw [hmain, hparent, ite_eq_left ht,
            Int.mul_add (sign s) (walk P mul bias ((n-1)/base s)) _]
          unfold small at hc ⊢
          omega
        · rw [ite_eq_right ht, Int.add_zero] at hparent
          unfold combination
          rw [hmain, hparent]
          unfold small old bal
          omega
      · have eq : n/base s = (n-1)/base s := by
          rcases hd with hd | hd <;> rw [hd] at he ⊢ <;> omega
        unfold combination
        rw [hmain, eq]
        unfold small old bal
        omega
  unfold small bal at same
  omega

theorem Band.offset (rules : Band P u mul bias N M)
    (hm : mul = 1 ∨ mul = 2) (hp : ∀ m, P m → value u (5-u) m = 0)
    (s : Nat) (hs : s = 2 ∨ s = 4) :
    ∀ n, 3*N+70 ≤ n → n ≤ M →
      small (combination P mul bias s n -
        5*((combination P mul bias s (3*N+70)+2)/5)) := by
  let C := combination P mul bias s
  let a := 3*N+70
  have h (n : Nat) (hn : a ≤ n) (hu : n ≤ M) : (C n+2)/5 = (C a+2)/5 := by
    induction n with
    | zero => unfold a at hn; omega
    | succ n ih =>
      by_cases he : n+1 = a
      · rw [he]
      have hprev := ih (by omega) (by omega)
      exact (constant_step rules hm hp hs hn hu).trans hprev
  intro n hn hu
  change small (C n - 5 * ((C a+2)/5))
  rw [← h n hn hu]
  change small (C n - 5 * ((C n+2)/5))
  unfold small
  omega

theorem Band.halfplane_at {T : Nat} (rules : Band P u mul bias N T) (hm : mul = 1 ∨ mul = 2)
    (B : Int) (s : Nat) (hs : s = 7 ∨ s = 8) (M : Nat)
    (ht : 3*(M+N+100)+42 ≤ T)
    (hy : ∀ n, M ≤ n → n ≤ T →
      if s = 7 then 1 ≤ walk P mul bias n - 5*B ∧ walk P mul bias n - 5*B ≤ 2
      else -2 ≤ walk P mul bias n - 5*B ∧ walk P mul bias n - 5*B ≤ -1) :
    False := by
  let n := 30*((M+N+60)/10)
  obtain ⟨r,i,hr,hi,hit,fail⟩ := rules.side n s (by unfold n; omega) (by unfold n; omega) hs (by unfold n; omega)
  let m := n/den r+i-42
  have len : M ≤ m := by
    unfold rootRow at hr
    rcases hr with rfl|rfl|rfl <;> unfold m n <;> simp only [den] <;> omega
  have div : m%5 = (i+3)%5 := by
    unfold rootRow at hr
    rcases hr with rfl|rfl|rfl <;> unfold m n <;> simp only [den] <;> omega
  have hp := congruent (P := P) (mul := mul) (bias := bias) m
  rw [last_pair (show P m from hit)] at hp
  have upper : m ≤ T := by
    have hd := Nat.div_le_self n (den r)
    unfold m
    unfold n at *
    omega
  have hw := hy m len upper
  apply fail
  unfold zone
  dsimp only
  rcases hm with rfl|rfl <;> split at hw <;> split <;> omega

theorem Band.halfplane {T : Nat} (rules : Band P u mul bias N T) (hm : mul = 1 ∨ mul = 2)
    (B : Int) (s : Nat) (hs : s = 7 ∨ s = 8) (M : Nat)
    (ht : 30*(M+N+100)+42 ≤ T)
    (hy : ∀ n, M ≤ n → n ≤ T →
      if s = 7 then 1 ≤ walk P mul bias n - 5*B ∧ walk P mul bias n - 5*B ≤ 2
      else -2 ≤ walk P mul bias n - 5*B ∧ walk P mul bias n - 5*B ≤ -1) :
    False :=
  rules.halfplane_at hm B s hs M (by omega) hy

end Walk

end IMark.Long.Rank.Phase
