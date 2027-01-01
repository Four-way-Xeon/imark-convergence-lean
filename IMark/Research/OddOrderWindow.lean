import IMark.Research.OddOrderSilent

/-!
# A finite reset test for outcome agreement at one start

One reset ahead of each relevant residue suffices. The other
odd cells in the top chain have a zero division input. The even
cells then agree by one further subtraction. Lower chains use
the existing uniform synchronization theorem.
-/

namespace IMark.Long.OddOrder
open Tracks Sparse ThirdLayers
variable {A x y j B a b n k : Nat} {f h : Nat → Nat}

def Window (A x y b k : Nat) :=
  ∀ r, b ≤ r → r < b+(x+y) → r%6=3 → ∃ i ≤ k, Reset A x y (r+i*(x+y))

def offset (A x y j : Nat) := ThirdLayers.start (A*x) (A*y) (j+1)+3*y+1

def cost (A x y j k : Nat) := A*(offset A x y j + k*(x+y)+y)

namespace Pair

theorem after (g : Pair A x y j) (p : Prior A x y B)
    (hf : Follows (A*x) (A*y) a f) (hh : Follows (A*x) (A*y) a h)
    (large : B+2*y ≤ b) (late : a+3*(A*y) ≤ A*b)
    (row : b%6=3) (hit : Reset A x y b) (i : Nat) :
    f (A*(b+i*(x+y))) = 0 ↔ h (A*(b+i*(x+y))) = 0 := by
  have := g.facts
  induction i with
  | zero =>
    rw [Nat.zero_mul,Nat.add_zero,g.row p hf large late row,g.row p hh large late row]
    unfold Reset at hit
    grind
  | succ i ih =>
    have e : 6 ∣ (i+1)*(x+y) := Nat.dvd_mul_left_of_dvd (by omega) _
    have r : (b+(i+1)*(x+y))%6=3 := by omega
    have l := Nat.le_trans late (Nat.mul_le_mul_left A
      (show b ≤ b+(i+1)*(x+y) by omega))
    rw [g.row p hf (by omega) l r,g.row p hh (by omega) l r,
      show b+(i+1)*(x+y)-(x+y)=b+i*(x+y) by rw [Nat.succ_mul]; omega]
    exact and_congr_right fun _ => or_congr ih Iff.rfl

private theorem rows (g : Pair A x y j) (p : Prior A x y B)
    (hf : Follows (A*x) (A*y) a f) (hh : Follows (A*x) (A*y) a h)
    (large : B+2*y ≤ b) (late : a+3*(A*y) ≤ A*b)
    (w : Window A x y b k) (size : b+k*(x+y) ≤ n) (row : n%6=3) :
    f (A*n) = 0 ↔ h (A*n) = 0 := by
  have := g.facts
  let r := b+(n-b)%(x+y)
  let q := (n-b)/(x+y)
  have pos : 0<x+y := by omega
  have less : r<b+(x+y) := by
    have := Nat.mod_lt (n-b) pos
    unfold r
    omega
  have l : b≤r := by unfold r; omega
  have eq : n=r+q*(x+y) := by
    unfold q r
    rw [Nat.mul_comm ((n-b)/(x+y))]
    have := Nat.div_add_mod (n-b) (x+y)
    omega
  have div : 6 ∣ q*(x+y) := Nat.dvd_mul_left_of_dvd (by omega) _
  have qr : k ≤ q := (Nat.le_div_iff_mul_le pos).mpr (by omega)
  obtain ⟨i,d,hit⟩ := w r l less (by omega)
  have r' : 6 ∣ i*(x+y) := Nat.dvd_mul_left_of_dvd (by omega) _
  have hp := g.after p hf hh (by omega)
    (Nat.le_trans late (Nat.mul_le_mul_left A (show b ≤ r+i*(x+y) by omega)))
    (by omega) hit (q-i)
  rwa [Nat.sub_mul,show r+i*(x+y)+(q*(x+y)-i*(x+y))=n by
    have := Nat.mul_le_mul_right (x+y) (Nat.le_trans d qr)
    omega] at hp

private theorem top (g : Pair A x y j) (p : Prior A x y B)
    (hf : Follows (A*x) (A*y) a f) (hh : Follows (A*x) (A*y) a h)
    (large : B+2*y ≤ b) (late : a+3*(A*y) ≤ A*b)
    (w : Window A x y b k) (size : b+k*(x+y)+y ≤ n) :
    f (A*n) = 0 ↔ h (A*n) = 0 := by
  have := g.facts
  have odd (r : Nat) (big : b+k*(x+y) ≤ r) (o : ¬2 ∣ r) :
      f (A*r) = 0 ↔ h (A*r) = 0 := by
    by_cases d : 3 ∣ r
    · exact g.rows p hf hh large late w big (by omega)
    have l : a+A*y ≤ A*r :=
      Nat.le_trans (Nat.le_trans (by omega) late)
        (Nat.mul_le_mul_left A (by omega))
    exact iff_of_false (fun z => o (((g.update p hf (by omega) l).mp z).2.2.2.2 d))
      (fun z => o (((g.update p hh (by omega) l).mp z).2.2.2.2 d))
  by_cases e : 2 ∣ n
  · have l : a+A*y ≤ A*n :=
      Nat.le_trans (Nat.le_trans (by omega) late)
        (Nat.mul_le_mul_left A (by omega))
    rw [g.update p hf (by omega) l,g.update p hh (by omega) l]
    simp only [ne_eq,odd (n-x) (by omega) (by omega),odd (n-y) (by omega) (by omega)]
  exact odd n (by omega) e

theorem local_bound (g : Pair A x y j) (w : Window A x y (a/A+offset A x y j) k) :
    LocalBound (A*x) (A*y) a (cost A x y j k) := by
  intro f h hf hh m large
  have := g.facts
  unfold cost at large
  by_cases d : A ∣ m
  · obtain ⟨n,rfl⟩ := d
    have div := Nat.div_add_mod a A
    have rem := Nat.mod_lt a g.size
    apply g.top g.prior hf.1 hh.1 _ _ w
    · apply Nat.le_of_mul_le_mul_left _ g.size
      rw [Nat.add_assoc (a/A),Nat.add_assoc (a/A),Nat.mul_add A (a/A)]
      omega
    · apply Nat.le_trans _ (Nat.le_add_left _ (a/A))
      unfold offset
      omega
    unfold offset
    rw [Nat.mul_add A (a/A),Nat.mul_add A _ 1,Nat.mul_add A _ (3*y),Nat.mul_left_comm A 3,
      Nat.mul_one]
    omega
  have off : ¬3^(j+1) ∣ m := by rwa [← g.power]
  have lo : a+ThirdLayers.start (A*x) (A*y) (j+1)+4*(A*y) ≤ m := by
    unfold offset at large
    have q := Nat.le_mul_of_pos_left (ThirdLayers.start (A*x) (A*y) (j+1)) g.size
    simp only [Nat.mul_add,Nat.mul_left_comm A 3] at large
    omega
  have l : 3^(j+1) ∣ A*x := by rw [← g.power]; exact Nat.dvd_mul_right _ _
  have r : 3^(j+1) ∣ A*y := by rw [← g.power]; exact Nat.dvd_mul_right _ _
  rw [outside g.same l r hf.1 off lo,outside g.same l r hh.1 off lo]

end Pair
end IMark.Long.OddOrder
