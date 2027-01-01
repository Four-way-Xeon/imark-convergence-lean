import IMark.Research.CongruenceErrors

/-!
# Positive infinite families with subtraction three

If the larger odd subtraction is divisible by three, the odd heaps
outside multiples of three are losing and the even ones are winning.
The general mask propagation theorem starts from this information
alone. The checks below cover *all* heaps and starting positions for
each subtraction in a congruence class.
-/

namespace IMark.Long.Planes.Triple

open Tracks IMark.Bits

variable {u w v r s n z B : Nat}

theorem parity (hv : 3 < v) (odd : v%2 = 1) (d : 3 ∣ v) (unit : ¬3 ∣ n) :
    value 3 v n = 0 ↔ ¬2 ∣ n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    constructor
    · intro z e
      by_cases h : 3 ≤ n
      · exact sub_u_ne (by decide) h z ((ih (n-3) (by omega) (by omega)).mpr (by omega))
      have eq : n = 2 := by omega
      exact quotient_ne (.inl rfl) (by decide : 0 < 1)
        (by rw [eq] at z; exact z) ((ih 1 (by omega) (by decide)).mpr (by decide))
    intro o
    rw [value_eq,mex_eq_zero_iff]
    intro z
    obtain ⟨q,hq,m⟩ := List.mem_map.mp z
    have lt := smaller hq
    have div : q ∉ divisions [2,3] n := by
      intro e
      obtain ⟨k,hk,_,_,a,_⟩ := mem_divisions.mp e
      simp at hk
      rcases hk with rfl|rfl <;> omega
    have options : (v ≤ n ∧ q = n-v) ∨ (3 ≤ n ∧ q = n-3) := by
      unfold moves IMark.moves at hq
      split at hq <;> split at hq <;> simp only [List.mem_cons] at hq <;> grind
    exact ((ih q lt (by omega)).mp m) (by omega)

def start (w : Nat) : Row :=
  let even := multiples w 2
  let third := multiples w 3
  let odd := flipLow w even
  fun i => if i = 0 then ⟨odd ||| third,even ||| third⟩ else ⟨even ||| third,full w⟩

theorem start_cover (cfg : Config u v w r s z)
    (par : ∀ n, B ≤ n → ¬3 ∣ n → (value u v n = 0 ↔ ¬2 ∣ n)) :
    Covers w u v z B (start w) := by
  intro n h i _
  have p := par n h
  have width := cfg.width
  have two := read_multiples width (by decide : 2 ≤ 2) cfg.two (n := z*n) |>.trans (cfg.test (.inl rfl))
  have three := read_multiples width (by decide : 2 ≤ 3) cfg.three (n := z*n) |>.trans (cfg.test (.inr rfl))
  unfold start
  split
  · simp only [Band.Holds,read_or,read_flip width,two,three]
    omega
  exact ⟨by rw [read_or,two,three]; omega,fun _ => read_full width _⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
theorem cert99 : verified 432 3 99 (start 432) 80 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
theorem cert387 : verified 432 3 387 (start 432) 80 = true := by decide +kernel

theorem family (hv : v%432 = 99 ∨ v%432 = 387) : PaperBound 3 v (80*v) := by
  have cfg : Config 3 v 432 3 (v%432) 1 :=
    ⟨by decide,by omega,by decide,by decide,by decide,by decide,by decide,rfl,by simp⟩
  have base := start_cover cfg (B := 0) (fun _ _ => parity cfg.lt (by omega) (by omega))
  apply bound cfg base (by omega) (by omega) (by decide)
  rcases hv with h|h
  · rw [h]; exact cert99
  rw [h]; exact cert387

end IMark.Long.Planes.Triple
