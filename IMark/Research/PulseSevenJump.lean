import IMark.Research.PulseSevenStair

/-!
# A complete staircase forced by every seven-loss run

Write A = 6*(n-9) = T-59, where T is the first sampled heap. For
eighty consecutive starts the absolute settling time takes just five
values. The longest wait in this interval is exactly 68 at A.
-/

namespace IMark.Long.Pulse.Sixth.Seven

open ResidueHits Sparse

open Stair
variable {n a : Nat}

private theorem large (r : Run 2 n 7 true) : 1986≤anchor n := by
  have e := seven23_residue r
  unfold anchor
  omega

private theorem bars (r : Run 2 n 7 true) (s : a+1=anchor n ∨ a=anchor n+65 ∨ a=anchor n+77) :
    At a (a+3) := by
  have h := large r
  apply blocked (by omega)
  intro j hj
  have q : ∀ i ∈ [2,3,4,68,69,70,80,81,82], gates.testBit i=true := by decide +kernel
  suffices z : a+3+j-anchor n ∈ [2,3,4,68,69,70,80,81,82] by
    have l := (forced r _ (by omega)).mp (q _ z)
    rw [Nat.add_sub_cancel' (by omega : anchor n≤a+3+j)] at l
    exact l
  simp only [List.mem_cons,List.not_mem_nil,or_false]
  omega

theorem start0 (r : Run 2 n 7 true) :
    At (anchor n+0) (anchor n+68) ∧ Echo (anchor n+0) 68 true := by
  have h := large r
  rw [show anchor n+68=anchor n+0+68 by omega]
  exact trace (by omega) (shift r (by decide))
    [0x31886230c6218c620,0x31886230c6218c621,0x31886230c6218c622,0x31886230c6218c623,
     0xc6230862318c63184,0xc6230862318c63185,0xc6230862318c63186,0xc6230862318c63187] (by decide +kernel)

theorem start66 (r : Run 2 n 7 true) :
    At (anchor n+66) (anchor n+79) ∧ Echo (anchor n+66) 13 true := by
  have h := large r
  rw [show anchor n+79=anchor n+66+13 by omega]
  exact trace (by omega) (shift r (by decide))
    [0xc60,0xc61,0xc62,0xc63,
     0x18c4,0x18c5,0x18c6,0x18c7] (by decide +kernel)

theorem start67 (r : Run 2 n 7 true) :
    At (anchor n+67) (anchor n+80) ∧ Echo (anchor n+67) 13 true := by
  have h := large r
  rw [show anchor n+80=anchor n+67+13 by omega]
  exact trace (by omega) (shift r (by decide))
    [0x630,0x631,0xc62,0xc63,
     0x18c4,0x18c5,0x18c6,0x18c7] (by decide +kernel)

theorem start78 (r : Run 2 n 7 true) :
    At (anchor n+78) (anchor n+89) ∧ Echo (anchor n+78) 11 false := by
  have h := large r
  rw [show anchor n+89=anchor n+78+11 by omega]
  exact trace (by omega) (shift r (by decide))
    [0xc60,0xc61,0xc62,0xc63,
     0x8c4,0x8c5,0x8c6,0x8c7] (by decide +kernel)

/-- Moving the starting window one heap forward increases the sharp
waiting time from three to sixty-eight. -/
theorem jump (r : Run 2 n 7 true) (c : Nat) :
    (LocalBound 2 3 (anchor n-1) c ↔ 3≤c) ∧ (LocalBound 2 3 (anchor n) c ↔ 68≤c) := by
  have h := large r
  have early := bars (a:=anchor n-1) r (.inl (by omega)) c
  have late := (start0 r).1 c
  simp only [Nat.add_zero] at late
  exact ⟨early.trans (by omega),late.trans (by omega)⟩

theorem staircase (r : Run 2 n 7 true) :
    At (anchor n-1) (anchor n+2) ∧
    (∀ a, anchor n≤a → a≤anchor n+65 → At a (anchor n+68)) ∧
    At (anchor n+66) (anchor n+79) ∧
    (∀ a, anchor n+67≤a → a≤anchor n+77 → At a (anchor n+80)) ∧
    At (anchor n+78) (anchor n+89) := by
  have h := large r
  refine ⟨?_,?_,(start66 r).1,?_,(start78 r).1⟩
  · rw [show anchor n+2=anchor n-1+3 by omega]
    exact bars r (.inl (by omega))
  · intro a lo hi
    exact interval (start0 r).1 (bars r (.inr (.inl rfl))) lo hi (by omega)
  intro a lo hi
  exact interval (start67 r).1 (bars r (.inr (.inr rfl))) lo hi (by omega)

theorem echo (r : Run 2 n 7 true) (f : Nat → Nat) (hf : Follows 2 3 (anchor n) f) :
    (f (anchor n+67)=0 ↔ f (anchor n+2)=0) ∧ value 2 3 (anchor n+67) ≠ 0 := by
  have h := large r
  have eq := (start0 r).2
  simp only [Nat.add_zero] at eq
  have link (g : Nat → Nat) (hg : Follows 2 3 (anchor n) g) :
      g (anchor n+67)=0 ↔ g (anchor n+2)=0 := by
    simpa using eq _ hg
  refine ⟨link f hf,?_⟩
  rw [ne_eq,link _ (real_follows (by decide) (by decide) _),
    Tracks.real_zero_iff (by decide) (by decide) (by omega)]
  have g := (forced r 2 (by decide)).mp (by decide +kernel)
  simp [g]

end IMark.Long.Pulse.Sixth.Seven
