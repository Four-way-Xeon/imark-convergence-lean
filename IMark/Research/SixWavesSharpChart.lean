import IMark.Research.SixWavesSharpWindows

/-!
# Checking a short reset with five Boolean labels

The columns are zero, nonzero, one, not one, and already fixed.
Any flag may be left unset. The first five positions of every chart
are blank. The next labels must follow from earlier ones and the
true zero mask. In particular, the checker never assumes that all
initial positions are bounded, or that there are finitely many
starting states to enumerate.
-/

namespace IMark.Long.SixWaves.Sharp
local notation "G" => value 3 15

structure Chart where
  z : Nat
  h : Nat
  o : Nat
  m : Nat
  c : Nat

namespace Chart

variable {a b s n i x t : Nat} {w : Chart}

def Holds (w : Chart) (a n i : Nat) : Prop :=
  (∀ f, Follows 3 15 a f →
    (w.z.testBit i = true → f (3*n) = 0) ∧
    (w.h.testBit i = true → f (3*n) ≠ 0) ∧
    (w.o.testBit i = true → f (3*n) = 1) ∧
    (w.m.testBit i = true → f (3*n) ≠ 1)) ∧
  (w.c.testBit i = true → Fixed a n)

abbrev blocked (x n : Nat) : Prop :=
  x.testBit n = true ∨ (2 ∣ n ∧ x.testBit (3*(n/2)) = true)

abbrev Row (w : Chart) (x n i : Nat) : Prop :=
  (w.z.testBit (i+5) = true → ¬blocked x n ∧ w.h.testBit i = true ∧
    w.h.testBit (i+4) = true) ∧
  (w.h.testBit (i+5) = true → blocked x n ∨ w.z.testBit i = true ∨
    w.z.testBit (i+4) = true) ∧
  (w.o.testBit (i+5) = true → ¬2 ∣ n ∧ x.testBit n = true ∧
    w.m.testBit i = true ∧ w.m.testBit (i+4) = true) ∧
  (w.m.testBit (i+5) = true → w.z.testBit (i+5) = true ∨
    (¬3 ∣ n ∧ ((15 ≤ n ∧ n%4 = 2) ∨ (60 ≤ n ∧ n%16 = 8))) ∨
    w.o.testBit i = true ∨ w.o.testBit (i+4) = true) ∧
  (w.c.testBit (i+5) = true → w.z.testBit (i+5) = true ∨ w.o.testBit (i+5) = true ∨
    (w.c.testBit i = true ∧ w.c.testBit (i+4) = true))

private theorem step (data : Sparse.Known 3 15 ⟨0,4096,x⟩)
    (late : a+15 ≤ 3*n) (small : 3*n < 8192)
    (l : w.Holds a (n-5) i) (r : w.Holds a (n-1) (i+4))
    (ok : w.Row x n i) : w.Holds a n (i+5) := by
  have spec (j : Nat) (lt : j < 4096) : x.testBit j = true ↔ G j = 0 := by
    simpa using data j lt
  have block : blocked x n ↔ G n = 0 ∨ (2 ∣ n ∧ Z (n/2)) := by
    unfold blocked Z
    rw [spec n (by omega),spec _ (by omega)]
  have zeroed (f : Nat → Nat) (hf : Follows 3 15 a f)
      (b : w.z.testBit (i+5) = true) : f (3*n) = 0 := by
    have ⟨free,p,q⟩ := ok.1 b
    exact (scaled_update hf late).mpr ⟨(r.1 f hf).2.1 q,(l.1 f hf).2.1 p,
      fun z => free (block.mpr (.inl z)), fun e z => free (block.mpr (.inr ⟨e,z⟩))⟩
  have oneAt (f : Nat → Nat) (hf : Follows 3 15 a f)
      (b : w.o.testBit (i+5) = true) : f (3*n) = 1 := by
    have ⟨e,d,p,q⟩ := ok.2.2.1 b
    exact one hf late e ((spec n (by omega)).mp d) ((l.1 f hf).2.2.2 p)
      ((r.1 f hf).2.2.2 q)
  constructor
  · intro f hf
    refine ⟨zeroed f hf,?_,oneAt f hf,?_⟩
    · intro b z
      have ⟨u,v,y,d⟩ := (scaled_update hf late).mp z
      rcases ok.2.1 b with k|k|k
      · rcases block.mp k with hit|⟨e,hit⟩
        · exact y hit
        exact d e hit
      · exact v ((l.1 f hf).1 k)
      exact u ((r.1 f hf).1 k)
    intro b
    rcases ok.2.2.2.1 b with p|⟨d,⟨hl,e⟩|⟨hl,e⟩⟩|p|p
    · rw [zeroed f hf p]
      decide
    · exact (two_one hl d e) ▸ excludes hf late
    · exact avoid_one hf late hl d (.inr e)
    · intro y
      rw [hf _ late,show 3*n-15=3*(n-5) by omega] at y
      exact mex_not_mem _ (by rw [y,(l.1 f hf).2.2.1 p]; simp)
    intro y
    rw [hf _ late,show 3*n-3=3*(n-1) by omega] at y
    exact mex_not_mem _ (by rw [y,(r.1 f hf).2.2.1 p]; simp)
  intro b
  rcases ok.2.2.2.2 b with p|p|⟨p,q⟩
  · exact fixed 0 fun f hf => zeroed f hf p
  · exact fixed 1 fun f hf => oneAt f hf p
  exact next late (l.2 p) (r.2 q)

abbrev Blank (w : Chart) (i : Nat) : Prop :=
  w.z.testBit i = false ∧ w.h.testBit i = false ∧ w.o.testBit i = false ∧
  w.m.testBit i = false ∧ w.c.testBit i = false

abbrev Valid (w : Chart) (x s k : Nat) : Prop :=
  (∀ i : Fin 5, w.Blank i.val) ∧
  (∀ i : Fin k, w.Row x (s+i.val) i.val) ∧
  (∀ i : Fin 5, w.c.testBit (k+i.val) = true)

theorem sound {k : Nat} (data : Sparse.Known 3 15 ⟨0,4096,x⟩)
    (early : a+15 ≤ 3*s) (hi : 3*(s+k) ≤ 8192) (len : 5 ≤ k)
    (late : a+63 ≤ t) (align : t ≤ 3*(s+k-5) ∧ 3*(s+k-5) ≤ t+2)
    (ok : w.Valid x s k) : Done a t := by
  have all (j : Nat) (lt : j < k+5) : w.Holds a (s+j-5) j := by
    induction j using Nat.strongRecOn with
    | ind j ih =>
      by_cases d : j < 5
      · obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := ok.1 ⟨j,d⟩
        simp only at h₁ h₂ h₃ h₄ h₅
        simp [Holds,h₁,h₂,h₃,h₄,h₅]
      let i : Fin k := ⟨j-5,by omega⟩
      have e : j=i.val+5 := by unfold i; simp only; omega
      have l := ih i.val (by omega) (by omega)
      have r := ih (i.val+4) (by omega) (by omega)
      rw [show s+(i.val+4)-5=s+i.val-1 by omega] at r
      rw [show s+j-5=s+i.val by omega,e]
      exact step data (by omega) (by omega) l r (ok.2.1 i)
  apply finish late align
  intro n l r
  let i : Fin 5 := ⟨n-(s+k-5),by omega⟩
  have e : s+(k+i.val)-5=n := by unfold i; simp only; omega
  have eq := (all (k+i.val) (by omega)).2 (ok.2.2 i)
  rwa [e] at eq

end Chart
end IMark.Long.SixWaves.Sharp
