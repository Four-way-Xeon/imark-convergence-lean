import IMark.Research.PulseMergeAssemble

/-!
# A common pair of legal guesses for the sharpness proofs

Give every initial position the score one except for one zero. Put
that zero last on the first trajectory and penultimate on the second.
The algorithm that proposes traces and quotient data is not trusted.
-/

namespace IMark.Long.Pulse.Sixth.Merge

open ResidueHits

open Sparse

variable {u v a t k c n i x ds : Nat} {loss : Bool}

def PairAt (u n c : Nat) : Prop :=
  ∃ a f g, a+(5-u)=start n ∧ Legal u (5-u) a f ∧ Legal u (5-u) a g ∧
    (∀ i, i<5-u → f (a+i)=(if i+1=5-u then 0 else 1) ∧
      g (a+i)=(if i+2=5-u then 0 else 1)) ∧
    ¬ (f (a+c-1)=0 ↔ g (a+c-1)=0)

theorem PairAt.delay (h : PairAt u n c) (r : Run u n k loss) : Delay u k loss c := by
  obtain ⟨a,f,g,ea,hf,hg,_,e⟩ := h
  exact ⟨n,r,a,f,g,ea,hf,hg,e⟩

def seed (v x j : Nat) := ∀ i ∈ List.range v, (x.testBit i=true ↔ i+j=v)
instance (v x j : Nat) : Decidable (seed v x j) := by unfold seed;infer_instance

private theorem read (hu : 0<u) (hv : u<v) (ha : v≤a) (hd : Gates u v a c ds)
    (hx : runOK u v c ds x=true) (hi : i<c) :
    x.testBit i=true ↔ trial u v a x (a+i)=0 := by
  apply run_sound (r:=0) hu hv hd hx (trial_legal hu hv ha x).1 _ hi (Nat.zero_le _)
  intro j hj
  rw [trial,ite_eq_right (by omega),Nat.add_sub_cancel_left]
  cases x.testBit (0+j) <;> simp

private theorem init (h : seed v x t) (hi : i<v) :
    trial u v a x (a+i) = if i+t=v then 0 else 1 := by
  rw [trial,ite_eq_right (by omega),Nat.add_sub_cancel_left]
  have e := h i (List.mem_range.mpr hi)
  split
  · rw [ite_eq_left (e.mp (by assumption))]
  rw [ite_eq_right (fun z => by apply ‹¬ x.testBit i=true›;exact e.mpr z)]

theorem certify (u n a c : Nat) (data : List Line × Nat × Nat)
    (arith : (u=1 ∨ u=2) ∧ a+(5-u)=start n ∧ 6≤a ∧ 0<c)
    (s : seed (5-u) data.2.1 1 ∧ seed (5-u) data.2.2 2)
    (verified : witness u (5-u) a c data.1 data.2.1 data.2.2=true) :
    PairAt u n c := by
  rcases data with ⟨ls,x,y⟩
  let v := 5-u
  have hu : 0<u := by omega
  have hv : u<v := by unfold v;omega
  have ha : v≤a := by unfold v;omega
  change witness u v a c ls x y=true at verified
  simp only [witness,Bool.and_eq_true,bne_iff_ne] at verified
  obtain ⟨⟨⟨⟨⟨hl,h₂⟩,h₃⟩,hx⟩,hy⟩,hne⟩ := verified
  have known := incoming (by omega) (by omega)
    (checked_sound hu hv hl 0) (checked_sound hu hv hl 1) h₂ h₃
  have hd : Gates u v a c
      (signals (a-a%6) (c+a%6) (get ls 0) (get ls 1) >>> (a%6)) := by
    intro i hi
    rw [Nat.testBit_shiftRight,known _ (by omega),show a-a%6+(a%6+i)=a+i by omega]
  refine ⟨a,_,_,arith.2.1,trial_legal hu hv ha x,trial_legal hu hv ha y,
    fun i hi => ⟨init s.1 hi,init s.2 hi⟩,?_⟩
  intro e
  apply hne
  apply Bool.eq_iff_iff.mpr
  rw [read hu hv ha hd hx (by omega : c-1<c),read hu hv ha hd hy (by omega : c-1<c),
    show a+(c-1)=a+c-1 by omega]
  exact e

def Present (u n k : Nat) (z : Bool) (ls : List Line) :=
  let p := get ls 0
  checked u (5-u) ls=true ∧ ∀ j ∈ List.range k,
    p.start≤start (n+j) ∧ start (n+j)<p.start+p.size ∧
    (p.bits.testBit (start (n+j)-p.start)=true ↔ z=true)

instance (u n k : Nat) (z : Bool) (ls : List Line) : Decidable (Present u n k z ls) := by
  unfold Present;infer_instance

theorem samples (ls : List Line) (star : u=1 ∨ u=2) (cert : Present u n k loss ls) :
    Run u n k loss := by
  intro j hj
  let p := get ls 0
  obtain ⟨lo,hi,e⟩ := cert.2 j (List.mem_range.mpr hj)
  have truth : Known u (5-u) p := checked_sound (by omega) (by omega) cert.1 0
  have h := truth (start (n+j)-p.start) (by unfold p;omega)
  rw [show p.start+(start (n+j)-p.start)=start (n+j) by unfold p;omega] at h
  exact h.symm.trans e

end IMark.Long.Pulse.Sixth.Merge
