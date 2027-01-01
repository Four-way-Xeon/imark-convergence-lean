import IMark.Research.RayExitGateBook
import IMark.Research.RayExitLabel

/-!
# Stronger endpoint shapes and compulsory gates

The odd case must use a legal division at P−1. The even case needs
two earlier intrinsic exceptions, at P/4 and (P−4)/3 simultaneously.
All conclusions concern the unedited first game.
-/

namespace IMark.Long.Rank.Phase14.Exit

open IMark.Long.Tracks Gate
variable {P x : Nat}

namespace Gate

private theorem off {d r a b : Nat} (q : Reject d r a b true) (h : Last P)
    (pos : 0 < d) (lo : d ≤ P) (rem : P%d=r) (eq : a*(P/d-1)+b=x) : ¬ Z x := by
  have n := q.at h pos lo rem
  rwa [eq,ite_eq_left rfl] at n

private theorem on {d r a b : Nat} (q : Reject d r a b false) (h : Last P)
    (pos : 0 < d) (lo : d ≤ P) (rem : P%d=r) (eq : a*(P/d-1)+b=x) : Z x := by
  have n := q.at h pos lo rem
  rw [eq,ite_eq_right (by decide : ¬ false=true)] at n
  exact Classical.byContradiction n

end Gate

private theorem odd_near (h : Last P) (odd : P%10=7) :
    ¬Z (P-2) ∧ ¬Z (P-5) ∧ ¬Z (P-7) := by
  have := h.large
  rcases (by omega : P%30=7 ∨ P%30=17 ∨ P%30=27) with r|r|r
  · exact ⟨Gate.off sevenTwo h (by decide) (by omega) r (by omega),
      Gate.off sevenFive h (by decide) (by omega) r (by omega),
      Gate.off sevenSeven h (by decide) (by omega) r (by omega)⟩
  · exact ⟨Gate.off seventeenTwo h (by decide) (by omega) r (by omega),
      Gate.off seventeenFive h (by decide) (by omega) r (by omega),
      Gate.off seventeenSeven h (by decide) (by omega) r (by omega)⟩
  · exact ⟨Gate.off twentySevenTwo h (by decide) (by omega) r (by omega),
      Gate.off twentySevenFive h (by decide) (by omega) r (by omega),
      Gate.off twentySevenSeven h (by decide) (by omega) r (by omega)⟩

theorem Last.refined (h : Last P) :
    (P%10=7 ∧ P%90≠57) ∨ P%120=28 := by
  have := h.large
  have n : P%90≠57 := fun r => Gate.off no57 h (by decide) (by omega) r (by omega) h.hit.1
  have m : P%60≠58 := fun r => Gate.off no58 h (by decide) (by omega) r (by omega) h.hit.1
  have q : P%120≠88 := fun r => Gate.off no88 h (by decide) (by omega) r (by omega) h.hit.1
  have := h.shape
  omega

/-- Neither subtraction accounts for the nonzero immediately before
an odd terminal mirror. At least one exact quotient is a loss. -/
theorem Last.odd_source (h : Last P) (odd : P%10=7) :
    Z ((P-1)/2) ∨ (3 ∣ P-1 ∧ Bad ((P-1)/3)) := by
  have := h.large
  obtain ⟨two,five,_⟩ := odd_near h odd
  have ne := sub_u_ne (by decide : 0 < 1) (by omega) h.hit.1
  have g := gate_of_ne (by decide : 0 < 1) (by decide : 1 < 4) (m := P-1) (by omega) ne
    (by rwa [show P-1-4=P-5 by omega]) (by rwa [show P-1-1=P-2 by omega])
  rcases gate_cases g with ⟨_,z⟩|⟨d,z⟩
  · exact .inl z
  exact .inr ⟨d,z,by omega⟩

theorem Last.odd_alternatives (h : Last P) (odd : P%10=7) :
    Bad ((P-1)/2) ∨ (3 ∣ P-1 ∧ Bad ((P-1)/3)) ∨
      (P%20=7 ∧ Label ((P+3)/10)) := by
  have := h.large
  rcases h.odd_source odd with half|third
  · by_cases e : P%20=7
    · refine .inr (.inr ⟨e,(h.clear.label (by omega)).mpr ⟨by omega,?_⟩⟩)
      unfold Tail.event
      rwa [show 5*((P+3)/10)-2=(P-1)/2 by omega]
    exact .inl ⟨half,by omega⟩
  exact .inr (.inl third)

/-- Two distinct compulsory witnesses. The quarter is an odd mirror.
The other position is an even event. -/
theorem Last.even_sources (h : Last P) (even : P%30=28) :
    P%120=28 ∧ Bad (P/4) ∧ Bad ((P-4)/3) ∧ P/4 < (P-4)/3 := by
  have := h.large
  have r : P%120=28 := by have := h.refined; omega
  exact ⟨r,⟨on quarter h (by decide) (by omega) r (by omega),by omega⟩,
    ⟨on Gate.third h (by decide) (by omega) r (by omega),by omega⟩,by omega⟩

/-- There are at least eight consecutive nonexceptions immediately
before the final intrinsic exception. -/
theorem Last.isolated (h : Last P) (lt : x < P) (near : P ≤ x+8) : ¬ Bad x := by
  have := h.large
  rintro ⟨z,m⟩
  rcases h.refined with ⟨o,_⟩|r
  · obtain ⟨two,five,seven⟩ := odd_near h o
    rcases (by omega : x=P-2 ∨ x=P-5 ∨ x=P-7) with e|e|e
    · exact two (e ▸ z)
    · exact five (e ▸ z)
    exact seven (e ▸ z)
  rcases (by omega : x=P-1 ∨ x=P-3 ∨ x=P-6 ∨ x=P-8) with e|e|e|e
  · exact sub_u_ne (by decide : 0 < 1) (by omega) h.hit.1 (e ▸ z)
  · exact Gate.off evenThree h (by decide) (by omega) r (by omega) z
  · exact Gate.off evenSix h (by decide) (by omega) r (by omega) z
  exact Gate.off evenEight h (by decide) (by omega) r (by omega) z

private theorem previous (e : ∃ x, x < P ∧ Bad x) :
    ∃ Q, Q < P ∧ Bad Q ∧ (∀ x, Q < x → x < P → ¬ Bad x) := by
  induction P with
  | zero => obtain ⟨_,lo,_⟩ := e; omega
  | succ P ih =>
    by_cases b : Bad P
    · exact ⟨P,by omega,b,fun _ _ _ => by omega⟩
    obtain ⟨x,lt,hit⟩ := e
    have ne : x≠P := fun eq => b (eq ▸ hit)
    obtain ⟨Q,l,q,gap⟩ := ih ⟨x,by omega,hit⟩
    refine ⟨Q,by omega,q,?_⟩
    intro y a c
    by_cases r : y=P
    · exact r.symm ▸ b
    exact gap y a (by omega)

/-- The last two intrinsic exceptions have a gap of at least nine.
At a genuine endpoint the factor-four part of the test cannot occur. -/
theorem Last.penultimate (h : Last P) :
    ∃ Q, Bad Q ∧ Q+9 ≤ P ∧ P ≤ 3*Q+4 ∧
      (∀ x, Q < x → x < P → ¬Bad x) := by
  have := h.large
  obtain ⟨y,lo,b,_⟩ := Prior.earlier (by omega) h.hit
  obtain ⟨Q,lt,q,gap⟩ := previous ⟨y,lo,b⟩
  have sep : Q+9 ≤ P := Nat.le_of_not_gt fun n => h.isolated lt (by omega) q
  have test := (first_probe h.hit lt gap).2
  have := h.shape
  unfold Probe at test
  exact ⟨Q,q,sep,by omega,gap⟩

end IMark.Long.Rank.Phase14.Exit
