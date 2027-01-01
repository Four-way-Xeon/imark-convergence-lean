import IMark.Research.FifthStairRates14Tail

/-!
# The gap around the critical ray

The upper slope itself is never attained. Away from two early starts
for d=6 the signed errors avoid a whole open interval containing zero.
The two ends are attained at consecutive starts on each long step
following a y marker.
-/

namespace IMark.Driven.Fifth.Stair.First

def above (d : Nat) := 2*d-4
def below (d : Nat) := mass d-above d

def Center (d z : Nat) : Prop := z = 5*d+1 ∨ ∃ h, z = y d h+1
def Exception (d a : Nat) : Prop := d = 6 ∧ (a = 74 ∨ a = 443)

variable {d a c z h : Nat} {F : Nat → Nat}

theorem above_pos (hd : 6 ≤ d) : 0 < above d := by unfold above;omega

theorem below_pos (hd : 6 ≤ d) : 0 < below d := by
  unfold below mass above q
  omega

theorem sides (hd : 6 ≤ d) : above d+below d = mass d := by
  have := below_pos hd
  unfold below at *
  omega

private theorem prefix_line (hd : 6 ≤ d) :
    q d*(x d 0+1) = mass d*(5*d+1)+above d := by
  rw [mass_eq hd,x_zero]
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hd
  rw [q,above,show 5*(6+m)-4=26+5*m by omega,show 2*(6+m)-4=8+2*m by omega,
      show 2*(6+m)-1=11+2*m by omega]
  grind

private theorem second_line (hd : 6 ≤ d) (h : Nat) :
    q d*(x d (h+1)+1) = mass d*(y d h+1)+above d := by
  have e : offset d = p d+above d := by
    unfold offset p above
    rw [← Nat.succ_mul,show (d-1).succ=d by omega]
  rw [Nat.mul_add,Nat.mul_one,second_pair hd h,e,Nat.mul_add,Nat.mul_one]
  unfold mass
  omega

private theorem long_room (hd : 6 ≤ d) (h : Nat) :
    y d h+2+6*d+6 ≤ x d (h+1) := by
  induction h with
  | zero =>
    rw [x_step,x_zero,y_zero]
    obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hd
    grind
  | succ h ih =>
    have hi := Nat.mul_le_mul_left d (show y d h+(6*d+8) ≤ x d (h+1) by omega)
    have grow := Nat.le_mul_of_pos_left (6*d+8) (show 0 < d by omega)
    rw [Nat.mul_add] at hi
    rw [x_step d (h+1),y_step d h,Nat.mul_add,Nat.mul_add d (x d (h+1)),Nat.mul_one]
    omega

private theorem center_line (hd : 6 ≤ d) (form : Formula14 d F) (center : Center d z)
    (lo : z ≤ a) (hi : a ≤ z+1) :
    q d*(a+F a) = mass d*z+above d := by
  rcases center with rfl|⟨h,rfl⟩
  · have room : 5*d+2+6*d+6 ≤ x d 0 := by
      rw [x_zero]
      obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hd
      grind
    have val : a+F a=x d 0+1 := form.1 a (by change a+6*d+6 ≤ x d 0;omega)
    rw [val,prefix_line hd]
  have room := long_room hd h
  have sp : Span14 d (y d h) (x d (h+1)) F := (form.2 h).2
  rw [sp.2 a (by omega) (by omega),second_line hd h]

private structure GapAt (d a c : Nat) : Prop where
  outside : p d*a+above d ≤ q d*c ∨ q d*c+below d ≤ p d*a ∨ Exception d a
  plus : q d*c = p d*a+above d → Center d a
  minus : q d*c+below d = p d*a → ∃ z, Center d z ∧ a = z+1

private theorem line_iff (hd : 6 ≤ d) (eq : q d*(a+c) = mass d*z+above d) :
    (q d*c = p d*a+above d ↔ a=z) ∧
    (q d*c+below d = p d*a ↔ a=z+1) := by
  have ma : mass d*a=p d*a+q d*a := Nat.add_mul _ _ _
  have mz : mass d*(z+1)=mass d*z+mass d := Nat.mul_succ (mass d) z
  have s := sides hd
  rw [Nat.mul_add] at eq
  constructor
  · exact ⟨fun _ => Nat.mul_left_cancel (mass_pos hd) (by omega),fun h => by subst a;omega⟩
  exact ⟨fun _ => Nat.mul_left_cancel (mass_pos hd) (by omega),fun h => by subst a;omega⟩

private theorem line_gap (hd : 6 ≤ d) (center : Center d z)
    (eq : q d*(a+c) = mass d*z+above d) : GapAt d a c := by
  obtain ⟨plus,minus⟩ := line_iff hd eq
  refine ⟨?_,fun e => (plus.mp e).symm ▸ center,fun e => ⟨z,center,minus.mp e⟩⟩
  have ma : mass d*a=p d*a+q d*a := Nat.add_mul _ _ _
  rw [Nat.mul_add] at eq
  by_cases le : a ≤ z
  · have := Nat.mul_le_mul_left (mass d) le
    exact .inl (by omega)
  have s := sides hd
  have late := Nat.mul_le_mul_left (mass d) (show z+1 ≤ a by omega)
  rw [Nat.mul_succ] at late
  exact .inr (.inl (by omega))

private theorem second_short (hd : 6 ≤ d) (short : a+5*d+4 ≤ y d h)
    (val : a+c=x d (h+1)-2) : GapAt d a c := by
  have room := long_room hd h
  have e := second_line hd h
  rw [show x d (h+1)+1=a+c+3 by omega,Nat.mul_add,Nat.mul_add (q d) a] at e
  have much := Nat.mul_le_mul_left (mass d) (show a+3 ≤ y d h+1 by omega)
  rw [Nat.mul_add] at much
  have ma : mass d*a=p d*a+q d*a := Nat.add_mul _ _ _
  have pm := p_pos hd
  have extra : q d < mass d := by unfold mass;omega
  have b := below_pos hd
  have t := above_pos hd
  exact ⟨.inl (by omega),fun _ => False.elim (by omega),fun _ => False.elim (by omega)⟩

private theorem first_bound (hd : 6 ≤ d) (form : Formula14 d F)
    (lo : x d h < a+6*d+6) (hi : a+6*d+6 ≤ y d h) :
    q d*F a+deficit d*d^(h+2) ≤ p d*a+top d := by
  have sp : Span14 d (x d h) (y d h) F := (form.2 h).1
  by_cases short : a+5*d+4 ≤ x d h
  · have val := sp.1 a lo short
    have e := error_identity hd (a := a) (c := F a) (z := 0) (first_pair hd h) (by omega)
    have := Nat.mul_le_mul_left (mass d) (show x d h ≤ a+6*d+5 by omega)
    rw [Nat.mul_zero] at e
    omega
  have val := sp.2 a (by omega) hi
  have e := error_identity hd (a := a) (c := F a) (z := 3) (first_pair hd h) (by omega)
  have le := Nat.mul_le_mul_left (mass d) (show x d h+(d+2) ≤ a+6*d+5 by omega)
  rw [Nat.mul_add] at le
  have strict := wide_cost hd
  rw [Nat.mul_comm 3] at strict
  omega

private theorem large_deficit (hd : 11 ≤ d) (h : Nat) :
    top d + below d < deficit d*d^(h+2) := by
  have hd6 : 6 ≤ d := by omega
  have small : below d ≤ mass d := Nat.sub_le _ _
  have le := Nat.mul_le_mul_left (deficit d)
    (Nat.pow_le_pow_right (show 0 < d by omega) (show 2 ≤ h+2 by omega))
  have aux : top d+mass d < deficit d*d^2 := by
    have e := top_polynomial hd6
    rw [mass_eq hd6,deficit]
    obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hd
    rw [show 11+m-6=5+m by omega,show 4*(11+m)-1=43+4*m by omega,
      show 2*(11+m)-1=21+2*m by omega]
    grind
  omega

private theorem far_gap (hd : 6 ≤ d) (form : Formula14 d F)
    (lo : x d h < a+6*d+6) (hi : a+6*d+6 ≤ y d h)
    (large : top d+below d < deficit d*d^(h+2)) : GapAt d a (F a) := by
  have := first_bound hd form lo hi
  exact ⟨.inr (.inl (by omega)),fun _ => False.elim (by omega),fun _ => False.elim (by omega)⟩

private theorem small_gap
    (data : (36<a ∧ a≤44 ∧ a+c=184) ∨ (44<a ∧ a≤144 ∧ a+c=187) ∨
      (432<a ∧ a≤440 ∧ a+c=1120) ∨ (440<a ∧ a≤1080 ∧ a+c=1123)) :
    GapAt 6 a c := by
  constructor
  · change 40*a+8 ≤ 26*c ∨ 26*c+58 ≤ 40*a ∨ (6=6 ∧ (a=74 ∨ a=443))
    omega
  · change 26*c = 40*a+8 → _
    intro eq
    omega
  change 26*c+58 = 40*a → _
  intro eq
  omega

private theorem six_gap (form : Formula14 6 F)
    (lo : x 6 h < a+6*6+6) (hi : a+6*6+6 ≤ y 6 h) : GapAt 6 a (F a) := by
  have sp : Span14 6 (x 6 h) (y 6 h) F := (form.2 h).1
  by_cases early : h<2
  · apply small_gap
    by_cases zero : h=0
    · subst h
      change 78 < a+42 at lo
      change a+42 ≤ 186 at hi
      change Span14 6 78 186 F at sp
      by_cases short : a+34 ≤ 78
      · have := sp.1 a lo short
        omega
      have := sp.2 a (by omega) hi
      omega
    have one : h=1 := by omega
    subst h
    change 474 < a+42 at lo
    change a+42 ≤ 1122 at hi
    change Span14 6 474 1122 F at sp
    by_cases short : a+34 ≤ 474
    · have := sp.1 a lo short
      omega
    have := sp.2 a (by omega) hi
    omega
  apply far_gap (by decide) form lo hi
  exact Nat.lt_of_lt_of_le (by decide : top 6+below 6 < deficit 6*6^4)
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega)))

private theorem gap (hd : 6 ≤ d) (mod : d%5=1) (form : Formula14 d F) (a : Nat) :
    GapAt d a (F a) := by
  rcases cover hd a with early|⟨l,r,edge,lo,hi⟩
  · unfold wide at early
    have val : a+F a=x d 0+1 := form.1 a (by change a+6*d+6 ≤ x d 0;omega)
    exact line_gap hd (z := 5*d+1) (.inl rfl) (by rw [val,prefix_line hd])
  unfold wide at lo hi
  cases edge with
  | first h =>
    by_cases six : d=6
    · subst d
      exact six_gap form lo hi
    exact far_gap hd form lo hi (large_deficit (by omega) h)
  | second h =>
    have sp : Span14 d (y d h) (x d (h+1)) F := (form.2 h).2
    by_cases short : a+5*d+4 ≤ y d h
    · exact second_short hd short (sp.1 a lo short)
    have val := sp.2 a (by omega) hi
    exact line_gap hd (z := y d h+1) (.inr ⟨h,rfl⟩) (by rw [val,second_line hd])

/-- Exact signed errors at the only two potential exceptions. -/
theorem six_exceptions (form : Formula14 6 F) :
    26*F 74 + 22 = 40*74 ∧ 26*F 443 + 40 = 40*443 := by
  have s0 : Span14 6 78 186 F := (form.2 0).1
  have s1 : Span14 6 474 1122 F := (form.2 1).1
  have h0 := s0.2 74 (by decide) (by decide)
  have h1 := s1.2 443 (by decide) (by decide)
  omega

theorem gap_above_iff (hd : 6 ≤ d) (mod : d%5=1) (form : Formula14 d F) (a : Nat) :
    q d*F a=p d*a+above d ↔ Center d a := by
  refine ⟨(gap hd mod form a).plus,?_⟩
  intro mark
  have e := center_line hd form mark (a := a) (by omega) (by omega)
  exact (line_iff hd e).1.mpr rfl

theorem gap_below_iff (hd : 6 ≤ d) (mod : d%5=1) (form : Formula14 d F) (a : Nat) :
    q d*F a+below d=p d*a ↔ ∃ z, Center d z ∧ a=z+1 := by
  refine ⟨(gap hd mod form a).minus,?_⟩
  rintro ⟨z,mark,rfl⟩
  have e := center_line hd form mark (a := z+1) (by omega) (by omega)
  exact (line_iff hd e).2.mpr rfl

/-- The two exceptional starts lie strictly inside the limiting gap. -/
theorem gap_iff (hd : 6 ≤ d) (mod : d%5=1) (form : Formula14 d F) (a : Nat) :
    (q d*F a < p d*a+above d ∧ p d*a < q d*F a+below d) ↔ Exception d a := by
  constructor
  · intro inside
    rcases (gap hd mod form a).outside with pos|neg|exc
    · omega
    · omega
    exact exc
  rintro ⟨rfl,hit⟩
  have := six_exceptions form
  change 26*F a < 40*a+8 ∧ 40*a < 26*F a+58
  rcases hit with rfl|rfl <;> omega

theorem positive_gap (hd : 6 ≤ d) (mod : d%5=1) (form : Formula14 d F)
    (nonneg : p d*a ≤ q d*F a) : p d*a+above d ≤ q d*F a := by
  have := below_pos hd
  by_cases low : q d*F a < p d*a+above d
  · obtain ⟨rfl,hit⟩ := (gap_iff hd mod form a).mp ⟨low,by omega⟩
    have := six_exceptions form
    change 40*a ≤ 26*F a at nonneg
    exfalso
    clear low
    rcases hit with rfl|rfl <;> omega
  omega

theorem critical_never (hd : 6 ≤ d) (mod : d%5=1) (form : Formula14 d F) (a : Nat) :
    q d*F a ≠ p d*a := by
  intro eq
  have := positive_gap hd mod form (Nat.le_of_eq eq.symm)
  have := above_pos hd
  omega

/-- Every tail contains adjacent starts realizing the two endpoints
of the limiting gap. -/
theorem gap_pair (hd : 6 ≤ d) (mod : d%5=1) (form : Formula14 d F) (A : Nat) :
    ∃ a, A ≤ a ∧ q d*F a=p d*a+above d ∧ q d*F (a+1)+below d=p d*(a+1) := by
  have := cofinal hd A
  have := (spacing hd A).1
  have center : Center d (y d A+1) := .inr ⟨A,rfl⟩
  exact ⟨_,by omega,(gap_above_iff hd mod form _).mpr center,
    (gap_below_iff hd mod form _).mpr ⟨_,center,rfl⟩⟩

end IMark.Driven.Fifth.Stair.First
