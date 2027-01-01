import IMark.Research.ComplexityGap

/-!
# Infinitely many positive accepted integers

For an N-state machine it suffices to test whether an accepting suffix
of length N is available from some reachable state. This requires only
N rounds each of the existing suffix and reachability updates. A negative
answer gives the strict upper bound b^N on all positive accepted inputs.
-/

namespace IMark.Gaps.Machine

variable {b N n : Nat} {x y : Fin N} {B : Nat → Bool}

def infiniteTest (A : Machine b N) : Bool :=
  let dead := Vector.ofFn fun s : Fin N => !(A.flags N)[s.val]
  let safe := A.checkReach dead N
  (List.finRange b).any fun d => d.val != 0 && !safe[(A.first d).val]

variable (A : Machine b N)

theorem infiniteTest_iff : A.infiniteTest = true ↔ ∃ x, A.Reachable x ∧ A.Hit N x := by
  have eq : A.infiniteTest = true ↔ ∃ d : Fin b, 0 < d.val ∧
      ¬ ∀ m ≤ N, ∀ y : Fin N, A.Walk m (A.first d) y → ¬ A.Hit N y := by
    unfold infiniteTest
    simp only [List.any_eq_true,List.mem_finRange,true_and,Bool.and_eq_true,
      bne_iff_ne,Bool.not_eq_true',← Bool.not_eq_true,reach_iff,
      Vector.getElem_ofFn,flags_iff,Nat.pos_iff_ne_zero]
  rw [eq]
  constructor
  · rintro ⟨d,hd,bad⟩
    apply Classical.byContradiction
    intro no
    exact bad fun m _ y w hit => no ⟨y,⟨d,hd,m,w⟩,hit⟩
  rintro ⟨q,⟨d,hd,k,walk⟩,hit⟩
  obtain ⟨m,_,lt,_,short⟩ := A.shorten walk (by decide : 0 < 1)
  exact ⟨d,hd,fun no => no m (by omega) q short hit⟩

private theorem path (w : A.Walk n x y) :
    ∃ f : Nat → Fin N, f 0=x ∧ f n=y ∧
      ∀ i j, i ≤ j → j ≤ n → A.Walk (j-i) (f i) (f j) := by
  induction n generalizing x with
  | zero =>
    have eq : x=y := w
    refine ⟨fun _ => x,rfl,eq,?_⟩
    intro i j lo hi
    rw [show j-i=0 by omega]
    rfl
  | succ n ih =>
    obtain ⟨d,tail⟩ := w
    obtain ⟨f,start,last,walk⟩ := ih tail
    let g : Nat → Fin N := fun i => match i with
      | 0 => x
      | k+1 => f k
    refine ⟨g,rfl,last,?_⟩
    intro i j lo hi
    cases i with
    | zero =>
      cases j with
      | zero => rfl
      | succ j =>
        have step := walk 0 j (Nat.zero_le _) (by omega)
        rw [Nat.sub_zero,start] at step
        exact ⟨d,step⟩
    | succ i =>
      cases j with
      | zero => omega
      | succ j =>
        rw [Nat.succ_sub_succ]
        exact walk i j (by omega) (by omega)

theorem pump_hit (h : A.Hit N x) :
    ∃ i p, 0 < p ∧ i+p=N ∧ ∀ t, A.Hit (i+t*p) x := by
  obtain ⟨y,w,accept⟩ := h
  obtain ⟨f,start,last,walk⟩ := A.path w
  obtain ⟨i,j,lt,hi,same⟩ := collision f
  have first := walk 0 i (Nat.zero_le _) (by omega)
  rw [Nat.sub_zero,start] at first
  have loop := walk i j (by omega) hi
  rw [same] at first loop
  have tail := walk j N hi (Nat.le_refl _)
  rw [last] at tail
  refine ⟨i+(N-j),j-i,by omega,by omega,?_⟩
  intro t
  refine ⟨y,?_,accept⟩
  rw [Nat.add_right_comm]
  exact A.join (A.join first (A.repeat_cycle loop t)) tail

theorem infiniteTest_sound (hb : 1 < b) (read : A.Reads hb B) :
    A.infiniteTest = true ↔ ∀ K, ∃ n, K ≤ n ∧ B n = true := by
  rw [A.infiniteTest_iff]
  constructor
  · rintro ⟨q,r,hit⟩ K
    obtain ⟨x,hx,rfl⟩ := A.prefix_of_reachable hb r
    obtain ⟨i,p,pos,_,many⟩ := A.pump_hit hit
    obtain ⟨t,_,ok⟩ := (A.hit_iff hb read hx _).mp (many K)
    have lo := Nat.le_mul_of_pos_right K pos
    have lt := Nat.lt_pow_self (n := i+K*p) hb
    have big := Nat.le_mul_of_pos_right (b^(i+K*p)) hx
    exact ⟨_,by omega,ok⟩
  intro many
  obtain ⟨n,hn,ok⟩ := many (b^N)
  have pos : 0 < b^N := Nat.pow_pos (by omega)
  have hx := Nat.div_pos hn pos
  exact ⟨_,A.reachable hb hx,(A.hit_iff hb read hx _).mpr
    ⟨n%b^N,Nat.mod_lt n pos,by rwa [Nat.div_add_mod]⟩⟩

theorem cutoff_test (hb : 1 < b) (read : A.Reads hb B) :
    A.infiniteTest = true ↔ ∃ n, b^N ≤ n ∧ B n = true := by
  constructor
  · exact fun yes => (A.infiniteTest_sound hb read).mp yes _
  rintro ⟨n,hn,ok⟩
  have pos : 0 < b^N := Nat.pow_pos (by omega)
  have hx := Nat.div_pos hn pos
  exact A.infiniteTest_iff.mpr ⟨_,A.reachable hb hx,(A.hit_iff hb read hx _).mpr
    ⟨n%b^N,Nat.mod_lt n pos,by rwa [Nat.div_add_mod]⟩⟩

theorem examples : Examples.powers.infiniteTest = true ∧
    Examples.evens.infiniteTest = true ∧
    (fromTables (b := 2) (N := 2) #v[0,0] #v[#v[1,1],#v[1,1]] #v[true,false]).infiniteTest = false := by
  decide +kernel

end IMark.Gaps.Machine
