import IMark.Research.TernaryCommon

/-!
# Finite arithmetic progressions on long stretches

The finite colouring lemma is van der Waerden’s theorem, proved by
colour focusing. A fan consists of several monochromatic progressions
with distinct colours, all one step short of the same focus. Repeating
a whole coloured block either extends a progression or adds a colour.

For a piecewise syndetic set, colour the starts in a long stretch by
the distance to a hit. The common distance along a progression gives
a progression of hits. A second finite selection fixes its difference
on arbitrarily long stretches of starting positions.
-/

namespace IMark.Long.Spacing

private def code (C : Nat) (f : Nat → Nat) (x : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => C * code C f (x+1) n + f x

variable {C m q N i j x y d z : Nat} {f : Nat → Nat}

private theorem code_lt (small : ∀ n, f n < C) (x n : Nat) :
    code C f x n < C^n := by
  induction n generalizing x with
  | zero => simp [code]
  | succ n ih =>
    have le := Nat.mul_le_mul_left C (show code C f (x+1) n+1 ≤ C^n from ih _)
    rw [Nat.mul_succ] at le
    rw [code,Nat.pow_succ,Nat.mul_comm (C^n)]
    have := small x
    omega

private theorem same (small : ∀ n, f n < C) {n : Nat}
    (e : code C f x n = code C f y n) (hi : i < n) : f (x+i) = f (y+i) := by
  have pos : 0 < C := Nat.lt_of_le_of_lt (Nat.zero_le _) (small 0)
  induction n generalizing x y i with
  | zero => omega
  | succ n ih =>
    rw [code,code] at e
    cases i with
    | zero =>
      have a := congrArg (fun t => t%C) e
      simpa only [Nat.add_zero,Nat.mul_add_mod,Nat.mod_eq_of_lt (small _)] using a
    | succ i =>
      have a := congrArg (fun t => t/C) e
      simp only [Nat.mul_add_div pos,Nat.div_eq_of_lt (small _),Nat.add_zero] at a
      rw [show x+(i+1)=x+1+i by omega,show y+(i+1)=y+1+i by omega]
      exact ih a (by omega)

private def Spoke (f : Nat → Nat) (m x z : Nat) : Prop :=
  ∃ d, 0 < d ∧ m*d ≤ x ∧ ∀ j, 1 ≤ j → j ≤ m → f (x-j*d) = z

private def Fan (f : Nat → Nat) (m x q : Nat) : Prop :=
  ∃ l : List Nat, l.length = q ∧ l.Nodup ∧ ∀ z ∈ l, Spoke f m x z

private def Good (m : Nat) : Prop :=
  ∀ C, 0 < C → ∃ N, ∀ f : Nat → Nat, (∀ n, f n < C) →
    ∃ x ≤ N, ∃ z, Spoke f m x z

private theorem Spoke.translate (a : Nat) (h : Spoke (fun n => f (a+n)) m x z) :
    Spoke f m (a+x) z := by
  obtain ⟨d,p,l,r⟩ := h
  refine ⟨d,p,by omega,?_⟩
  intro j hj hm
  have := Nat.mul_le_mul_right d hm
  rw [show a+x-j*d = a+(x-j*d) by omega]
  exact r j hj hm

private theorem spread (small : ∀ n, f n < C) (mpos : 0 < m)
    (p : 0 < d) (sz : m*d ≤ y)
    (sameBlocks : ∀ j, 1 ≤ j → j ≤ m → code C f (y-j*d) (N+1) = z)
    (xx : x ≤ N) (fan : Fan (fun n => f (y-d+n)) m x q) :
    (∃ a ≤ y+x, Spoke f m a (f a)) ∨ Fan f m (y+x) (q+1) := by
  have repeatBlock (j t : Nat) (l : 1 ≤ j) (r : j ≤ m) (s : t ≤ N) :
      f (y-j*d+t) = f (y-d+t) := by
    have one : code C f (y-d) (N+1) = z := by simpa using sameBlocks 1 (by decide) mpos
    exact same small ((sameBlocks j l r).trans one.symm) (by omega)
  obtain ⟨l,len,nd,all⟩ := fan
  by_cases old : f (y-d+x) ∈ l
  · exact .inl ⟨y-d+x,by omega,(all _ old).translate (y-d)⟩
  right
  refine ⟨f (y-d+x) :: l,by simp [len],List.nodup_cons.mpr ⟨old,nd⟩,?_⟩
  intro c hc
  rcases List.mem_cons.mp hc with rfl|hc
  · refine ⟨d,p,by omega,?_⟩
    intro j hj hm
    have := Nat.mul_le_mul_right d hm
    rw [show y+x-j*d = y-j*d+x by omega]
    exact repeatBlock j x hj hm xx
  obtain ⟨w,pw,b,witness⟩ := all c hc
  refine ⟨d+w,by omega,by rw [Nat.mul_add]; omega,?_⟩
  intro j hj hm
  have jd := Nat.mul_le_mul_right d hm
  have jw := Nat.mul_le_mul_right w hm
  rw [Nat.mul_add,show y+x-(j*d+j*w) = y-j*d+(x-j*w) by omega]
  exact (repeatBlock j (x-j*w) hj hm (by omega)).trans (witness j hj hm)

private theorem buildFans (hm : 0 < m) (h : Good m) (p : 0 < C) (q : Nat) :
    ∃ N, ∀ f : Nat → Nat, (∀ n, f n < C) →
      ∃ x ≤ N, Spoke f m x (f x) ∨ Fan f m x q := by
  induction q with
  | zero =>
    exact ⟨0,fun _ _ => ⟨0,Nat.le_refl _,.inr ⟨[],rfl,by simp,by simp⟩⟩⟩
  | succ q ih =>
    obtain ⟨N,prev⟩ := ih
    obtain ⟨B,choose⟩ := h (C^(N+1)) (Nat.pow_pos p)
    refine ⟨B+N,?_⟩
    intro f small
    obtain ⟨y,hy,z,d,pd,sz,blocks⟩ := choose (fun n => code C f n (N+1))
      (fun n => code_lt small n _)
    obtain ⟨x,hx,done|fan⟩ := prev (fun n => f (y-d+n)) (fun n => small _)
    · exact ⟨y-d+x,by omega,.inl (done.translate (y-d))⟩
    rcases spread small hm pd sz blocks hx fan with ⟨a,ha,v⟩ | next
    · exact ⟨a,by omega,.inl v⟩
    exact ⟨y+x,by omega,.inr next⟩

private theorem finish (hm : 0 < m) (h : Good m) : Good (m+1) := by
  intro C p
  obtain ⟨N,make⟩ := buildFans hm h p (C+1)
  refine ⟨N+N,?_⟩
  intro f small
  obtain ⟨x,hx,done|fan⟩ := make f small
  · obtain ⟨d,pd,l,all⟩ := done
    have := Nat.le_mul_of_pos_left d hm
    refine ⟨x+d,by omega,f x,d,pd,by rw [Nat.succ_mul]; omega,?_⟩
    intro j hj up
    cases j with
    | zero => omega
    | succ j =>
      rw [Nat.succ_mul,show x+d-(j*d+d) = x-j*d by omega]
      by_cases eq : j = 0
      · simp [eq]
      exact all j (by omega) (by omega)
  obtain ⟨l,len,nd,all⟩ := fan
  have sub : l ⊆ List.range C := by
    intro c hc
    obtain ⟨d,_,_,steps⟩ := all c hc
    rw [← steps 1 (by decide) hm]
    exact List.mem_range.mpr (small _)
  have := nd.length_le_of_subset sub
  rw [List.length_range] at this
  omega

private theorem positive (m : Nat) (hm : 0 < m) : Good m := by
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases z : m = 0
    · subst m
      intro C _
      exact ⟨1,fun f _ => ⟨1,Nat.le_refl _,f 0,1,by decide,by decide,by
        intro j a b
        rw [show 1-j*1=0 by omega]⟩⟩
    exact finish (by omega) (ih (by omega))

theorem progression (hm : 0 < m) (hc : 0 < C) :
    ∃ N, ∀ f : Nat → Nat, (∀ n, f n < C) →
      ∃ a d z, 0 < d ∧ a+m*d ≤ N ∧ ∀ i, i < m → f (a+i*d) = z := by
  obtain ⟨N,h⟩ := positive m hm C hc
  refine ⟨N,?_⟩
  intro f small
  obtain ⟨x,hx,z,d,p,l,all⟩ := h f small
  refine ⟨x-m*d,d,z,p,by omega,?_⟩
  intro i hi
  have := all (m-i) (by omega) (by omega)
  rw [Nat.sub_mul] at this
  have := Nat.mul_le_mul_right d (Nat.le_of_lt hi)
  rwa [show x-m*d+i*d = x-(m*d-i*d) by omega]

open PebbleScale

private theorem select {P : Nat → Nat → Prop} {B L : Nat}
    (h : Stretches (fun x => ∃ d, 0 < d ∧ d ≤ B ∧ P d x) L) :
    ∃ d E, 0 < d ∧ d ≤ B ∧ Stretches (P d) E := by
  induction B generalizing L with
  | zero =>
    obtain ⟨_,_,all⟩ := h 1 0
    obtain ⟨_,_,_,d,p,u,_⟩ := all 0 (by decide)
    omega
  | succ B ih =>
    by_cases yes : Stretches (P (B+1)) L
    · exact ⟨B+1,L,by omega,Nat.le_refl _,yes⟩
    unfold Stretches at yes
    obtain ⟨H,no⟩ := Classical.not_forall.mp yes
    obtain ⟨N,no⟩ := Classical.not_forall.mp no
    have rest : Stretches (fun x => ∃ d, 0 < d ∧ d ≤ B ∧ P d x) (H+L) := by
      intro A R
      obtain ⟨n,hn,all⟩ := h (A+H) (N+R)
      refine ⟨n,by omega,?_⟩
      intro j hj
      apply Classical.byContradiction
      intro fail
      apply no
      refine ⟨n+j,by omega,?_⟩
      intro i hi
      obtain ⟨x,l,u,d,p,b,t⟩ := all (j+i) (by omega)
      have e : d = B+1 := by
        apply Classical.byContradiction
        intro ne
        exact fail ⟨x,by omega,by omega,d,p,by omega,t⟩
      exact ⟨x,by omega,by omega,e ▸ t⟩
    obtain ⟨d,E,p,b,thick⟩ := ih rest
    exact ⟨d,E,p,by omega,thick⟩

/-- For each requested length, one common positive difference gives
a piecewise syndetic set of starts. -/
theorem fixed_difference {S : Nat → Prop} {L : Nat} (h : Stretches S L) (hm : 0 < m) :
    ∃ d E, 0 < d ∧ Stretches (fun x => ∀ i, i < m → S (x+i*d)) E := by
  obtain ⟨B,find⟩ := progression hm (Nat.zero_lt_succ L)
  have hits : Stretches (fun x => ∃ d, 0 < d ∧ d ≤ B ∧ ∀ i, i < m → S (x+i*d)) (B+L) := by
    intro H N
    obtain ⟨n,lo,all⟩ := h (H+B+1) N
    refine ⟨n,lo,?_⟩
    intro j hj
    have pick (r : Nat) : ∃ a, a < L+1 ∧ (r ≤ B → S (n+j+r+a)) := by
      by_cases t : r ≤ B
      · obtain ⟨y,u,v,w⟩ := all (j+r) (by omega)
        exact ⟨y-(n+j+r),by omega,fun _ => by rw [Nat.add_sub_of_le (by omega)]; exact w⟩
      exact ⟨0,by omega,fun e => (t e).elim⟩
    obtain ⟨f,hf⟩ := Classical.skolem.mp pick
    obtain ⟨a,d,z,p,u,sameColour⟩ := find f (fun r => (hf r).1)
    have dz := Nat.le_mul_of_pos_left d hm
    have zc : f a = z := by simpa using sameColour 0 hm
    have zlo := (hf a).1
    refine ⟨n+j+a+z,by omega,by omega,d,p,by omega,?_⟩
    intro i hi
    have il := Nat.mul_le_mul_right d (Nat.le_of_lt hi)
    have e := (hf (a+i*d)).2 (by omega)
    rw [sameColour i hi] at e
    rwa [show n+j+a+z+i*d = n+j+(a+i*d)+z by omega]
  obtain ⟨d,E,p,_,g⟩ := select (P := fun d x => ∀ i, i < m → S (x+i*d)) hits
  exact ⟨d,E,p,g⟩

end IMark.Long.Spacing
