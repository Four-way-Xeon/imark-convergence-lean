import IMark.Research.TernaryCommon

/-!
# Coherent choices for countably many finite covers

Each covering family may depend on its own index. One piece of each
family can be selected once and for all so that every finite prefix
of pieces has a piecewise syndetic intersection and common ternary
scales. The gap bound and ternary interval may depend on the prefix.
There is no claim about the intersection of infinitely many pieces.
-/

namespace IMark.Long.Train.Choices

open PebbleScale

def Rich (S : Nat → Prop) : Prop := ∃ L, Stretches S L ∧ CommonScales S

theorem Rich.mono {S T : Nat → Prop} (h : Rich S) (f : ∀ x, S x → T x) : Rich T := by
  obtain ⟨L,s,t⟩ := h
  refine ⟨L,?_,?_⟩
  · intro H N
    obtain ⟨n,hn,z⟩ := s H N
    refine ⟨n,hn,?_⟩
    intro j hj
    obtain ⟨k,l,u,w⟩ := z j hj
    exact ⟨k,l,u,f k w⟩
  · exact t.dilate (d := 1) (by decide) (fun x hx => by simpa using f x hx)

theorem Rich.exists {S : Nat → Prop} (h : Rich S) : ∃ x, S x := by
  obtain ⟨_,s,_⟩ := h
  obtain ⟨_,_,z⟩ := s 1 0
  obtain ⟨x,_,_,w⟩ := z 0 (by decide)
  exact ⟨x,w⟩

private def digit (k c : Nat) : Nat → Nat
  | 0 => c%k
  | i+1 => digit k (c/k) i

private theorem small {k : Nat} (hk : 0 < k) (c i : Nat) : digit k c i < k := by
  induction i generalizing c with
  | zero => exact Nat.mod_lt _ hk
  | succ i ih => exact ih _

private theorem encode {k x : Nat} (hk : 0 < k) (n : Nat) (F : Nat → Nat → Nat → Prop)
    (h : ∀ i, ∃ z, z < k ∧ F i z x) :
    ∃ c, c < k^n ∧ ∀ i, i < n → F i (digit k c i) x := by
  induction n generalizing F with
  | zero => exact ⟨0,by simp,by simp⟩
  | succ n ih =>
    obtain ⟨z,hz,w⟩ := h 0
    obtain ⟨c,hc,hf⟩ := ih (fun i => F (i+1)) (fun i => h (i+1))
    have div : (z+k*c)/k = c := by
      rw [Nat.add_mul_div_left _ _ hk,Nat.div_eq_of_lt hz,Nat.zero_add]
    refine ⟨z+k*c,?_,?_⟩
    · rw [Nat.pow_succ,← Nat.div_lt_iff_lt_mul hk,div]
      exact hc
    intro i hi
    cases i with
    | zero => rwa [digit,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hz]
    | succ i =>
      rw [digit,div]
      exact hf i (by omega)

private def Often (S : Nat → Prop) : Prop := ∀ N, ∃ m, N ≤ m ∧ S m

private theorem pigeon (S : Nat → Prop) (f : Nat → Nat) (k : Nat)
    (h : Often (fun m => S m ∧ f m < k)) :
    ∃ z, z < k ∧ Often (fun m => S m ∧ f m = z) := by
  induction k with
  | zero =>
    obtain ⟨_,_,_,e⟩ := h 0
    omega
  | succ k ih =>
    by_cases last : Often (fun m => S m ∧ f m = k)
    · exact ⟨k,by omega,last⟩
    obtain ⟨N,stop⟩ := Classical.not_forall.mp last
    have rest : Often (fun m => S m ∧ f m < k) := by
      intro M
      obtain ⟨m,hm,s,t⟩ := h (M+N)
      have ne : f m ≠ k := fun e => stop ⟨m,by omega,s,e⟩
      exact ⟨m,by omega,s,by omega⟩
    obtain ⟨z,hz,r⟩ := ih rest
    exact ⟨z,by omega,r⟩

private theorem diagonal {k : Nat} (key : Nat → Nat → Nat) (cap : ∀ m i, key m i < k) :
    ∃ f : Nat → Nat, (∀ i, f i < k) ∧ ∀ n, ∃ m, n ≤ m ∧ ∀ i, i < n → key m i = f i := by
  let A := {S : Nat → Prop // Often S}
  have pick (i : Nat) (s : A) : ∃ z, z < k ∧ Often (fun m => s.val m ∧ key m i = z) := by
    apply pigeon s.val (fun m => key m i) k
    intro N
    obtain ⟨m,hm,w⟩ := s.property N
    exact ⟨m,hm,w,cap m i⟩
  let step (i : Nat) (s : A) : A := ⟨_,(Classical.choose_spec (pick i s)).2⟩
  let start : A := ⟨fun _ => True,fun n => ⟨n,Nat.le_refl _,trivial⟩⟩
  let seq : Nat → A := Nat.rec (motive := fun _ => A) start step
  let f := fun i => Classical.choose (pick i (seq i))
  have stable (n m : Nat) (hm : (seq n).val m) : ∀ i, i < n → key m i = f i := by
    induction n with
    | zero => simp
    | succ n ih =>
      change (seq n).val m ∧ key m n = f n at hm
      intro i hi
      by_cases eq : i = n
      · exact eq.symm ▸ hm.2
      exact ih hm.1 i (by omega)
  refine ⟨f,fun i => (Classical.choose_spec (pick i (seq i))).1,?_⟩
  intro n
  obtain ⟨m,hm,t⟩ := (seq n).property n
  exact ⟨m,hm,stable n m t⟩

/-- Freeze one choice for every family, with a joint recurrence
conclusion at each finite stage. -/
theorem simultaneous {k : Nat} (F : Nat → Nat → Nat → Prop)
    (h : ∀ i x, 0 < x → ∃ z, z < k ∧ F i z x) :
    ∃ f : Nat → Nat, (∀ i, f i < k) ∧ ∀ n, Rich (fun x => ∀ i, i < n → F i (f i) x) := by
  have hk : 0 < k := by obtain ⟨_,a,_⟩ := h 0 1 (by decide); omega
  have finite (n : Nat) : ∃ c, Rich (fun x => ∀ i, i < n → F i (digit k c i) x) := by
    obtain ⟨c,L,_,g,p⟩ := common_piece (K := k^n) (fun c x => ∀ i, i < n → F i (digit k c i) x)
      (fun x hx => encode hk n F (fun i => h i x hx))
    exact ⟨c,L,g,p⟩
  obtain ⟨c,hc⟩ := Classical.skolem.mp finite
  obtain ⟨f,hf,d⟩ := diagonal (fun n => digit k (c n)) (fun n => small hk (c n))
  refine ⟨f,hf,?_⟩
  intro n
  obtain ⟨m,hm,a⟩ := d n
  apply (hc m).mono
  intro x hx i hi
  rw [← a i hi]
  exact hx i (by omega)

end IMark.Long.Train.Choices
