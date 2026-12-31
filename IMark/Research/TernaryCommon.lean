import IMark.Research.TernaryShell

/-!
# Simultaneous visits at a common ternary scale

A shell cover may use a different power of two and a different power
of three in every cell. Choosing the shell height itself to be a power
of three leaves just finitely many possibilities for the relative
exponent. We successively discard a colour on a subinterval whenever
it fails to visit every cell together. The surviving colour gives
simultaneous visits by the original predicate, with no dilation.

At each resolution the good exponents have bounded gaps on arbitrarily
long stretches. The bound is independent of the resolution. This is
the piecewise syndetic property. Outside those stretches no bound is
imposed. The proof also allows a finite cover of the original set.
-/

namespace IMark.Long.PebbleScale

/-- Each of H consecutive starting positions has a witness within L
steps, and the stretch can be found arbitrarily far out. -/
def Stretches (S : Nat → Prop) (L : Nat) : Prop :=
  ∀ H N : Nat, ∃ n : Nat, N ≤ n ∧ ∀ j : Nat, j < H →
    ∃ k : Nat, n+j ≤ k ∧ k ≤ n+j+L ∧ S k

/-- Every cell in a fixed interval is visited at the same exponent k.
The interval and the bound L on the stretches work for every r. -/
def CommonScales (P : Nat → Prop) : Prop :=
  ∃ a b L : Nat, 0 < a ∧ a < b ∧ ∀ r : Nat,
    Stretches (fun k => ∀ i : Nat, a*3^r ≤ i → i+1 ≤ b*3^r →
      ∃ y : Nat, P y ∧ i*3^k < y ∧ y < (i+1)*3^k) L

variable {P S T : Nat → Prop} {a b c d U M r L k j i p : Nat}

/-- Ordinary ternary interior follows by keeping one exponent. -/
theorem CommonScales.interior (h : CommonScales P) : IMark.Ternary.Interior P := by
  obtain ⟨a,b,L,ha,hb,hit⟩ := h
  refine ⟨a,b,ha,hb,?_⟩
  intro r i j hi hij hj N
  obtain ⟨n,hn,s⟩ := hit r 1 N
  obtain ⟨k,hk,_,s⟩ := s 0 (by decide)
  obtain ⟨y,py,lo,hi⟩ := s i (by omega) (by omega)
  exact ⟨k,by omega,y,by omega,
    Nat.le_trans (Nat.le_of_lt hi) (Nat.mul_le_mul_right _ hij),py⟩

private theorem Stretches.move {R t : Nat} (h : Stretches S L)
    (f : ∀ e, R ≤ e → S e → T (e-t)) : Stretches T L := by
  intro H N
  obtain ⟨n,hn,g⟩ := h H (N+R+t)
  refine ⟨n-t,by omega,?_⟩
  intro j hj
  obtain ⟨k,lo,hi,hk⟩ := g j hj
  exact ⟨k-t,by omega,by omega,f k (by omega) hk⟩

private theorem Stretches.keep (h : Stretches S L)
    (f : ∀ e, S e → T e) : Stretches T L :=
  h.move (R := 0) (t := 0) (fun e _ => f e)

/-- If the good starts cannot cover a long stretch with the old bound,
the bad starts cover arbitrarily long stretches with a new bound. -/
private theorem Stretches.split (h : Stretches S L) (T : Nat → Prop) :
    Stretches (fun e => S e ∧ T e) L ∨
      ∃ D, Stretches (fun e => S e ∧ ¬ T e) D := by
  by_cases ok : Stretches (fun e => S e ∧ T e) L
  · exact .inl ok
  unfold Stretches at ok
  obtain ⟨H,f⟩ := Classical.not_forall.mp ok
  obtain ⟨N,f⟩ := Classical.not_forall.mp f
  refine .inr ⟨H+L,?_⟩
  intro len low
  obtain ⟨n,hn,g⟩ := h (len+H) (low+N)
  refine ⟨n,by omega,?_⟩
  intro j hj
  apply Classical.byContradiction
  intro no
  apply f
  refine ⟨n+j,by omega,?_⟩
  intro t ht
  obtain ⟨k,lo,hi,hk⟩ := g (j+t) (by omega)
  exact ⟨k,by omega,by omega,hk,Classical.byContradiction
    (fun he => no ⟨k,by omega,by omega,hk,he⟩)⟩

private theorem select (Q : Nat → Nat → Prop) (h : Stretches S L)
    (f : ∀ e, S e → ∃ i, a ≤ i ∧ i+1 ≤ b ∧ Q e i) :
    ∃ i D, a ≤ i ∧ i+1 ≤ b ∧ Stretches (fun e => S e ∧ Q e i) D := by
  induction b generalizing S L with
  | zero =>
    obtain ⟨_,_,g⟩ := h 1 0
    obtain ⟨e,_,_,he⟩ := g 0 (by decide)
    obtain ⟨_,_,he,_⟩ := f e he
    omega
  | succ b ih =>
    rcases h.split (fun e => Q e b) with yes | ⟨D,no⟩
    · obtain ⟨_,_,g⟩ := h 1 0
      obtain ⟨e,_,_,he⟩ := g 0 (by decide)
      obtain ⟨_,_,he',_⟩ := f e he
      exact ⟨b,L,by omega,Nat.le_refl _,yes⟩
    · have less : ∀ e, S e ∧ ¬Q e b → ∃ i, a ≤ i ∧ i+1 ≤ b ∧ Q e i := by
        intro e he
        obtain ⟨i,lo,hi,hit⟩ := f e he.1
        have ne : i ≠ b := fun eq => he.2 (eq ▸ hit)
        exact ⟨i,lo,by omega,hit⟩
      obtain ⟨i,D,lo,hi,hit⟩ := ih no less
      exact ⟨i,D,lo,by omega,hit.keep (fun _ he => ⟨he.1.1,he.2⟩)⟩

private def Visit (P : Nat → Prop) (c d k i : Nat) : Prop :=
  ∃ y, P y ∧ d*i*3^k < c*y ∧ c*y < d*(i+1)*3^k

private theorem fit {x y t : Nat} (ht : 0 < t) (h : x+2*t ≤ y) :
    ∃ i : Nat, 0 < i ∧ x ≤ t*i ∧ t*(i+1) ≤ y := by
  have h₁ := Nat.mod_lt x ht
  have h₂ := Nat.mod_add_div x t
  refine ⟨x/t+1,Nat.succ_pos _,?_⟩
  simp only [Nat.mul_succ]
  omega

private theorem wide {x y t : Nat} (ht : 0 < t) (h : x < y) (m : Nat) :
    t*x*3^(2*m) + 2*m ≤ t*y*3^(2*m) := by
  have h₁ := Nat.mul_le_mul_left t h
  rw [Nat.mul_succ] at h₁
  have h₂ := Nat.mul_le_mul_right (3^(2*m)) h₁
  rw [Nat.add_mul] at h₂
  have h₃ : 2*m < 3^(2*m) := Nat.lt_pow_self (by decide)
  have h₄ := Nat.le_mul_of_pos_left (3^(2*m)) ht
  omega

/-- An outer cell is shrunk once, then every target cell is refined
far enough to contain a source cell, independently of its index. -/
private theorem rescale (ha : a < b) (hc : 0 < c) (hd : 0 < d) :
    ∃ A : Nat, 0 < A ∧ ∀ r j : Nat, A*3^r ≤ j → j+1 ≤ (A+1)*3^r →
      ∃ i : Nat, a*3^(2*c+r+2*d) ≤ i ∧ i+1 ≤ b*3^(2*c+r+2*d) ∧
        c*j*3^(2*d) ≤ d*i ∧ d*(i+1) ≤ c*(j+1)*3^(2*d) := by
  obtain ⟨A,hA,hl,hr⟩ := fit hc (wide hd ha c)
  refine ⟨A,hA,?_⟩
  intro r j lo hi
  obtain ⟨i,_,il,ir⟩ := fit hd (wide hc (Nat.lt_succ_self j) d)
  refine ⟨i,?_,?_,il,ir⟩
  · apply Nat.le_of_mul_le_mul_left _ hd
    calc
      d*(a*3^(2*c+r+2*d)) = d*a*3^(2*c)*3^r*3^(2*d) := by
        rw [Nat.pow_add, Nat.pow_add 3 (2*c) r]
        ac_rfl
      _ ≤ c*A*3^r*3^(2*d) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hl)
      _ ≤ c*j*3^(2*d) := by
        rw [Nat.mul_assoc c A]
        exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ lo)
      _ ≤ d*i := il
  · apply Nat.le_of_mul_le_mul_left _ hd
    calc
      d*(i+1) ≤ c*(j+1)*3^(2*d) := ir
      _ ≤ c*(A+1)*3^r*3^(2*d) := by
        rw [Nat.mul_assoc c (A+1)]
        exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hi)
      _ ≤ d*b*3^(2*c)*3^r*3^(2*d) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hr)
      _ = d*(b*3^(2*c+r+2*d)) := by
        rw [Nat.pow_add 3 (2*c+r), Nat.pow_add 3 (2*c) r]
        ac_rfl

private theorem remove_scale (ha : a < b) (hc : 0 < c) (hd : 0 < d)
    (hits : ∀ r : Nat, Stretches (fun e => ∀ i, a*3^r ≤ i → i+1 ≤ b*3^r →
      Visit P c d (e-(p+r)) i) L) : CommonScales P := by
  obtain ⟨A,hA,s⟩ := rescale ha hc hd
  refine ⟨A,A+1,L,hA,Nat.lt_succ_self _,?_⟩
  intro r
  let t := 2*c+r+2*d
  apply (hits t).move (R := p+t) (t := p+(2*c+r))
  intro e he all j lo hi
  obtain ⟨i,il,ir,h₁,h₂⟩ := s r j lo hi
  obtain ⟨y,py,hl,hr⟩ := all i il ir
  refine ⟨y,py,?_,?_⟩
  · apply Nat.lt_of_mul_lt_mul_left (a := c)
    rw [← Nat.mul_assoc, show e-(p+(2*c+r)) = 2*d+(e-(p+t)) by unfold t at *; omega,
      Nat.pow_add, ← Nat.mul_assoc]
    exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ h₁) hl
  · apply Nat.lt_of_mul_lt_mul_left (a := c)
    rw [← Nat.mul_assoc c (j+1), show e-(p+(2*c+r)) = 2*d+(e-(p+t)) by unfold t at *; omega,
      Nat.pow_add, ← Nat.mul_assoc]
    exact Nat.lt_of_lt_of_le hr (Nat.mul_le_mul_right _ h₂)

private theorem Visit.parent (h : Visit P c d k j) (hl : i*3^r ≤ j)
    (hr : j+1 ≤ (i+1)*3^r) : Visit P c d (r+k) i := by
  obtain ⟨y,py,lo,hi⟩ := h
  refine ⟨y,py,?_,?_⟩
  · rw [Nat.pow_add, ← Nat.mul_assoc, Nat.mul_assoc d i]
    exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left d hl)) lo
  · rw [Nat.pow_add, ← Nat.mul_assoc, Nat.mul_assoc d (i+1)]
    exact Nat.lt_of_lt_of_le hi (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left d hr))

private def Covers (F : Nat → Nat → Prop) (S : Nat → Prop)
    (colours : List (Nat × Nat × Nat)) (a b p : Nat) : Prop :=
  ∀ r : Nat, ∃ N : Nat, ∀ e : Nat, N ≤ e → S e →
    ∀ i : Nat, a*3^r ≤ i → i+1 ≤ b*3^r →
      ∃ q ∈ colours, Visit (F q.2.2) q.1 q.2.1 (e-(p+r)) i

private theorem extract {colours : List (Nat × Nat × Nat)} {F : Nat → Nat → Prop} {K : Nat}
    (valid : ∀ q ∈ colours, 0 < q.1 ∧ 0 < q.2.1 ∧ q.2.2 < K)
    (ha : 0 < a) (hb : a < b) (st : Stretches S L)
    (hit : Covers F S colours a b p) : ∃ z, z < K ∧ CommonScales (F z) := by
  induction colours generalizing a b p S L with
  | nil =>
    obtain ⟨N,h⟩ := hit 0
    obtain ⟨n,hn,g⟩ := st 1 N
    obtain ⟨e,lo,_,he⟩ := g 0 (by decide)
    obtain ⟨_,bad,_⟩ := h e (by omega) he a (by simp) (by simpa)
    contradiction
  | cons q rest ih =>
    have hq := valid q List.mem_cons_self
    let Full (r e : Nat) := ∀ i, a*3^r ≤ i → i+1 ≤ b*3^r →
      Visit (F q.2.2) q.1 q.2.1 (e-(p+r)) i
    by_cases done : ∀ r, Stretches (fun e => S e ∧ Full r e) L
    · exact ⟨q.2.2,hq.2.2,remove_scale (p := p) (L := L) hb hq.1 hq.2.1 fun r =>
        (done r).keep (fun _ he => he.2)⟩
    obtain ⟨r,stop⟩ := Classical.not_forall.mp done
    obtain ⟨D,thin⟩ := (st.split (Full r)).resolve_left stop
    have missing (e) (he : S e ∧ ¬ Full r e) :
        ∃ i, a*3^r ≤ i ∧ i+1 ≤ b*3^r ∧ ¬ Visit (F q.2.2) q.1 q.2.1 (e-(p+r)) i := by
      apply Classical.byContradiction
      intro bad
      exact he.2 fun i il ir => Classical.byContradiction fun no => bad ⟨i,il,ir,no⟩
    obtain ⟨i,D,il,ir,still⟩ := select
      (fun e i => ¬Visit (F q.2.2) q.1 q.2.1 (e-(p+r)) i) thin missing
    refine ih (fun t ht => valid t (List.mem_cons_of_mem _ ht))
      (Nat.lt_of_lt_of_le (Nat.mul_pos ha (Nat.pow_pos (by decide))) il)
      (Nat.lt_succ_self i) still (p := p+r) ?_
    intro t
    obtain ⟨N,h⟩ := hit (r+t)
    refine ⟨N+p+r+t,?_⟩
    intro e he se j jl jr
    have lo : a*3^(r+t) ≤ j := by
      rw [Nat.pow_add, ← Nat.mul_assoc]
      exact Nat.le_trans (Nat.mul_le_mul_right _ il) jl
    have hi : j+1 ≤ b*3^(r+t) := by
      rw [Nat.pow_add, ← Nat.mul_assoc]
      exact Nat.le_trans jr (Nat.mul_le_mul_right _ ir)
    obtain ⟨v,hv,hc⟩ := h e (by omega) se.1.1 j lo hi
    rw [← Nat.add_assoc] at hc
    rcases List.mem_cons.mp hv with eq | mem
    · subst v
      have clash := hc.parent jl jr
      rw [show t+(e-(p+r+t)) = e-(p+r) by omega] at clash
      exact (se.2 clash).elim
    · exact ⟨v,mem,hc⟩

private theorem exp_lt {x y z : Nat} (h : 3^x ≤ z*3^y) : x < z+y := by
  have more : z < 3^z := Nat.lt_pow_self (by decide)
  have hi : z*3^y < 3^(z+y) := by
    rw [Nat.pow_add]
    exact Nat.mul_lt_mul_of_pos_right more (Nat.pow_pos (by decide))
  apply Nat.lt_of_not_ge
  intro no
  exact (Nat.not_le_of_lt (Nat.lt_of_le_of_lt h hi))
    (Nat.pow_le_pow_right (by decide) no)

private def palette (d U W K : Nat) : List (Nat × Nat × Nat) :=
  (List.range (U+1)).flatMap fun u =>
    (List.range W).flatMap fun v =>
      (List.range K).map fun z => (2^u,d*3^v,z)

/-- The relative ternary exponent is bounded because all the heaps lie
in a single multiplicative interval. The bound need not be optimal. -/
theorem ShellDenseAt.common_of_cover (h : ShellDenseAt P d U M) (hd : 0 < d)
    {K : Nat} (F : Nat → Nat → Prop) (incl : ∀ y, P y → ∃ z, z < K ∧ F z y) :
    ∃ z, z < K ∧ CommonScales (F z) := by
  obtain ⟨a,b,ha,hb,hits⟩ := h
  let W := d*b+2^U*M
  have valid (q) (mem : q ∈ palette d U W K) :
      0 < q.1 ∧ 0 < q.2.1 ∧ q.2.2 < K := by
    obtain ⟨u,_,m⟩ := List.mem_flatMap.mp mem
    obtain ⟨v,_,m⟩ := List.mem_flatMap.mp m
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp m
    exact ⟨Nat.pow_pos (by decide),Nat.mul_pos hd (Nat.pow_pos (by decide)),
      List.mem_range.mp hz⟩
  have all : Stretches (fun _ => True) 0 :=
    fun _ N => ⟨N,Nat.le_refl _,fun j _ => ⟨N+j,by omega,by omega,trivial⟩⟩
  apply extract (p := 0) valid ha hb all
  intro r
  obtain ⟨R,h⟩ := hits r 0
  refine ⟨R+r,?_⟩
  intro e he _ i il ir
  let Y := 3^(e+d*b)
  have hY : R ≤ Y := Nat.le_trans (by omega : R ≤ e+d*b)
    (Nat.le_of_lt (Nat.lt_pow_self (by decide)))
  obtain ⟨y,u,j,lo,hi,py,hu,_,hl,hr⟩ := h Y hY i il ir
  have lower : 3^(e+d*b) ≤ d*b*3^(r+j) := by
    calc
      3^(e+d*b) ≤ y := lo
      _ ≤ 2^u*y := Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide))
      _ ≤ d*(i+1)*3^j := Nat.le_of_lt hr
      _ ≤ d*b*3^(r+j) := by
        rw [Nat.pow_add, ← Nat.mul_assoc, Nat.mul_assoc d b]
        exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ ir)
  have upper : 3^(r+j) ≤ 2^U*M*3^(e+d*b) := by
    calc
      3^(r+j) ≤ d*i*3^j := by
        rw [Nat.pow_add]
        exact Nat.mul_le_mul_right _ (Nat.le_trans
          (Nat.le_trans (Nat.le_mul_of_pos_left _ ha) il) (Nat.le_mul_of_pos_left _ hd))
      _ ≤ 2^u*y := Nat.le_of_lt hl
      _ ≤ 2^U*M*3^(e+d*b) := by
        rw [Nat.mul_assoc]
        exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hu) (Nat.le_of_lt hi)
  have h₁ := exp_lt lower
  have h₂ := exp_lt upper
  let v := j-(e-r)
  have hv : v < W := by unfold v W; omega
  obtain ⟨z,hz,pz⟩ := incl y py
  refine ⟨(2^u,d*3^v,z),List.mem_flatMap.mpr ⟨u,List.mem_range.mpr (by omega),
    List.mem_flatMap.mpr ⟨v,List.mem_range.mpr hv,
      List.mem_map.mpr ⟨z,List.mem_range.mpr hz,rfl⟩⟩⟩,y,pz,?_⟩
  have eq (i : Nat) : d*3^v*i*3^(e-(0+r)) = d*i*3^j := by
    have hj : 3^j = 3^v*3^(e-(0+r)) := by
      rw [← Nat.pow_add,show v+(e-(0+r)) = j by unfold v; omega]
    rw [hj]
    ac_rfl
  dsimp only
  rw [eq,eq]
  exact ⟨hl,hr⟩

/-- No projection or colouring occurs in the resulting cells. -/
theorem ShellDenseAt.common (h : ShellDenseAt P d U M) (hd : 0 < d) :
    CommonScales P := by
  obtain ⟨_,_,hit⟩ := h.common_of_cover hd (K := 1) (fun _ => P)
    (fun _ py => ⟨0,by decide,py⟩)
  exact hit

/-- Every finite cover of the positive integers has a member with
both kinds of recurrence. It has bounded gaps along arbitrarily long
stretches of integers, and simultaneous visits at common scales. -/
theorem common_piece {K : Nat} (F : Nat → Nat → Prop)
    (cover : ∀ m, 0 < m → ∃ z, z < K ∧ F z m) :
    ∃ z L, z < K ∧ Stretches (F z) L ∧ CommonScales (F z) := by
  let G (z m : Nat) := F z m ∧ ∃ L, Stretches (F z) L
  let A (m : Nat) := ∃ z, z < K ∧ G z m
  have few : ¬Stretches (fun m => 0 < m ∧ ¬A m) 0 := by
    intro many
    have incl (e : Nat) (he : 0 < e ∧ ¬A e) : ∃ i, 0 ≤ i ∧ i+1 ≤ K ∧ F i e := by
      obtain ⟨i,hi,fi⟩ := cover e he.1
      exact ⟨i,Nat.zero_le _,hi,fi⟩
    obtain ⟨i,L,_,hi,st⟩ := select (fun e i => F i e) many incl
    obtain ⟨n,_,w⟩ := st 1 0
    obtain ⟨m,_,_,hm,fi⟩ := w 0 (by decide)
    exact hm.2 ⟨i,hi,fi,L,st.keep (fun _ z => z.2)⟩
  unfold Stretches at few
  obtain ⟨H,f⟩ := Classical.not_forall.mp few
  obtain ⟨N,f⟩ := Classical.not_forall.mp f
  have near (n) (hn : N < n) : ∃ m, n ≤ m ∧ m < n+H ∧ A m := by
    apply Classical.byContradiction
    intro no
    apply f
    refine ⟨n,by omega,?_⟩
    intro j hj
    exact ⟨n+j,by omega,by omega,by omega,fun h => no ⟨n+j,by omega,by omega,h⟩⟩
  have valid (q) (mem : q ∈ palette 1 0 1 K) :
      0 < q.1 ∧ 0 < q.2.1 ∧ q.2.2 < K := by
    obtain ⟨u,_,m⟩ := List.mem_flatMap.mp mem
    obtain ⟨v,_,m⟩ := List.mem_flatMap.mp m
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp m
    exact ⟨Nat.pow_pos (by decide),Nat.mul_pos (by decide) (Nat.pow_pos (by decide)),
      List.mem_range.mp hz⟩
  have all : Stretches (fun _ => True) 0 :=
    fun _ N => ⟨N,Nat.le_refl _,fun j _ => ⟨N+j,by omega,by omega,trivial⟩⟩
  have hits : Covers G (fun _ => True) (palette 1 0 1 K) 1 2 0 := by
    intro r
    refine ⟨N+H+r+1,?_⟩
    intro e he _ i il _
    have size : e-r < 3^(e-r) := Nat.lt_pow_self (by decide)
    have ip : 0 < i := Nat.lt_of_lt_of_le
      (Nat.mul_pos (by decide) (Nat.pow_pos (by decide))) il
    have big := Nat.le_mul_of_pos_left (3^(e-r)) ip
    obtain ⟨m,lo,hi,z,hz,hm⟩ := near (i*3^(e-r)+1) (by omega)
    refine ⟨(1,1,z),List.mem_flatMap.mpr ⟨0,List.mem_range.mpr (by decide),
      List.mem_flatMap.mpr ⟨0,List.mem_range.mpr (by decide),
        List.mem_map.mpr ⟨z,List.mem_range.mpr hz,rfl⟩⟩⟩,m,hm,?_⟩
    simp only [Nat.zero_mul, Nat.zero_add, Nat.succ_mul]
    omega
  obtain ⟨z,hz,a,b,D,ha,hb,hit⟩ := extract valid (by decide) (by decide) all hits
  obtain ⟨_,_,s⟩ := hit 0 1 0
  obtain ⟨_,_,_,s⟩ := s 0 (by decide)
  obtain ⟨_,⟨_,L,st⟩,_⟩ := s a (by simp) (by simpa)
  refine ⟨z,L,hz,st,a,b,D,ha,hb,?_⟩
  intro r
  apply (hit r).keep
  intro k hk i il ir
  obtain ⟨y,hy,h₁,h₂⟩ := hk i il ir
  exact ⟨y,hy.1,h₁,h₂⟩

/-- Scaling a set of integers multiplies its gap bound by at most
the dilation factor after allowing a single unit for alignment. -/
theorem Stretches.dilate (h : Stretches S L) (hd : 0 < d)
    (incl : ∀ k, S k → T (d*k)) : Stretches T (d*(L+1)) := by
  intro H N
  obtain ⟨n,hn,a⟩ := h (H+1) N
  refine ⟨d*n,Nat.le_trans hn (Nat.le_mul_of_pos_left _ hd),?_⟩
  intro j hj
  have h₁ := Nat.div_le_self j d
  have h₂ := Nat.mod_lt j hd
  have h₃ := Nat.mod_add_div j d
  obtain ⟨k,lo,hi,hk⟩ := a (j/d+1) (by omega)
  have l := Nat.mul_le_mul_left d lo
  have u := Nat.mul_le_mul_left d hi
  simp only [Nat.mul_add,Nat.mul_one] at l u
  refine ⟨d*k,by omega,?_,incl k hk⟩
  rw [Nat.mul_succ]
  omega

theorem CommonScales.dilate (h : CommonScales S) (hd : 0 < d)
    (incl : ∀ k, S k → T (d*k)) : CommonScales T := by
  obtain ⟨a,b,L,_,hb,h⟩ := h
  apply remove_scale (p := 0) (L := L) hb (by decide : 0 < 1) hd
  intro r H N
  obtain ⟨n,hn,g⟩ := h r H N
  refine ⟨n+r,by omega,?_⟩
  intro j hj
  obtain ⟨k,lo,hi,hk⟩ := g j hj
  refine ⟨k+r,by omega,by omega,?_⟩
  intro i il ir
  obtain ⟨y,py,yl,yr⟩ := hk i il ir
  refine ⟨d*y,incl y py,?_⟩
  rw [Nat.one_mul, Nat.zero_add, Nat.add_sub_cancel, Nat.mul_assoc, Nat.mul_assoc d (i+1)]
  exact ⟨Nat.mul_lt_mul_of_pos_left yl hd,Nat.mul_lt_mul_of_pos_left yr hd⟩

end IMark.Long.PebbleScale
