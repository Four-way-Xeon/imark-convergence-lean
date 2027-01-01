import IMark.Research.SparseWaves

/-!
# The second game with interacting exceptional rays

Here a centre is a heap, so an even-centre event at index n in
RankRays has centre 10*n. Events differing by a factor of eight
produce a second left exception. It must be included before doubling
to obtain the right exceptions.
-/

namespace IMark.Long.SparseWaves.RayCode23

variable {E : Nat → Prop} {a b n x y : Nat}

/-- A family of exceptional centres, closed under tripling, with all
births at or below b. The initial scaling by 90 separates neighbours. -/
structure Family (E : Nat → Prop) (b : Nat) : Prop where
  shape : ∀ x, E x → 90 ∣ x ∧ 90 ≤ x
  next : ∀ x, E x → E (3*x)
  prev : ∀ x, b < x → E x → E (x/3)
  separate : ∀ x, E x → ¬ E (2*x)

def Link (E : Nat → Prop) (x : Nat) := E x ∧ 8 ∣ x ∧ E (x/8)

def Left (E : Nat → Prop) (x : Nat) := E x ∨ Link E (x-5)

abbrev Right (E : Nat → Prop) := Twice (Left E)

def Third (P : Nat → Prop) (x : Nat) := 3 ∣ x ∧ P (x/3)

def Two (E : Nat → Prop) (x : Nat) :=
  ¬ Left E x ∧ ¬ Twice (Right E) x ∧ ¬ Third (Left E) (x+5)

def Three (E : Nat → Prop) (x : Nat) :=
  ¬ Right E x ∧ ¬ Right E (x+5) ∧ ¬ Third (Right E) x

/-- The five entries of a block with first heap x. The entry at x is
always nonzero. A true bit indicates a zero Grundy value. -/
def hit (E : Nat → Prop) (n : Nat) :=
  (n%5 = 1 ∧ Right E (n-1)) ∨ (n%5 = 2 ∧ Two E (n-2)) ∨
  (n%5 = 3 ∧ Three E (n-3)) ∨ (n%5 = 4 ∧ Left E (n+1))

theorem center (E : Nat → Prop) (hn : n%5 = 0) : ¬ hit E n := by simp [hit, hn]

theorem one (E : Nat → Prop) (hn : n%5 = 1) :
    hit E n ↔ Right E (n-1) := by simp [hit, hn]

theorem two (E : Nat → Prop) (hn : n%5 = 2) :
    hit E n ↔ Two E (n-2) := by simp [hit, hn]

theorem three (E : Nat → Prop) (hn : n%5 = 3) :
    hit E n ↔ Three E (n-3) := by simp [hit, hn]

theorem four (E : Nat → Prop) (hn : n%5 = 4) :
    hit E n ↔ Left E (n+1) := by simp [hit, hn]

private theorem Family.left_cases (h : Family E b) (l : Left E x) :
    E x ∨ ∃ d, x = d+5 ∧ Link E d := by
  rcases l with e | p
  · exact Or.inl e
  · have := h.shape _ p.1
    exact Or.inr ⟨x-5,by omega,p⟩

private theorem Family.near (h : Family E b) (l : Left E x) :
    ∃ d, E d ∧ d ≤ x ∧ x ≤ d+5 := by
  rcases h.left_cases l with e | ⟨d,rfl,p⟩
  · exact ⟨x,e,by omega,by omega⟩
  · exact ⟨d,p.1,by omega,by omega⟩

private theorem Family.gap (h : Family E b) (e : E x) (f : E y)
    (l : x ≤ 2*y+35) (r : 2*y ≤ x+35) : False := by
  have := h.shape _ e
  have := h.shape _ f
  exact h.separate _ f (by rwa [show 2*y=x by omega])

private theorem Family.fail_two (h : Family E b) (a : ¬ Two E x) :
    ∃ d, E d ∧ ((d ≤ x+5 ∧ x ≤ d+20) ∨ (4*d ≤ x ∧ x ≤ 4*d+20)) := by
  by_cases l : Left E x
  · obtain ⟨d,e,_,_⟩ := h.near l
    exact ⟨d,e,Or.inl ⟨by omega,by omega⟩⟩
  by_cases r : Twice (Right E) x
  · obtain ⟨d,e,_,_⟩ := h.near r.2.2
    have := r.1
    have := r.2.1
    exact ⟨d,e,Or.inr ⟨by omega,by omega⟩⟩
  have t : Third (Left E) (x+5) :=
    Classical.byContradiction fun no => a ⟨l,r,no⟩
  obtain ⟨d,e,_,_⟩ := h.near t.2
  have := t.1
  exact ⟨3*d,h.next _ e,Or.inl ⟨by omega,by omega⟩⟩

private theorem Family.fail_three (h : Family E b) (a : ¬ Three E x) :
    ∃ d, E d ∧ 2*d ≤ x+5 ∧ x ≤ 2*d+30 := by
  by_cases l : Right E x
  · obtain ⟨d,e,_,_⟩ := h.near l.2
    have := l.1
    exact ⟨d,e,by omega,by omega⟩
  by_cases r : Right E (x+5)
  · obtain ⟨d,e,_,_⟩ := h.near r.2
    have := r.1
    exact ⟨d,e,by omega,by omega⟩
  have t : Third (Right E) x :=
    Classical.byContradiction fun no => a ⟨l,r,no⟩
  obtain ⟨d,e,_,_⟩ := h.near t.2.2
  have := t.1
  have := t.2.1
  exact ⟨3*d,h.next _ e,by omega,by omega⟩

/-- Each block has at least one of its two usual zero positions. -/
theorem Family.pair (h : Family E b) (x : Nat) : Two E x ∨ Three E x := by
  by_cases l : Two E x
  · exact Or.inl l
  right
  apply Classical.byContradiction
  intro r
  obtain ⟨u,e,hu⟩ := h.fail_two l
  obtain ⟨v,f,_,_⟩ := h.fail_three r
  rcases hu with t | t
  · exact h.gap e f (by omega) (by omega)
  · exact h.gap f e (by omega) (by omega)

theorem Family.left_three (h : Family E b) (l : Left E x) : Three E x :=
  (h.pair x).resolve_left (fun e => e.1 l)

theorem Family.right_two (h : Family E b) (r : Right E x) : Two E x :=
  (h.pair x).resolve_right (fun e => e.1 r)

private theorem Family.free_zero (h : Family E b) (hn : 5 ≤ n) (r : n%5=0) :
    ¬ Free 2 3 (hit E) n := by
  rintro ⟨a,c,_⟩
  rw [three _ (by omega),show n-2-3=n-5 by omega] at a
  rw [two _ (by omega),show n-3-2=n-5 by omega] at c
  exact a ((h.pair _).resolve_left c)

private theorem Family.free_one (h : Family E b) (hn : 6 ≤ n) (r : n%5=1) :
    Free 2 3 (hit E) n ↔ Right E (n-1) := by
  constructor
  · rintro ⟨_,a,d,t⟩
    rw [three _ (by omega),show n-3-3=n-6 by omega] at a
    apply Classical.byContradiction
    intro miss
    apply a
    refine ⟨?_,by rwa [show n-6+5=n-1 by omega],?_⟩
    · intro old
      have := old.1
      apply d (by omega)
      rw [three _ (by omega),show n/2-3=(n-6)/2 by omega]
      exact h.left_three old.2
    · intro old
      have := old.1
      apply t (by omega)
      rw [two _ (by omega),show n/3-2=(n-6)/3 by omega]
      exact h.right_two old.2
  · intro a
    have := a.1
    have ht : ¬ 3 ∣ n := by
      rcases h.left_cases a.2 with e | ⟨u,_,p⟩
      · have := h.shape _ e
        omega
      · have := h.shape _ p.1
        omega
    refine ⟨?_,?_,fun d => by omega,fun t => False.elim (ht t)⟩
    · rw [four _ (by omega),show n-2+1=n-1 by omega]
      exact (h.right_two a).1
    · rw [three _ (by omega),Three,show n-3-3+5=n-1 by omega]
      exact fun e => e.2.1 a

private theorem free_two (E : Nat → Prop) (hn : 5 ≤ n) (r : n%5=2) :
    Free 2 3 (hit E) n ↔ Two E (n-2) := by
  have pair : (2 ∣ n → ¬ hit E (n/2)) ↔ ¬ Twice (Right E) (n-2) := by
    constructor
    · rintro a ⟨d,e⟩
      apply a (by omega)
      rw [one _ (by omega),show n/2-1=(n-2)/2 by omega]
      exact e
    · intro a d e
      rw [one _ (by omega),show n/2-1=(n-2)/2 by omega] at e
      exact a ⟨by omega,e⟩
  have triple : (3 ∣ n → ¬ hit E (n/3)) ↔ ¬ Third (Left E) (n-2+5) := by
    constructor
    · rintro a ⟨d,e⟩
      apply a (by omega)
      rw [four _ (by omega),show n/3+1=(n-2+5)/3 by omega]
      exact e
    · intro a d e
      rw [four _ (by omega),show n/3+1=(n-2+5)/3 by omega] at e
      exact a ⟨by omega,e⟩
  unfold Free
  rw [four (n := n-3) _ (by omega),show n-3+1=n-2 by omega,pair,triple]
  exact ⟨fun h => h.2,fun h => ⟨center _ (by omega),h⟩⟩

private theorem free_three (E : Nat → Prop) (hn : 5 ≤ n) (r : n%5=3) :
    Free 2 3 (hit E) n ↔ Three E (n-3) := by
  have pair : (2 ∣ n → ¬ hit E (n/2)) ↔ ¬ Right E (n-3+5) := by
    constructor
    · rintro a ⟨d,e⟩
      apply a (by omega)
      rw [four _ (by omega),show n/2+1=(n-3+5)/2 by omega]
      exact e
    · intro a d e
      rw [four _ (by omega),show n/2+1=(n-3+5)/2 by omega] at e
      exact a ⟨by omega,e⟩
  have triple : (3 ∣ n → ¬ hit E (n/3)) ↔ ¬ Third (Right E) (n-3) := by
    constructor
    · rintro a ⟨d,e⟩
      apply a (by omega)
      rw [one _ (by omega),show n/3-1=(n-3)/3 by omega]
      exact e
    · intro a d e
      rw [one _ (by omega),show n/3-1=(n-3)/3 by omega] at e
      exact a ⟨by omega,e⟩
  unfold Free
  rw [one _ (by omega),show n-2-1=n-3 by omega,pair,triple]
  exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,center _ (by omega),h.2⟩⟩

theorem Family.left_pure (h : Family E b) (d : 3 ∣ x) :
    Left E x ↔ E x := by
  refine ⟨fun a => ?_,Or.inl⟩
  rcases h.left_cases a with e | ⟨u,e,p⟩
  · exact e
  · have := h.shape _ p.1
    omega

private theorem Family.no_half (h : Family E b) (e : E x) : ¬ E (x/2) := by
  intro f
  have := h.shape _ e
  apply h.separate _ f
  rwa [show 2*(x/2)=x by omega]

/-- At an event, a missing ordinary zero two steps after its half
is precisely the interaction with the event one eighth as large. -/
theorem Family.link_iff (h : Family E b) (e : E x) :
    Link E x ↔ ¬ Two E (x/2) := by
  have := h.shape _ e
  constructor
  · rintro ⟨_,d,f⟩ a
    apply a.2.1
    refine ⟨by omega,by omega,Or.inl ?_⟩
    rwa [show x/2/2/2=x/8 by omega]
  · intro miss
    have p : Twice (Right E) (x/2) := by
      apply Classical.byContradiction
      intro no
      apply miss
      refine ⟨fun r => h.no_half e ((h.left_pure (by omega)).mp r),no,?_⟩
      intro q
      have := q.1
      omega
    have := p.1
    have := p.2.1
    refine ⟨e,by omega,?_⟩
    rw [show x/8=x/2/2/2 by omega]
    exact (h.left_pure (by omega)).mp p.2.2

private theorem Family.late_odd (h : Family E b) (l : Link E x) :
    Two E ((3*x+10)/2) := by
  have := h.shape _ l.1
  have := l.2.1
  refine ⟨?_,?_,?_⟩
  · intro f
    rcases h.left_cases f with e | ⟨u,d,p⟩
    · have := h.shape _ e
      omega
    · apply h.no_half (h.next _ l.1)
      rw [show 3*x/2=u by omega]
      exact p.1
  · intro f
    have := f.1
    omega
  · intro f
    have := f.1
    omega

private theorem Family.free_four (h : Family E b) (hn : b+10 ≤ n) (r : n%5=4) :
    Free 2 3 (hit E) n ↔ Left E (n+1) := by
  unfold Free
  rw [two _ (by omega),show n-2-2=n-4 by omega,one _ (by omega),
    show n-3-1=n-4 by omega]
  constructor
  · rintro ⟨a,_,d,t⟩
    by_cases l : Left E (n-4)
    · rcases h.left_cases l with e | ⟨u,hu,p⟩
      · have := h.shape _ e
        right
        rw [show n+1-5=n-4 by omega,h.link_iff e]
        intro yes
        apply d (by omega)
        rw [two _ (by omega),show n/2-2=(n-4)/2 by omega]
        exact yes
      · have := h.shape _ p.1
        exfalso
        apply t (by omega)
        rw [three _ (by omega),show n/3-3=u/3 by omega]
        exact h.left_three (Or.inl (h.prev _ (by omega) p.1))
    by_cases q : Twice (Right E) (n-4)
    · have := q.1
      exfalso
      apply d (by omega)
      rw [two _ (by omega),show n/2-2=(n-4)/2 by omega]
      exact h.right_two q.2
    have v : Third (Left E) (n-4+5) :=
      Classical.byContradiction fun no => a ⟨l,q,no⟩
    have := v.1
    rcases h.left_cases v.2 with e | ⟨u,hu,p⟩
    · left
      have k := h.next _ e
      rwa [show 3*((n-4+5)/3)=n+1 by omega] at k
    · have := h.shape _ p.1
      exfalso
      apply d (by omega)
      rw [two _ (by omega),show n/2-2=(3*u+10)/2 by omega]
      exact h.late_odd p
  · intro l
    rcases h.left_cases l with e | ⟨u,hu,p⟩
    · have := h.shape _ e
      have a : ¬ Two E (n-4) := by
        intro f
        apply f.2.2
        rw [show n-4+5=n+1 by omega]
        exact ⟨by omega,Or.inl (h.prev _ (by omega) e)⟩
      exact ⟨a,((h.pair _).resolve_left a).1,fun d => by omega,fun t => by omega⟩
    · have := h.shape _ p.1
      have e : E (n-4) := by rw [show n-4=u by omega]; exact p.1
      refine ⟨fun f => f.1 (Or.inl e),(h.left_three (Or.inl e)).1,?_,fun t => by omega⟩
      intro d
      rw [two _ (by omega),show n/2-2=u/2 by omega]
      exact (h.link_iff p.1).mp p

/-- Every heap beyond the final birth buffer obeys the exact zero rule. -/
theorem Family.law (h : Family E b) (hn : b+10 ≤ n) :
    hit E n ↔ Free 2 3 (hit E) n := by
  have p : n%5=0 ∨ n%5=1 ∨ n%5=2 ∨ n%5=3 ∨ n%5=4 := by omega
  rcases p with r | r | r | r | r
  · exact iff_of_false (center _ r) (h.free_zero (by omega) r)
  · exact (one _ r).trans (h.free_one (by omega) r).symm
  · exact (two _ r).trans (free_two _ (by omega) r).symm
  · exact (three _ r).trans (free_three _ (by omega) r).symm
  · exact (four _ r).trans (h.free_four hn r).symm

end IMark.Long.SparseWaves.RayCode23
