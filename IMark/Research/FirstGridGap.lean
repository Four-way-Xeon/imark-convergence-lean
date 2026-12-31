import IMark.Research.FirstGridTriangle

/-!
# Short gaps between projections of new runs in every residue class

A new run starts at a zero preceded by two nonzeros on the progression.
For each residue class, a uniform bound c forces a projected start in
every interval of length 1134(c+1000). All coordinates are integer heap
sizes. The class is specified on the original scale before division.

The proof uses twenty-one consecutive intervals. Each has a mixed row
by the triangle obstruction. A row occurring twice has two consecutive
nonzeros in the earlier interval and a zero in the later one. Its first
zero after the nonzeros starts a new run.
-/

namespace IMark.Long.FirstGrid

variable {u v r A B d m n c : Nat}

/-- A genuine zero separated from earlier zeros in the same residue. -/
def StartAt (u v r n : Nat) : Prop :=
  10 ≤ n ∧ n%5 = r%5 ∧ Z u v n ∧ ¬ Z u v (n-5) ∧ ¬ Z u v (n-10)

def ProjectedAt (u v r x : Nat) : Prop :=
  x%5 = r%5 ∧ ∃ d n, d ∈ divisors ∧ StartAt u v (phase r d) n ∧ x = d*n

/-- The central class stays central under all twenty projections. -/
def Start (u v n : Nat) : Prop :=
  10 ≤ n ∧ 5 ∣ n ∧ Z u v n ∧ ¬ Z u v (n-5) ∧ ¬ Z u v (n-10)

/-- A projection uses only products of two and three. -/
def Projected (u v x : Nat) : Prop := ∃ d n, d ∈ divisors ∧ Start u v n ∧ x = d*n

def span (c : Nat) := 1134*(c+1000)

private theorem first (hn : n%5 = r%5) (hm : m%5 = r%5) (le : n ≤ m)
    (h₀ : ¬ Z u v n) (h₁ : ¬ Z u v (n+5)) (endHit : Z u v m) :
    ∃ x, n+10 ≤ x ∧ x ≤ m ∧ StartAt u v r x := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    have room : n+10 ≤ m := by
      by_cases e : m = n
      · exact (h₀ (e ▸ endHit)).elim
      by_cases e' : m = n+5
      · exact (h₁ (e' ▸ endHit)).elim
      omega
    by_cases a : Z u v (m-5)
    · obtain ⟨x,l,r,h⟩ := ih (m-5) (by omega) (by omega) (by omega) a
      exact ⟨x,l,by omega,h⟩
    by_cases b : Z u v (m-10)
    · obtain ⟨x,l,r,h⟩ := ih (m-10) (by omega) (by omega) (by omega) b
      exact ⟨x,l,by omega,h⟩
    exact ⟨m,room,Nat.le_refl _,by omega,hm,endHit,a,b⟩

theorem divisor_range (h : d ∈ divisors) : 1 ≤ d ∧ d ≤ 162 :=
  (show ∀ i ∈ divisors, 1 ≤ i ∧ i ≤ 162 by decide +kernel) d h

private theorem from_two {C E : Nat} (hd : d ∈ divisors) (bc : B ≤ C)
    (x : ¬ DenseAt u v r A B d) (y : ¬ DryAt u v r C E d) :
    ∃ t, A ≤ t ∧ t ≤ E ∧ ProjectedAt u v r t := by
  unfold DenseAt at x
  unfold DryAt at y
  simp only [Classical.not_forall,not_or] at x
  simp only [Classical.not_forall,Classical.not_not] at y
  obtain ⟨n,h₅,lo,hi,a,b⟩ := x
  obtain ⟨m,h₅',lo',hi',z⟩ := y
  have le := Nat.le_of_mul_le_mul_left (Nat.le_trans hi (Nat.le_trans bc lo'))
    (divisor_range hd).1
  obtain ⟨q,a',b',start⟩ := first h₅ h₅' le a b z
  refine ⟨d*q, Nat.le_trans lo (Nat.mul_le_mul_left d (by omega)),
    Nat.le_trans (Nat.mul_le_mul_left d b') hi',?_,d,q,hd,start,rfl⟩
  have unit := (show ∀ i ∈ divisors, ¬5 ∣ i by decide +kernel) d hd
  have eq := phase_mul r 1 d unit
  rw [Nat.one_mul] at eq
  rw [Nat.mul_mod, start.2.1, ← Nat.mul_mod, eq]
  simp [phase]

private theorem repeated (f : Nat → Nat) (h : ∀ i, f i ∈ divisors) :
    ∃ i j, i < j ∧ j < 21 ∧ f i = f j := by
  apply Classical.byContradiction
  intro no
  let L := (List.range 21).map f
  have nd : L.Nodup := by
    unfold L
    rw [List.nodup_iff_pairwise_ne,List.pairwise_iff_getElem]
    intro i j hi hj ij
    simp only [List.length_map,List.length_range] at hj
    simp only [List.getElem_map,List.getElem_range]
    exact fun eq => no ⟨i,j,ij,hj,eq⟩
  have sub : L ⊆ divisors := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
    exact h i
  have := nd.length_le_of_subset sub
  simp only [L,List.length_map,List.length_range] at this
  exact (by decide : ¬ 21 ≤ divisors.length) this

/-- A uniform convergence bound puts an explicit upper bound on gaps
between the twenty projections of starts. -/
theorem projected_gap_at (g : Rules u v) (hc : PaperBound u v c) (A r : Nat) :
    ∃ t, A ≤ t ∧ t ≤ A+span c ∧ ProjectedAt u v r t := by
  let w := 54*(c+1000)
  let p := fun i : Nat => A+i*w
  have pick (i : Nat) : ∃ d, d ∈ divisors ∧ ¬ DenseAt u v r (p i) (p (i+1)) d ∧
      ¬ DryAt u v r (p i) (p (i+1)) d := by
    apply mixed_at g r hc
    change A+i*w+w ≤ A+(i+1)*w
    rw [Nat.succ_mul i w,Nat.add_assoc]
    exact Nat.le_refl _
  obtain ⟨f,hf⟩ := Classical.skolem.mp pick
  obtain ⟨i,j,lt,le,eq⟩ := repeated f (fun i => (hf i).1)
  have between : p (i+1) ≤ p j := Nat.add_le_add_left (Nat.mul_le_mul_right w lt) _
  have right : p (j+1) ≤ A+span c := by
    have scale : 21*w = span c := by unfold w span; rw [←Nat.mul_assoc]
    rw [← scale]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right w le) _
  have g := (hf i).2.1
  rw [eq] at g
  obtain ⟨t,lo,hi,z⟩ := from_two (hf j).1 between g (hf j).2.2
  exact ⟨t,Nat.le_trans (Nat.le_add_right _ _) lo,Nat.le_trans hi right,z⟩

theorem projected_gap (g : Rules u v) (hc : PaperBound u v c) (A : Nat) :
    ∃ t, A ≤ t ∧ t ≤ A+span c ∧ Projected u v t := by
  obtain ⟨_,lo,hi,_,d,n,hd,h,rfl⟩ := projected_gap_at g hc A 0
  have hn : n%5 = 0 := by simpa [phase] using h.2.1
  exact ⟨_,lo,hi,d,n,hd,⟨h.1,by omega,h.2.2⟩,rfl⟩

/-- Every sufficiently long projection-free interval disproves its
corresponding candidate bound. There is no lower cutoff on the start. -/
theorem refute (g : Rules u v) (A c : Nat)
    (h : ∀ d ∈ divisors, ∀ n, A ≤ d*n → d*n ≤ A+span c → ¬ Start u v n) :
    ¬ PaperBound u v c := by
  intro hc
  obtain ⟨_,lo,hi,d,n,hd,z,rfl⟩ := projected_gap g hc A
  exact h d hd n lo hi z

theorem no_bound (g : Rules u v) (h : ∀ L, ∃ A, ∀ d ∈ divisors, ∀ n,
    A ≤ d*n → d*n ≤ A+L → ¬ Start u v n) : ¬ ∃ c, PaperBound u v c := by
  rintro ⟨c,hc⟩
  obtain ⟨A,miss⟩ := h (span c)
  exact refute g A c miss hc

end IMark.Long.FirstGrid
