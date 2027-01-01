import IMark.Research.CongruenceLift

/-!
# Positive density of uniformly convergent subtraction pairs

Partition the larger subtraction into blocks of 1296. In block b
there are 48b choices of the smaller subtraction below 432b. Each
such choice admits eleven distinct larger subtractions. The list
of witnesses is explicit and requires no game simulation.

For k = floor(N/1296) this gives 264k(k-1) pairs with 0 < u < v < N
and a uniform settling time of at most 688v. Compared with all
(N-1)(N-2)/2 pairs, the limiting lower proportion is 11/34992.
-/

namespace IMark.Long.Planes.Triple

variable {u v b i j k : Nat}

def admissible (u v : Nat) : Prop :=
  v%432 = (33*u)%432 ∨ v%432 = (129*u)%432 ∨
  v%432 = (57*u)%432 ∨ v%648 = (9*u)%648

theorem uniform (odd : u%2 = 1) (du : 3 ∣ u) (unit : ¬9 ∣ u) (ratio : 3*u ≤ v)
    (hv : admissible u v) : PaperBound u v (688*v) := by
  have g : 0 < u ∧ u < v := by omega
  have enlarge (n : Nat) (h : PaperBound u v n) (le : n ≤ 688*v) :
      PaperBound u v (688*v) := by
    refine ⟨by omega,?_⟩
    intro a f q hf hq x late _
    exact h.tail g.1 g.2 hf hq (by omega)
  rcases hv with h|h|h|h
  · exact enlarge _ (cone odd du unit ratio (.inl h)) (by omega)
  · exact enlarge _ (cone odd du unit ratio (.inr h)) (by omega)
  · exact enlarge _ (cone57 odd du unit ratio h) (by omega)
  exact enlarge _ (cone9 odd du unit ratio h) (by omega)

private def short (i : Nat) := 18*(i/2)+12*(i%2)+3

private theorem valid (i : Nat) : (short i)%2 = 1 ∧ 3 ∣ short i ∧ ¬9 ∣ short i := by
  unfold short
  omega

private def slot (u t : Nat) :=
  if t < 3 then (33*u)%432 + 432*t
  else if t < 6 then (129*u)%432 + 432*(t-3)
  else if t < 9 then (57*u)%432 + 432*(t-6)
  else (9*u)%648 + 648*(t-9)

private theorem distinct (odd : u%2 = 1) (unit : ¬9 ∣ u) (du : 3 ∣ u)
    (eq : slot u i = slot u j) : i = j := by
  unfold slot at eq
  repeat' split at eq
  all_goals omega

private def point (b i : Nat) : Nat × Nat :=
  (short (i/11),1296*b + slot (short (i/11)) (i%11))

private theorem point_unique (eq : point b i = point b j) : i = j := by
  have l : short (i/11) = short (j/11) := congrArg Prod.fst eq
  have e : i/11 = j/11 := by unfold short at l; omega
  have r : 1296*b + slot (short (i/11)) (i%11) =
      1296*b + slot (short (j/11)) (j%11) := congrArg Prod.snd eq
  rw [← e] at r
  obtain ⟨odd,du,unit⟩ := valid (i/11)
  have := distinct odd unit du (Nat.add_left_cancel r)
  omega

private theorem point_ok (h : i < 528*b) :
    let p := point b i
    0 < p.1 ∧ p.1 < p.2 ∧ 1296*b ≤ p.2 ∧ p.2 < 1296*(b+1) ∧
      PaperBound p.1 p.2 (688*p.2) := by
  let u := short (i/11)
  let v := 1296*b + slot u (i%11)
  have hu : 0 < u ∧ u < 432*b := by unfold u short; omega
  have hv : 1296*b ≤ v ∧ v < 1296*(b+1) ∧ admissible u v := by
    unfold admissible v slot
    repeat' split
    all_goals omega
  obtain ⟨odd,du,unit⟩ := valid (i/11)
  change 0 < u ∧ u < v ∧ 1296*b ≤ v ∧ v < 1296*(b+1) ∧ PaperBound u v (688*v)
  exact ⟨hu.1,by omega,hv.1,hv.2.1,uniform odd du unit (by change 3*u ≤ v; omega) hv.2.2⟩

def witnesses : Nat → List (Nat × Nat)
  | 0 => []
  | k+1 => witnesses k ++ (List.range (528*k)).map (point k)

theorem size (k : Nat) : (witnesses k).length = 264*(k*(k-1)) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [witnesses,List.length_append,List.length_map,List.length_range,ih,Nat.add_sub_cancel,
      Nat.succ_mul k k]
    have e : k*(k-1)+k = k*k := by
      cases k with
      | zero => rfl
      | succ k => rw [Nat.add_sub_cancel,Nat.mul_succ (k+1) k]
    omega

theorem correct (k : Nat) (p : Nat × Nat) (hp : p ∈ witnesses k) :
    0 < p.1 ∧ p.1 < p.2 ∧ p.2 < 1296*k ∧ PaperBound p.1 p.2 (688*p.2) := by
  induction k with
  | zero => simp [witnesses] at hp
  | succ k ih =>
    rw [witnesses] at hp
    rcases List.mem_append.mp hp with old|new
    · obtain ⟨h,e,b,ok⟩ := ih old
      exact ⟨h,e,by omega,ok⟩
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp new
    obtain ⟨a,b,_,c,ok⟩ := point_ok (List.mem_range.mp hi)
    exact ⟨a,b,c,ok⟩

theorem unique (k : Nat) : (witnesses k).Nodup := by
  induction k with
  | zero => simp [witnesses]
  | succ k ih =>
    rw [witnesses,List.nodup_append]
    refine ⟨ih,List.pairwise_map.mpr ?_,?_⟩
    · exact List.Pairwise.imp (fun h e => h (point_unique e)) List.nodup_range
    intro p hp q hq
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hq
    have lt := (correct k p hp).2.2.1
    have le := (point_ok (List.mem_range.mp hi)).2.2.1
    intro e
    rw [e] at lt
    omega

theorem many (N : Nat) :
    ∃ ps : List (Nat × Nat), ps.Nodup ∧ ps.length = 264*((N/1296)*(N/1296-1)) ∧
      ∀ p ∈ ps, 0 < p.1 ∧ p.1 < p.2 ∧ p.2 < N ∧ PaperBound p.1 p.2 (688*p.2) := by
  refine ⟨witnesses (N/1296),unique _,size _,?_⟩
  intro p hp
  obtain ⟨a,b,c,ok⟩ := correct _ p hp
  exact ⟨a,b,by omega,ok⟩

end IMark.Long.Planes.Triple
