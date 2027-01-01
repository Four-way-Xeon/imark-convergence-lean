import IMark.Research.Branch23LowSamples

/-!
# Disjoint initial codes from the full left-neighbour sample

The enumeration skips precisely the four absent bits. The midpoint is
three times the earlier pivot. All other samples have a large code.
-/

namespace IMark.Long.Branch23.Low

def offset (i : Nat) :=
  if i < 41140 then i else if i < 100187 then i+2 else if i < 159235 then i+3 else i+4

def indices := (List.range 392606).map (fun i => 3*first+offset i)

variable {m n d : Nat}

theorem offsets (j : Nat) (hi : j < 392610) :
    Good j ↔ ∃ i, i < 392606 ∧ offset i = j := by
  unfold Good
  constructor
  · intro h
    by_cases a : j < 41140
    · exact ⟨j,by omega,by unfold offset; repeat' first | omega | split⟩
    by_cases b : j < 100189
    · exact ⟨j-2,by omega,by unfold offset; repeat' first | omega | split⟩
    by_cases c : j < 159238
    · exact ⟨j-3,by omega,by unfold offset; repeat' first | omega | split⟩
    exact ⟨j-4,by omega,by unfold offset; repeat' first | omega | split⟩
  rintro ⟨i,hi,rfl⟩
  unfold offset
  split <;> try omega
  split <;> try omega
  split <;> omega

private theorem use_offset {i : Nat} (hi : i < 392606) : offset i < 392610 := by
  unfold offset
  split <;> try omega
  split <;> try omega
  split <;> omega

theorem inside : m ∈ indices ↔ 3*first ≤ m ∧ m < 3*first+392610 ∧ Sample m := by
  rw [indices,List.mem_map]
  constructor
  · rintro ⟨i,hi,rfl⟩
    have e := use_offset (List.mem_range.mp hi)
    exact ⟨by omega,by omega,(samples _ e).mpr ((offsets _ e).mpr ⟨i,List.mem_range.mp hi,rfl⟩)⟩
  rintro ⟨l,u,z⟩
  have e : m-3*first < 392610 := by omega
  rw [show m = 3*first+(m-3*first) by omega] at z
  obtain ⟨i,hi,eq⟩ := (offsets _ e).mp ((samples _ e).mp z)
  exact ⟨i,List.mem_range.mpr hi,by omega⟩

theorem size : indices.length = 392606 := by simp [indices]

theorem unique : indices.Nodup := by
  apply List.Pairwise.map _ _ List.nodup_range
  intro i j h e
  unfold offset at e
  split at e <;> repeat' first | omega | split at e

private theorem span : first+76699 = pivot ∧ 76699*(4*10^57) < first := by
  decide +kernel

private theorem gap (different : m ≠ n) (x : d ∣ m) (y : d ∣ n) :
    d ≤ m-n ∨ d ≤ n-m := by
  by_cases lt : n < m
  · exact .inl (Nat.le_of_dvd (by omega) (Nat.dvd_sub x y))
  exact .inr (Nat.le_of_dvd (by omega) (Nat.dvd_sub y x))

private theorem middle : 3*pivot = 2^62*3^93 := by decide +kernel

private theorem close (h : m ∈ indices) (off : m ≠ 3*pivot) (x : d ∣ m)
    (y : d ∣ 2^62*3^93) : d ≤ 230097 := by
  rw [← middle] at y
  have := gap off x y
  have := inside.mp h
  have := span.1
  omega

private theorem factors (h : m ∈ indices) :
    ∃ i j, m = 2^i * 3^j * code first m := by
  obtain ⟨a,b,_⟩ := inside.mp h
  have := span.2
  obtain ⟨i,j,e,_⟩ := code_factor (by omega : 0 < m) (by omega : m+1 < 18*first)
  exact ⟨i,j,e⟩

theorem giant (h : m ∈ indices) (off : m ≠ 3*pivot) : 4*10^57 < code first m := by
  obtain ⟨i,j,e⟩ := factors h
  have d : 2^i * 3^j ∣ m := ⟨_,e⟩
  have a : i ≤ 62 := by
    apply Classical.byContradiction
    intro no
    have t : 2^62 ∣ m := Nat.dvd_trans
      (Nat.dvd_mul_right_of_dvd (Nat.pow_dvd_pow _ (by omega)) _) d
    have := close h off t (Nat.dvd_mul_right _ _)
    omega
  have b : j ≤ 93 := by
    apply Classical.byContradiction
    intro no
    have t : 3^93 ∣ m := Nat.dvd_trans
      (Nat.dvd_mul_left_of_dvd (Nat.pow_dvd_pow _ (by omega)) _) d
    have := close h off t (Nat.dvd_mul_left _ _)
    omega
  have lim := close h off d (Nat.mul_dvd_mul (Nat.pow_dvd_pow _ a) (Nat.pow_dvd_pow _ b))
  have := Nat.mul_le_mul_right (code first m) lim
  have := (inside.mp h).1
  have := span.2
  omega

private theorem divides (h : m ∈ indices) : code first m ∣ m := by
  obtain ⟨i,j,e⟩ := factors h
  exact ⟨2^i*3^j,by rwa [Nat.mul_comm]⟩

theorem separate (h : m ∈ indices) (f : n ∈ indices) (ne : m ≠ n) :
    code first m ≠ code first n := by
  intro eq
  have := gap ne (divides h) (eq.symm ▸ divides f)
  have := inside.mp h
  have := inside.mp f
  by_cases off : m = 3*pivot
  · have := giant f (by omega)
    omega
  have := giant h off
  omega

theorem midpoint : 3*pivot ∈ indices := by
  apply List.mem_map.mpr
  refine ⟨230093,List.mem_range.mpr (by decide),?_⟩
  change 3*first+offset 230093 = 3*pivot
  decide +kernel

def ceiling := 72*(3*first+392609)

private theorem cap {m t : Nat} (u : m < 3*first+392610) (c : t ≤ 72*m) : t ≤ ceiling := by
  exact Nat.le_trans c (Nat.mul_le_mul_left 72 (Nat.le_of_lt_succ u))

private theorem choose_all {Q : List Nat} (sub : ∀ q ∈ Q, q ∈ indices) :
    ∃ T : List Nat, (T.map (code first)).map (decode first) = Q.map (code first) ∧
      ∀ t ∈ T, 0 < t ∧ first ≤ t ∧ t ≤ ceiling ∧ Hit t ∧
        ∃ q ∈ Q, decode first (code first t) = code first q := by
  induction Q with
  | nil => exact ⟨[],rfl,by simp⟩
  | cons q Q ih =>
    obtain ⟨l,u,z⟩ := inside.mp (sub _ (by simp : q ∈ q::Q))
    have := span.2
    obtain ⟨t,a,b,c,d,e⟩ := enter z l (by omega)
    obtain ⟨T,f,g⟩ := ih (fun m h => sub m (by simp [h]))
    refine ⟨t::T,by simp [e,f],?_⟩
    intro r hr
    rcases List.mem_cons.mp hr with rfl|hr
    · exact ⟨a,b,cap u c,d,q,List.mem_cons_self,e⟩
    obtain ⟨pos,bound,cap,hit,m,mem,eq⟩ := g r hr
    exact ⟨pos,bound,cap,hit,m,by simp [mem],eq⟩

theorem choose_distinct {Q : List Nat} (sub : ∀ q ∈ Q, q ∈ indices) (nd : Q.Nodup) :
    ∃ T : List Nat, T.length = Q.length ∧ (T.map (code first)).Nodup ∧
      ∀ t ∈ T, 0 < t ∧ first ≤ t ∧ t ≤ ceiling ∧ Hit t ∧
        ∃ q ∈ Q, decode first (code first t) = code first q := by
  obtain ⟨T,e,h⟩ := choose_all sub
  have z : (Q.map (code first)).Nodup :=
    (nd.imp_of_mem (S := fun i j => code first i ≠ code first j)
      (fun x y ne => separate (sub _ x) (sub _ y) ne)).map _ (fun _ _ x => x)
  rw [← e] at z
  exact ⟨T,by simpa using congrArg List.length e,z.of_map _ (fun _ _ u v => u (congrArg _ v)),h⟩

theorem batch :
    ∃ Q : List Nat, Q.length = 392606 ∧ (Q.map (code first)).Nodup ∧
      ∀ q ∈ Q, 0 < q ∧ first ≤ q ∧ q ≤ ceiling ∧ Hit q := by
  obtain ⟨Q,e,nd,h⟩ := choose_distinct (Q := indices) (fun _ p => p) unique
  refine ⟨Q,e.trans size,nd,?_⟩
  intro q hq
  obtain ⟨a,b,c,d,_⟩ := h _ hq
  exact ⟨a,b,c,d⟩

end IMark.Long.Branch23.Low
