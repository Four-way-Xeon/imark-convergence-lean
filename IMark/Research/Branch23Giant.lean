import IMark.Research.Branch23Packing
import IMark.Research.Branch23Samples

/-!
# 130870 disjoint continuations

The centre of the sampled interval is 2^62·3^92. Away from this one
centre, the product of all factors of two and three divides the
distance to the centre. Thus the remaining factor exceeds 4·10^57,
which in particular exceeds the length of the interval.
-/

namespace IMark.Long.Branch23

open SparseWaves.RayCode23

def block := List.range' first 130870

variable {q r d N : Nat} {S : Nat → Prop}

private theorem span : first + 76699 = pivot ∧ 76699*(4*10^57) < first := by
  decide +kernel

theorem in_block : q ∈ block ↔ first ≤ q ∧ q < first+130870 := by
  rw [block,List.mem_range']
  constructor
  · rintro ⟨i,hi,e⟩
    omega
  rintro ⟨a,b⟩
  exact ⟨q-first,by omega,by omega⟩

theorem size : block.length = 130870 := List.length_range'

private theorem gap (different : q ≠ r) (x : d ∣ q) (y : d ∣ r) :
    d ≤ q-r ∨ d ≤ r-q := by
  by_cases lt : r < q
  · exact .inl (Nat.le_of_dvd (by omega) (Nat.dvd_sub x y))
  exact .inr (Nat.le_of_dvd (by omega) (Nat.dvd_sub y x))

private theorem close (h : q ∈ block) (off : q ≠ pivot) (x : d ∣ q) (y : d ∣ pivot) :
    d ≤ 76699 := by
  have := gap off x y
  have := in_block.mp h
  have := span.1
  omega

private theorem factors (h : q ∈ block) :
    ∃ i j, q = 2^i * 3^j * code first q := by
  obtain ⟨a,b⟩ := in_block.mp h
  have := span.2
  obtain ⟨i,j,e,_⟩ := code_factor (by omega : 0 < q) (by omega : q+1 < 18*first)
  exact ⟨i,j,e⟩

/-- Only the midpoint can have a small code. -/
theorem giant (h : q ∈ block) (off : q ≠ pivot) : 4*10^57 < code first q := by
  obtain ⟨i,j,e⟩ := factors h
  have d : 2^i * 3^j ∣ q := ⟨_,e⟩
  have a : i ≤ 62 := by
    apply Classical.byContradiction
    intro no
    have t : 2^62 ∣ q := Nat.dvd_trans
      (Nat.dvd_mul_right_of_dvd (Nat.pow_dvd_pow _ (by omega)) _) d
    have := close h off t (Nat.dvd_mul_right _ _)
    omega
  have b : j ≤ 92 := by
    apply Classical.byContradiction
    intro no
    have t : 3^92 ∣ q := Nat.dvd_trans
      (Nat.dvd_mul_left_of_dvd (Nat.pow_dvd_pow _ (by omega)) _) d
    have := close h off t (Nat.dvd_mul_left _ _)
    omega
  have lim := close h off d (Nat.mul_dvd_mul (Nat.pow_dvd_pow _ a) (Nat.pow_dvd_pow _ b))
  have bd := Nat.mul_le_mul_right (code first q) lim
  have := (in_block.mp h).1
  have := span.2
  omega

private theorem divides (h : q ∈ block) : code first q ∣ q := by
  obtain ⟨i,j,e⟩ := factors h
  exact ⟨2^i*3^j,by rwa [Nat.mul_comm]⟩

theorem separate (h : q ∈ block) (f : r ∈ block) (ne : q ≠ r) :
    code first q ≠ code first r := by
  intro eq
  have g := gap ne (divides h) (eq.symm ▸ divides f)
  have a := in_block.mp h
  have b := in_block.mp f
  by_cases off : q = pivot
  · have := giant f (by omega)
    omega
  have := giant h off
  omega

theorem distinct : (block.map (code first)).Nodup := by
  have nd : block.Nodup := List.nodup_range'
  have p := nd.imp_of_mem (S := fun q r => code first q ≠ code first r)
    (fun h f ne => separate h f ne)
  exact p.map _ (fun _ _ x => x)

theorem supply (h : q ∈ block) : 0 < q ∧ first ≤ q ∧ Hit q := by
  obtain ⟨a,b⟩ := in_block.mp h
  have := span.2
  exact ⟨by omega,a,seed (by omega) (samples q a b)⟩

/-- This is unconditional. The same list of 130870 codes works in
every subsequent window, with no merging even up to powers of 2 and 3. -/
theorem all_windows (hn : first+130869 ≤ N) :
    Matches first block (fun t => N ≤ t ∧ t < 36*N ∧ Hit t) := by
  apply windows
  intro q h
  obtain ⟨a,b,c⟩ := supply h
  have := in_block.mp h
  exact ⟨a,b,by omega,c⟩

theorem many_hits (hn : first+130869 ≤ N) :
    ∃ T : List Nat, T.length = 130870 ∧ T.Nodup ∧ (T.map (code first)).Nodup ∧
      ∀ t ∈ T, N ≤ t ∧ t < 36*N ∧ Hit t := by
  rw [← size]
  exact (all_windows hn).distinct distinct

theorem catalogue (p : Represents S (value 2 3)) : Matches first block S :=
  labels (fun _ h => supply h) p

theorem many_labels (p : Represents S (value 2 3)) :
    ∃ T : List Nat, T.length = 130870 ∧ T.Nodup ∧ (T.map (code first)).Nodup ∧
      ∀ t ∈ T, S t := by
  rw [← size]
  exact (catalogue p).distinct distinct

theorem many_giants (p : Represents S (value 2 3)) :
    ∃ T : List Nat, T.length = 130869 ∧ T.Nodup ∧ (T.map (code first)).Nodup ∧
      ∀ t ∈ T, S t ∧ 4*10^57 < t := by
  have nd : block.Nodup := List.nodup_range'
  have sub : ∀ q ∈ block.erase pivot, q ≠ pivot ∧ q ∈ block :=
    fun _ h => nd.mem_erase_iff.mp h
  have count : (block.erase pivot).length = 130869 := by
    have := span.1
    rw [List.length_erase_of_mem (in_block.mpr (by omega : first ≤ pivot ∧ _)),size]
  have uniq : ((block.erase pivot).map (code first)).Nodup := by
    have a := (nd.erase pivot).imp_of_mem (S := fun q r => code first q ≠ code first r)
      (fun h f ne => separate (sub _ h).2 (sub _ f).2 ne)
    exact a.map _ (fun _ _ x => x)
  have keep : Matches first (block.erase pivot) (fun t => S t ∧ 4*10^57 < t) := by
    apply collect
    intro q h
    obtain ⟨off,mem⟩ := sub _ h
    obtain ⟨a,b,z⟩ := supply mem
    obtain ⟨t,u,e⟩ := z.label a b p
    have := giant mem off
    have := code_le first t
    exact ⟨t,⟨u,by omega⟩,e⟩
  rw [← count]
  exact keep.distinct uniq

theorem failure_iff :
    ¬ Rank.Pointwise 2 3 ↔ ∃ S, Represents S (value 2 3) ∧ Matches first block S ∧
      ∀ T, Represents T (value 2 3) → S = T := by
  constructor
  · intro no
    obtain ⟨S,p,_,unique⟩ := actual_iff.mp no
    exact ⟨S,p,catalogue p,unique⟩
  rintro ⟨S,p,_,unique⟩
  exact actual_iff.mpr ⟨S,p,actual_nonempty p,unique⟩

end IMark.Long.Branch23
