import IMark.Research.Transfer14FrontEightScale

/-!
# Counting eight-term streams on and off the central residue

Using the inputs d(30i+1), with d equal to four or five, gives
two families. One consists of multiples of five and the other
avoids them altogether. Within each family different inflated
anchors are at least 864 apart, leaving a separation of 374 even
after both displacements. The bound includes the last stone of
every stream.
-/

namespace IMark.Long.Train.Eight

variable {c s d m i j : Nat}

private theorem coprime {x : Nat} (hs : Slope c s) (hp : Nat.Coprime x 6) :
    Nat.Coprime x s := by
  obtain ⟨_,a,b,_,_,rfl⟩ := hs
  have dv : 2^a*3^b ∣ 6^(a+b) := by
    rw [show 6^(a+b) = 2^(a+b)*3^(a+b) from Nat.mul_pow 2 3 _]
    exact Nat.mul_dvd_mul (Nat.pow_dvd_pow _ (by omega)) (Nat.pow_dvd_pow _ (by omega))
  exact Nat.Coprime.coprime_dvd_right dv (hp.pow_right _)

private theorem multiple (hs : Slope c s) (i d : Nat) : 216*d ∣ s*(d*(30*i+1)) := by
  have p : 216 ∣ s := by
    obtain ⟨_,a,b,ha,hb,rfl⟩ := hs
    exact Nat.mul_dvd_mul (Nat.pow_dvd_pow 2 ha) (Nat.pow_dvd_pow 3 hb)
  exact Nat.mul_dvd_mul p (Nat.dvd_mul_right _ _)

private theorem phase (hs : Slope c s) (hd : d = 4 ∨ d = 5)
    (r : m%5 = (s*(d*(30*i+1)))%5) : 5 ∣ m ↔ d = 5 := by
  constructor
  · intro e
    have dv : 5 ∣ s*(d*(30*i+1)) := by omega
    have := (coprime hs (by decide : Nat.Coprime 5 6)).dvd_of_dvd_mul_left dv
    rcases hd with rfl|rfl <;> omega
  · intro e
    have dv : 5 ∣ s*(d*(30*i+1)) := by
      rw [e]
      exact Nat.dvd_mul_left_of_dvd (Nat.dvd_mul_right _ _) _
    omega

private theorem recover {t : Nat} (hs : Slope c s) (ht : Slope c t) (hd : 0 < d)
    (eq : s*(d*(30*i+1)) = t*(d*(30*j+1))) : i = j := by
  rw [Nat.mul_left_comm, Nat.mul_left_comm t] at eq
  have e := Nat.eq_of_mul_eq_mul_left hd eq
  have key (z : Nat) : Nat.Coprime (30*z+1) 6 := by
    unfold Nat.Coprime
    rw [Nat.gcd_comm,Nat.gcd_rec,show (30*z+1)%6 = 1 by omega]
    decide
  have ij : 30*i+1 ∣ 30*j+1 := by
    apply (coprime ht (key i)).dvd_of_dvd_mul_left
    rw [← e]
    exact Nat.dvd_mul_left _ _
  have ji : 30*j+1 ∣ 30*i+1 := by
    apply (coprime hs (key j)).dvd_of_dvd_mul_left
    rw [e]
    exact Nat.dvd_mul_left _ _
  have := Nat.dvd_antisymm ij ji
  omega

def Catalogue (N d : Nat) (L : List Nat) : Prop :=
  L.Nodup ∧ (∀ m, m ∈ L → m+35 ≤ N ∧ Stream m ∧ (5 ∣ m ↔ d = 5)) ∧
    ∀ m, m ∈ L → ∀ n, n ∈ L → m < n → m+374 ≤ n

theorem count_of_check (checked : CheckPush) (hc : PaperBound 1 4 c) (N : Nat)
    (hd : d = 4 ∨ d = 5) :
    ∃ L, L.length = (N-320)/(150*limit c) ∧ Catalogue N d L := by
  have hp : 0 < d := by omega
  have ex (i : Nat) := raw_of_check checked hc (x := d*(30*i+1)) (Nat.mul_pos hp (by omega))
  obtain ⟨s,hs⟩ := Classical.skolem.mp ex
  obtain ⟨f,hf⟩ := Classical.skolem.mp hs
  have apart (i j : Nat) (ne : i ≠ j) : f i+374 ≤ f j ∨ f j+374 ≤ f i := by
    obtain ⟨si,li,hi,_⟩ := hf i
    obtain ⟨sj,lj,hj,_⟩ := hf j
    have di := multiple si i d
    have dj := multiple sj j d
    have neq := mt (recover si sj hp (i := i) (j := j)) ne
    rcases hd with rfl|rfl <;> omega
  let q := (N-320)/(150*limit c)
  refine ⟨(List.range q).map f,by simp [q],?_,?_,?_⟩
  · rw [List.nodup_iff_pairwise_ne,List.pairwise_iff_getElem]
    intro i j _ _ h
    simp only [List.getElem_map,List.getElem_range]
    have := apart i j (Nat.ne_of_lt h)
    omega
  · intro m hm
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hm
    obtain ⟨h,_,upper,res,stream⟩ := hf i
    refine ⟨?_,stream,phase h hd res⟩
    have lt := List.mem_range.mp hi
    have le : d*(30*i+1) ≤ 150*q := by rcases hd with rfl|rfl <;> omega
    have h₁ := Nat.mul_le_mul h.1 le
    have h₂ : 150*limit c*q ≤ N-320 := Nat.mul_div_le _ _
    have h₃ : q ≤ N-320 := Nat.div_le_self _ _
    rw [Nat.mul_left_comm (limit c) 150,← Nat.mul_assoc 150 (limit c)] at h₁
    omega
  · intro m hm n hn lt
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hm
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hn
    have := apart i j (fun e => (Nat.ne_of_lt lt) (congrArg f e))
    omega

end IMark.Long.Train.Eight
