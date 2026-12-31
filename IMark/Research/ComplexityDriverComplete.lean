import IMark.Research.ComplexityDriverVerify

/-!
# Completeness of the finite verifier

An M-state candidate gives finitely many possible data signatures.
In a sufficiently long digit string, two nested prefixes have the same
signature. Deleting the intervening digits preserves all the data at
the end of the word. Consequently every heap is represented below an
explicit finite cutoff, and every correct leading-zero-normalized
candidate admits a finite successful certificate.
-/

namespace IMark.Driven.Candidate

open IMark.Long.Complexity

variable {b M i j m n k L : Nat}

private theorem prod_pos (D : List Nat) (h : ∀ d ∈ D, 1 < d) : 0 < D.prod := by
  induction D with
  | nil => decide
  | cons d D ih =>
    rw [List.prod_cons]
    exact Nat.mul_pos (Nat.lt_trans Nat.zero_lt_one (h d (by simp)))
      (ih fun i hi => h i (by simp [hi]))

private theorem dvd_prod {d : Nat} {D : List Nat} (h : d ∈ D) : d ∣ D.prod := by
  induction D with
  | nil => contradiction
  | cons t D ih =>
    rw [List.prod_cons]
    rcases List.mem_cons.mp h with rfl | h'
    · exact Nat.dvd_mul_right _ _
    · exact Nat.dvd_mul_left_of_dvd (ih h') _

/-- An upper bound on the number of possible data signatures. -/
def count (M : Nat) (R : Rules) :=
  (R.w+1) * (M^(R.w+1) * (M^R.D.length * R.D.prod))

variable (C : Candidate b M) (hb : 1 < b) (R : Rules)

private def lags (n i : Nat) : Nat := (C.run hb (n-i)).val

private def quotients (n i : Nat) : Nat :=
  (C.run hb (n/(R.D[i]?.getD 2))).val

private theorem lag_lt (n i : Nat) : C.lags hb n i < M := (C.run hb _).isLt

private theorem quot_lt (n i : Nat) : C.quotients hb R n i < M := (C.run hb _).isLt

private def signature (n : Nat) : Fin (count M R) :=
  ⟨min n R.w + (R.w+1) *
    (pack M (C.lags hb n) (R.w+1) + M^(R.w+1) *
      (pack M (C.quotients hb R n) R.D.length + M^R.D.length * (n%R.D.prod))),
    pair_lt (by omega : min n R.w < R.w+1)
      (pair_lt (pack_lt (C.lag_lt hb n) _)
        (pair_lt (pack_lt (C.quot_lt hb R n) _) (Nat.mod_lt _ (prod_pos _ R.divs))))⟩

private theorem similar_of_signature (e : C.signature hb R m = C.signature hb R n) :
    C.Similar hb R m n := by
  obtain ⟨hm,he⟩ := pair_unique (by omega : min m R.w < R.w+1)
    (by omega : min n R.w < R.w+1) (congrArg Fin.val e)
  obtain ⟨hl,hq⟩ := pair_unique (pack_lt (C.lag_lt hb m) (R.w+1))
    (pack_lt (C.lag_lt hb n) (R.w+1)) he
  obtain ⟨hv,hr⟩ := pair_unique (pack_lt (C.quot_lt hb R m) R.D.length)
    (pack_lt (C.quot_lt hb R n) R.D.length) hq
  refine ⟨hm,fun i hi => Fin.ext (unpack (C.lag_lt hb m) (C.lag_lt hb n) hl i (by omega)),?_⟩
  intro d hd
  have hd' := dvd_prod hd
  constructor
  · rw [← Nat.mod_mod_of_dvd m hd',← Nat.mod_mod_of_dvd n hd',hr]
  · obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hd
    have eq := unpack (C.quot_lt hb R m) (C.quot_lt hb R n) hv i hi
    simp only [quotients,List.getElem?_eq_getElem hi,Option.getD_some] at eq
    exact Fin.ext eq

/-- Similarity survives appending the same suffix of any fixed length. -/
theorem suffix (h₀ : C.Leading hb) (h : C.Similar hb R m n) (hi : i < b^k) :
    C.Similar hb R (b^k*m+i) (b^k*n+i) := by
  induction k generalizing i with
  | zero => simpa [show i = 0 by simpa using hi] using h
  | succ k ih =>
    have hlt : i/b < b^k := by
      rw [Nat.div_lt_iff_lt_mul (by omega)]
      rwa [Nat.pow_succ] at hi
    let a : Fin b := ⟨i%b,Nat.mod_lt _ (by omega)⟩
    have eq (u : Nat) : b^(k+1)*u+i = b*(b^k*u+i/b)+a.val := by
      rw [Nat.pow_succ',Nat.mul_add,Nat.mul_assoc,Nat.add_assoc]
      exact congrArg (b*(b^k*u) + ·) (Nat.div_add_mod i b).symm
    rw [eq m, eq n]
    exact C.extend hb R h₀ (ih hlt) a

/-- Every heap is similar to a short representative. -/
theorem covered (h₀ : C.Leading hb) (n : Nat) :
    ∃ i < b^count M R, C.Similar hb R i n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hn : n < b^count M R
    · exact ⟨n,hn,C.refl hb R n⟩
    obtain ⟨i,j,hij,hj,e⟩ := Gaps.collision (N := count M R)
      (fun k => C.signature hb R (n/b^k))
    have hp : 0 < b^i := Nat.pow_pos (by omega)
    have he : n/b^j < n/b^i := by
      have hle := Nat.pow_le_pow_right (by omega : 0 < b) (Nat.le_trans (Nat.le_of_lt hij) hj)
      have ht : 1 < b^(j-i) := Nat.lt_of_le_of_lt (by omega) (Nat.lt_pow_self hb)
      have h := Nat.div_lt_self (Nat.div_pos (by omega : b^i ≤ n) hp) ht
      rwa [Nat.div_div_eq_div_mul,← Nat.pow_add,Nat.add_sub_of_le (Nat.le_of_lt hij)] at h
    have hlt := Nat.mul_lt_mul_of_pos_left he hp
    have hn' := Nat.div_add_mod n (b^i)
    have h := C.suffix hb R h₀ (C.similar_of_signature hb R e.symm) (Nat.mod_lt n hp)
    rw [hn'] at h
    obtain ⟨u,hu,hs⟩ := ih (b^i*(n/b^j)+n%b^i) (by omega)
    exact ⟨u,hu,C.trans hb R hs h⟩

theorem rep_of_witness (h : ∃ i ≤ L, C.Similar hb R i n) :
    C.Similar hb R (C.rep hb R L n).val n := by
  unfold rep
  cases he : (List.finRange (L+1)).find? (fun i => decide (C.Similar hb R i.val n)) with
  | some i =>
    have hs := List.find?_some he
    exact of_decide_eq_true hs
  | none =>
    obtain ⟨i,hi,hs⟩ := h
    let a : Fin (L+1) := ⟨i,by omega⟩
    exact False.elim (List.find?_eq_none.mp he a (List.mem_finRange _) (decide_eq_true hs))

/-- At a worst-case bound the verifier is both sound and complete.
Smaller certificates are usually much more practical. -/
theorem verify_iff (hL : b^count M R ≤ L+1) :
    C.verify hb R L = true ↔ C.Leading hb ∧ C.val hb = R.value := by
  constructor
  · intro h
    exact ⟨(of_decide_eq_true h).1,C.correct hb R h⟩
  · rintro ⟨h₀,hv⟩
    apply decide_eq_true
    refine ⟨h₀,?_,?_⟩
    · intro i _ a
      obtain ⟨m,hm,hs⟩ := C.covered hb R h₀ (b*i+a.val)
      exact C.rep_of_witness hb R ⟨m,by omega,hs⟩
    · intro i _
      rw [hv]
      exact R.value_eq i

theorem certificate_iff :
    (∃ L, C.verify hb R L = true) ↔ C.Leading hb ∧ C.val hb = R.value := by
  constructor
  · rintro ⟨L,h⟩
    exact ⟨(of_decide_eq_true h).1,C.correct hb R h⟩
  · exact fun h => ⟨b^count M R,(C.verify_iff hb R (by omega)).mpr h⟩

/-- A three-way result at sufficient size. Incorrect candidates, including
ones that mishandle leading zeroes, are rejected. The two genuine game
verdicts are exactly characterized by the proposition on the right. -/
theorem verdict_iff (hL : b^count M R ≤ L+1) (answer : Bool) :
    C.verdict hb R L = some answer ↔ C.Leading hb ∧ C.val hb = R.value ∧
      (answer = true ↔ ∃ c, R.PaperBound c) := by
  constructor
  · intro h
    have hv : C.verify hb R L = true := by
      unfold verdict at h
      split at h
      · assumption
      · contradiction
    obtain ⟨h₀,he⟩ := (C.verify_iff hb R hL).mp hv
    exact ⟨h₀,he,C.sound hb R h⟩
  · rintro ⟨h₀,he,ha⟩
    have hv := (C.verify_iff hb R hL).mpr ⟨h₀,he⟩
    rw [verdict,ite_eq_left hv]
    exact congrArg some (Bool.eq_iff_iff.mpr
      (((C.source hb R L).decides R hb (C.reads hb R hv)).trans ha.symm))

end IMark.Driven.Candidate
