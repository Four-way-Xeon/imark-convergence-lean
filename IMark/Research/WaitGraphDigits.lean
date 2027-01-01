import IMark.Research.WaitReader

/-!
# Reading simultaneous digits

A word of length n represents any pair of natural numbers below b^n.
Appending t multiplies both coordinates by b^|t| and adds the values
of t. No restriction on leading zeroes is needed.
-/

namespace IMark.Driven.Joint

variable {b : Nat} {Q : Type}

private theorem number_sum (ds : List (Fin b)) (a c : Nat) :
    number b (a+c) ds = b^ds.length*a + number b c ds := by
  induction ds generalizing a c with
  | nil => simp [number]
  | cons d ds ih =>
    change number b (b*(a+c)+d.val) ds = b^(ds.length+1)*a + number b (b*c+d.val) ds
    rw [Nat.mul_add,Nat.add_assoc,ih,Nat.pow_succ,Nat.mul_assoc]

theorem number_append (ds : List (Fin b)) (a : Nat) :
    number b a ds = b^ds.length*a + number b 0 ds :=
  number_sum ds a 0

theorem number_concat (u v : List (Fin b)) (a : Nat) :
    number b a (u++v) = b^v.length*number b a u + number b 0 v := by
  rw [show number b a (u++v) = number b (number b a u) v by
    simp only [number,List.foldl_append]]
  exact number_append v _

theorem fst_append (u v : List (Letter b)) : fst (u++v) = b^v.length*fst u + fst v := by
  simp only [fst,List.map_append,number_concat,List.length_map]

theorem snd_append (u v : List (Letter b)) : snd (u++v) = b^v.length*snd u + snd v := by
  simp only [snd,List.map_append,number_concat,List.length_map]

theorem fst_digit (w : List (Letter b)) (d : Letter b) :
    fst (w++[d]) = b*fst w + d.1.val := by
  rw [fst_append]
  simp [fst,number]

theorem snd_digit (w : List (Letter b)) (d : Letter b) :
    snd (w++[d]) = b*snd w + d.2.val := by
  rw [snd_append]
  simp [snd,number]

theorem number_lt (_hb : 0 < b) (ds : List (Fin b)) : number b 0 ds < b^ds.length := by
  induction ds with
  | nil => simp [number]
  | cons d ds ih =>
    change number b (b*0+d.val) ds < b^(ds.length+1)
    rw [Nat.mul_zero,Nat.zero_add,number_append,Nat.pow_succ]
    exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left ih _)
      (by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ d.isLt)

theorem fst_lt (hb : 0 < b) (w : List (Letter b)) : fst w < b^w.length := by
  simpa only [fst,List.length_map] using number_lt hb (w.map Prod.fst)

theorem snd_lt (hb : 0 < b) (w : List (Letter b)) : snd w < b^w.length := by
  simpa only [snd,List.length_map] using number_lt hb (w.map Prod.snd)

theorem pair_fixed (hb : 0 < b) (a c n : Nat) (ha : a < b^n) (hc : c < b^n) :
    ∃ w : List (Letter b), w.length=n ∧ fst w=a ∧ snd w=c := by
  induction n generalizing a c with
  | zero =>
    simp only [Nat.pow_zero] at ha hc
    exact ⟨[],rfl,by change 0=a; omega,by change 0=c; omega⟩
  | succ n ih =>
    rw [Nat.pow_succ] at ha hc
    obtain ⟨w,l,x,y⟩ := ih (a/b) (c/b)
      ((Nat.div_lt_iff_lt_mul hb).mpr ha) ((Nat.div_lt_iff_lt_mul hb).mpr hc)
    let d : Letter b := (⟨a%b,Nat.mod_lt _ hb⟩,⟨c%b,Nat.mod_lt _ hb⟩)
    refine ⟨w++[d],by simp [l],?_,?_⟩
    · rw [fst_digit,x]
      exact Nat.div_add_mod a b
    · rw [snd_digit,y]
      exact Nat.div_add_mod c b

theorem pair_word (hb : 1 < b) (a c : Nat) :
    ∃ w : List (Letter b), fst w=a ∧ snd w=c := by
  have big := Nat.lt_pow_self (n := a+c) hb
  obtain ⟨w,_,x,y⟩ := pair_fixed (by omega : 0 < b) a c (a+c) (by omega) (by omega)
  exact ⟨w,x,y⟩

theorem Reader.run_append (A : Reader b Q) (q : Q) (u v : List (Letter b)) :
    A.run q (u++v) = A.run (A.run q u) v := by
  simp only [Reader.run,List.foldl_append]

end IMark.Driven.Joint
