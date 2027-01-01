import IMark.Research.RayFifthLetters

/-!
# Verification from the legal moves, including short initial heaps
-/

namespace IMark.Driven.Fifth

variable {t : Kind} {s r : Letter} {k n i j : Nat}

def score (t : Kind) (k n : Nat) := out t (letter t k n)

private def previous : Vector Nat 4 :=
  #v[0x1818181818181818181846118461181846611800,
    0x1818181818181818181846118461181846611800,
    0x105012018142510142509021602181609021800,
    0x1818142510142509010501201816021609021800]

private def back (t : Kind) (s : Letter) (j : Nat) :=
  ((previous.get t) >>> (8*s.val+2*(j-1)))%4

set_option maxHeartbeats 1500000 in
private theorem cross : ∀ t : Kind, ∀ s r : Letter, adjacent t s r=true →
    ∀ j : Fin 5, 0 < j.val → j.val ≤ v t →
    (small t=true → out t (child t s (6-j.val))=back t r j.val) ∧
    (small t=false → out t (child t s (11-j.val))=back t r j.val ∧
      out t (child t s (16-j.val))=back t r j.val) := by decide +kernel

private theorem left_edge (k : Nat) (a : adjacent t s r=true) (pos : 0 < j) (le : j ≤ v t) :
    out t (child t s (d t k-j))=back t r j := by
  have size := bounds t
  have x := cross t s r a ⟨j,by omega⟩ pos le
  cases e : small t with
  | true => rw [d,ite_eq_left e];exact x.1 e
  | false =>
    rw [d,ite_eq_right (by simp [e])]
    by_cases z : k=0
    · subst k;exact (x.2 e).1
    have same : slot (11+5*k-j)=slot (16-j) := by
      unfold slot;split <;> split <;> omega
    unfold child
    rw [same]
    exact (x.2 e).2

private theorem previous_score (p : 0 < n) (pos : 0 < j) (le : j ≤ v t) :
    score t k (d t k*n-j)=back t (letter t k n) j := by
  cases n with
  | zero => omega
  | succ n =>
    have h := large t k
    have b := bounds t
    rw [Nat.mul_succ,show d t k*n+d t k-j=d t k*n+(d t k-j) by omega,
      score,at_digit _ (by omega)]
    exact left_edge k (links t k n) pos le

private def sub (t : Kind) (s : Letter) (i j : Nat) : List Nat :=
  if j ≤ i then [out t (child t s (i-j))]
  else if s=0 then [] else [back t s (j-i)]

private def div (t : Kind) (s : Letter) (i : Nat) : List Nat :=
  if s ≠ 0 ∧ i=0 then [out t s] else []

private def Formula (t : Kind) (s : Letter) (i : Nat) :=
  out t (child t s i)=mex ((sub t s i (v t) ++ sub t s i (u t)) ++ div t s i)

private instance (t : Kind) (s : Letter) (i : Nat) : Decidable (Formula t s i) := by
  unfold Formula;infer_instance

set_option maxHeartbeats 3000000 in
private theorem local_check : ∀ t : Kind, ∀ s : Letter, ∀ i : Fin 20,
    (small t=true → i.val<6) → Formula t s i.val := by decide +kernel

private theorem formula (s : Letter) (hi : i < d t k) : Formula t s i := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    by_cases low : i < 20
    · exact local_check t s ⟨i,low⟩ (fun h => by rw [d,ite_eq_left h] at hi;exact hi)
    have old := ih (i-5) (by omega) (by omega)
    have b := bounds t
    have step (j : Nat) (le : j ≤ 4) : sub t s i j=sub t s (i-5) j := by
      rw [sub,ite_eq_left (by omega),sub,ite_eq_left (by omega),← child_add t s
        (i := i-5-j) (by omega),show i-5-j+5=i-j by omega]
    have v' : div t s i = div t s (i-5) := by
      unfold div;rw [ite_eq_right (by omega),ite_eq_right (by omega)]
    unfold Formula at *
    rw [step (v t) b.2.2,step (u t) (by omega),v']
    rw [← child_add t s (i := i-5) (by omega),show i-5+5=i by omega] at old
    exact old

private theorem choice (hi : i < d t k) (pos : 0 < j) (le : j ≤ v t) :
    (if j ≤ d t k*n+i then [score t k (d t k*n+i-j)] else []) =
      sub t (letter t k n) i j := by
  have h := large t k
  have b := bounds t
  by_cases e : j ≤ i
  · rw [sub,ite_eq_left e,ite_eq_left (by omega),
      show d t k*n+i-j=d t k*n+(i-j) by omega,score,at_digit n (by omega)]
  rw [sub,ite_eq_right e]
  by_cases z : n=0
  · rw [z,Nat.mul_zero,Nat.zero_add,zero,ite_eq_left rfl,ite_eq_right e]
  have p : 0 < n := Nat.pos_of_ne_zero z
  have big := Nat.le_mul_of_pos_right (d t k) p
  rw [ite_eq_right (positive p),ite_eq_left (by omega),
    show d t k*n+i-j=d t k*n-(j-i) by omega,previous_score p (by omega) (by omega)]

private theorem quotient (n : Nat) (hi : i < d t k) :
    (divisions [d t k] (d t k*n+i)).map (score t k)=div t (letter t k n) i := by
  have hd := large t k
  have q : (d t k*n+i)/d t k=n := by
    rw [Nat.add_comm,Nat.add_mul_div_left _ _ (by omega),Nat.div_eq_of_lt hi,Nat.zero_add]
  have rem : d t k ∣ d t k*n+i ↔ i=0 := by
    rw [Nat.dvd_iff_mod_eq_zero,Nat.add_comm,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hi]
  have valid : (1 < d t k ∧ 0 < d t k*n+i ∧ d t k ∣ d t k*n+i) ↔
      (letter t k n ≠ 0 ∧ i=0) := by
    rw [rem]
    by_cases z : n=0
    · rw [z,Nat.mul_zero,zero];simp;omega
    have p := Nat.mul_pos (by omega : 0 < d t k) (Nat.pos_of_ne_zero z)
    have a := positive (t := t) (k := k) (Nat.pos_of_ne_zero z)
    exact ⟨fun h => ⟨a,h.2.2⟩,fun h => ⟨by omega,by omega,h.2⟩⟩
  rw [divisions,List.filterMap_cons,List.filterMap_nil,div]
  by_cases h : letter t k n ≠ 0 ∧ i=0
  · rw [ite_eq_left (valid.mpr h),q,ite_eq_left h];rfl
  rw [ite_eq_right (mt valid.mp h),ite_eq_right h];rfl

private theorem subs (m : Nat) :
    (([v t,u t] : List Nat).filterMap fun s =>
      if 0 < s ∧ s ≤ m then some (m-s) else none).map (score t k) =
      ((if v t ≤ m then [score t k (m-v t)] else []) ++
       (if u t ≤ m then [score t k (m-u t)] else [])) := by
  have h := bounds t
  by_cases a : v t ≤ m <;> by_cases b : u t ≤ m <;>
    simp [a,b,show 0 < v t by omega,show 0 < u t by omega]

theorem correct (t : Kind) (k n : Nat) : (game t k).value n=score t k n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rw [Rules.value_eq]
    have e : ((game t k).moves n).map (game t k).value =
        ((game t k).moves n).map (score t k) := by
      apply List.map_congr_left
      intro m hm
      exact ih _ ((game t k).smaller hm)
    rw [e,Rules.moves,List.map_append]
    let q := n/d t k
    let r := n%d t k
    have low : r < d t k := Nat.mod_lt _ (by have := large t k;omega)
    have eq : n=d t k*q+r := (Nat.div_add_mod _ _).symm
    have b := bounds t
    change mex ((([v t,u t] : List Nat).filterMap (fun s =>
      if 0 < s ∧ s ≤ n then some (n-s) else none)).map (score t k) ++
        (divisions [d t k] n).map (score t k)) = score t k n
    rw [subs,eq,choice low (by omega) (Nat.le_refl _),choice low b.1 (by omega),
      quotient _ low,score,at_digit _ low]
    exact (formula _ low).symm

theorem first_update (t : Kind) (k : Nat) (hn : 0 < n) :
    (game t k).inputs (d t k*n)=[out t (letter t k n)] := by
  have hd := large t k
  change (divisions [d t k] (d t k*n)).map (game t k).value=_
  rw [show (game t k).value=score t k from funext (correct t k),← Nat.add_zero (d t k*n),
    quotient n (by omega),div,ite_eq_left ⟨positive hn,rfl⟩]

theorem no_input (n : Nat) (pos : 0 < i) (hi : i < d t k) :
    (game t k).inputs (d t k*n+i)=[] := by
  have no : ¬d t k ∣ d t k*n+i := by
    rw [Nat.dvd_iff_mod_eq_zero,Nat.add_comm,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hi];omega
  change (divisions [d t k] _).map _=_
  simp [divisions,no]

open IMark.Long.Complexity

def machine (t : Kind) (k : Nat) : DigitMachine (d t k) 20 (game t k).value where
  state := letter t k
  step s j := child t s j.val
  read := out t
  update n _ j := at_digit n j.isLt
  correct n _ := correct t k n

theorem automatic (t : Kind) (k : Nat) : Automatic (d t k) (game t k).value :=
  ⟨20,⟨machine t k⟩⟩

end IMark.Driven.Fifth
