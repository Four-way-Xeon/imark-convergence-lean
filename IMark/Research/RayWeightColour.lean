import IMark.Research.RayWeightGrid
import IMark.Research.RayWeightWords
import IMark.Research.RayWeightModulo

/-!
# Ultimately periodic observations of the projection weight

No nonconstant periodic colouring of a tail of the weight can be
automatic after a last centre. Even an automaton deciding a single
nontrivial residue test would contradict this result.
-/

namespace IMark.Long.OffsetGrid.WeightColour

open Rank LastCenter WeightResidue Complexity WeightMod

variable {u v L m q d b N A H B x y i j c : Nat} {f F : Nat → Nat}

/-- In a block aligned at a multiple of q the entire residue word can
be recovered from the colours. Only the first period is needed. -/
def Decode (u v : Nat) (f : Nat → Nat) (m q H : Nat) :=
  ∀ x y, H ≤ x → H ≤ y → q ∣ x → q ∣ y →
    (∀ t, t < m → f (weight u v (5*(x+t))) = f (weight u v (5*(y+t)))) →
    ∀ t, t < q → weight u v (5*(x+t))%m = weight u v (5*(y+t))%m

theorem local_decode (h : LastCenter u v L) (g : Star u v) (p : Least f A m) :
    ∃ H, Decode u v f m (3^m) H := by
  obtain ⟨R,step⟩ := h.aligned g m
  let H := R+(2*A+1)*L
  have high (x : Nat) (hx : H ≤ x) : A ≤ weight u v (5*x) := by
    have low := tail_lower h.size h.last (by omega : 5 ∣ 5*x)
    apply Nat.le_of_not_gt
    intro bad
    have up := Nat.mul_lt_mul_of_pos_right (show 2*weight u v (5*x)+1 < 2*A+1 by omega)
      (show 0 < L by have := h.size; omega)
    unfold H at hx
    omega
  refine ⟨H,?_⟩
  intro x y hx hy dx dy same t ht
  have left := step x (by unfold H at hx; omega) dx
  have right := step y (by unfold H at hy; omega) dy
  rw [left t ht,right t ht]
  apply Nat.add_mod_eq_add_mod_right
  apply (p.decode (high x hx) (high y hy)).mp
  intro a ha
  have small := Nat.lt_trans ha (Nat.lt_pow_self (by decide : 1 < 3))
  rw [← left a small,← right a small]
  exact same a ha

private theorem congruent (input : x%m=y%m)
    (output : weight u v (5*x)%m=weight u v (5*y)%m) :
    Matches u v m c x ↔ Matches u v m c y := by
  unfold Matches
  rw [Nat.add_assoc,Nat.add_assoc,Nat.add_mod (2*weight u v (5*x)),
    Nat.mul_mod_mul_left,output,← Nat.mul_mod_mul_left,← Nat.add_mod,
    Nat.mul_mod_mul_left,input,← Nat.mul_mod_mul_left]

private def key (M : DigitMachine b N F) (d m x : Nat) :=
  x%m + m*((M.state (d*x)).val + N*(M.state (d*x+1)).val)

private theorem across (M : DigitMachine b N F) (hb : 1 < b)
    (hx : 0 < x) (hy : 0 < y)
    (first : M.state x = M.state y) (next : M.state (x+1) = M.state (y+1))
    (hi : i < 2*b^j) : F (b^j*x+i)=F (b^j*y+i) := by
  by_cases low : i < b^j
  · exact M.aligned_blocks hb hx hy first low
  have out := M.aligned_blocks hb (Nat.succ_pos _) (Nat.succ_pos _) next
    (by omega : i-b^j < b^j)
  rw [Nat.mul_succ,Nat.mul_succ (b^j) y,Nat.add_assoc,Nat.add_assoc (b^j*y),
    Nat.add_sub_of_le (by omega : b^j ≤ i)] at out
  exact out

private theorem copy (M : DigitMachine b N F) (hb : 1 < b)
    (hm : 1 < m) (hd : 0 < d) (small : d ≤ 5)
    (hq : m ≤ q) (localRule : Decode u v f m q H)
    (read : ∀ x y, B ≤ x → B ≤ y → F (d*x) = F (d*y) →
      f (weight u v (5*x)) = f (weight u v (5*y)))
    (hx : 0 < x) (hy : 0 < y) (dx : q ∣ x) (dy : q ∣ y)
    (eq : key M d m x = key M d m y)
    (high : H+B+5*q ≤ b^j) (short : 5*i < b^j) :
    Matches u v m c (b^j*x+i) ↔ Matches u v m c (b^j*y+i) := by
  obtain ⟨res,st⟩ := pair_unique (Nat.mod_lt x (by omega : 0 < m))
    (Nat.mod_lt y (by omega : 0 < m)) eq
  obtain ⟨left,right⟩ := pair_unique (M.state _).isLt (M.state _).isLt st
  apply congruent
  · rw [Nat.add_mod,Nat.mul_mod,res,← Nat.mul_mod,← Nat.add_mod]
  let r := q*(i/q)
  have low : r ≤ i := Nat.mul_div_le i q
  have full : r+i%q = i := Nat.div_add_mod i q
  have addX := Nat.le_mul_of_pos_right (b^j) hx
  have addY := Nat.le_mul_of_pos_right (b^j) hy
  have dr : q ∣ r := Nat.dvd_mul_right q _
  have all := localRule (b^j*x+r) (b^j*y+r) (by omega) (by omega)
    (Nat.dvd_add (Nat.dvd_mul_left_of_dvd dx _) dr)
    (Nat.dvd_add (Nat.dvd_mul_left_of_dvd dy _) dr)
  rw [show b^j*x+i=b^j*x+r+i%q by omega,show b^j*y+i=b^j*y+r+i%q by omega]
  refine all ?_ _ (Nat.mod_lt _ (by omega))
  intro t ht
  apply read _ _ (by omega) (by omega)
  rw [Nat.add_assoc,Nat.add_assoc (b^j*y),Nat.mul_add d (b^j*x),Nat.mul_add d (b^j*y),
    Nat.mul_left_comm d (b^j) x,Nat.mul_left_comm d (b^j) y]
  refine across M hb (Nat.mul_pos hd hx) (Nat.mul_pos hd hy) (Fin.ext left) (Fin.ext right) ?_
  have size := Nat.mul_le_mul_right (r+t) small
  omega

private theorem uniform (M : DigitMachine b N F) (hb : 1 < b)
    (hm : 1 < m) (hd : 0 < d) (small : d ≤ 5)
    (hq : m ≤ q) (localRule : Decode u v f m q H)
    (read : ∀ x y, B ≤ x → B ≤ y → F (d*x) = F (d*y) →
      f (weight u v (5*x)) = f (weight u v (5*y)))
    (often : ∀ x, 0 < x → ∃ K, ∀ T, K ≤ T → ∃ i, 5*i < T ∧ ¬ Matches u v m c (T*x+i))
    (s : Nat) :
    ∃ J, ∀ j, J ≤ j → ∀ x, 0 < x → q ∣ x → key M d m x < s →
      ∃ i, 5*i < b^j ∧ ¬ Matches u v m c (b^j*x+i) := by
  induction s with
  | zero => exact ⟨0,by intro j hj x hx dx e; omega⟩
  | succ s ih =>
    obtain ⟨J,old⟩ := ih
    by_cases seen : ∃ y, 0 < y ∧ q ∣ y ∧ key M d m y = s
    · obtain ⟨y,hy,dy,eq⟩ := seen
      obtain ⟨K,good⟩ := often y hy
      refine ⟨J+K+H+B+5*q,?_⟩
      intro j high x hx dx le
      by_cases low : key M d m x < s
      · exact old j (by omega) x hx dx low
      have tall : j < b^j := Nat.lt_pow_self hb
      obtain ⟨i,hi,hit⟩ := good (b^j) (by omega)
      refine ⟨i,hi,?_⟩
      exact fun z => hit ((copy M hb hm hd small hq localRule read hx hy dx dy
        (by omega) (by omega) hi).mp z)
    refine ⟨J,?_⟩
    intro j high x hx dx le
    exact old j high x hx dx (Nat.lt_of_le_of_ne (by omega) (fun e => seen ⟨x,hx,dx,e⟩))

/-- The automaton may have any output alphabet and may err on a finite
prefix. It only needs to separate different colours on the given column. -/
theorem not_automatic (h : LastCenter u v L) (g : Star u v)
    (hb : 1 < b) (hd : 0 < d) (small : d ≤ 5)
    (pos : 0 < i) (per : Period f A i)
    (varies : ∃ x y, A ≤ x ∧ A ≤ y ∧ f x ≠ f y)
    (read : ∀ x y, B ≤ x → B ≤ y → F (d*x) = F (d*y) →
      f (weight u v (5*x)) = f (weight u v (5*y))) : ¬ Automatic b F := by
  rintro ⟨N,⟨M⟩⟩
  obtain ⟨m,p⟩ := least_of_period pos per
  have hm := p.nontrivial varies
  obtain ⟨H,localRule⟩ := local_decode h g p
  obtain ⟨l,hl⟩ := h.dvd
  have lp : 0 < l := by have := h.size; omega
  obtain ⟨a,r,s,pattern⟩ := classes lp hm
  let q := 3^m
  have large : m ≤ q := Nat.le_of_lt (Nat.lt_pow_self (by decide))
  obtain ⟨J,good⟩ := uniform M hb hm hd small large localRule read
    (c := code l r) (fun _ hx => WeightMod.populated h g hl hm pattern hx) (m*(N*N))
  let P := b^J*q
  obtain ⟨z,_,quiet⟩ := gaps h g hl hm pattern (2*P) 0
  let x := q*(z/P+1)
  have xp : 0 < x := Nat.mul_pos (by omega) (Nat.succ_pos _)
  have pow : 0 < P := Nat.mul_pos (Nat.pow_pos (by omega)) (by omega)
  have base : b^J ≤ P := Nat.le_mul_of_pos_right _ (by omega)
  have eq : b^J*x = P*(z/P+1) := (Nat.mul_assoc _ _ _).symm
  have left : z < b^J*x := by rw [eq]; exact Nat.lt_mul_div_succ z pow
  have right : b^J*x ≤ z+P := by
    rw [eq,Nat.mul_succ]
    have := Nat.mul_div_le z P
    omega
  have bound : key M d m x < m*(N*N) :=
    pair_lt (Nat.mod_lt _ (by omega : 0 < m)) (pair_lt (M.state _).isLt (M.state _).isLt)
  obtain ⟨t,ht,miss⟩ := good J (Nat.le_refl _) x xp (Nat.dvd_mul_right q _) bound
  apply miss
  have hit := quiet (b^J*x+t-z) (by omega)
  rwa [Nat.add_sub_of_le (by omega : z ≤ b^J*x+t)] at hit

private theorem finite_tail (hb : 1 < b) (flat : ∀ n, A ≤ n → F n = F A) :
    Automatic b F := by
  refine ⟨A+1,⟨{
    state := fun n => ⟨min n A,by omega⟩
    step := fun s d => ⟨min (b*s.val+d.val) A,by omega⟩
    read := fun s => F s.val
    update := ?_
    correct := ?_
  }⟩⟩
  · intro n _ d
    apply Fin.ext
    change min (b*n+d.val) A = min (b*min n A+d.val) A
    rcases Nat.le_total n A with low|high
    · rw [Nat.min_eq_left low]
    have := Nat.le_mul_of_pos_left A (by omega : 0 < b)
    have := Nat.le_mul_of_pos_left n (by omega : 0 < b)
    rw [Nat.min_eq_right high]
    omega
  intro n _
  change F n = F (min n A)
  rcases Nat.le_total n A with low|high
  · rw [Nat.min_eq_left low]
  rw [Nat.min_eq_right high,flat n high]

/-- A complete classification on the multiples of five. -/
theorem column_iff (h : LastCenter u v L) (g : Star u v) (hb : 1 < b)
    (pos : 0 < i) (per : Period f A i) :
    Automatic b (fun n => f (weight u v (5*n))) ↔ ∀ n, A ≤ n → f n = f A := by
  constructor
  · intro machine n hn
    apply Classical.byContradiction
    intro diff
    exact not_automatic h g hb (by decide : 0 < 1) (by decide) pos per
      ⟨n,A,hn,Nat.le_refl _,diff⟩ (B := 0)
      (by intro x y _ _ eq; simpa only [Nat.one_mul] using eq) machine
  intro flat
  let K := (2*A+1)*L
  have high (x : Nat) (hx : K ≤ x) : A ≤ weight u v (5*x) := by
    have low := tail_lower h.size h.last (by omega : 5 ∣ 5*x)
    apply Nat.le_of_not_gt
    intro bad
    have up := Nat.mul_lt_mul_of_pos_right (show 2*weight u v (5*x)+1 < 2*A+1 by omega)
      (show 0 < L by have := h.size; omega)
    unfold K at hx
    omega
  apply finite_tail hb (A := K)
  intro n hn
  exact (flat _ (high n hn)).trans (flat _ (high K (Nat.le_refl _))).symm

theorem all_heaps (h : LastCenter u v L) (g : Star u v) (hb : 1 < b)
    (pos : 0 < i) (per : Period f A i)
    (varies : ∃ x y, A ≤ x ∧ A ≤ y ∧ f x ≠ f y) :
    ¬ Automatic b (fun n => f (weight u v n)) :=
  not_automatic h g hb (by decide : 0 < 5) (by decide) pos per varies (B := 0)
    (fun _ _ _ _ eq => eq)

def indicator (m r n : Nat) := if n%m = r then 1 else 0

/-- Even the single bit indicating any specified residue is impossible. -/
theorem single_residue (h : LastCenter u v L) (g : Star u v)
    (hb : 1 < b) (hm : 1 < m) (hr : i < m) :
    ¬ Automatic b (fun n => indicator m i (weight u v (5*n))) ∧
    ¬ Automatic b (fun n => indicator m i (weight u v n)) := by
  have per : Period (indicator m i) 0 m := by
    intro n _
    simp only [indicator,Nat.add_mod_right]
  let y := if i=0 then 1 else 0
  have low : y < m := by unfold y; split <;> omega
  have ne : y ≠ i := by unfold y; split <;> omega
  have diff : indicator m i i ≠ indicator m i y := by
    simp [indicator,Nat.mod_eq_of_lt hr,Nat.mod_eq_of_lt low,ne]
  refine ⟨?_,all_heaps h g hb (by omega) per ⟨i,y,by omega,by omega,diff⟩⟩
  intro aut
  have flat := (column_iff h g hb (by omega) per).mp aut
  exact diff ((flat i (by omega)).trans (flat y (by omega)).symm)

end IMark.Long.OffsetGrid.WeightColour
