import IMark.Research.EdgeRamp
import IMark.Research.CascadeCount

/-!
# Few interruptions before a high weight on a progression

Consider H consecutive positions of step five ending at a weight
at least 2H. At most k+1 of them admit any exact losing quotient
when H ≤ 3^k. All other steps increase the weight by precisely one.
No divisibility is imposed on the endpoint.

There is a trade-off. Raising the required weight to H + H·3^e
permits H ≤ 3^((e+1)k) with the same bound k+1. The proof groups
exact quotient denominators by their exponents of three. Two in
one group would have a common divisor at least H, coprime to five.
-/

namespace IMark.Long.EdgeRamp

open OffsetGrid Multiples

variable {u v x H k t e i j a b c d : Nat}

/-- The sample comprises x+5, x+10, …, x+5H. -/
def point (x i : Nat) := x+5*(i+1)

noncomputable def hits (u v x H : Nat) := by
  classical
  exact (List.range H).filter fun i => decide (Marked u v (point x i))

theorem mem_hits : i ∈ hits u v x H ↔ i < H ∧ Marked u v (point x i) := by
  classical
  simp [hits]

theorem price_before (g : Rank.Star u v) (lo : i ≤ H) :
    weight u v (x+5*H)+i ≤ weight u v (x+5*i)+H := by
  induction H with
  | zero => rw [show i=0 by omega]; exact Nat.le_refl _
  | succ H ih =>
    by_cases eq : i=H+1
    · rw [eq]; exact Nat.le_refl _
    have up := rise g.pos.1 g.pos.2 (by unfold Rank.Star at g;omega)
      (by omega : 5 ≤ x+5*(H+1))
    rw [show x+5*(H+1)-5=x+5*H by omega] at up
    have := ih (by omega)
    omega

/-- A single exact losing quotient gives a large smooth
denominator on a high-weight interval. -/
theorem certificate (g : Rank.Star u v) (hi : H+H*3^e ≤ weight u v (x+5*H))
    (mem : i ∈ hits u v x H) : ∃ a b, H*3^e ≤ 2^a*3^b ∧ 2^a*3^b ∣ point x i := by
  obtain ⟨lt,a,b,m,eq,z⟩ := mem_hits.mp mem
  have old := price_before (x := x) g (show i+1 ≤ H by omega)
  have up := entry_bound z a b
  rw [← eq] at up
  have long := Nat.le_mul_of_pos_right (2^a) (Nat.pow_pos (n := b) (by decide : 0 < 3))
  refine ⟨a,b,?_,m,by rw [eq,Nat.mul_assoc]⟩
  unfold point at up
  omega

def bucket (e k b : Nat) := min (b/(e+1)) k

private theorem common (h : H ≤ 3^((e+1)*k)) (lo : H*3^e ≤ 2^a*3^b)
    (hi : H*3^e ≤ 2^c*3^d) (same : bucket e k b = bucket e k d) :
    H ≤ 2^(min a c)*3^b := by
  unfold bucket at same
  by_cases cap : k ≤ b/(e+1)
  · have le := (Nat.le_div_iff_mul_le (by omega : 0 < e+1)).mp cap
    rw [Nat.mul_comm] at le
    exact Nat.le_trans h (Nat.le_trans (Nat.pow_le_pow_right (by decide) le)
      (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide))))
  have band : d/(e+1) = b/(e+1) := by omega
  have more : d ≤ b+e := by
    have upper := Nat.lt_div_mul_add (a := d) (by omega : 0 < e+1)
    rw [band] at upper
    have := Nat.div_mul_le_self b (e+1)
    omega
  rcases Nat.le_total a c with le|le
  · rw [Nat.min_eq_left le]
    exact Nat.le_trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide))) lo
  rw [Nat.min_eq_right le]
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (n := e) (by decide : 0 < 3))
  rw [Nat.mul_assoc,← Nat.pow_add]
  exact Nat.le_trans hi (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) more))

private theorem spaced (h : H ≤ 3^((e+1)*k)) (lo : H*3^e ≤ 2^a*3^b)
    (hi : H*3^e ≤ 2^c*3^d) (left : 2^a*3^b ∣ point x i) (right : 2^c*3^d ∣ point x j)
    (order : b ≤ d) (same : bucket e k b = bucket e k d) :
    H ≤ i-j ∨ H ≤ j-i ∨ i=j := by
  have big := common h lo hi same
  have di := Nat.dvd_trans (Nat.mul_dvd_mul (Nat.pow_dvd_pow 2 (Nat.min_le_left a c))
    (Nat.dvd_refl _)) left
  have dj := Nat.dvd_trans (Nat.mul_dvd_mul (Nat.pow_dvd_pow 2 (Nat.min_le_right a c))
    (Nat.pow_dvd_pow 3 order)) right
  have cop := ((by decide : Nat.Coprime 2 5).pow_left (min a c)).mul_left
    ((by decide : Nat.Coprime 3 5).pow_left b)
  unfold point at di dj
  rcases Nat.lt_trichotomy i j with lt|eq|lt
  · have dv := Nat.dvd_sub dj di
    rw [show x+5*(j+1)-(x+5*(i+1))=5*(j-i) by omega] at dv
    exact .inr (.inl (Nat.le_trans big (Nat.le_of_dvd (by omega)
      (cop.dvd_of_dvd_mul_left dv))))
  · exact .inr (.inr eq)
  have dv := Nat.dvd_sub di dj
  rw [show x+5*(i+1)-(x+5*(j+1))=5*(i-j) by omega] at dv
  exact .inl (Nat.le_trans big (Nat.le_of_dvd (by omega) (cop.dvd_of_dvd_mul_left dv)))

/-- At most k+1 positions have any exact losing quotient, including
those at which the weight happens to keep growing. -/
theorem count (g : Rank.Star u v) (hi : H+H*3^e ≤ weight u v (x+5*H))
    (scale : H ≤ 3^((e+1)*k)) : (hits u v x H).length ≤ k+1 := by
  have choose (i) : ∃ a b, i ∈ hits u v x H →
      H*3^e ≤ 2^a*3^b ∧ 2^a*3^b ∣ point x i := by
    by_cases mem : i ∈ hits u v x H
    · obtain ⟨a,b,h⟩ := certificate g hi mem
      exact ⟨a,b,fun _ => h⟩
    exact ⟨0,0,fun p => False.elim (mem p)⟩
  obtain ⟨f,hf⟩ := Classical.skolem.mp choose
  have choose2 (i) : ∃ b, i ∈ hits u v x H →
      H*3^e ≤ 2^(f i)*3^b ∧ 2^(f i)*3^b ∣ point x i := hf i
  obtain ⟨b,hb⟩ := Classical.skolem.mp choose2
  let label := fun i => bucket e k (b i)
  have unique : ((hits u v x H).map label).Nodup := by
    rw [List.nodup_iff_pairwise_ne,List.pairwise_map]
    have nd : (hits u v x H).Nodup := List.nodup_range.filter _
    apply List.Pairwise.imp_of_mem _ (List.nodup_iff_pairwise_ne.mp nd)
    intro i j mi mj ne eq
    obtain ⟨li,di⟩ := hb i mi
    obtain ⟨lj,dj⟩ := hb j mj
    have lt := (mem_hits.mp mi).1
    have gt := (mem_hits.mp mj).1
    rcases Nat.le_total (b i) (b j) with ord|ord
    · have := spaced scale li lj di dj ord eq
      omega
    have := spaced scale lj li dj di ord eq.symm
    omega
  have range : (hits u v x H).map label ⊆ List.range (k+1) := by
    intro v mem
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp mem
    exact List.mem_range.mpr (Nat.lt_succ_of_le (Nat.min_le_right _ _))
  simpa using unique.length_le_of_subset range

theorem count_log (g : Rank.Star u v) (hi : 2*H ≤ weight u v (x+5*H))
    (scale : H ≤ 3^k) : (hits u v x H).length ≤ k+1 :=
  count (e := 0) g (by omega) (by simpa using scale)

/-- A run starts at x and has t consecutive increments. -/
def Stretch (u v x t : Nat) : Prop :=
  ∀ i, i ≤ t → weight u v (x+5*i) = weight u v x+i

theorem stretch_of_clear (g : Rank.Star u v)
    (clear : ∀ i, i < t → ¬Marked u v (point x i)) : Stretch u v x t := by
  intro i hi
  induction i with
  | zero => simp
  | succ i ih =>
    have step := rise_eq g.pos.1 g.pos.2 (by unfold Rank.Star at g;omega)
      (by unfold point;omega) (clear i hi)
    unfold point at step
    rw [show x+5*(i+1)-5=x+5*i by omega,ih (by omega)] at step
    exact step

/-- One of k+2 consecutive chunks is completely free of exact
losing quotients. This gives a run ending no later than x+5H. -/
theorem segment (g : Rank.Star u v) (hi : H+H*3^e ≤ weight u v (x+5*H))
    (scale : H ≤ 3^((e+1)*k)) (room : t*(k+2) ≤ H) :
    ∃ s, s+t ≤ H ∧ (∀ i, i < t → ¬Marked u v (point (x+5*s) i)) ∧
      Stretch u v (x+5*s) t := by
  have inside (i) (lt : i < k+2) : t*i+t ≤ H := by
    have := Nat.mul_le_mul_left t (show i+1 ≤ k+2 by omega)
    rw [Nat.mul_succ] at this
    omega
  apply Classical.byContradiction
  intro no
  have many : k+2 ≤ (hits u v x H).length := by
    apply Cascade.Change.charge (P := fun i z => t*i ≤ z ∧ z < t*i+t)
    · intro i lt
      have small := inside i lt
      apply Classical.byContradiction
      intro miss
      have clear : ∀ a, a < t → ¬Marked u v (point (x+5*(t*i)) a) := by
        intro a ha hit
        apply miss
        refine ⟨t*i+a,mem_hits.mpr ⟨by omega,?_⟩,by omega⟩
        rw [show point x (t*i+a)=point (x+5*(t*i)) a by unfold point;omega]
        exact hit
      exact no ⟨t*i,small,clear,stretch_of_clear g clear⟩
    intro i j lt _ z a b
    have step := Nat.mul_le_mul_left t (show i+1 ≤ j by omega)
    rw [Nat.mul_succ] at step
    omega
  have := count g hi scale
  omega

/-- For a height of 2H, the guaranteed length is at least
floor(H/(k+2)) when H ≤ 3^k. -/
theorem long_segment (g : Rank.Star u v) (hi : 2*H ≤ weight u v (x+5*H))
    (scale : H ≤ 3^k) :
    ∃ s, s+H/(k+2) ≤ H ∧ Stretch u v (x+5*s) (H/(k+2)) := by
  obtain ⟨s,small,_,run⟩ := segment g (e := 0) (H := H) (x := x) (k := k)
    (by omega) (by simpa using scale) (Nat.div_mul_le_self H (k+2))
  exact ⟨s,small,run⟩

/-- A high endpoint itself supplies room for the sample when H
is at least three. The whole extracted stretch stays above H. -/
theorem at_height {n : Nat} (g : Rank.Star u v) (large : 3 ≤ H)
    (hi : 2*H ≤ weight u v n) (scale : H ≤ 3^k) (room : t*(k+2) ≤ H) :
    ∃ x s, x+5*H=n ∧ (hits u v x H).length ≤ k+1 ∧ s+t ≤ H ∧
      H+s ≤ weight u v (x+5*s) ∧ Stretch u v (x+5*s) t := by
  have space := size g n
  let x := n-5*H
  have eq : x+5*H=n := by unfold x;omega
  rw [← eq] at hi
  obtain ⟨s,small,_,run⟩ := segment g (e := 0) (H := H) (x := x) (k := k)
    (by omega) (by simpa using scale) room
  have := price_before g (x := x) (show s ≤ H by omega)
  exact ⟨x,s,eq,count_log g hi scale,small,by omega,run⟩

/-- Unbounded weights are equivalent to arbitrarily long exact
stretches whose initial heights are already arbitrarily large. -/
theorem stretch_iff (g : Rank.Star u v) :
    Unbounded u v ↔ ∀ t, ∃ x, t ≤ weight u v x ∧ Stretch u v x t := by
  constructor
  · intro h t
    let k := (t+1)+(t+1)+1
    have pow := Nat.lt_pow_self (n := t+1) (by decide : 1 < 3)
    have bound : t*(k+2) ≤ 3^k := by
      unfold k
      rw [Nat.pow_succ,Nat.pow_add,Nat.mul_assoc]
      exact Nat.mul_le_mul (by omega) (by omega)
    have low : k < 3^k := Nat.lt_pow_self (by decide)
    obtain ⟨n,hi⟩ := h (2*3^k)
    obtain ⟨x,s,_,_,_,start,run⟩ := at_height g (H := 3^k) (by unfold k at *;omega)
      (Nat.le_of_lt hi) (Nat.le_refl _) bound
    exact ⟨_,by unfold k at *;omega,run⟩
  intro h t
  obtain ⟨x,hi,_⟩ := h (t+1)
  exact ⟨x,hi⟩

end IMark.Long.EdgeRamp
