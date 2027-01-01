import IMark.Research.CongruencePlanes
import IMark.Research.Tracks

/-!
# Residue masks for true values

Row zero starts at an optional cutoff B. The row numbered j > 0
is valid at every heap n ≥ j*K if K ≥ max(B+v,3B). Thus the two
subtraction inputs use row j-1, whereas the division inputs only
need rows floor(j/2) and floor(j/3). The method does not assume
eventual periodicity. An individual residue may allow several values.
Multiplication by a unit modulo six can relabel all the residues.
-/

namespace IMark.Long.Planes

variable {u v w r s n i a h t j z B K : Nat}

structure Config (u v w r s z : Nat) : Prop where
  pos : 0 < u
  lt : u < v
  width : 0 < w
  two : 2 ∣ w
  three : 3 ∣ w
  odd : ¬2 ∣ z
  unit : ¬3 ∣ z
  small : (z*u)%w = r
  large : (z*v)%w = s

abbrev Row := Nat → Band

def Covers (w u v z L : Nat) (p : Row) : Prop :=
  ∀ n, L ≤ n → ∀ i, i < 4 → Band.Holds w (p i) (z*n) (value u v n = i)

def gates (w : Nat) (b c : Row) : Row := fun i =>
  (Band.divide w 2 (b i)).disj (Band.divide w 3 (c i))

def input (w r s : Nat) (p d : Row) : Row := fun i =>
  (Band.back w s (p i)).disj ((Band.back w r (p i)).disj (d i))

def earlier (w : Nat) (p : Row) : Nat → Band
  | 0 => ⟨full w,0⟩
  | k+1 => (earlier w p k).conj (p k)

def minimum (w : Nat) (p : Row) : Row := fun i =>
  (earlier w p i).conj (p i).neg

def refineRow (w r s : Nat) (p b c : Row) : Row := fun i =>
  (p i).meet (minimum w (input w r s p (gates w b c)) i)

variable {b c p : Row}

private theorem mem_div (pos : 0 < n) :
    i ∈ divValues u v n ↔
    (2 ∣ n ∧ value u v (n/2) = i) ∨ (3 ∣ n ∧ value u v (n/3) = i) := by
  constructor
  · intro h
    obtain ⟨q,hq,hi⟩ := List.mem_map.mp h
    obtain ⟨d,hd,_,_,dvd,rfl⟩ := mem_divisions.mp hq
    simp at hd
    rcases hd with rfl|rfl
    · exact .inl ⟨dvd,hi⟩
    exact .inr ⟨dvd,hi⟩
  rintro (⟨e,l⟩|⟨d,l⟩)
  · exact List.mem_map.mpr ⟨n/2,mem_divisions.mpr ⟨2,by decide,by decide,pos,e,rfl⟩,l⟩
  exact List.mem_map.mpr ⟨n/3,mem_divisions.mpr ⟨3,by decide,by decide,pos,d,rfl⟩,l⟩

theorem Config.test (cfg : Config u v w r s z) {d : Nat} (hd : d = 2 ∨ d = 3) :
    d ∣ z*n ↔ d ∣ n := by
  rw [Nat.dvd_iff_mod_eq_zero,Nat.mul_mod]
  rcases hd with rfl|rfl
  · rw [show z%2 = 1 by have := cfg.odd; omega]
    omega
  have : z%3=1 ∨ z%3=2 := by have := cfg.unit; omega
  rcases this with h|h <;> rw [h] <;> omega

private theorem readDiv (cfg : Config u v w r s z) {d : Nat} {P : Prop} {b : Band}
    (hd : d = 2 ∨ d = 3) (dw : d ∣ w) (m : Band.Holds w b (z*(n/d)) P) :
    Band.Holds w (Band.divide w d b) (z*n) (d ∣ n ∧ P) := by
  by_cases e : d ∣ n
  · rw [← Nat.mul_div_assoc z e] at m
    rw [← cfg.test hd (n := n)]
    exact Band.Holds.divide cfg.width hd dw m
  exact ⟨fun p => False.elim (e p.1),fun _ => read_or.mpr (.inr
    ((read_flip cfg.width).mpr (fun mark => e ((cfg.test hd).mp
      ((read_multiples cfg.width (by omega) dw).mp mark)))))⟩

private theorem readSub (cfg : Config u v w r s z) {d i : Nat} {P : Prop} {b : Band}
    (res : (z*d)%w = i) (later : d ≤ n) (m : Band.Holds w b (z*(n-d)) P) :
    Band.Holds w (Band.back w i b) (z*n) P := by
  rw [Nat.mul_sub_left_distrib] at m
  exact Band.Holds.back cfg.width res (Nat.mul_le_mul_left z later) m

theorem gates_cover (cfg : Config u v w r s z) (hb : Covers w u v z h b)
    (hc : Covers w u v z t c) (pos : 0 < n) (lh : h ≤ n/2) (lt : t ≤ n/3)
    (hi : i < 4) : Band.Holds w (gates w b c i) (z*n) (i ∈ divValues u v n) := by
  rw [mem_div pos]
  exact (readDiv cfg (.inl rfl) cfg.two (hb _ lh _ hi)).disj
    (readDiv cfg (.inr rfl) cfg.three (hc _ lt _ hi))

private theorem input_cover (cfg : Config u v w r s z) (hp : Covers w u v z a p)
    (hb : Covers w u v z h b) (hc : Covers w u v z t c)
    (late : a+v ≤ n) (lh : h ≤ n/2) (lt : t ≤ n/3) (hi : i < 4) :
    Band.Holds w (input w r s p (gates w b c) i) (z*n)
      (i ∈ value u v (n-v) :: value u v (n-u) :: divValues u v n) := by
  have lt' := cfg.lt
  simp only [List.mem_cons,eq_comm (a := i)]
  exact (readSub cfg cfg.large (by omega) (hp _ (by omega) _ hi)).disj
    ((readSub cfg cfg.small (by omega) (hp _ (by omega) _ hi)).disj
    (gates_cover cfg hb hc (by omega) lh lt hi))

private theorem below {xs : List Nat} (hw : 0 < w)
    (covers : ∀ k, k < 4 → Band.Holds w (p k) n (k ∈ xs)) (hi : i ≤ 4) :
    Band.Holds w (earlier w p i) n (∀ k, k < i → k ∈ xs) := by
  induction i with
  | zero => exact ⟨fun _ => read_full hw _,fun h => False.elim (h (by omega))⟩
  | succ i ih =>
    rw [show (∀ k, k < i+1 → k ∈ xs) ↔ (∀ k, k < i → k ∈ xs) ∧ i ∈ xs from
      ⟨fun h => ⟨fun k l => h k (by omega),h i (by omega)⟩,
        fun ⟨h,e⟩ k l => by by_cases a : k = i; exact a ▸ e; exact h k (by omega)⟩]
    exact (ih (by omega)).conj (covers _ (by omega))

theorem mex_eq {xs : List Nat} :
    mex xs = i ↔ (∀ k, k < i → k ∈ xs) ∧ i ∉ xs := by
  constructor
  · rintro rfl
    exact ⟨fun _ hk => mem_of_lt_mex hk,mex_not_mem _⟩
  rintro ⟨all,no⟩
  have : ¬ mex xs < i := fun h => mex_not_mem xs (all _ h)
  have : ¬ i < mex xs := fun h => no (mem_of_lt_mex h)
  omega

theorem refine_cover (cfg : Config u v w r s z) (hp : Covers w u v z a p)
    (hb : Covers w u v z h b) (hc : Covers w u v z t c)
    {L : Nat} (la : a+v ≤ L) (lh : 2*h ≤ L) (lt : 3*t ≤ L) :
    Covers w u v z L (refineRow w r s p b c) := by
  intro n hn i hi
  apply (hp n (by omega) i hi).meet
  have all := fun k (hk : k < 4) => input_cover cfg hp hb hc
    (n := n) (by omega) (by omega) (by omega) hk
  rw [real_follows cfg.pos cfg.lt 0 n (by omega),mex_eq]
  exact (below cfg.width all (by omega)).conj (all i hi).neg

/-- Return every row computed so far. Lower indices refer to earlier
validity thresholds. -/
def rows (w r s : Nat) (seed : Row) : Nat → Nat → Row
  | 0 => fun _ => seed
  | j+1 =>
    let old := rows w r s seed j
    let next := refineRow w r s (old j) (old ((j+1)/2)) (old ((j+1)/3))
    fun k => if k = j+1 then next else old k

def startAt (B K j : Nat) : Nat := if j = 0 then B else j*K

theorem start_next (bk : B+v ≤ K) :
    startAt B K j + v ≤ (j+1)*K := by
  unfold startAt
  rw [Nat.succ_mul]
  split
  · next h => subst j; omega
  omega

theorem start_div {d : Nat} (hd : d = 2 ∨ d = 3) (bk : 3*B ≤ K) :
    d*startAt B K ((j+1)/d) ≤ (j+1)*K := by
  unfold startAt
  split
  · rw [Nat.succ_mul]
    rcases hd with rfl|rfl <;> omega
  rw [← Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ (Nat.mul_div_le _ _)

theorem rows_cover (cfg : Config u v w r s z) (base : Covers w u v z B p)
    (hv : B+v ≤ K) (bk : 3*B ≤ K) (hi : i ≤ j) :
    Covers w u v z (startAt B K i) (rows w r s p j i) := by
  induction j generalizing i with
  | zero =>
    have : i = 0 := by omega
    subst i
    simpa [rows,startAt] using base
  | succ j ih =>
    rw [rows]
    dsimp only
    split
    · next e =>
      subst i
      rw [show startAt B K (j+1) = (j+1)*K from ite_eq_right (by omega)]
      exact refine_cover cfg (ih (Nat.le_refl _)) (ih (by omega)) (ih (by omega))
        (start_next hv) (start_div (.inl rfl) bk) (start_div (.inr rfl) bk)
    exact ih (by omega)

end IMark.Long.Planes
