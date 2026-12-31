import IMark.Research.ResidueFamilyTriples
import IMark.Research.Tracks

/-!
# Locating a reset within a fixed number of heaps

After compressing equal adjacent blocking residues, three consecutive
letters might a priori span arbitrarily many heaps. In the game with
steps 2 and 3, a resetting triple at level zero has representatives in
17 consecutive heaps. At level one, 14 heaps suffice.

The short arithmetic certificate below deals with the level-zero gaps
from 17 to 26 between the first and last representatives. Each probe
specifies an affine heap `base + k * stride`. Either one legal option
is zero or the heap itself is zero. At the two endpoint probes we use
the stronger fact that some division option is zero. Erase positions
already known to be nonzero. A singleton forces a zero and the empty
list certifies an impossibility. The parameter `k` remains arbitrary.
-/

namespace IMark.Long.Triples

open Rank Tracks

variable {j a b c m n k x y L : Nat}

def Z (n : Nat) : Prop := value 2 3 n = 0
def G (n : Nat) : Prop := 0 ∈ divValues 2 3 n

/-- The two endpoint heaps are blocked. Every strictly intermediate
block has the same residue, at offset `x` modulo 5 from the first. -/
def Narrow (j a L x : Nat) : Prop :=
  block 2 3 j a = true ∧ block 2 3 j (a+L) = true ∧
  ∀ t, 0 < t → t < L → block 2 3 j (a+t) = true → t%5 = x

theorem block_zero (n : Nat) : block 2 3 0 n = true ↔ G n := by
  simp [block, G]

private theorem free_zero (hm : 3 ≤ m) (hf : ¬2 ∣ m ∧ ¬3 ∣ m) :
    Z m ∨ Z (m-2) ∨ Z (m-3) := by
  by_cases h₂ : Z (m-2)
  · exact .inr (.inl h₂)
  by_cases h₃ : Z (m-3)
  · exact .inr (.inr h₃)
  left
  exact (real_zero_iff (by decide) (by decide) hm).mpr ⟨h₃, h₂, fun h => by
    rcases gate_dvd h with h|h
    · exact hf.1 h
    · exact hf.2 h⟩

theorem gives_gate (hd : x = 2 ∨ x = 3) (hm : 0 < m) (hz : Z m) : G (x*m) := by
  apply List.mem_map.mpr
  refine ⟨m, mem_divisions.mpr ⟨x, by simpa using hd, by omega, Nat.mul_pos (by omega) hm,
    Nat.dvd_mul_right x m, Nat.mul_div_cancel_left _ (by omega)⟩, hz⟩

namespace GapCheck

abbrev Point := Nat × Nat
def atHeap (p : Point) (k : Nat) := p.1 + k*p.2
def plus (p : Point) (i : Nat) : Point := (p.1+i,p.2)
def times (p : Point) (d : Nat) : Point := (d*p.1,d*p.2)

theorem plus_at (p : Point) (k i : Nat) :
    atHeap (plus p i) k = atHeap p k + i := by
  simp only [plus, atHeap]
  omega

theorem times_at (p : Point) (k d : Nat) :
    atHeap (times p d) k = d * atHeap p k := by
  simp only [times, atHeap, Nat.mul_add, Nat.mul_left_comm k d]

/-- A known zero excludes its subtraction and division neighbours. -/
def edgeFor (u v : Nat) (p q : Point) : Bool :=
  q == plus p u || q == plus p v ||
  (0 < p.1 && (q == times p 2 || q == times p 3))

theorem edgeFor_sound {u v : Nat} (hu : 0 < u) (hv : u < v) {p q : Point} (h : edgeFor u v p q = true)
    (zp : value u v (atHeap p k) = 0) (zq : value u v (atHeap q k) = 0) : False := by
  simp only [edgeFor, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  rcases h with (rfl | rfl) | ⟨hl, rfl | rfl⟩
  · rw [plus_at] at zq
    exact add_u_ne hu zp zq
  · rw [plus_at] at zq
    exact add_v_ne (by omega) zp zq
  · rw [times_at] at zq
    exact quotient_ne (.inl rfl) (by unfold atHeap; omega) zq zp
  · rw [times_at] at zq
    exact quotient_ne (.inr rfl) (by unfold atHeap; omega) zq zp

abbrev edge := edgeFor 2 3

theorem edge_sound {p q : Point} (h : edge p q = true)
    (zp : Z (atHeap p k)) (zq : Z (atHeap q k)) : False :=
  edgeFor_sound (by decide) (by decide) h zp zq

private def ruled (A : Point) (L x : Nat) (p : Point) (d : Nat) : Bool :=
  let t := d*p.1 - A.1
  d*p.2 == A.2 && 0 < t && t < L && t%5 != x

private theorem ruled_sound {A p : Point} {d : Nat}
    (hg : Narrow 0 (atHeap A k) L x) (hd : d = 2 ∨ d = 3)
    (h : ruled A L x p d = true) (hz : Z (atHeap p k)) : False := by
  simp only [ruled, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, bne_iff_ne] at h
  obtain ⟨⟨⟨hs, ht⟩, he⟩, hn⟩ := h
  apply hn
  apply hg.2.2 _ ht he
  apply (block_zero _).mpr
  have eq : atHeap A k + (d*p.1-A.1) = d*atHeap p k := by
    rw [← times_at]
    simp only [times, atHeap, hs]
    omega
  rw [eq]
  apply gives_gate hd _ hz
  have hp : 0 < p.1 := by rcases hd with rfl | rfl <;> omega
  unfold atHeap
  omega

private def keep (A : Point) (L x : Nat) (zs : List Point) (p : Point) : Bool :=
  !(ruled A L x p 2 || ruled A L x p 3 || zs.any (fun q => edge p q || edge q p))

private theorem keep_zero {A p : Point} {zs : List Point}
    (hg : Narrow 0 (atHeap A k) L x) (hzs : ∀ q ∈ zs, Z (atHeap q k))
    (hz : Z (atHeap p k)) : keep A L x zs p = true := by
  rw [keep, Bool.not_eq_true', Bool.eq_false_iff]
  intro he
  simp only [Bool.or_eq_true, List.any_eq_true] at he
  rcases he with (h | h) | ⟨q,hq,h | h⟩
  · exact ruled_sound hg (.inl rfl) h hz
  · exact ruled_sound hg (.inr rfl) h hz
  · exact edge_sound h hz (hzs q hq)
  · exact edge_sound h (hzs q hq) hz

def offered (p : Point) : List Point :=
  (if 2 ∣ p.1 then [(p.1/2,p.2/2)] else []) ++
  (if 3 ∣ p.1 then [(p.1/3,p.2/3)] else [])

theorem offeredFor_sound {u v : Nat} {p : Point} (hs : 6 ∣ p.2)
    (hg : 0 ∈ divValues u v (atHeap p k)) : ∃ q ∈ offered p, value u v (atHeap q k) = 0 := by
  have div (d : Nat) (hd : d = 2 ∨ d = 3) (h : d ∣ atHeap p k) :
      d ∣ p.1 ∧ atHeap (p.1/d,p.2/d) k = atHeap p k / d := by
    have hd' : d ∣ p.2 := by rcases hd with rfl | rfl <;> omega
    have hl := Nat.dvd_mul_left_of_dvd hd' k
    have hm : d ∣ p.1 := by
      unfold atHeap at h
      exact (Nat.dvd_add_left hl).mp h
    refine ⟨hm, ?_⟩
    have he : d * atHeap (p.1/d,p.2/d) k = atHeap p k := by
      simp only [atHeap, Nat.mul_add, Nat.mul_left_comm d k, Nat.mul_div_cancel' hm,
        Nat.mul_div_cancel' hd']
    rw [← he, Nat.mul_div_cancel_left _ (by omega)]
  rcases gate_cases hg with ⟨h, hz⟩ | ⟨h, hz⟩
  · obtain ⟨hd, he⟩ := div 2 (.inl rfl) h
    exact ⟨_, List.mem_append.mpr (.inl (by rw [ite_eq_left hd]; exact List.mem_cons_self)),
      by rw [he]; exact hz⟩
  · obtain ⟨hd, he⟩ := div 3 (.inr rfl) h
    exact ⟨_, List.mem_append.mpr (.inr (by rw [ite_eq_left hd]; exact List.mem_cons_self)),
      by rw [he]; exact hz⟩

theorem offered_sound {p : Point} (hs : 6 ∣ p.2)
    (hg : G (atHeap p k)) : ∃ q ∈ offered p, Z (atHeap q k) :=
  offeredFor_sound hs hg

def coverFor (u v : Nat) (p : Point) : List Point :=
  p :: (p.1-u,p.2) :: (p.1-v,p.2) :: offered p

theorem coverFor_sound {u v : Nat} (hu : 0 < u) (hv : u < v) {p : Point} (k : Nat) (hs : 6 ∣ p.2) (hl : v ≤ p.1) :
    ∃ q ∈ coverFor u v p, value u v (atHeap q k) = 0 := by
  unfold coverFor
  have hm : v ≤ atHeap p k := by unfold atHeap; omega
  by_cases h : 0 ∈ divValues u v (atHeap p k)
  · obtain ⟨q,hq,zq⟩ := offeredFor_sound hs h
    exact ⟨q, by simp [hq], zq⟩
  by_cases zu : value u v (atHeap p k - u) = 0
  · exact ⟨(p.1-u,p.2), by simp,
      by rw [show atHeap (p.1-u,p.2) k = atHeap p k-u by simp only [atHeap]; omega]; exact zu⟩
  by_cases zv : value u v (atHeap p k - v) = 0
  · exact ⟨(p.1-v,p.2), by simp,
      by rw [show atHeap (p.1-v,p.2) k = atHeap p k-v by simp only [atHeap]; omega]; exact zv⟩
  exact ⟨p, List.mem_cons_self,
    (real_zero_iff hu hv hm).mpr ⟨zv, zu, h⟩⟩

abbrev cover := coverFor 2 3

theorem cover_sound {p : Point} (k : Nat) (hs : 6 ∣ p.2) (hl : 3 ≤ p.1) :
    ∃ q ∈ cover p, Z (atHeap q k) :=
  coverFor_sound (by decide : 0 < 2) (by decide : 2 < 3) k hs hl

private def endpoint (A : Point) (L : Nat) (p : Point) := p == A || p == plus A L

private def options (A : Point) (L : Nat) (p : Point) : List Point :=
  if endpoint A L p then offered p
  else cover p

private theorem options_sound {A p : Point} (hg : Narrow 0 (atHeap A k) L x)
    (hs : 6 ∣ p.2) (hp : endpoint A L p = true ∨ 3 ≤ p.1) :
    ∃ q ∈ options A L p, Z (atHeap q k) := by
  unfold options
  split
  · rename_i he
    apply offered_sound hs
    simp only [endpoint, Bool.or_eq_true, beq_iff_eq] at he
    rcases he with rfl | rfl
    · exact (block_zero _).mp hg.1
    · rw [plus_at]
      exact (block_zero _).mp hg.2.1
  · rename_i he
    exact cover_sound k hs (hp.resolve_left he)

private def check (A : Point) (L x : Nat) : List Point → List Point → Bool
  | _, [] => false
  | zs, p :: rest =>
    decide (6 ∣ p.2) && (endpoint A L p || decide (3 ≤ p.1)) &&
    match (options A L p).filter (keep A L x zs) with
    | [] => true
    | [q] => check A L x (q::zs) rest
    | _ => check A L x zs rest

private theorem sound {A : Point} {zs probes : List Point}
    (hg : Narrow 0 (atHeap A k) L x) (hzs : ∀ q ∈ zs, Z (atHeap q k))
    (h : check A L x zs probes = true) : False := by
  induction probes generalizing zs with
  | nil => simp [check] at h
  | cons p probes ih =>
    simp only [check, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hs,hp⟩,h⟩ := h
    obtain ⟨q,hq,zq⟩ := options_sound hg hs hp
    have hm := List.mem_filter.mpr ⟨hq,keep_zero hg hzs zq⟩
    split at h
    · rename_i eq
      rw [eq] at hm
      contradiction
    · rename_i p' eq
      rw [eq, List.mem_singleton] at hm
      subst p'
      refine ih (zs := q::zs) ?_ h
      intro t ht
      rcases List.mem_cons.mp ht with rfl | h'
      · exact zq
      · exact hzs t h'
    · exact ih hzs h

/-- All ordinary cases use the same 13 probes. The two shorter-scale
coordinates are the quotients of the first endpoint. A probe with more
than one surviving choice is simply skipped. -/
private def survey (r L : Nat) : List Point :=
  let p := r / 2
  let q := r / 3
  [(p+8,18), (p+9,18), (p+4,18), (p+6,18), (p+7,18), (p+11,18),
   (q+5,12), (p+3,18), (p+5,18), (q+4,12), (q+6,12), (r,36), (r+L,36)]

/-- Possible pairs of endpoint separation and first difference when
a reset has endpoints at least 17 and at most 26 apart. -/
private def casesToCheck : List (Nat × Nat) :=
  [(17,1),(18,4),(19,1),(21,4),(22,1),(23,4),(24,1),(26,4)]

private def inspect (r : Nat) : Bool :=
  casesToCheck.all fun t =>
    (r == 12 && t.1 == 18 && t.2 == 4) ||
    check (r,36) t.1 t.2 [] (survey r t.1)

set_option maxHeartbeats 3000000 in
private theorem inspected : ∀ r : Fin 36, inspect r.val = true := by
  decide +kernel

private theorem exceptional {a : Nat} (hr : a%36 = 12) (hg : Narrow 0 a 18 4) : False := by
  by_cases he : a = 12
  · subst a
    have h : block 2 3 0 (12+3) = true :=
      (block_zero _).mpr (gives_gate (x := 3) (.inr rfl) (by decide : 0 < 5)
        (by unfold Z; decide +kernel))
    have := hg.2.2 3 (by decide) (by decide) h
    omega
  rcases (show a = 48 + a/72 * 72 ∨ a = 84 + ((a-84)/72)*72 by omega) with h | h
  · have hc : check (48,72) 18 4 []
        [(20,24),(29,36),(25,36),(27,36),(48,72),(17,24),(21,24),
         (13,18),(14,24),(11,18),(12,24),(5,6),(7,12)] = true := by decide +kernel
    rw [h] at hg
    exact sound (A := (48,72)) (zs := []) (k := a/72) hg (by simp) hc
  · have hc : check (84,72) 18 4 []
        [(32,24),(47,36),(50,36),(43,36),(45,36),(84,72),
         (29,24),(33,24),(23,18),(26,24),(14,12),(24,24)] = true := by decide +kernel
    rw [h] at hg
    exact sound (A := (84,72)) (zs := []) (k := (a-84)/72) hg (by simp) hc

theorem exclude (hg : Narrow 0 a L x) (hl : 17 ≤ L) (hr : L ≤ 26)
    (h : (x = 1 ∧ (L%5 = 2 ∨ L%5 = 4)) ∨ (x = 4 ∧ (L%5 = 1 ∨ L%5 = 3))) :
    False := by
  have ht : (L,x) ∈ casesToCheck := by simp [casesToCheck]; omega
  have hc := List.all_eq_true.mp (inspected ⟨a%36, by omega⟩) _ ht
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hc
  rcases hc with ⟨⟨h₁, rfl⟩, rfl⟩ | hc
  · exact exceptional h₁ hg
  · have he : a = a%36 + a/36 * 36 := by omega
    rw [he] at hg
    exact sound (A := (a%36,36)) (zs := []) (k := a/36) hg (by simp) hc

end GapCheck

/-! ## Two distinct zero residues in every interval of 13 heaps -/

private theorem choice :
    ∀ (s : Fin 6) (r : Fin 5), ∃ t : Fin 13, 3 ≤ t.val ∧
    ¬ 2 ∣ s.val+t.val ∧ ¬ 3 ∣ s.val+t.val ∧
    t.val%5 ≠ r.val ∧ (t.val-2)%5 ≠ r.val ∧ (t.val-3)%5 ≠ r.val := by
  decide +kernel

/-- For any excluded residue `r`, a zero in the interval avoids it.
Indeed a suitable heap has no division and the entire three-position
subtraction test avoids the excluded class. -/
theorem zero_avoids (a r : Nat) :
    ∃ m, a ≤ m ∧ m < a+13 ∧ value 2 3 m = 0 ∧ m%5 ≠ r%5 := by
  obtain ⟨t, ht, h₂, h₃, he, he₂, he₃⟩ :=
    choice ⟨a%6, by omega⟩ ⟨(r+5-a%5)%5, by omega⟩
  simp only at h₂ h₃ he he₂ he₃
  rcases free_zero (m := a+t.val) (by omega) (by omega) with h | h | h
  all_goals unfold Z at h; exact ⟨_, by omega, by omega, h, by omega⟩

private theorem narrow_zero (h : Narrow 0 a L x) : L ≤ 26 := by
  by_cases hl : L ≤ 26
  · exact hl
  obtain ⟨n, hn, htop, hz, hr⟩ := zero_avoids (a/2+1) (3*(a+x))
  have hg : block 2 3 0 (a+(2*n-a)) = true := by
    rw [show a+(2*n-a) = 2*n by omega]
    exact (block_zero _).mpr (gives_gate (.inl rfl) (by omega) hz)
  have := h.2.2 (2*n-a) (by omega) (by omega) hg
  omega

private theorem narrow_one (h : Narrow 1 a L x) : L ≤ 13 := by
  by_cases hl : L ≤ 13
  · exact hl
  obtain ⟨n, hn, htop, hz, hr⟩ := zero_avoids (a+1) (a+x)
  have hg : block 2 3 1 (a+(n-a)) = true := by
    rw [show a+(n-a) = n by omega]
    simp [block, hz]
  have := h.2.2 (n-a) (by omega) (by omega) hg
  omega

/-- For either low layer a resetting triple can be represented by
endpoints at most 16 apart. The middle letter is encoded by its offset. -/
theorem narrow_bound {r : Tag} (hj : j < 2) (h : Narrow j a L (diff (tag a) r))
    (hr : resets (tag a) r (tag (a+L))) : L ≤ 16 := by
  rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
  · by_cases hl : L ≤ 16
    · exact hl
    apply False.elim (GapCheck.exclude h (by omega) (narrow_zero h) _)
    simp only [resets, diff, tag] at hr ⊢
    omega
  · have := narrow_one h
    omega

end IMark.Long.Triples
