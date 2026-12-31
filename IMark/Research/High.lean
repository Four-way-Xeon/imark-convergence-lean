import IMark.Research.RankCuts

/-!
# Uniform extinction of discrepancies above the first two values

A disagreement at a position of true value at least two can only come
from one of its two subtraction followers. We keep a sliding window of
true values clipped at two. A second high symbol records where an earlier
disagreement could still be felt. The two quotient windows are updated
independently, allowing arbitrary interference at their own division moves.

Only the scheduling of the divisions is periodic. The checker starts from
completely unknown histories and branches over a superset of the true
possibilities. Its closed computations are checked by kernel reduction.
-/

namespace IMark.Long.Rank

variable {u v a b m n r k d x y z t i : Nat} {P : Nat → Prop}

namespace High

-- Five symbols, newest at the units digit. 0 and 1 mean their literal values,
-- 2 and 3 mean high (safe and possibly affected), 4 means unknown.
private def read (x i : Nat) : Nat := x / 5^(i-1) % 5
private def push (v x t : Nat) := (5*x + t) % 5^v
private def blank (v : Nat) := 5^v - 1

private def seen (k a b c d : Nat) : Bool :=
  a == k || b == k || c == k || d == k

-- An unknown input may supply either smaller digit. This admits some
-- extra cases, for instance one unknown supplying both at once.
private def options (u v x c d : Nat) : List Nat :=
  let a := read x u
  let b := read x v
  let z := seen 0 a b c d
  let o := seen 1 a b c d
  let w := seen 4 a b c d
  (if z then [] else [0]) ++
  (if !o && (z || w) then [1] else []) ++
  (if (z && o) || w then [2] else [])

private def wild (r d : Nat) : Nat := if r % d == 0 then 4 else 2

private def parent (u v d r x : Nat) : List Nat :=
  if r % d == 0 then options u v x (wild (r/d) 2) (wild (r/d) 3) else [2]

private def move (v d r x t : Nat) :=
  if r % d == 0 then push v x t else x

private def mark (u v x t : Nat) : Nat :=
  if t == 2 && (read x u >= 3 || read x v >= 3) then 3 else t

private def done (v x : Nat) : Bool :=
  read x 1 < 3 && read x 2 < 3 && read x 3 < 3 && (v == 3 || read x 4 < 3)

private def check (u v : Nat) : Nat → Nat → Nat → Nat → Nat → Bool
  | 0, _, x, _, _ => done v x
  | k+1, r, x, y, z =>
    done v x ||
    (parent u v 2 r y).all fun s =>
    (parent u v 3 r z).all fun t =>
    (options u v x s t).all fun l =>
      check u v k (r+1) (push v x (mark u v x l)) (move v 2 r y s) (move v 3 r z t)

def root (u v k r : Nat) := check u v k r (blank v) (blank v) (blank v)

-- Split the first step into nine independent kernel reductions. This
-- reduces peak RAM and makes the cost of each branch easy to inspect.
def first (u v k r s t : Nat) : Bool :=
  let x := blank v
  (options u v x s t).all fun l =>
    check u v k (r+1) (push v x (mark u v x l)) (move v 2 r x s) (move v 3 r x t)

theorem combine (k : Nat)
    (hc : ∀ s t : Nat, s ≤ 2 → t ≤ 2 → first 1 4 k 18 s t = true) :
    root 1 4 (k+1) 18 = true := by
  simp only [root, check, Bool.or_eq_true, List.all_eq_true]
  right
  have h₂ : parent 1 4 2 18 (blank 4) = [0,1,2] := by decide +kernel
  have h₃ : parent 1 4 3 18 (blank 4) = [0,1,2] := by decide +kernel
  rw [h₂, h₃]
  intro s hs t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs ht
  exact List.all_eq_true.mp (hc s t (by omega) (by omega))

-- A digit is a safe description of a true value.
private def Describes (t n : Nat) : Prop := t = 4 ∨ min t 2 = min n 2

private def Window (u v : Nat) (P : Nat → Prop) (n x : Nat) : Prop :=
  ∀ i, 1 ≤ i → i ≤ v →
    Describes (read x i) (value u v (n-i)) ∧ (read x i < 3 → P (n-i))

private theorem init (g : Star u v) : Window u v P n (blank v) := by
  intro i hi hv
  have e : read (blank v) i = 4 := by
    rcases g with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
      have : i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
    all_goals rcases this with rfl | rfl | rfl | rfl <;> first | omega | rfl
  rw [e]
  exact ⟨Or.inl rfl, by omega⟩

private theorem push_one (g : Star u v) (h : t ≤ 3) : read (push v x t) 1 = t := by
  rcases g with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
    simp only [read, push, Nat.reduceSub, Nat.reducePow, Nat.div_one] <;> omega

private theorem push_other (g : Star u v) (h : t ≤ 3) (hi : 1 < i) (hv : i ≤ v) :
    read (push v x t) i = read x (i-1) := by
  rcases g with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
    have : i = 2 ∨ i = 3 ∨ i = 4 := by omega
  all_goals
    rcases this with rfl | rfl | rfl <;>
      simp only [read, push, Nat.reduceSub, Nat.reducePow, Nat.div_one] <;> omega

private theorem advance (g : Star u v) (hw : Window u v P n x) (ht : t ≤ 3)
    (hs : Describes t (value u v n)) (hp : t < 3 → P n) :
    Window u v P (n+1) (push v x t) := by
  intro i hi hv
  by_cases e : i = 1
  · rw [e, push_one g ht, Nat.add_sub_cancel]
    exact ⟨hs, hp⟩
  rw [push_other g ht (by omega) hv, show n+1-i = n-(i-1) by omega]
  exact hw _ (by omega) (by omega)

private def offer (u v n d : Nat) :=
  if n % d = 0 then value u v (n/d) else 2

private theorem small (g : Star u v) (hn : v ≤ n) (hi : i < 2) :
    i ∈ value u v (n-v) :: value u v (n-u) :: divValues u v n ↔
    value u v (n-v) = i ∨ value u v (n-u) = i ∨
      offer u v n 2 = i ∨ offer u v n 3 = i := by
  have := g.pos
  simp only [List.mem_cons, divValues, List.mem_map, mem_divisions, List.not_mem_nil,
    or_false, offer]
  constructor
  · rintro (h|h|⟨q, ⟨d, hd, _, _, hdv, rfl⟩, hv⟩)
    · exact Or.inl h.symm
    · exact Or.inr (Or.inl h.symm)
    rcases hd with rfl | rfl
    · exact Or.inr (Or.inr (Or.inl (by rw [ite_eq_left (by omega), hv])))
    · exact Or.inr (Or.inr (Or.inr (by rw [ite_eq_left (by omega), hv])))
  · rintro (h|h|h|h)
    · exact Or.inl h.symm
    · exact Or.inr (Or.inl h.symm)
    · split at h
      · exact Or.inr (Or.inr ⟨_, ⟨2, Or.inl rfl, by omega, by omega, by omega, rfl⟩, h⟩)
      · omega
    · split at h
      · exact Or.inr (Or.inr ⟨_, ⟨3, Or.inr rfl, by omega, by omega, by omega, rfl⟩, h⟩)
      · omega

private theorem Describes.out (h : Describes t n) (hi : i < 2) (hs : t = i) :
    n = i := by unfold Describes at h; omega

private theorem Describes.inp (h : Describes t n) (hi : i < 2) (hs : n = i) :
    t = i ∨ t = 4 := by unfold Describes at h; omega

private theorem options_sound {s : Nat} (g : Star u v) (hn : v ≤ n)
    (hx : Window u v P n x) (hy : Describes s (offer u v n 2))
    (hz : Describes t (offer u v n 3)) :
    min (value u v n) 2 ∈ options u v x s t := by
  have h₁ := (hx u g.pos.1 (Nat.le_of_lt g.pos.2)).1
  have h₂ := (hx v (by have := g.pos; omega) (Nat.le_refl _)).1
  let ls := value u v (n-v) :: value u v (n-u) :: divValues u v n
  have he : value u v n = mex ls := real_follows g.pos.1 g.pos.2 0 n (by omega)
  have neg (i) (hi : i < 2) (h : value u v n = i) :
      seen i (read x u) (read x v) s t = false := by
    have h' : i ∉ ls := by rw [← h, he]; exact mex_not_mem _
    have no := mt (small g hn hi).mpr h'
    simp only [seen, Bool.or_eq_false_iff, beq_eq_false_iff_ne]
    exact ⟨⟨⟨fun e => no (.inr (.inl (h₁.out hi e))),
      fun e => no (.inl (h₂.out hi e))⟩, fun e => no (.inr (.inr (.inl (hy.out hi e))))⟩,
      fun e => no (.inr (.inr (.inr (hz.out hi e))))⟩
  have pos (i) (hi : i < 2) (h : i < value u v n) :
      seen i (read x u) (read x v) s t = true ∨
      seen 4 (read x u) (read x v) s t = true := by
    have h' := (small g hn hi).mp (mem_of_lt_mex (he ▸ h : i < mex ls))
    simp only [seen, Bool.or_eq_true, beq_iff_eq]
    rcases h' with e | e | e | e
    · rcases h₂.inp hi e with h|h <;> simp [h]
    · rcases h₁.inp hi e with h|h <;> simp [h]
    · rcases hy.inp hi e with h|h <;> simp [h]
    · rcases hz.inp hi e with h|h <;> simp [h]
  by_cases h : value u v n = 0
  · simp [options, h, neg 0 (by omega) h]
  by_cases h' : value u v n = 1
  · have := pos 0 (by omega) (by omega)
    simp [options, h', neg 1 (by omega) h', this]
  have h₀ := pos 0 (by omega) (by omega)
  have h₁' := pos 1 (by omega) (by omega)
  have ho : (seen 0 (read x u) (read x v) s t && seen 1 (read x u) (read x v) s t ||
      seen 4 (read x u) (read x v) s t) = true := by
    simp only [Bool.or_eq_true, Bool.and_eq_true]
    grind
  simp [options, ho, show min (value u v n) 2 = 2 by omega]

private def cursor (n d : Nat) := (n+d-1) / d
private def Upstream (u v n d y : Nat) : Prop :=
  Window u v (fun _ => True) (cursor n d) y

private theorem wild_ok (hd : d = 2 ∨ d = 3) (hr : n%6 = r%6) :
    Describes (wild r d) (offer u v n d) := by
  simp only [wild, beq_iff_eq, offer, Describes]
  rcases hd with rfl | rfl <;> split <;> split <;> omega

private theorem parent_step (g : Star u v) (hd : d = 2 ∨ d = 3)
    (hn : 3*v ≤ n) (hr : n%36 = r%36) (hy : Upstream u v n d y) :
    ∃ s ∈ parent u v d r y, Describes s (offer u v n d) ∧
       Upstream u v (n+1) d (move v d r y s) := by
  have eq : n%d = r%d := by rcases hd with rfl | rfl <;> omega
  simp only [parent, move, beq_iff_eq, Upstream, offer, eq] at *
  by_cases he : r%d = 0
  · have hs : cursor n d = n/d := by unfold cursor; rcases hd with rfl | rfl <;> omega
    have hs' : cursor (n+1) d = n/d+1 := by
      unfold cursor; rcases hd with rfl | rfl <;> omega
    have hq : v ≤ n/d := by rcases hd with rfl | rfl <;> omega
    have hq' : n/d%6 = r/d%6 := by rcases hd with rfl | rfl <;> omega
    rw [hs] at hy
    simp only [he, ↓reduceIte, hs']
    refine ⟨min (value u v (n/d)) 2,
      options_sound g hq hy (wild_ok (Or.inl rfl) hq') (wild_ok (Or.inr rfl) hq'),
      Or.inr (by omega), ?_⟩
    exact advance g hy (by omega) (Or.inr (by omega)) (fun _ => trivial)
  · have hs : cursor (n+1) d = cursor n d := by
      unfold cursor; rcases hd with rfl | rfl <;> omega
    simp only [ite_eq_right he, hs]
    exact ⟨2, List.mem_cons_self, Or.inr rfl, hy⟩

/-- A property certified at low values, inherited at higher values from
both subtraction followers. -/
def Closed (u v b : Nat) (P : Nat → Prop) : Prop :=
  ∀ n, b ≤ n → (value u v n < 2 ∨ (P (n-u) ∧ P (n-v))) → P n

private theorem main_step (g : Star u v) (cl : Closed u v b P)
    (hn : b ≤ n) (hx : Window u v P n x) :
    Window u v P (n+1) (push v x (mark u v x (min (value u v n) 2))) := by
  apply advance g hx
  · unfold mark; split <;> omega
  · simp only [mark, Describes, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq]
    split <;> omega
  · intro h
    apply cl n hn
    by_cases he : value u v n < 2
    · exact Or.inl he
    simp only [mark, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    have hg := g.pos
    split at h
    · omega
    · exact Or.inr ⟨(hx u (by omega) (by omega)).2 (by omega),
        (hx v (by omega) (by omega)).2 (by omega)⟩

private theorem finish (g : Star u v) (cl : Closed u v b P)
    (hn : b ≤ n) (hv : v ≤ n) (hx : Window u v P n x) (hd : done v x = true)
    (hm : n ≤ m+v) : P m := by
  induction m using Nat.strongRecOn with
  | ind i ih =>
    have hg := g.pos
    by_cases he : n ≤ i
    · exact cl i (by omega) (Or.inr ⟨ih (i-u) (by omega) (by omega),
        ih (i-v) (by omega) (by omega)⟩)
    have hs : read x (n-i) < 3 := by
      simp only [done, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at hd
      have : n-i = 1 ∨ n-i = 2 ∨ n-i = 3 ∨ n-i = 4 := by unfold Star at g; omega
      rcases this with h | h | h | h <;> rw [h] <;> omega
    simpa only [show n-(n-i) = i by omega] using
      (hx (n-i) (by omega) (by omega)).2 hs

private theorem sound (g : Star u v) (cl : Closed u v b P) (hb : b ≤ n)
    (hn : 3*v ≤ n) (hr : n%36 = r%36) (hx : Window u v P n x)
    (hy : Upstream u v n 2 y) (hz : Upstream u v n 3 z)
    (hc : check u v k r x y z = true) (hm : n+k ≤ m+v) : P m := by
  induction k generalizing n r x y z with
  | zero => exact finish g cl hb (by omega) hx hc hm
  | succ k ih =>
    simp only [check, Bool.or_eq_true, List.all_eq_true] at hc
    rcases hc with h|h
    · exact finish g cl hb (by omega) hx h (by omega)
    obtain ⟨s,hs,hs',hs''⟩ := parent_step g (Or.inl rfl) hn hr hy
    obtain ⟨t,ht,ht',ht''⟩ := parent_step g (Or.inr rfl) hn hr hz
    exact ih (n := n+1) (r := r+1) (by omega) (by omega) (by omega)
      (main_step g cl hb hx) hs'' ht''
      (h s hs t ht _ (options_sound g (by omega) hx hs' ht')) (by omega)

/-- Every successful residue check applies at every sufficiently large
starting heap of this residue, uniformly in the property being propagated. -/
theorem root_sound (g : Star u v) (cl : Closed u v b P) (hb : b ≤ n)
    (hn : 3*v ≤ n) (hr : n%36 = r%36) (hc : root u v k r = true)
    (hm : n+k ≤ m+v) : P m :=
  sound g cl hb hn hr (init g) (init g) (init g) hc hm

end High
end IMark.Long.Rank
