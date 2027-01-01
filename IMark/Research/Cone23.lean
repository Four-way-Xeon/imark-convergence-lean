import IMark.Research.ConeCounts
import IMark.Research.GrowthLadder23

/-!
# A one-column criterion with errors in the second starred game

At index n in phase r inspect the two neighbours of 5*n+r.
Use the base-six descendants of a whole interval of w indices.
If fewer than w exceptions occur over all the requested levels,
a complete subtree of the same depth survives. It supplies both
a square of nonzero smooth multiples and a weight lower bound.

Unbounded weights are equivalent to arbitrarily tall such sparse
arrays in one fixed phase. In the other direction even completely
clean trees with arbitrarily large roots are available.
-/

namespace IMark.Long.Cone23

open Density ConeCounts GrowthLadder GrowthLadder23 GrowthSquare

variable {r p k a N c w : Nat}

/-- A failure means that at least one of the examined neighbours is losing. -/
def fault (r n : Nat) :=
  if value 2 3 (5*n+r-1) = 0 ∨ value 2 3 (5*n+r+1) = 0 then 1 else 0

theorem pass (r n : Nat) : fault r n = 0 ↔ Quiet (5*n+r) := by
  simp [fault,Quiet,not_or]

/-- The empty suffix is included. -/
def Clean (r p N : Nat) := ∀ j, j ≤ N → ∀ t, t < 6^j → fault r (6^j*p+t) = 0

def SparseRun (r : Nat) :=
  ∀ N, ∃ a w, 0 < a ∧ cost (fault r) a w (scales 6 N) < w

def Complete (r : Nat) := ∀ N A, ∃ p, A < p ∧ Clean r p N

theorem recover (small : cost (fault r) a w (scales 6 N) < w) :
    ∃ p, a ≤ p ∧ p < a+w ∧ Clean r p N := by
  obtain ⟨p,l,h,all⟩ := extract (B := fault r) (a := a) (w := w) (r := 1)
    (D := scales 6 N) (by rwa [Nat.one_mul])
  rw [Nat.one_mul] at h
  refine ⟨p,l,by omega,?_⟩
  intro j hj t ht
  exact all _ (mem_scales _ hj) _ (by rwa [Nat.mul_one])

private theorem mod_five (j : Nat) : 6^j%5 = 1 := by
  induction j with
  | zero => decide
  | succ j ih => rw [Nat.pow_succ,Nat.mul_mod,ih]

/-- One path through the full tree has its actual heap multiplied by
six at each step, even for phases other than zero. -/
theorem Clean.run (h : Clean r p N) (hr : r < 5) : Run Quiet (5*p+r) N := by
  intro j hj
  have md : (6^j*r)%5 = r := by rw [Nat.mul_mod,mod_five,Nat.one_mul,Nat.mod_mod,Nat.mod_eq_of_lt hr]
  have lt : 6^j*r/5 < 6^j := (Nat.div_lt_iff_lt_mul (by decide : 0 < 5)).mpr
    (Nat.mul_lt_mul_of_pos_left hr (Nat.pow_pos (by decide)))
  have eq := Nat.div_add_mod (6^j*r) 5
  rw [md] at eq
  have quiet := (pass _ _).mp (h _ hj _ lt)
  rw [show 6^j*(5*p+r) = 5*(6^j*p+6^j*r/5)+r by
    rw [Nat.mul_add (6^j),Nat.mul_left_comm (6^j) 5,Nat.mul_add 5]; omega]
  exact quiet

/-- One successful run through level 2k+1 fills a whole square of
side k+1. The same lower-left vertex works in both directions. -/
theorem square (h : Clean r p (2*k+1)) (hr : r < 5) (hp : 0 < p) :
    ∀ i j, i ≤ k → j ≤ k → Left (place (2^k*(6*(5*p+r))) i j) := by
  intro i j hi hj
  let m := 6*(5*p+r)
  have run : Run Left m (2*k) := quiet_to_left (by omega) (h.run hr)
  have got := rule.fill (by unfold m; omega) (by unfold m; omega) run
    (i := k+i-j) (j := j) (by omega)
  have eq : vertex m (k+i-j) j = place (2^k*m) i j := by
    unfold vertex place
    rw [show 6^j = 2^j*3^j by rw [← Nat.mul_pow],
      ← Nat.mul_assoc (2^(k+i-j)) _ m,
      ← Nat.mul_assoc (2^(k+i-j)) (2^j) (3^j),← Nat.pow_add,
      Nat.sub_add_cancel (by omega : j ≤ k+i),Nat.pow_add]
    ac_rfl
  rwa [eq] at got

theorem weight (h : Clean r p (2*k+1)) (hr : r < 5) (hp : 0 < p) :
    3*2^k ≤ 2*OffsetGrid.weight 2 3 (vertex (6*(5*p+r)) k k)+1 := by
  have b := rule.weight (by omega : 3 ≤ 6*(5*p+r)) (by omega)
    (quiet_to_left (by omega) (h.run hr)) (i := k) (j := k) (by omega)
  rwa [Nat.min_eq_left (Nat.pow_le_pow_left (by decide : 2 ≤ 3) k)] at b

theorem SparseRun.unbounded (s : SparseRun r) (hr : r < 5) :
    OffsetGrid.Unbounded 2 3 := by
  apply quiet_iff.mp
  intro N
  obtain ⟨a,w,ha,low⟩ := s N
  obtain ⟨p,hp,_,good⟩ := recover low
  exact ⟨5*p+r,by omega,good.run hr⟩

theorem sparse_column (h : ConeCounts.Sparse (fault r) 6 p) (hr : r < 5)
    (hp : 0 < p) : OffsetGrid.Unbounded 2 3 := by
  apply SparseRun.unbounded (r := r) _ hr
  intro N
  obtain ⟨k,f⟩ := h N (scales 6 N).sum
  exact ⟨_,_,Nat.mul_pos (Nat.pow_pos (by decide)) hp,low_cost f⟩

/-- Uniform convergence would force a definite density of exceptions
in at least one of every 2k+2 consecutive levels, at every prefix. -/
theorem dense (bound : PaperBound 2 3 c) (hr : r < 5) (hp : 0 < p)
    (big : c < 5*((3*2^k-2)/2)+3) :
    Dense (fault r) 6 p (2*k+1) (scales 6 (2*k+1)).sum := by
  intro b
  apply Classical.byContradiction
  intro no
  have low (j) (hj : j ≤ 2*k+1) :
      (scales 6 (2*k+1)).sum*total (fault r) (6^(b+j)*p) (6^(b+j)) < 6^(b+j) :=
    Nat.lt_of_not_ge (fun e => no ⟨j,hj,e⟩)
  obtain ⟨x,hx,_,good⟩ := recover (low_cost low)
  have pos := Nat.mul_pos (Nat.pow_pos (n := b) (by decide : 0 < 6)) hp
  have l := GrowthLadder23.lower (i := k) (j := k) (by omega : 0 < 5*x+r)
    (by rw [show k+k = 2*k by omega]; exact good.run hr) bound
  rw [Nat.min_eq_left (Nat.pow_le_pow_left (by decide : 2 ≤ 3) k)] at l
  omega

private theorem zero_total {B : Nat → Nat} (h : ∀ t < w, B (a+t) = 0) : total B a w = 0 := by
  induction w generalizing a with
  | zero => rfl
  | succ w ih =>
    have head : B a = 0 := h 0 (by omega)
    rw [total,head,Nat.zero_add]
    exact ih (fun t ht => by rw [Nat.add_assoc]; exact h _ (by omega))

theorem Complete.sparse (h : Complete r) : SparseRun r := by
  intro N
  obtain ⟨p,hp,clean⟩ := h N 0
  refine ⟨p,1,hp,?_⟩
  have empty (d) (hd : d ∈ scales 6 N) : total (fault r) (d*p) (d*1) = 0 := by
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hd
    rw [Nat.mul_one]
    exact zero_total (clean j (Nat.le_of_lt_succ (List.mem_range.mp hj)))
  suffices ∀ l : List Nat, (∀ d ∈ l, d ∈ scales 6 N) → cost (fault r) p 1 l = 0 by
    rw [this _ (fun _ h => h)]
    decide
  intro l hl
  induction l with
  | nil => rfl
  | cons d ds ih =>
    have z := ih (fun e he => hl e (List.mem_cons_of_mem _ he))
    simp only [cost] at z ⊢
    rw [List.map_cons,List.sum_cons,z,empty d (hl _ (by simp))]

private theorem from_square (h : OffsetGrid.Unbounded 2 3) (N : Nat) :
    ∃ r p, r < 5 ∧ N < p ∧ Clean r p N := by
  obtain ⟨x,hx,sq⟩ := ordinary_square (.inr ⟨rfl,rfl⟩) h N (10*6^N+5) (5*N)
  let r := x%5
  let q := x/5
  have hr : r < 5 := Nat.mod_lt _ (by decide)
  refine ⟨r,q+1,hr,by unfold q; omega,?_⟩
  intro j hj t ht
  have ordinary := sq j j (by omega) (by omega)
  unfold place at ordinary
  rw [← Nat.mul_pow] at ordinary
  let y := 5*(6^j*(q+1)+t)+r
  have shift : 6^j*x = 5*(6^j*q)+6^j*r := by
    rw [show x = 5*q+r by unfold q r; omega,Nat.mul_add,Nat.mul_left_comm]
  have l := Nat.mul_lt_mul_of_pos_left hr (Nat.pow_pos (n := j) (by decide : 0 < 6))
  have m : 6^j*r%5 = r := by
    rw [Nat.mul_mod,mod_five,Nat.one_mul,Nat.mod_mod,Nat.mod_eq_of_lt hr]
  have upper := Nat.pow_le_pow_right (by decide : 0 < 6) hj
  have yy : y = 5*(6^j*q+6^j+t)+r := by unfold y; rw [Nat.mul_succ]
  apply (pass _ _).mpr
  change value 2 3 (y-1) ≠ 0 ∧ value 2 3 (y+1) ≠ 0
  have prevent (z : Nat) (lower : 6^j*x ≤ z) (high : z ≤ 6^j*x+(10*6^N+5))
      (res : (z-6^j*x)%5 ≠ 2 ∧ (z-6^j*x)%5 ≠ 3) : value 2 3 z ≠ 0 := by
    have hz := ordinary (z-6^j*x) (by omega)
    rw [Nat.add_sub_of_le lower] at hz
    exact fun bad => (hz.mp bad).elim res.1 res.2
  constructor <;> apply prevent <;> omega

/-- A fixed phase works for all depths and all lower thresholds on
the root. It need not be the zero residue modulo five. -/
theorem complete_of_unbounded (h : OffsetGrid.Unbounded 2 3) :
    ∃ r, r < 5 ∧ Complete r := by
  apply Classical.byContradiction
  intro no
  have fail (r : Nat) (hr : r < 5) :
      ∃ b, ∀ p, b < p → ¬ Clean r p b := by
    obtain ⟨n,hn⟩ := Classical.not_forall.mp (show ¬ Complete r from fun e => no ⟨r,hr,e⟩)
    obtain ⟨m,hm⟩ := Classical.not_forall.mp hn
    exact ⟨m+n,fun p hp clean => hm ⟨p,by omega,fun j hj => clean j (by omega)⟩⟩
  obtain ⟨a,fa⟩ := fail 0 (by decide)
  obtain ⟨b,fb⟩ := fail 1 (by decide)
  obtain ⟨c,fc⟩ := fail 2 (by decide)
  obtain ⟨d,fd⟩ := fail 3 (by decide)
  obtain ⟨e,fe⟩ := fail 4 (by decide)
  obtain ⟨r,p,hr,hp,f⟩ := from_square h (a+b+c+d+e)
  rcases (by omega : r=0 ∨ r=1 ∨ r=2 ∨ r=3 ∨ r=4) with rfl|rfl|rfl|rfl|rfl
  · exact fa p (by omega) (fun j hj => f j (by omega))
  · exact fb p (by omega) (fun j hj => f j (by omega))
  · exact fc p (by omega) (fun j hj => f j (by omega))
  · exact fd p (by omega) (fun j hj => f j (by omega))
  exact fe p (by omega) (fun j hj => f j (by omega))

theorem sparse_iff :
    (∃ r, r < 5 ∧ SparseRun r) ↔ OffsetGrid.Unbounded 2 3 := by
  refine ⟨fun ⟨_,hr,h⟩ => h.unbounded hr,?_⟩
  intro h
  obtain ⟨r,hr,hc⟩ := complete_of_unbounded h
  exact ⟨r,hr,hc.sparse⟩

theorem complete_iff :
    (∃ r, r < 5 ∧ Complete r) ↔ OffsetGrid.Unbounded 2 3 :=
  ⟨fun ⟨_,hr,h⟩ => h.sparse.unbounded hr,complete_of_unbounded⟩

theorem no_bound (s : SparseRun r) (hr : r < 5) : ¬ ∃ c, PaperBound 2 3 c :=
  OffsetGrid.no_bound (by decide) (by decide) rfl (s.unbounded hr)

end IMark.Long.Cone23
