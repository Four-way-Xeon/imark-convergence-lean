import IMark.Research.Ternary
import IMark.Research.RayAutomatic

/-!
# Ternary automata and positive lower density

Keep the residue modulo five together with the output automaton state.
Inside a ternary interval where every smaller interval has arbitrarily
late hits, choose a prefix from which every descendant state can return.
A loop of positive length d lets us arrange a common return length for
all descendants at depths divisible by d. Following the return by one
fixed accepting path gives a hit in each of many disjoint intervals.

Every large prefix of the natural numbers consequently contains a fixed
positive proportion of hits. The proportion may depend on the machine.
-/

namespace IMark.Ternary

open Long.Complexity

variable {P : Nat → Prop} {a b p x y z t i j k d h B u v : Nat} {f : Nat → Nat}

/-- The ternary representation of y extends the positive prefix x
by k digits. The arithmetic definition also covers the empty suffix. -/
def Prefix (x k y : Nat) : Prop := x*3^k ≤ y ∧ y < (x+1)*3^k

private theorem Prefix.pos (e : Prefix x k y) (hx : 0 < x) : 0 < y :=
  Nat.lt_of_lt_of_le (Nat.mul_pos hx (Nat.pow_pos (by decide))) e.1

private theorem Prefix.refl (x : Nat) : Prefix x 0 x := by simp [Prefix]

private theorem Prefix.join (e : Prefix x i y) (g : Prefix y j z) : Prefix x (i+j) z := by
  unfold Prefix
  rw [Nat.pow_add, ← Nat.mul_assoc, ← Nat.mul_assoc]
  exact ⟨Nat.le_trans (Nat.mul_le_mul_right _ e.1) g.1,
    Nat.lt_of_lt_of_le g.2 (Nat.mul_le_mul_right _ e.2)⟩

private theorem Prefix.split (e : Prefix x k y) :
    ∃ t, t < 3^k ∧ y = 3^k*x+t := by
  unfold Prefix at e
  rw [Nat.succ_mul, Nat.mul_comm x] at e
  exact ⟨y-3^k*x, by omega, by omega⟩

private theorem Prefix.of_offset (x : Nat) (ht : t < 3^k) : Prefix x k (3^k*x+t) := by
  unfold Prefix
  rw [Nat.succ_mul, Nat.mul_comm x]
  omega

/-- A regularly spaced family of ternary depths. Each prefix at one
of these depths has a hit among its extensions by exactly h digits. -/
def Grid (P : Nat → Prop) (p d h : Nat) : Prop :=
  ∀ k y : Nat, Prefix p (d*k) y → ∃ m, Prefix y h (5*m) ∧ P m

namespace Regular

private def Mark (P : Nat → Prop) (z : Nat) := ∃ m, z = 5*m ∧ P m

/-- The code remembers enough to decide the mark at every extension. -/
private structure Code (P : Nat → Prop) where
  key : Nat → Nat
  bound : Nat
  small : ∀ x, key x < bound
  reads : ∀ {x y}, 0 < x → 0 < y → key x = key y → (Mark P x ↔ Mark P y)
  extend : ∀ {x y k t}, 0 < x → 0 < y → key x = key y → t < 3^k →
    key (3^k*x+t) = key (3^k*y+t)

private theorem code_of_automatic (aut : Automatic 3 f)
    (hp : ∀ m, P m ↔ f (5*m) = 0) : Nonempty (Code P) := by
  obtain ⟨N,⟨M⟩⟩ := aut
  let key := fun z => 5*(M.state z).val + z%5
  have same {x y : Nat} (he : key x = key y) : M.state x = M.state y ∧ x%5 = y%5 := by
    unfold key at he
    exact ⟨Fin.ext (by omega), by omega⟩
  have mark (x : Nat) : Mark P x ↔ x%5 = 0 ∧ f x = 0 := by
    constructor
    · rintro ⟨m,rfl,e⟩
      exact ⟨by omega, (hp m).mp e⟩
    · rintro ⟨hd,hz⟩
      obtain ⟨m,rfl⟩ := Nat.dvd_of_mod_eq_zero hd
      exact ⟨m,rfl,(hp m).mpr hz⟩
  refine ⟨key,5*N,?_,?_,?_⟩
  · intro x
    unfold key
    have := (M.state x).isLt
    omega
  · intro x y hx hy he
    obtain ⟨hs,hr⟩ := same he
    rw [mark,mark,M.correct x hx,M.correct y hy,hs,hr]
  · intro x y k t hx hy he ht
    obtain ⟨hs,hr⟩ := same he
    have rem : (3^k*x+t)%5 = (3^k*y+t)%5 := by
      rw [Nat.add_mod, Nat.mul_mod, hr, ← Nat.mul_mod, ← Nat.add_mod]
    unfold key
    rw [M.append_digits (by decide) hx hy hs ht, rem]

/-- Shrink a cylinder of raw heap indices to a ternary interval of
centre indices. Three extra digits allow for the factor of five. -/
private theorem marked_subtree (full : Interior P) :
    ∃ x, 0 < x ∧ ∀ i y, Prefix x i y → ∃ h z, Prefix y h z ∧ Mark P z := by
  obtain ⟨a,b,ha,hab,hit⟩ := full
  refine ⟨5*a,by omega,?_⟩
  intro i y py
  let l := y*27/5+1
  have lo : a*3^(i+3) < l := by
    have h := py.1
    rw [Nat.mul_assoc] at h
    rw [Nat.pow_add, ← Nat.mul_assoc]
    unfold l
    omega
  have hi : l+1 < b*3^(i+3) := by
    have h := Nat.lt_of_lt_of_le py.2 (Nat.mul_le_mul_right (3^i) (show 5*a+1 ≤ 5*b by omega))
    rw [Nat.mul_assoc] at h
    rw [Nat.pow_add, ← Nat.mul_assoc]
    unfold l
    omega
  obtain ⟨j,_,m,hl,hh,e⟩ := hit (i+3) l (l+1) lo (by omega) hi 0
  refine ⟨3+j,5*m,?_,m,rfl,e⟩
  unfold Prefix
  rw [Nat.pow_add, ← Nat.mul_assoc, ← Nat.mul_assoc]
  have bot := Nat.mul_le_mul_right (3^j) (show y*3^3 ≤ 5*l by unfold l; omega)
  have top := Nat.mul_lt_mul_of_pos_right (show 5*(l+1) < (y+1)*3^3 by unfold l; omega)
    (show 0 < 3^j from Nat.pow_pos (by decide))
  rw [Nat.mul_assoc 5] at bot top
  omega

namespace Code

variable (A : Code P)

/-- Return to a given state after appending exactly k digits. -/
private def Path (x k q : Nat) := ∃ z, Prefix x k z ∧ A.key z = q

private theorem copy {q : Nat} (h : A.Path x k q) (hx : 0 < x) (hy : 0 < y)
    (he : A.key x = A.key y) : A.Path y k q := by
  obtain ⟨z,hz,eq⟩ := h
  obtain ⟨t,ht,rfl⟩ := hz.split
  exact ⟨_,Prefix.of_offset y ht,(A.extend hx hy he ht).symm.trans eq⟩

private theorem join {q : Nat} (e : A.Path x i (A.key y)) (g : A.Path y j q)
    (hx : 0 < x) (hy : 0 < y) : A.Path x (i+j) q := by
  obtain ⟨z,hz,eq⟩ := e
  obtain ⟨w,hw,ew⟩ := A.copy g hy (hz.pos hx) eq.symm
  exact ⟨w,hz.join hw,ew⟩

private theorem repeat_path (hp : 0 < p) (loop : A.Path p d (A.key p)) (k : Nat) :
    A.Path p (d*k) (A.key p) := by
  induction k with
  | zero => exact ⟨p,Prefix.refl p,rfl⟩
  | succ k ih =>
    rw [Nat.mul_succ]
    exact A.join ih loop hp hp

private def Closed (p : Nat) := ∀ i y, Prefix p i y → ∃ r, A.Path y r (A.key p)

/-- If a state cannot be reached again, move past it and remove it
from the finite list of available states. -/
private theorem closed_prefix (x : Nat) : ∃ i p, Prefix x i p ∧ A.Closed p := by
  suffices go : ∀ n (L : List Nat) x, L.length ≤ n →
      (∀ i y, Prefix x i y → A.key y ∈ L) → ∃ i p, Prefix x i p ∧ A.Closed p from
    go A.bound (List.range A.bound) x (by simp) (fun _ _ _ => List.mem_range.mpr (A.small _))
  intro n
  induction n with
  | zero =>
    intro L x hl cover
    have h := cover 0 x (Prefix.refl x)
    simp [List.eq_nil_of_length_eq_zero (by omega : L.length = 0)] at h
  | succ n ih =>
    intro L x hl cover
    by_cases good : A.Closed x
    · exact ⟨0,x,Prefix.refl x,good⟩
    unfold Closed at good
    obtain ⟨i,bad⟩ := Classical.not_forall.mp good
    obtain ⟨y,bad⟩ := Classical.not_forall.mp bad
    obtain ⟨py,no⟩ := Classical.not_imp.mp bad
    have mem := cover 0 x (Prefix.refl x)
    have smaller : (L.erase (A.key x)).length ≤ n := by
      rw [List.length_erase_of_mem mem]
      omega
    have rest (j z : Nat) (pz : Prefix y j z) : A.key z ∈ L.erase (A.key x) := by
      have ne : A.key z ≠ A.key x := fun e => no ⟨j,z,pz,e⟩
      exact (List.mem_erase_of_ne ne).mpr (cover _ _ (py.join pz))
    obtain ⟨j,p,pp,hp⟩ := ih _ y smaller rest
    exact ⟨i+j,p,py.join pp,hp⟩

end Code

end Regular

namespace Regular

private theorem bounded_choices (F : Nat → Nat → Prop) (B : Nat) :
    ∃ R, ∀ q, q < B → (∃ r, F q r) → ∃ r, r ≤ R ∧ F q r := by
  induction B with
  | zero => exact ⟨0,fun q h => by omega⟩
  | succ B ih =>
    obtain ⟨R,bound⟩ := ih
    by_cases e : ∃ r, F B r
    · obtain ⟨r,h⟩ := e
      refine ⟨R+r,?_⟩
      intro q hq he
      by_cases eq : q = B
      · subst q
        exact ⟨r,by omega,h⟩
      obtain ⟨s,hs,g⟩ := bound q (by omega) he
      exact ⟨s,by omega,g⟩
    · refine ⟨R,?_⟩
      intro q hq he
      have ne : q ≠ B := fun h => e (h ▸ he)
      exact bound q (by omega) he

namespace Code

variable (A : Code P)

/-- A path of length d*k followed by a return of length r makes a
loop. Appending d−1 copies of that loop to the return makes the
combined length divisible by d. -/
private theorem return_multiple (hp : 0 < p) (hd : 0 < d) (closed : A.Closed p)
    (py : Prefix p (d*k) y) : ∃ s, A.Path y (d*s) (A.key p) := by
  obtain ⟨r,back⟩ := closed _ _ py
  have loop := A.join (x := p) (y := y) ⟨y,py,rfl⟩ back hp (py.pos hp)
  have path := A.join back (A.repeat_path hp loop (d-1)) (py.pos hp) hp
  have eq : r+(d*k+r)*(d-1) = d*(r+k*(d-1)) := by
    have e : r*(d-1)+r = d*r := by
      rw [← Nat.mul_succ, show (d-1).succ = d by omega, Nat.mul_comm]
    rw [Nat.add_mul, Nat.mul_add d, ← Nat.mul_assoc]
    omega
  exact ⟨r+k*(d-1),by rwa [← eq]⟩

/-- The common bound on return lengths can be turned into an exact
length by padding with copies of the original d-digit loop. -/
private theorem uniform_return (hp : 0 < p) (hd : 0 < d) (closed : A.Closed p)
    (loop : A.Path p d (A.key p)) :
    ∃ R, ∀ k y, Prefix p (d*k) y → A.Path y (d*R) (A.key p) := by
  let F := fun q r => ∀ y, 0 < y → A.key y = q → A.Path y (d*r) (A.key p)
  obtain ⟨R,bounded⟩ := bounded_choices F A.bound
  refine ⟨R,?_⟩
  intro k y py
  obtain ⟨s,hs⟩ := A.return_multiple hp hd closed py
  have ex : ∃ r, F (A.key y) r :=
    ⟨s,fun _ hw he => A.copy hs (py.pos hp) hw he.symm⟩
  obtain ⟨r,hr,back⟩ := bounded (A.key y) (A.small y) ex
  have path := A.join (back y (py.pos hp) rfl) (A.repeat_path hp loop (R-r)) (py.pos hp) hp
  rwa [← Nat.mul_add, Nat.add_sub_of_le hr] at path

private theorem grid (full : Interior P) (A : Code P) :
    ∃ p d h, 0 < p ∧ 0 < d ∧ Grid P p d h := by
  obtain ⟨x,hx,hit⟩ := marked_subtree full
  obtain ⟨i,p,pp,closed⟩ := A.closed_prefix x
  have hp := pp.pos hx
  have first : Prefix p 1 (p*3) := by
    simp [Prefix,Nat.succ_mul]
  obtain ⟨r,back⟩ := closed 1 (p*3) first
  let d := 1+r
  have hd : 0 < d := by unfold d; omega
  have loop : A.Path p d (A.key p) :=
    A.join (y := p*3) ⟨_,first,rfl⟩ back hp (first.pos hp)
  obtain ⟨R,paths⟩ := A.uniform_return hp hd closed loop
  obtain ⟨e,z,pz,hz⟩ := hit i p pp
  refine ⟨p,d,d*R+e,hp,hd,?_⟩
  intro k y py
  have path := A.join (paths k y py) (q := A.key z) ⟨z,pz,rfl⟩ (py.pos hp) hp
  obtain ⟨w,pw,eq⟩ := path
  obtain ⟨m,rfl,hm⟩ := (A.reads (pw.pos (py.pos hp)) (pz.pos hp) eq).mpr hz
  exact ⟨m,pw,hm⟩

end Code

end Regular

/-- On one fixed prefix, the hit blocks have a bounded size along
an arithmetic progression of depths. Neither p nor h depends on k. -/
theorem Interior.automatic_grid (full : Interior P) (aut : Automatic 3 f)
    (hp : ∀ m, P m ↔ f (5*m) = 0) :
    ∃ p d h, 0 < p ∧ 0 < d ∧ Grid P p d h := by
  obtain ⟨A⟩ := Regular.code_of_automatic aut hp
  exact Regular.Code.grid full A

/-- Number of hits at centre indices in [0,N). -/
def tally (P : Nat → Prop) [DecidablePred P] (N : Nat) :=
  ((List.range N).filter fun m => decide (P m)).length

/-- Positive lower asymptotic density, with the reciprocal of an
integer as lower bound. -/
def LowerDensity (P : Nat → Prop) [DecidablePred P] : Prop :=
  ∃ C S : Nat, 0 < C ∧ ∀ N, S ≤ N → N ≤ C*tally P N

section Counting

variable [DecidablePred P]

/-- Distinct prefixes of the same length force distinct centre hits.
The upper endpoint ignores a possible extra factor of five. -/
theorem Grid.count (g : Grid P p d h) (k N : Nat)
    (hn : (p+1)*3^h*3^(d*k) ≤ N) : 3^(d*k) ≤ tally P N := by
  let q := 3^(d*k)
  let y := fun i => q*p+i
  have py (i : Nat) (hi : i < q) : Prefix p (d*k) (y i) := Prefix.of_offset p hi
  have ex (i : Nat) : ∃ m, i < q → Prefix (y i) h (5*m) ∧ P m := by
    by_cases hi : i < q
    · obtain ⟨m,e⟩ := g k (y i) (py i hi)
      exact ⟨m,fun _ => e⟩
    · exact ⟨0,fun h => False.elim (hi h)⟩
  obtain ⟨choose,pick⟩ := Classical.skolem.mp ex
  have increasing {i j : Nat} (hi : i < q) (hj : j < q) (lt : i < j) :
      choose i < choose j := by
    have end₁ := (pick i hi).1.2
    have start₂ := (pick j hj).1.1
    have middle := Nat.mul_le_mul_right (3^h) (show y i+1 ≤ y j by unfold y; omega)
    omega
  let hits := (List.range q).map choose
  have nd : hits.Nodup := by
    unfold hits
    rw [List.nodup_iff_pairwise_ne, List.pairwise_iff_getElem]
    intro i j hi hj ij
    simp only [List.length_map, List.length_range] at hi hj
    simp only [List.getElem_map, List.getElem_range]
    exact Nat.ne_of_lt (increasing hi hj ij)
  have sub : hits ⊆ (List.range N).filter fun m => decide (P m) := by
    intro m hm
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hm
    have il := List.mem_range.mp hi
    obtain ⟨pm,good⟩ := pick i il
    have lt := pm.2
    have le := Nat.mul_le_mul_right (3^h) (show y i+1 ≤ (p+1)*q from (py i il).2)
    unfold q at le
    rw [Nat.mul_right_comm (p+1)] at le
    exact List.mem_filter.mpr ⟨List.mem_range.mpr (by omega),decide_eq_true good⟩
  have := nd.length_le_of_subset sub
  simpa only [tally,hits,q,List.length_map,List.length_range] using this

private theorem between_scales (ha : 0 < a) (hd : 0 < d) {N : Nat} (hn : a ≤ N) :
    ∃ k, a*3^(d*k) ≤ N ∧ N < a*3^(d*(k+1)) := by
  have grow (k : Nat) : a*3^(d*k) < a*3^(d*(k+1)) := by
    apply Nat.mul_lt_mul_of_pos_left _ ha
    exact Nat.pow_lt_pow_right (by decide) (by rw [Nat.mul_succ]; omega)
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le hn
  clear hn
  induction u with
  | zero => exact ⟨0, by simp, by simpa using grow 0⟩
  | succ u ih =>
    obtain ⟨k,h₁,h₂⟩ := ih
    by_cases e : a+u+1 < a*3^(d*(k+1))
    · exact ⟨k,by omega,e⟩
    · have := grow (k+1)
      exact ⟨k+1,by omega,by omega⟩

/-- The last completed family of blocks already contributes a
positive fraction of any sufficiently long initial segment. -/
theorem Grid.lower_density (g : Grid P p d h) (hd : 0 < d) : LowerDensity P := by
  let A := (p+1)*3^h
  have ha : 0 < A := Nat.mul_pos (by omega) (Nat.pow_pos (by decide))
  refine ⟨A*3^d,A,Nat.mul_pos ha (Nat.pow_pos (by decide)),?_⟩
  intro N hn
  obtain ⟨k,h₁,h₂⟩ := between_scales ha hd hn
  rw [Nat.mul_succ, Nat.pow_add, Nat.mul_comm (3^(d*k)), ← Nat.mul_assoc] at h₂
  exact Nat.le_trans (Nat.le_of_lt h₂) (Nat.mul_le_mul_left _ (g.count k N h₁))

theorem Interior.automatic_density (full : Interior P) (aut : Automatic 3 f)
    (hp : ∀ m, P m ↔ f (5*m) = 0) : LowerDensity P := by
  obtain ⟨p,d,h,_,hd,g⟩ := full.automatic_grid aut hp
  exact g.lower_density hd

end Counting

open Long

/-- It suffices to derive transfer under the nowhere dense hypothesis.
Then a ternary-automatic outcome sequence cannot have infinitely many
losing multiples of five with lower density zero among those multiples. -/
theorem centers_density {K : Nat}
    (step : ND (fun m => value u v (5*m) = 0) →
      Transfer (fun m => value u v (5*m) = 0) K)
    (aut : Automatic 3 (RayAutomatic.labels u v))
    (inf : ∀ N, ∃ m, N ≤ m ∧ value u v (5*m) = 0) :
    LowerDensity (fun m => value u v (5*m) = 0) := by
  have full : Interior (fun m => value u v (5*m) = 0) := by
    apply interior_iff.mpr
    intro nd
    obtain ⟨N,empty⟩ := finite_of_nd nd (step nd)
    obtain ⟨m,hm,hit⟩ := inf N
    exact empty m hm hit
  exact full.automatic_density aut (fun m => (RayAutomatic.labels_zero u v (5*m)).symm)

end IMark.Ternary
