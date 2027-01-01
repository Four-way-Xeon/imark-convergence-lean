import IMark.Research.OddOrderPointSpread

/-!
# Constant classes need not spread to every class

Without relative primality, an eventually nonzero class can
persist even when resets recur. Its set of residues is invariant
under translations by either step, as well as multiplication by
six. This suffices to obtain zeros on the even unit cells of that
component.
-/

namespace IMark.Long.OddOrder
open Tracks
variable {A x y j B h n r p : Nat}

theorem tail_congr {q : Prop} (e : n%h=r%h) :
    Tail A x y h n q ↔ Tail A x y h r q := by
  unfold Tail
  rw [e]

private theorem stabilize (A x y h : Nat) (q : Prop) (pos : 0<h) :
    ∃ N, ∀ n, N ≤ n → n%6=3 → Tail A x y h n q → (Z A x y n ↔ q) := by
  have all (k : Nat) :
      ∃ N, ∀ n, n%h < k → N ≤ n → n%6=3 → Tail A x y h n q → (Z A x y n ↔ q) := by
    induction k with
    | zero => exact ⟨0,fun n l => by omega⟩
    | succ k ih =>
      obtain ⟨N,old⟩ := ih
      by_cases t : Tail A x y h k q
      · obtain ⟨M,u⟩ := t
        refine ⟨N+M,?_⟩
        intro n bound late row hit
        by_cases eq : n%h=k
        · exact u _ (by omega) row (by rw [←eq,Nat.mod_mod])
        exact old _ (by omega) (by omega) row hit
      refine ⟨N,?_⟩
      intro n bound late row hit
      by_cases eq : n%h=k
      · exact False.elim (t ((tail_congr (show n%h=k%h by rw [←eq,Nat.mod_mod])).mp hit))
      exact old _ (by omega) late row hit
  obtain ⟨N,hit⟩ := all h
  exact ⟨N,fun n => hit n (Nat.mod_lt n pos)⟩

namespace Repeats
variable (b : Repeats A x y j B h)
include b

theorem miss (eq : r%6=3) (bad : ∀ i, ¬Z A x y (r+i*(x+y))) :
    Tail A x y h r False := by
  refine ⟨r,?_⟩
  intro n hn row same
  have dh : h ∣ n-r := Nat.dvd_of_mod_eq_zero (Nat.sub_mod_eq_zero_of_mod_eq same)
  have d : x+y ∣ n-r := by
    rw [b.sum,Nat.mul_comm]
    exact b.cop.mul_dvd_of_dvd_of_dvd dh (by omega)
  obtain ⟨i,e⟩ := d
  rw [Nat.mul_comm] at e
  exact iff_false_intro (by rw [show n=r+i*(x+y) by omega];exact bad _)

private theorem perm (choice : p=x ∨ p=y) :
    Tail A x y h (6*r+3*p) False ↔ Tail A x y h r False := by
  classical
  let P := fun i => Tail A x y h i False
  let f := fun i => (6*i+3*p)%h
  have pos : 0<h := by have := b.pair.facts; have := b.sum;omega
  have forward (i : Nat) (v : P i) : P (6*i+3*p) := by
    have t := b.double (b.triple v) choice
    rwa [show 2*(3*i)+3*p=6*i+3*p by omega] at t
  refine ⟨?_,forward r⟩
  intro hit
  apply Classical.byContradiction
  intro no
  let set := (List.range h).filter (fun i => decide (P i))
  have mem (i : Nat) : i ∈ set ↔ i<h ∧ P i := by simp [set]
  have nd : (set.map f).Nodup := by
    rw [List.nodup_iff_pairwise_ne,List.pairwise_map]
    have d : set.Nodup := List.Pairwise.filter _ List.nodup_range
    apply List.Pairwise.imp_of_mem _ d
    intro i k hi hk ne same
    have e := Bound.cancel b.cop same
    rw [Nat.mod_eq_of_lt ((mem _).mp hi).1,Nat.mod_eq_of_lt ((mem _).mp hk).1] at e
    exact ne e
  have fresh : f r ∉ set.map f := by
    intro m
    obtain ⟨i,l,e⟩ := List.mem_map.mp m
    exact no ((tail_congr (Bound.cancel b.cop e)).mp ((mem _).mp l).2)
  have image (i : Nat) (v : P (6*i+3*p)) : f i ∈ set :=
    (mem _).mpr ⟨Nat.mod_lt _ pos,(tail_congr (Nat.mod_mod _ _)).mpr v⟩
  have sub : f r :: set.map f ⊆ set := by
    intro i hi
    rcases List.mem_cons.mp hi with rfl|m
    · exact image _ hit
    obtain ⟨s,l,rfl⟩ := List.mem_map.mp m
    exact image _ (forward _ ((mem _).mp l).2)
  have e := (List.nodup_cons.mpr ⟨fresh,nd⟩).length_le_of_subset sub
  simp only [List.length_cons,List.length_map] at e
  omega

theorem shift (choice : p=x ∨ p=y) :
    Tail A x y h (r+p) False ↔ Tail A x y h r False := by
  have := b.sum
  have q : ∃ s, (s=x ∨ s=y) ∧ p+s=x+y := by
    rcases choice with e|e
    · exact ⟨y,.inr rfl,by omega⟩
    exact ⟨x,.inl rfl,by omega⟩
  obtain ⟨s,pick,eq⟩ := q
  rw [← b.perm pick,← b.perm (r:=r) choice]
  apply tail_congr
  rw [show 6*(r+p)+3*s=6*r+3*p+18*h by omega,Nat.add_mul_mod_self_right]

theorem scale : Tail A x y h (6*r) False ↔ Tail A x y h r False := by
  have u := b.perm (r:=r) (.inl rfl)
  rw [show 6*r+3*x=6*r+x+x+x by omega,b.shift (.inl rfl),b.shift (.inl rfl),
    b.shift (.inl rfl)] at u
  exact u

theorem retreat (choice : p=x ∨ p=y) (l : p≤n) (low : Tail A x y h n False) :
    Tail A x y h (n-p) False := (b.shift choice).mp (by rwa [Nat.sub_add_cancel l])

theorem reverse (row : n%6=3) (low : Tail A x y h (2*n) False) :
    Tail A x y h n True := by
  have v := b.triple ((b.scale (r := n/3)).mp (by rwa [show 6*(n/3)=2*n by omega]))
  rwa [show 3*(n/3)=n by omega] at v

theorem units : ∃ N, ∀ n, N ≤ n → 2 ∣ n → ¬3 ∣ n → Tail A x y h n False → Z A x y n := by
  have pos : 0<h := by have := b.pair.facts; have := b.sum;omega
  obtain ⟨L,low⟩ := stabilize A x y h False pos
  obtain ⟨H,high⟩ := stabilize A x y h True pos
  have := b.pair.facts
  refine ⟨2*(L+H+B+y),?_⟩
  intro n l even unit v
  have prev (p : Nat) (pick : p=x ∨ p=y) : ¬ Z A x y (n-p) := by
    by_cases d : 3 ∣ n-p
    · exact (low _ (by omega) (by omega) (b.retreat pick (by omega) v)).mp
    exact b.pair.no_unit b.prior (by omega) (by omega) d
  have half : ¬Z A x y (n/2) := by
    by_cases e : 2 ∣ n/2
    · have tri (a c d : Nat) (ua : ¬3 ∣ a) (uc : ¬3 ∣ c) (ud : ¬3 ∣ d)
          (sep : c%3 ≠ d%3) : a%3=c%3 ∨ a%3=d%3 := by omega
      have q : ∃ p, (p=x ∨ p=y) ∧ 3 ∣ n/2-p := by
        rcases tri (n/2) x y (by omega) (by omega) (by omega) (by omega) with k|k
        · exact ⟨x,.inl rfl,Nat.dvd_of_mod_eq_zero (Nat.sub_mod_eq_zero_of_mod_eq k)⟩
        exact ⟨y,.inr rfl,Nat.dvd_of_mod_eq_zero (Nat.sub_mod_eq_zero_of_mod_eq k)⟩
      obtain ⟨p,pick,div⟩ := q
      have u := b.retreat pick (by omega) (b.retreat pick (by omega) v)
      have row : (n/2-p)%6=3 := by omega
      have t := b.reverse row (by rwa [show 2*(n/2-p)=n-p-p by omega])
      exact fun z => b.pair.avoids pick (by omega) z ((high _ (by omega) row t).mpr trivial)
    exact b.pair.no_unit b.prior (by omega) e (by omega)
  have d := Nat.mul_le_mul_left A (show y ≤ n by omega)
  apply (b.pair.update b.prior (real_follows b.pair.same.pos b.pair.same.lt 0)
    (by omega) (by rw [Nat.zero_add];exact d)).mpr
  exact ⟨prev _ (.inl rfl),prev _ (.inr rfl),fun _ => half,
    fun d => (unit d).elim,fun _ => even⟩

end Repeats
end IMark.Long.OddOrder
