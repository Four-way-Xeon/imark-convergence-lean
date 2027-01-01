import IMark.Research.WaitProductCarry
import IMark.Research.WaitProductBounds
import IMark.Research.WaitBasic

/-!
# Simultaneous readers for exact legal waiting times

The left-to-right reader keeps bounded legal-window information and the
map induced on a right-to-left interval machine. The same map is applied
at two different starting carries to test c and c-1. This also covers
arbitrarily many common leading zeroes and the empty word.

No convergence hypothesis is used. If some start has no finite wait,
the least-wait reader accepts no pair with that first coordinate.
-/

namespace IMark.Driven.Joint

variable {b N : Nat} (A : Source b N) (R : Rules) (hb : 1 < b)

namespace Sync

abbrev Low (R : Rules) (N : Nat) := Carry.State N R.memories R.w
abbrev State (R : Rules) (N : Nat) := Bounds.State R × (Low R N → Low R N)

def catalogue (N : Nat) : Catalogue (State R N) :=
  let X := Carry.catalogue N R.memories R.w
  (Bounds.catalogue R).prod (X.arrow X id)

def initial (N : Nat) : State R N := (Bounds.describe R 0 0,id)

def advance (q : State R N) (d : Letter b) : State R N :=
  (Bounds.advance R q.1 d, q.2 ∘ Carry.step (A.driver R) hb d)

def summary (ds : List (Letter b)) : State R N :=
  (Bounds.describe R (fst ds) (snd ds), fun x => ds.foldr (Carry.step (A.driver R) hb) x)

theorem advance_summary (ds : List (Letter b)) (d : Letter b) :
    advance A R hb (summary A R hb ds) d = summary A R hb (ds++[d]) := by
  simp only [advance,summary,Bounds.advance_describe R hb,
    fst_digit,snd_digit,List.foldr_append,List.foldr_cons,List.foldr_nil]
  rfl

theorem run_from (u v : List (Letter b)) :
    v.foldl (advance A R hb) (summary A R hb u) = summary A R hb (u++v) := by
  induction v generalizing u with
  | nil => simp
  | cons d v ih =>
    rw [List.foldl_cons,advance_summary,ih,List.append_assoc]
    rfl

theorem run_summary (ds : List (Letter b)) :
    ds.foldl (advance A R hb) (initial R N) = summary A R hb ds :=
  run_from A R hb [] ds

theorem update_zero : R.update 0 = R.tick [] := by
  have aux (D : List Nat) : divisions D 0 = [] := by
    induction D with
    | nil => rfl
    | cons d D ih => simp [divisions]
  simp [Rules.update,Rules.inputs,aux]

def product (q : State R N) (k : Fin 2) : Endo R.memories :=
  Carry.output (A.driver R) hb
    (q.2 (Carry.first (A.driver R) (R.tick []) R.w (R.w-k.val) (Nat.sub_le _ _)))

theorem product_summary (read : A.Reads hb R.inputs) (ds : List (Letter b)) (k : Fin 2) :
    product A R hb (summary A R hb ds) k =
      steps R.update (fst ds+R.w) (snd ds-k.val) := by
  have e := Carry.output_run (A.driver R) hb (A.reads_update R hb read)
    (Nat.sub_le R.w k.val) ds
  have := R.positive
  rw [update_zero R,show fst ds+snd ds+(R.w-k.val)-(fst ds+R.w)=snd ds-k.val by omega] at e
  exact e

def test (q : State R N) (k : Fin 2) : Bool :=
  decide (R.w+k.val ≤ q.1.2.2.val) &&
    merges R (Bounds.representative R q.1) (product A R hb q k)

theorem test_summary (read : A.Reads hb R.inputs) (ds : List (Letter b)) (k : Fin 2) :
    test A R hb (summary A R hb ds) k = true ↔ R.Waits (fst ds) (snd ds-k.val) := by
  rw [test,Bool.and_eq_true,decide_eq_true_eq,product_summary A R hb read,
    waits_iff_merges R]
  change R.w+k.val ≤ min (snd ds) (R.w+1) ∧
    merges R (Bounds.representative R (Bounds.describe R (fst ds) (snd ds))) _ = true ↔ _
  rw [Bounds.merges_representative]
  have := R.positive
  exact and_congr_left' (by omega)

def earliest (q : State R N) : Bool :=
  test A R hb q 0 && !test A R hb q 1

theorem earliest_summary (read : A.Reads hb R.inputs) (ds : List (Letter b)) :
    earliest A R hb (summary A R hb ds) = true ↔ R.LeastWait (fst ds) (snd ds) := by
  rw [earliest,Bool.and_eq_true,Bool.not_eq_true',Bool.eq_false_iff,ne_eq,
    test_summary A R hb read,test_summary A R hb read,Rules.leastWait_iff]
  change R.Waits (fst ds) (snd ds) ∧ ¬R.Waits (fst ds) (snd ds-1) ↔ _
  refine ⟨fun p => ⟨p.1,.inr p.2⟩,?_⟩
  rintro ⟨ok,prev⟩
  have hw := R.positive
  have hc := ok.1
  exact ⟨ok,prev.resolve_left (by omega)⟩

def reader (accept : State R N → Bool) : Reader b (State R N) where
  initial := initial R N
  step := advance A R hb
  accept := accept
  states := (catalogue R N).items
  complete := (catalogue R N).complete

end Sync

/-- A machine recognizing all sufficient deadlines, including equality. -/
def waitsReader : Reader b (Sync.State R N) :=
  Sync.reader A R hb (fun q => Sync.test A R hb q 0)

/-- A machine recognizing the graph of finite least waiting times. -/
def leastReader : Reader b (Sync.State R N) :=
  Sync.reader A R hb (Sync.earliest A R hb)

theorem waitsReader_reads (read : A.Reads hb R.inputs) : (waitsReader A R hb).Reads R.Waits := by
  intro ds
  change Sync.test A R hb (ds.foldl (Sync.advance A R hb) (Sync.initial R N)) 0 = true ↔ _
  rw [Sync.run_summary]
  exact Sync.test_summary A R hb read ds 0

theorem leastReader_reads (read : A.Reads hb R.inputs) :
    (leastReader A R hb).Reads R.LeastWait := by
  intro ds
  change Sync.earliest A R hb (ds.foldl (Sync.advance A R hb) (Sync.initial R N)) = true ↔ _
  rw [Sync.run_summary]
  exact Sync.earliest_summary A R hb read ds

theorem waits_regular (read : A.Reads hb R.inputs) : Regular b R.Waits :=
  ⟨_,(Sync.catalogue R N).eq,waitsReader A R hb,waitsReader_reads A R hb read⟩

theorem leastWait_regular (read : A.Reads hb R.inputs) : Regular b R.LeastWait :=
  ⟨_,(Sync.catalogue R N).eq,leastReader A R hb,leastReader_reads A R hb read⟩

end IMark.Driven.Joint
