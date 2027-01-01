import Std

/-!
# Taking a limit of binary arrays and a distinguished second trace

The two integer coordinates index the exponents of 2 and 3.
For each finite box one sample realizes all bits at once, including
the auxiliary trace. The proof uses successive infinite pigeonholes.
-/

namespace IMark.Long.Inverse

abbrev Plane := Int → Int → Nat → Bool

structure Sample where
  grid : Plane
  trial : Nat → Bool

def SameBox (K : Nat) (a b : Sample) : Prop :=
  ∀ i j : Int, ∀ t : Nat, i.natAbs ≤ K → j.natAbs ≤ K → t ≤ K →
    a.grid i j t = b.grid i j t ∧ a.trial t = b.trial t

private structure Pool where
  has : Nat → Prop
  often : ∀ B : Nat, ∃ n, B ≤ n ∧ has n

namespace Pool

private def Sub (S T : Pool) := ∀ n, S.has n → T.has n

private def Holds (S : Pool) (P : Nat → Nat → Prop) :=
  ∀ n m, S.has n → S.has m → P n m

private theorem restrict {S T : Pool} {P : Nat → Nat → Prop} (h : Sub S T) (p : Holds T P) :
    Holds S P := fun n m hn hm => p n m (h n hn) (h m hm)

private theorem one (S : Pool) (f : Nat → Bool) :
    ∃ T : Pool, Sub T S ∧ Holds T (fun n m => f n = f m) := by
  by_cases yes : ∀ B : Nat, ∃ n, B ≤ n ∧ S.has n ∧ f n = true
  · exact ⟨⟨fun n => S.has n ∧ f n = true,yes⟩,fun _ e => e.1,
      fun _ _ a b => a.2.trans b.2.symm⟩
  obtain ⟨B,no⟩ := Classical.not_forall.mp yes
  have off (n) (h : S.has n ∧ B ≤ n) : f n ≠ true := fun e => no ⟨n,h.2,h.1,e⟩
  refine ⟨⟨fun n => S.has n ∧ B ≤ n,?_⟩,fun _ e => e.1,?_⟩
  · intro k
    obtain ⟨n,hn,p⟩ := S.often (k+B)
    exact ⟨n,by omega,p,by omega⟩
  intro n m a b
  have := off n a
  have := off m b
  grind

private theorem several (P : Nat → Nat → Nat → Prop)
    (refineOne : ∀ i S, ∃ T : Pool, Sub T S ∧ Holds T (P i)) (k : Nat) (S : Pool) :
    ∃ T : Pool, Sub T S ∧ Holds T (fun n m => ∀ i, i < k → P i n m) := by
  induction k with
  | zero => exact ⟨S,fun _ h => h,fun _ _ _ _ i hi => False.elim (by omega)⟩
  | succ k ih =>
    obtain ⟨U,old,agree⟩ := ih
    obtain ⟨T,sub,extra⟩ := refineOne k U
    refine ⟨T,fun n h => old n (sub n h),?_⟩
    intro n m a b i hi
    by_cases last : i = k
    · exact last.symm ▸ extra n m a b
    exact restrict sub agree n m a b i (by omega)

private theorem signed (P : Int → Nat → Nat → Prop)
    (refineOne : ∀ i S, ∃ T : Pool, Sub T S ∧ Holds T (P i)) (K : Nat) (S : Pool) :
    ∃ T : Pool, Sub T S ∧ Holds T (fun n m => ∀ i : Int, i.natAbs ≤ K → P i n m) := by
  obtain ⟨T,sub,h⟩ := several (fun i => P ((i:Int)-K))
    (fun i => refineOne _) (2*K+1) S
  refine ⟨T,sub,?_⟩
  intro n m a b i hi
  have e := h n m a b (i+K).toNat (by omega)
  rwa [show ((i+K).toNat:Int)-K = i by omega] at e

private theorem box (D : Nat → Sample) (K : Nat) (S : Pool) :
    ∃ T : Pool, Sub T S ∧ Holds T (fun n m => SameBox K (D n) (D m)) := by
  let equal := fun (i j : Int) (t n m : Nat) =>
    (D n).grid i j t = (D m).grid i j t ∧ (D n).trial t = (D m).trial t
  have cell (i j t) (U : Pool) : ∃ T : Pool, Sub T U ∧ Holds T (equal i j t) := by
    obtain ⟨V,v,a⟩ := one U (fun n => (D n).grid i j t)
    obtain ⟨T,w,b⟩ := one V (fun n => (D n).trial t)
    exact ⟨T,fun n h => v n (w n h),fun n m l r => ⟨restrict w a n m l r,b n m l r⟩⟩
  let column := fun (i j : Int) (n m : Nat) => ∀ t, t < K+1 → equal i j t n m
  have allT (i j : Int) := several (equal i j) (cell i j) (K+1)
  let strip := fun (i : Int) (n m : Nat) => ∀ j : Int, j.natAbs ≤ K → column i j n m
  have allJ (i : Int) := signed (column i) (allT i) K
  obtain ⟨T,h,p⟩ := signed strip allJ K S
  exact ⟨T,h,fun n m a b i j t hi hj ht => p n m a b i hi j hj t (by omega)⟩

private noncomputable def pools (D : Nat → Sample) : Nat → Pool
  | 0 => ⟨fun _ => True,fun k => ⟨k,Nat.le_refl _,trivial⟩⟩
  | k+1 => Classical.choose (box D k (pools D k))

private theorem nested (D : Nat → Sample) {i j : Nat} (h : i ≤ j) :
    Sub (pools D j) (pools D i) := by
  induction j with
  | zero => rw [show i=0 by omega];exact fun _ e => e
  | succ j ih =>
    by_cases top : i = j+1
    · rw [top];exact fun _ e => e
    intro n e
    exact ih (by omega) n ((Classical.choose_spec (box D j (pools D j))).1 _ e)

end Pool

/-- Arbitrarily late samples agree with the limit on arbitrarily
large finite boxes, without any assumption on the sequence. -/
theorem compact (D : Nat → Sample) :
    ∃ L : Sample, ∀ K B : Nat, ∃ n, B ≤ n ∧ SameBox K (D n) L := by
  let index := fun k => Classical.choose ((Pool.pools D (k+1)).often k)
  have member (k : Nat) : (Pool.pools D (k+1)).has (index k) :=
    (Classical.choose_spec ((Pool.pools D (k+1)).often k)).2
  let lim : Sample := ⟨fun i j t => (D (index (max i.natAbs (max j.natAbs t)))).grid i j t,
    fun t => (D (index t)).trial t⟩
  refine ⟨lim,fun K B => ?_⟩
  obtain ⟨n,late,mem⟩ := (Pool.pools D (K+1)).often B
  refine ⟨n,late,?_⟩
  intro i j t hi hj ht
  have stable (k : Nat) (hk : k ≤ K) : SameBox k (D n) (D (index k)) :=
    (Classical.choose_spec (Pool.box D k (Pool.pools D k))).2 n (index k)
      (Pool.nested D (by omega : k+1 ≤ K+1) n mem) (member k)
  exact ⟨(stable (max i.natAbs (max j.natAbs t)) (by omega) i j t
    (by omega) (by omega) (by omega)).1,
    (stable t ht 0 0 t (by simp) (by simp) (Nat.le_refl _)).2⟩

end IMark.Long.Inverse
