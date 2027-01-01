import IMark.Research.GrowthBadDigit

/-!
# Reading an automatic word through a sequential finite-state machine

The state after reading the first n symbols is automatic in n. A digit
machine can record, for every assignment of a state transformation to
each input tag, the composition along this prefix. Reading a further
digit groups the old prefix into complete blocks and appends one short
block. The proof permits a finite alphabet of arbitrary Lean types.
-/

namespace IMark.Long.Complexity.Sequential

open GrowthBad

variable {α β σ : Type} {b N : Nat}

/-- The type admits an injection into a finite range. -/
def Small (α : Type) := ∃ N, ∃ f : α → Fin N, ∀ x y, f x = f y → x = y

theorem fin (N : Nat) : Small (Fin N) := ⟨N,id,fun _ _ h => h⟩

theorem bool : Small Bool :=
  ⟨2,fun a => ⟨a.toNat,by cases a <;> decide⟩,by intro x y;cases x <;> cases y <;> decide⟩

private def pack {M N : Nat} (x : Fin M) (y : Fin N) : Fin (M*N) :=
  ⟨x.val+M*y.val,pair_lt x.isLt y.isLt⟩

private theorem unpack {M N : Nat} {x x' : Fin M} {y y' : Fin N}
    (eq : pack x y = pack x' y') : x=x' ∧ y=y' := by
  obtain ⟨a,c⟩ := pair_unique x.isLt x'.isLt (congrArg Fin.val eq)
  exact ⟨Fin.ext a,Fin.ext c⟩

theorem Small.prod (a : Small α) (b : Small β) : Small (α × β) := by
  obtain ⟨M,f,hf⟩ := a
  obtain ⟨N,g,hg⟩ := b
  refine ⟨M*N,fun z => pack (f z.1) (g z.2),?_⟩
  intro x y h
  obtain ⟨l,r⟩ := unpack h
  exact Prod.ext (hf _ _ l) (hg _ _ r)

theorem Small.arrow (a : Small α) (b : Small β) : Small (α → β) := by
  obtain ⟨M,f,hf⟩ := a
  obtain ⟨N,g,hg⟩ := b
  have partial_code (k : Nat) : ∃ K, ∃ t : (α → β) → Fin K,
      ∀ x y, t x = t y → ∀ i, (f i).val < k → x i = y i := by
    induction k with
    | zero => exact ⟨1,fun _ => 0,by intros;omega⟩
    | succ k ih =>
      obtain ⟨K,t,dec⟩ := ih
      by_cases seen : ∃ i, (f i).val = k
      · obtain ⟨i,hit⟩ := seen
        refine ⟨K*N,fun x => pack (t x) (g (x i)),?_⟩
        intro x y eq j lt
        obtain ⟨l,r⟩ := unpack eq
        by_cases low : (f j).val < k
        · exact dec x y l j low
        have same : j=i := hf j i (Fin.ext (by omega))
        rw [same]
        exact hg _ _ r
      refine ⟨K,t,?_⟩
      intro x y eq i lt
      exact dec x y eq i (Nat.lt_of_le_of_ne (by omega) (fun e => seen ⟨i,e⟩))
  obtain ⟨K,t,dec⟩ := partial_code M
  exact ⟨K,t,fun x y eq => funext fun i => dec x y eq i (f i).isLt⟩

/-- Compose the first n transformations in reading order. -/
private def run (tag : Nat → α) (move : α → σ → σ) : Nat → σ → σ
  | 0 => id
  | n+1 => move (tag n) ∘ run tag move n

private theorem block {tag : Nat → α} {step : α → Nat → α}
    (extend : ∀ n i, i < b → tag (b*n+i) = step (tag n) i)
    (move : α → σ → σ) (n i : Nat) (hi : i ≤ b) :
    run tag move (b*n+i) = run (step (tag n)) move i ∘ run tag move (b*n) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [← Nat.add_assoc,run,extend n i hi,ih (by omega),run]
    rfl

private theorem complete {tag : Nat → α} {step : α → Nat → α}
    (extend : ∀ n i, i < b → tag (b*n+i) = step (tag n) i)
    (move : α → σ → σ) (n : Nat) :
    run tag move (b*n) = run tag (fun s => run (step s) move b) n := by
  induction n with
  | zero => simp [run]
  | succ n ih =>
    rw [Nat.mul_succ,block extend move n b (Nat.le_refl _),ih,run]

/-- The property Q can inspect the current input and the memory just
before it is read. Only equality of the finite input tags is used. -/
theorem observe {P Q : Nat → Prop} (input : Readable b P) (memory : Small σ)
    (q : Nat → σ) (move : Prop → σ → σ)
    (update : ∀ n, q (n+1) = move (P n) (q n))
    (out : ∀ x y, (P x ↔ P y) → q x = q y → (Q x ↔ Q y)) : Readable b Q := by
  classical
  obtain ⟨N,tag,read,next⟩ := input
  let rep (s : Fin N) := if h : ∃ n, tag n=s then Classical.choose h else 0
  have eq (n : Nat) : tag n = tag (rep (tag n)) := by
    have hit : ∃ t, tag t = tag n := ⟨n,rfl⟩
    unfold rep
    rw [dite_eq_left hit]
    exact (Classical.choose_spec hit).symm
  let step (s : Fin N) (d : Nat) := tag (b*rep s + d)
  have extend (n d : Nat) (hd : d < b) : tag (b*n+d) = step (tag n) d := next (eq n) d hd
  let act (s : Fin N) := move (P (rep s))
  have formula (n : Nat) : q n = run tag act n (q 0) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [update,ih,propext (read (eq n)),run]
      rfl
  have endo := memory.arrow memory
  have finite := (fin N).prod (((fin N).arrow endo).arrow endo)
  obtain ⟨K,encode,inj⟩ := finite
  let key (n : Nat) := (tag n,fun a : Fin N → σ → σ => run tag a n)
  refine ⟨K,fun n => encode (key n),?_,?_⟩
  · intro x y e
    have same := inj _ _ e
    have agree : tag x=tag y := congrArg Prod.fst same
    have action : run tag act x = run tag act y := congrFun (congrArg Prod.snd same) act
    exact out x y (read agree) (by rw [formula x,formula y,action])
  intro x y e d hd
  have same := inj _ _ e
  have agree : tag x=tag y := congrArg Prod.fst same
  apply congrArg encode
  apply Prod.ext (next agree d hd)
  funext a
  change run tag a (b*x+d) = run tag a (b*y+d)
  have action : run tag (fun s => run (step s) a b) x =
      run tag (fun s => run (step s) a b) y := congrFun (congrArg Prod.snd same) _
  rw [block extend _ _ _ (Nat.le_of_lt hd),block extend _ y _ (Nat.le_of_lt hd),
    complete extend,complete extend _ y,action,agree]

end IMark.Long.Complexity.Sequential
