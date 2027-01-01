import IMark.Research.PulseMergeCheck

/-!
# Exhausting all sampling indices

Check the short initial segment against the original game, then use a
separate universal proof for every possible residue of the index.
-/

namespace IMark.Long.Pulse.Sixth.Merge

open ResidueHits

variable {u v n d len c : Nat} {loss : Bool}

def first (u : Nat) : Nat :=
  if u=1 then 0x4a1290a5285290a4a14290a4290a5294a4a50942929425294a5294a5294a5294a5094a5294a5294a509429294a4a14a5294290a52850a5294a5294a10a429285290a4a14294a142828285294a4a5292850a4290a5294a5294a5294a5294a5294a528524a509294a4a5094292942850a42529290a5284a4294a1429094a5294250a4a149429285290a490a5294a4a10a5
  else 0x8c6118620c62318c318c6230c62188c318c6230c62318831886230863188c318c6230c62318c318621886318c6230862188c631846308c6318c631846318c6118622318c318c6230c6318621886318c6318c6230c6188c6318c62188c6230c631862188631886318c6218862188c62318863118620c61886231886230c631862308c6118c31886230c606318c6230863

def Small (u len : Nat) (loss : Bool) (d : Nat) :=
  ∀ n ∈ List.range (d*4),
    ¬ ∀ i ∈ List.range len, ((first u).testBit (6*(n+i)+5) = true ↔ loss=true)

instance (u len : Nat) (loss : Bool) (d : Nat) : Decidable (Small u len loss d) := by
  unfold Small
  infer_instance

theorem collect (d : Nat) (good : (u=1 ∨ u=2) ∧ 0<d ∧ 0<len ∧ d*4+len≤192)
    (early : Small u len loss d)
    (all : ∀ r, r<d → Case.Pass ⟨u,len,loss,c,d,r⟩)
    (span : 5-u≤c ∧ 6*(d*5)+5+c<10000) :
    Deadline u len loss c := by
  intro n run a f hf ready m late
  have star := good.1
  have enough : d*4≤n := by
    by_cases e : n<d*4
    · exfalso
      apply early n (List.mem_range.mpr e)
      have known : Sparse.Known u (5-u) ⟨0,1152,first u⟩ :=
        Sparse.base_sound (by omega) (by omega) (by
          rcases star with rfl|rfl <;> decide +kernel)
      intro i hi
      have lt := List.mem_range.mp hi
      have lim := good.2.2.2
      have h := known (6*(n+i)+5) (by change _<1152;omega)
      change (first u).testBit _ = true ↔ value u (5-u) (0+(6*(n+i)+5)) =0 at h
      rw [Nat.zero_add] at h
      exact h.trans (run i lt)
    omega
  have pos := good.2.1
  let r := n%d
  have rem : r<d := Nat.mod_lt _ pos
  let s : Case := ⟨u,len,loss,c,d,r⟩
  have ok : s.Valid := by
    simp only [Case.Valid,s,Case.v,Case.base]
    omega
  have eq : s.index (n/d-4)=n := by
    have four := (Nat.le_div_iff_mul_le pos).mpr (by rw [Nat.mul_comm];exact enough : 4*d≤n)
    change d*(n/d-4+4)+n%d=n
    rw [Nat.sub_add_cancel four,Nat.div_add_mod]
  apply s.forever (k:=n/d-4) (a:=a) ok (all r rem) _ hf
  · rw [eq];exact ready
  · rw [eq];exact late
  rw [eq]
  exact run

theorem Deadline.more (h : Deadline u len loss c) (le : len≤n) :
    Deadline u n loss c := fun _ r => h _ (r.shorten le)

theorem Deadline.later (h : Deadline u len loss c) (le : c≤n) :
    Deadline u len loss n := by
  intro x r a f hf ready m late
  exact h _ r a f hf ready m (by omega)

theorem minimal (pos : 0<c) (w : Delay u len loss c) (h : Deadline u len loss n) :
    c≤n := by
  obtain ⟨i,r,a,f,g,ea,hf,hg,ne⟩ := w
  by_cases lt : n<c
  · have le : start i+n≤a+c-1+(5-u) := by omega
    exact False.elim (ne ((h i r a f hf.1 (by omega) _ le).trans (h i r a g hg.1 (by omega) _ le).symm))
  omega

end IMark.Long.Pulse.Sixth.Merge
