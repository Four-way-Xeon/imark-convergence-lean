import IMark.Research.OddWitness
import IMark.Research.OddNine
import IMark.Research.Pointwise

/-!
# Dichotomy for odd subtractions with distinct residues modulo three

Uniform agreement of all legal histories is equivalent to eventual
agreement for each fixed start, even with arbitrary initial values.
A single binary probe on a cofinal set of starts suffices. If uniform
convergence fails, one fixed direction of alternating seed makes
even-outcome errors at gaps of at most 2v from every late start.
-/

namespace IMark.Long.OddPulse

open EvenScaleParity

variable {u v : Nat}

theorem RecurrentError.not_pointwise (h : RecurrentError u v) (g : Split u v) :
    ¬ Rank.Pointwise u v := by
  intro pw
  obtain ⟨A,hA,all⟩ := h.mistake
  obtain ⟨r,_,bad⟩ := all A (Nat.le_refl _)
  obtain ⟨T,same⟩ := pw A
  obtain ⟨n,lo,_,_,diff⟩ := bad (A+T) (by omega)
  exact diff (by rw [same _ (legal g.pos g.lt hA 1 r).1 n (by omega)])

theorem pointwise_iff (g : Split u v) :
    Rank.Pointwise u v ↔ ∃ c, PaperBound u v c := by
  constructor
  · intro pw
    apply (Nine.classification g).mpr
    exact Classical.byContradiction fun fail => (recurrent g fail).not_pointwise g pw
  intro bound
  obtain ⟨good,L,dry⟩ := (Nine.classification g).mp bound
  intro a
  exact ⟨a+Nine.cost v L,fun _ hf _ => Nine.full ((dry_iff g).mp dry) g good hf⟩

theorem error_iff (g : Split u v) :
    RecurrentError u v ↔ ¬ ∃ c, PaperBound u v c :=
  ⟨fun h ⟨c,hc⟩ => h.no_bound g c hc,
   fun hn => recurrent g (fun sol => hn ((Nine.classification g).mpr sol))⟩

theorem probe_iff (g : Split u v) :
    Probe u v ↔ ∃ c, PaperBound u v c := by
  refine ⟨fun p => (Nine.classification g).mpr (p.criterion g),?_⟩
  rintro ⟨c,hc⟩ A
  have h := (necessary g hc).2
  refine ⟨v+A,v+A+c,by omega,by omega,?_⟩
  intro n lo _ even
  rw [hc.tail g.pos g.lt (legal g.pos g.lt (show v ≤ v+A by omega) 1 0)
    (Tracks.real_legal g.pos g.lt _) lo]
  exact h n (by omega) even

theorem dichotomy (g : Split u v) :
    (∃ L, Good u v ∧ Dry u v L ∧ PaperBound u v (18*L+78*v)) ∨
      (RecurrentError u v ∧ ¬ Rank.Pointwise u v) := by
  by_cases solution : Good u v ∧ ∃ L, Dry u v L
  · obtain ⟨good,L,dry⟩ := solution
    have h := Nine.bound g good dry
    rw [show Nine.cost v L = 18*L+78*v by unfold Nine.cost bitCost; omega] at h
    exact .inl ⟨L,good,dry,h⟩
  have h := recurrent g solution
  exact .inr ⟨h,h.not_pointwise g⟩

end IMark.Long.OddPulse
