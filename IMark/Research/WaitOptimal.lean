import IMark.Research.WaitMaximum

/-!
# Certified sharp constants on a graph of a function

Both values are integers. A finite early spike can affect only the
first. A repeatable path attains the second at infinitely many starts.
-/

namespace IMark.Driven.Joint.Height

variable {b : Nat} {Q : Type} {A : Reader b Q} {L : Line}
  {F : Nat → Nat} {h : Nat} {B D : Int}

structure Maxima where
  anywhere : Int
  eventual : Int
  cutoff : Nat
  deriving Repr, DecidableEq

def Maxima.Valid (M : Maxima) (F : Nat → Nat) (L : Line) :=
  (∀ a, value L a (F a)≤M.anywhere) ∧
  (∃ a, value L a (F a)=M.anywhere) ∧
  (∀ a, M.cutoff≤a → value L a (F a)≤M.eventual) ∧
  ∀ N, ∃ a, N≤a ∧ value L a (F a)=M.eventual

/-- An accepted loop description gives a strictly increasing family of
points on the specified line. -/
def OnLine (b : Nat) (F : Nat → Nat) (L : Line) (z : Int) :=
  ∃ d : Circuit b, 0<d.loop.length ∧
    (∀ k, fst (d.path k)<fst (d.path (k+1))) ∧
    ∀ k, F (fst (d.path k))=snd (d.path k) ∧ score L (d.path k)=z

theorem OnLine.often {z : Int} (h : OnLine b F L z) (N : Nat) :
    ∃ a, N≤a ∧ value L a (F a)=z := by
  obtain ⟨d,_,inc,e⟩ := h
  have high (k : Nat) : k≤fst (d.path k) := by
    induction k with
    | zero => exact Nat.zero_le _
    | succ k ih => have := inc k;omega
  exact ⟨_,high N,by rw [(e N).1];exact (e N).2⟩

theorem Maxima.Valid.least {M : Maxima} (ok : M.Valid F L) (z : Int) :
    (M.anywhere≤z ↔ ∀ a, value L a (F a)≤z) ∧
    (M.eventual≤z ↔ ∃ N, ∀ a, N≤a → value L a (F a)≤z) := by
  obtain ⟨all,⟨a,ea⟩,tail,hit⟩ := ok
  refine ⟨⟨fun b x => Int.le_trans (all x) b,fun g => ?_⟩,
    ⟨fun b => ⟨_,fun x l => Int.le_trans (tail x l) b⟩,?_⟩⟩
  · rw [← ea];exact g _
  rintro ⟨N,cap⟩
  obtain ⟨x,l,e⟩ := hit N
  rw [← e]
  exact cap x l

theorem read_cap (read : A.Reads (fun a c => F a=c))
    (cap : ∀ a, value L a (F a)≤B) : Cap A L B := by
  intro w h
  unfold score
  rw [← (read w).mp h]
  exact cap _

theorem read_large (hb : 1<b) (read : A.Reads (fun a c => F a=c))
    (many : ∀ N, ∃ a, N≤a ∧ D≤value L a (F a)) : Large A L D := by
  intro N
  obtain ⟨a,ha,z⟩ := many N
  obtain ⟨w,x,y⟩ := pair_word hb a (F a)
  exact ⟨w,(read _).mpr (by rw [x,y]),by omega,by unfold score;rw [x,y];exact z⟩

variable [DecidableEq Q]

def compute (A : Reader b Q) (L : Line) (h : Nat) : Maxima :=
  ⟨peak A L,late A L h,threshold A h⟩

theorem calculate (hb : 1<b) (read : A.Reads (fun a c => F a=c))
    (cap : ∀ a, value L a (F a)≤B)
    (many : ∀ N, ∃ a, N≤a ∧ D≤value L a (F a))
    (enough : B-D<(b^h:Nat)) :
    (compute A L h).Valid F L ∧ OnLine b F L (compute A L h).eventual := by
  have pos : 0<b := by omega
  have bounded := read_cap read cap
  have often := read_large hb read many
  obtain ⟨w,ok,_⟩ := often 0
  obtain ⟨all,⟨u,ac,_,eq⟩⟩ := peak_exact pos read bounded ⟨w,ok⟩
  obtain ⟨_,tail,d,good,hit⟩ := late_exact hb read bounded often enough
  have exactTail : OnLine b F L (late A L h) := by
    refine ⟨d,good.1,Circuit.increases pos good,?_⟩
    intro k
    obtain ⟨yes,_,atK⟩ := Circuit.repeatable pos good k
    exact ⟨(read _).mp yes,atK.trans hit⟩
  refine ⟨⟨?_,⟨fst u,by rw [(read _).mp ac];exact eq⟩,?_,exactTail.often⟩,exactTail⟩
  · intro x
    obtain ⟨r,p,q⟩ := pair_word hb x (F x)
    have z := all r ((read _).mpr (by rw [p,q]))
    unfold score at z
    rw [p,q] at z
    exact z
  intro x lo
  obtain ⟨r,p,q⟩ := pair_word hb x (F x)
  have z := tail r ((read _).mpr (by rw [p,q])) (by rw [p];exact lo)
  unfold score at z
  rw [p,q] at z
  exact z

end IMark.Driven.Joint.Height
