import IMark.Research.ComplexityDriverGame
import IMark.Research.Density

/-!
# A one-bit test for symmetric subtraction sets

Let the finite nonempty subtraction set be symmetric about M/2:
for every s there is a move t with s+t=M. Allow any finite list of
exact divisors greater than one. At each start compare the parity
of the number of zeros in one common window of length

    L = 2 k M (product of the divisors) + 1.

For any k and delay T, equality of this bit for all legal histories at
every start is equivalent to uniform synchronization of the zero status
at delay T. The proof does not require the division set to be nonempty.
The conclusion concerns outcomes. Complete Grundy synchronization in
general is a stronger requirement.
-/

namespace IMark.Driven.Rules

open IMark.Long.Density

variable {R : Rules} {M a b n L T d : Nat} {f g : Nat → Nat}

/-- The reflection M−s is also available as a subtraction. -/
def SymmetricSteps (R : Rules) (M : Nat) : Prop :=
  ∀ s ∈ R.S, ∃ t ∈ R.S, s+t=M

def OutcomeSync (R : Rules) (T : Nat) : Prop :=
  ∀ a f g, R.Legal a f → R.Legal a g →
    ∀ n, a+T ≤ n → (f n = 0 ↔ g n = 0)

def zeroCount (f : Nat → Nat) (n L : Nat) := total (fun t => if f t = 0 then 1 else 0) n L

def ZeroParity (R : Rules) (T L : Nat) : Prop :=
  ∀ a f g, R.Legal a f → R.Legal a g →
    zeroCount f (a+T) L % 2 = zeroCount g (a+T) L % 2

def parityLength (R : Rules) (M k : Nat) := 2*k*M*R.D.prod+1

namespace Parity

private def Free (R : Rules) (n : Nat) := ∀ d ∈ R.D, ¬ d ∣ n
private def Different (f g : Nat → Nat) (n : Nat) := ¬ (f n = 0 ↔ g n = 0)
private def Repeat (f g : Nat → Nat) (b L : Nat) :=
  ∀ n, b ≤ n → ∀ i, Different f g n ↔ Different f g (n+i*L)

private theorem products (D : List Nat) (hd : ∀ d ∈ D, 1 < d) :
    0 < D.prod ∧ ∀ d ∈ D, d ∣ D.prod := by
  induction D with
  | nil => simp
  | cons x D ih =>
    obtain ⟨hp,hq⟩ := ih fun d h => hd _ (by simp [h])
    have hx := hd x (by simp)
    rw [List.prod_cons]
    refine ⟨Nat.mul_pos (by omega) hp,?_⟩
    intro d h
    rcases List.mem_cons.mp h with rfl|h
    · exact Nat.dvd_mul_right _ _
    exact Nat.dvd_mul_left_of_dvd (hq d h) _

private theorem free (R : Rules) (M k n : Nat) :
    ∃ j : Nat, Free R (n+j*R.parityLength M k) := by
  obtain ⟨hp,hd⟩ := products R.D R.divs
  let j := n*R.D.prod+1-n
  have h : n+j=n*R.D.prod+1 := by
    have := Nat.le_mul_of_pos_right n hp
    unfold j
    omega
  have he : n+j*R.parityLength M k = (n+j*(2*k*M))*R.D.prod+1 := by
    rw [parityLength,Nat.mul_add,Nat.mul_one,← Nat.mul_assoc j,
      Nat.add_mul n]
    omega
  refine ⟨j,?_⟩
  intro d hmem hdiv
  rw [he] at hdiv
  have one := (Nat.dvd_add_right (Nat.dvd_mul_left_of_dvd (hd d hmem) _)).mp hdiv
  have := R.divs d hmem
  have := Nat.le_of_dvd (by decide : 0 < 1) one
  omega

private theorem later (hf : R.Legal a f) (hb : a ≤ b) : R.Legal b f := by
  refine ⟨fun n hn => hf.1 _ (by omega),?_⟩
  intro n hn _
  by_cases h : a+R.w ≤ n
  · exact R.follows_le hf.1 h
  exact hf.2 n (by omega) (by omega)

private theorem slide_iff (h : R.ZeroParity T L) (hf : R.Legal a f)
    (hg : R.Legal a g) : Repeat f g (a+T) L := by
  have eq (m : Nat) (hm : a+T ≤ m) :
      zeroCount f m L % 2 = zeroCount g m L % 2 := by
    have ht := h (m-T) f g (later hf (by omega)) (later hg (by omega))
    rwa [Nat.sub_add_cancel (by omega : T ≤ m)] at ht
  let p := fun t => if f t = 0 then 1 else 0
  let q := fun t => if g t = 0 then 1 else 0
  have diff (m) : Different f g m ↔ (p m+q m)%2=1 := by
    by_cases h₁ : f m=0 <;> by_cases h₂ : g m=0 <;> simp [Different,p,q,h₁,h₂]
  have step (m : Nat) (hm : a+T ≤ m) : Different f g m ↔ Different f g (m+L) := by
    have h₁ : total p m L%2 = total q m L%2 := eq _ hm
    have h₂ : total p (m+1) L%2 = total q (m+1) L%2 := eq _ (by omega)
    have := slide p m L
    have := slide q m L
    rw [diff,diff]
    omega
  intro m hm k
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul,← Nat.add_assoc]
    exact ih.trans (step _ (by omega))

private theorem law (hf : R.Legal a f) (hn : a+R.w ≤ n) :
    f n = 0 ↔ (∀ s ∈ R.S, f (n-s) ≠ 0) ∧ 0 ∉ R.inputs n := by
  rw [hf.1 _ hn,mex_eq_zero_iff]
  simp

private theorem blocked (hf : R.Legal a f) (hd : d ∈ R.S)
    (hn : a+R.w ≤ n) (h : f n=0) : f (n+d) ≠ 0 := by
  intro he
  exact ((law hf (by omega)).mp he).1 d hd (by simpa using h)

private theorem passes (hs : R.SymmetricSteps M) (hf : R.Legal a f) (hg : R.Legal a g)
    (hn : a+R.w ≤ n) (hd : d ∈ R.S) (hz : f n=0)
    (hy : Different f g (n+d)) (hfree : Free R (n+M)) :
    Different f g (n+M) := by
  have h₁ : f (n+M)=0 := by
    apply (law hf (by omega)).mpr
    constructor
    · intro i hi
      obtain ⟨j,hj,he⟩ := hs i hi
      rw [show n+M-i=n+j by omega]
      exact blocked hf hj hn hz
    intro h
    obtain ⟨q,hq,_⟩ := List.mem_map.mp h
    obtain ⟨e,he,_,_,hm,_⟩ := mem_divisions.mp hq
    exact hfree e he hm
  have h₂ : g (n+d)=0 := by
    have := blocked hf hd hn hz
    unfold Different at hy
    omega
  obtain ⟨i,hi,he⟩ := hs d hd
  intro e
  exact ((law hg (by omega)).mp (e.mp h₁)).1 i hi (by rwa [show n+M-i=n+d by omega])

private theorem edge (hs : R.SymmetricSteps M) (fc : ∀ n, ∃ k : Nat, Free R (n+k*L))
    (hf : R.Legal a f) (hg : R.Legal a g) (rp : Repeat f g b L)
    (hn : a+R.w ≤ n) (hb : b ≤ n) (hd : d ∈ R.S)
    (hx : Different f g n) (hy : Different f g (n+d)) :
    Different f g (n+M) := by
  obtain ⟨k,hk⟩ := fc (n+M)
  apply (rp _ (by omega) k).mpr
  have h₁ := (rp _ hb k).mp hx
  have h₂ := (rp _ (by omega) k).mp hy
  rw [show n+M+k*L=n+k*L+M by omega] at hk ⊢
  rw [show n+d+k*L=n+k*L+d by omega] at h₂
  by_cases h : f (n+k*L) = 0
  · exact passes hs hf hg (by omega) hd h h₂ hk
  have hh : g (n+k*L) = 0 := by
    unfold Different at h₁
    omega
  exact fun e => passes hs hg hf (by omega) hd hh (fun e' => h₂ e'.symm) hk e.symm

private theorem shift (hs : R.SymmetricSteps M) (fc : ∀ n, ∃ k : Nat, Free R (n+k*L))
    (hf : R.Legal a f) (hg : R.Legal a g) (rp : Repeat f g b L)
    (hn : a+2*R.w ≤ n) (hb : b+R.w ≤ n)
    (hx : Different f g n) : Different f g (n+M) := by
  have he : ∃ d ∈ R.S, Different f g (n-d) := by
    apply Classical.byContradiction
    intro h
    have same (i) (hi : i ∈ R.S) : f (n-i)=0 ↔ g (n-i)=0 :=
      Classical.byContradiction (fun hm => h ⟨i,hi,hm⟩)
    apply hx
    rw [law hf (by omega),law hg (by omega)]
    exact ⟨fun ⟨h₁,h₂⟩ => ⟨fun i hi => mt (same i hi).mpr (h₁ i hi),h₂⟩,
      fun ⟨h₁,h₂⟩ => ⟨fun i hi => mt (same i hi).mp (h₁ i hi),h₂⟩⟩
  obtain ⟨d,hd,hy⟩ := he
  obtain ⟨t,ht,hm⟩ := hs d hd
  have := R.steps_le d hd
  have hz := edge hs fc hf hg rp (by omega : a+R.w ≤ n-d) (by omega) hd hy
    (by rwa [Nat.sub_add_cancel (by omega : d ≤ n)])
  rw [show n-d+M=n+t by omega] at hz
  exact edge hs fc hf hg rp (by omega) (by omega) ht hx hz

private theorem opposite (hd : ∀ m, n ≤ m → Different f g m) (L : Nat) :
    zeroCount f n L + zeroCount g n L = L := by
  unfold zeroCount
  induction L generalizing n with
  | zero => rfl
  | succ L ih =>
    have := ih (n := n+1) (fun _ h => hd _ (by omega))
    have hx := hd n (Nat.le_refl _)
    have e : (if f n=0 then 1 else 0) + (if g n=0 then 1 else 0) = 1 := by
      unfold Different at hx
      split <;> split <;> omega
    simp only [total]
    omega

private theorem sync (hs : R.SymmetricSteps M) (fc : ∀ n, ∃ k : Nat, Free R (n+k*L))
    {i j : Nat} (inv : i*M=j*L+1) (odd : L%2=1) (h : R.ZeroParity T L) :
    R.OutcomeSync T := by
  intro a f g hf hg n hn
  have rp := slide_iff h hf hg
  have hl : 0 < L := by omega
  have := Nat.le_mul_of_pos_right (2*R.w) hl
  let x := n+2*R.w*L
  have hb : a+T+R.w ≤ x := by unfold x;omega
  have ht : a+2*R.w ≤ x := by unfold x;omega
  apply Classical.byContradiction
  intro diff
  have hx : Different f g x := (rp n hn (2*R.w)).mp diff
  have all (m : Nat) (hm : x ≤ m) : Different f g m := by
    induction m with
    | zero => have := R.positive;omega
    | succ m ih =>
      by_cases e : m+1=x
      · rw [e];exact hx
      have jump (k : Nat) : Different f g (m+k*M) := by
        induction k with
        | zero => simpa using ih (by omega)
        | succ k ihk =>
          rw [Nat.succ_mul,← Nat.add_assoc]
          exact shift hs fc hf hg rp (by omega) (by omega) ihk
      have h₁ := jump i
      rw [inv,show m+(j*L+1)=m+1+j*L by omega] at h₁
      exact (rp (m+1) (by omega) j).mpr h₁
  have he := h (x-T) f g (later hf (by omega)) (later hg (by omega))
  rw [Nat.sub_add_cancel (by omega : T ≤ x)] at he
  have := opposite all L
  omega

end Parity

theorem OutcomeSync.parity (h : R.OutcomeSync T) (L : Nat) : R.ZeroParity T L := by
  intro a f g hf hg
  have eq (n : Nat) (hn : a+T ≤ n) : zeroCount f n L = zeroCount g n L := by
    unfold zeroCount
    induction L generalizing n with
    | zero => rfl
    | succ L ih =>
      simp only [total,h a f g hf hg n hn,ih (n+1) (by omega)]
  rw [eq _ (Nat.le_refl _)]

/-- Each of the indicated odd lengths gives a single-bit test preserving the delay. -/
theorem outcomeSync_iff_parity (hs : R.SymmetricSteps M) (T k : Nat) :
    R.OutcomeSync T ↔ R.ZeroParity T (R.parityLength M k) := by
  refine ⟨fun h => h.parity _,?_⟩
  have hm : 0 < M := by
    obtain ⟨j,_,h⟩ := hs R.w R.largest
    have := R.positive
    omega
  have form : R.parityLength M k = 2*k*R.D.prod*M+1 := by
    rw [parityLength,Nat.mul_right_comm (2*k)]
  have inv : ((M-1)*(2*k*R.D.prod)+1)*M = (M-1)*R.parityLength M k +1 := by
    rw [form,Nat.add_mul,Nat.one_mul,Nat.mul_add (M-1),Nat.mul_one,Nat.mul_assoc (M-1)]
    omega
  exact Parity.sync hs (Parity.free R M k) inv (by
    rw [parityLength,Nat.mul_assoc 2 k M,Nat.mul_assoc 2 (k*M)]
    omega)

theorem PaperBound.parity (h : R.PaperBound T) (L : Nat) : R.ZeroParity T L := by
  have sync : R.OutcomeSync T := by
    intro a f g hf hg n hn
    rw [R.tail h hf hg hn]
  exact sync.parity L

theorem no_bound_of_parity_failures (L : Nat) (h : ∀ T, ¬ R.ZeroParity T L) :
    ¬ ∃ c, R.PaperBound c := by
  rintro ⟨c,hc⟩
  exact h c (hc.parity L)

end IMark.Driven.Rules
