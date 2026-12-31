import IMark.Research.ComplexityDriverGame

/-!
# A bounded checksum for complete synchronization

For any finite i-Mark rules let B be the number of listed moves. Choose
a modulus p > 3B and a length L for which 2^L is 2 modulo p. The code
of a window is its sum with weights 1,2,4,..., reduced modulo p.
One code per initial history at every start detects full synchronization
at exactly the same delay. A possible choice is p = 2^m − 1 and L = mk+1;
p can be kept fixed as k grows. For example, when B=4 use p=15 and m=4.

The elementary decoding argument applies to arbitrary bounded streams.
Two equal codes at each of the consecutive starts n,n+1 imply
d(n)=2d(n+L), where d is the signed difference of the streams.
After j such comparisons the difference is divisible by 2^j. Thus a
finite set of 2j observations suffices if the values are less than 2^j.
-/

namespace IMark.Driven

namespace WindowCode

variable {n L p B j m : Nat} {f g : Nat → Nat}

def weighted (f : Nat → Nat) (n : Nat) : Nat → Nat
  | 0 => 0
  | L+1 => f n + 2 * weighted f (n+1) L

def code (f : Nat → Nat) (n L p : Nat) := weighted f n L % p

private theorem slide (f : Nat → Nat) (n L : Nat) :
    weighted f n L + 2^L*f (n+L) = f n + 2 * weighted f (n+1) L := by
  induction L generalizing n with
  | zero => simp [weighted]
  | succ L ih =>
    rw [weighted,weighted,Nat.pow_succ,Nat.mul_comm (2^L),
      Nat.mul_assoc,show n+(L+1)=n+1+L by omega]
    have := ih (n+1)
    omega

private theorem relation (hp : 3*B < p) (hl : 2^L % p = 2 % p)
    (hf : ∀ i, n ≤ i → f i ≤ B) (hg : ∀ i, n ≤ i → g i ≤ B)
    (e : code f n L p = code g n L p)
    (e' : code f (n+1) L p = code g (n+1) L p) :
    f n + 2*g (n+L) = g n + 2*f (n+L) := by
  obtain ⟨a,b,h⟩ := Nat.mod_eq_mod_iff.mp e
  obtain ⟨c,d,h'⟩ := Nat.mod_eq_mod_iff.mp e'
  have h₁ := slide f n L
  have h₂ := slide g n L
  have hm : (f n+2^L*g (n+L))%p = (g n+2^L*f (n+L))%p := by
    apply Nat.mod_eq_mod_iff.mpr
    refine ⟨a+2*d,b+2*c,?_⟩
    rw [Nat.add_mul,Nat.add_mul b,Nat.mul_assoc 2 d,Nat.mul_assoc 2 c]
    omega
  have red (x y : Nat) (hx : x ≤ B) (hy : y ≤ B) :
      (x+2^L*y)%p=x+2*y := by
    rw [← Nat.add_mod_mod,← Nat.mod_mul_mod,hl,Nat.mod_mul_mod,
      Nat.add_mod_mod,Nat.mod_eq_of_lt (by omega)]
  rwa [red _ _ (hf _ (by omega)) (hg _ (by omega)),
    red _ _ (hg _ (by omega)) (hf _ (by omega))] at hm

/-- Adjacent pairs of windows, with the first starts spaced L apart. -/
def Pairs (f g : Nat → Nat) (n L p j : Nat) : Prop :=
  ∀ i < j, code f (n+i*L) L p = code g (n+i*L) L p ∧
    code f (n+i*L+1) L p = code g (n+i*L+1) L p

private theorem gap (hp : 3*B < p) (hl : 2^L % p = 2 % p)
    (hf : ∀ i, n ≤ i → f i ≤ B) (hg : ∀ i, n ≤ i → g i ≤ B)
    (h : Pairs f g n L p j) (hne : f n < g n) :
    f n + 2^j ≤ g n := by
  induction j generalizing n with
  | zero => omega
  | succ j ih =>
    obtain ⟨e,e'⟩ := h 0 (by omega)
    simp only [Nat.zero_mul,Nat.add_zero] at e e'
    have r := relation hp hl hf hg e e'
    have tail : Pairs f g (n+L) L p j := by
      intro i hi
      have := h (i+1) (by omega)
      rwa [Nat.succ_mul,show n+(i*L+L)=n+L+i*L by omega] at this
    have := ih (n := n+L) (fun i hi => hf i (by omega))
      (fun i hi => hg i (by omega)) tail (by omega)
    rw [Nat.pow_succ]
    omega

theorem decode (hp : 3*B < p) (hl : 2^L % p = 2 % p) (hj : B < 2^j)
    (hf : ∀ i, n ≤ i → f i ≤ B) (hg : ∀ i, n ≤ i → g i ≤ B)
    (h : Pairs f g n L p j) : f n = g n := by
  have hf' := hf n (Nat.le_refl _)
  have hg' := hg n (Nat.le_refl _)
  rcases Nat.lt_trichotomy (f n) (g n) with hne|he|hne
  · have := gap hp hl hf hg h hne
    omega
  · exact he
  have h' : Pairs g f n L p j :=
    fun i hi => ⟨(h i hi).1.symm,(h i hi).2.symm⟩
  have := gap hp hl hg hf h' hne
  omega

theorem lengths (hp : 1 < 2^m-1) (k : Nat) :
    2^(m*k+1) % (2^m-1) = 2 % (2^m-1) := by
  have base : 2^m % (2^m-1) = 1 := by
    calc
      _ = (1+(2^m-1))%(2^m-1) := congrArg (· % (2^m-1)) (by omega)
      _ = 1 := by rw [Nat.add_mod_right,Nat.mod_eq_of_lt hp]
  rw [Nat.pow_succ,Nat.pow_mul,← Nat.mod_mul_mod,Nat.pow_mod,base,Nat.one_pow,
    Nat.mod_eq_of_lt hp,Nat.one_mul]

end WindowCode

namespace Rules

open WindowCode

variable {R : Rules} {a T L p m : Nat} {f g : Nat → Nat}

/-- One common window per start and one bounded integer per history. -/
def SameCode (R : Rules) (T L p : Nat) : Prop :=
  ∀ a f g, R.Legal a f → R.Legal a g →
    code f (a+T) L p = code g (a+T) L p

private theorem restart_later (hf : R.Legal a f) {b : Nat} (hb : a ≤ b) : R.Legal b f := by
  refine ⟨fun n hn => hf.1 _ (by omega),?_⟩
  intro n hn _
  by_cases h : a+R.w ≤ n
  · exact R.follows_le hf.1 h
  exact hf.2 n (by omega) (by omega)

theorem PaperBound.code (h : R.PaperBound T) (L p : Nat) : R.SameCode T L p := by
  intro a f g hf hg
  have eq (n : Nat) (hn : a+T ≤ n) : weighted f n L = weighted g n L := by
    induction L generalizing n with
    | zero => rfl
    | succ L ih => rw [weighted,weighted,R.tail h hf hg hn,ih (n+1) (by omega)]
  rw [WindowCode.code,WindowCode.code,eq _ (Nat.le_refl _)]

theorem paperBound_iff_code (hT : R.w ≤ T)
    (hp : 3*(R.radix-1) < p) (hl : 2^L%p=2%p) :
    R.PaperBound T ↔ R.SameCode T L p := by
  refine ⟨fun h => h.code _ _,?_⟩
  intro h
  refine ⟨hT,?_⟩
  intro a f g hf hg n hn _
  have equal (x : Nat) (hx : a+T ≤ x) : code f x L p = code g x L p := by
    have := h (x-T) f g (restart_later hf (by omega)) (restart_later hg (by omega))
    rwa [Nat.sub_add_cancel (by omega : T ≤ x)] at this
  refine decode hp hl (j := R.radix-1) Nat.lt_two_pow_self ?_ ?_ ?_
  · intro i hi
    have := R.digit_lt hf (by omega : a ≤ i)
    omega
  · intro i hi
    have := R.digit_lt hg (by omega : a ≤ i)
    omega
  exact fun _ _ => ⟨equal _ (by omega),equal _ (by omega)⟩

theorem paperBound_iff_mersenne (hT : R.w ≤ T)
    (hp : 3*(R.radix-1) < 2^m-1) (k : Nat) :
    R.PaperBound T ↔ R.SameCode T (m*k+1) (2^m-1) := by
  have hs : 0 < R.S.length := List.length_pos_of_mem R.largest
  apply paperBound_iff_code hT hp
  exact lengths (m := m) (by unfold radix at hp;omega) k

/-- Number of bits needed to store the default code. -/
def codeBits (R : Rules) := (3*(R.radix-1)+1).log2 + 1

theorem modulus_bounds (R : Rules) :
    3*(R.radix-1) < 2^R.codeBits-1 ∧ 2^R.codeBits-1 ≤ 6*(R.radix-1)+1 := by
  let b := 3*(R.radix-1)+1
  have lo : b < 2^R.codeBits := Nat.lt_log2_self
  have hi : 2^b.log2 ≤ b := Nat.log2_self_le (Nat.succ_ne_zero _)
  have eq : 2^R.codeBits = 2^b.log2*2 := Nat.pow_succ 2 b.log2
  unfold b at lo hi eq
  omega

/-- The modulus is independent of the observation length. -/
theorem paperBound_iff_default_code (hT : R.w ≤ T) (k : Nat) :
    R.PaperBound T ↔ R.SameCode T (R.codeBits*k+1) (2^R.codeBits-1) :=
  paperBound_iff_mersenne hT R.modulus_bounds.1 k

theorem paperBound_iff_code15 (hT : R.w ≤ T) (hB : R.S.length+R.D.length ≤ 4)
    (k : Nat) : R.PaperBound T ↔ R.SameCode T (4*k+1) 15 := by
  exact paperBound_iff_mersenne (m := 4) hT (by unfold radix;omega) k

end Rules
end IMark.Driven
