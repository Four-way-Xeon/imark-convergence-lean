import IMark.Research.OneBitSound
import IMark.Research.OneBitBook14
import IMark.Research.OneBitBook23
import IMark.Research.SplitCount

/-!
# One comparison per restart

At each start compare the all-zero guess at a single delay with the
truth, with the all-one guess, or with the all-zero guess started one
heap later. The last two tests do not compare to the true value at
the test heap. They still read true values at division followers.

Sixty successive successful starts beginning at an aligned base are
enough to certify a common tail for all earlier starts. The delay
need only be at least 36 and may have any residue modulo 36.
-/

namespace IMark.Long.OneBit

open Rank SplitCount

variable {u v a b i m d T A N : Nat} {f : Nat → Nat} {z : Kind}

def plan (u v : Nat) : Spec := ⟨u,v,36,60,6⟩

theorem impossible (g : Star u v) (w : Witness (plan u v)) : False := by
  rcases g with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact Game14.impossible w.valid
  exact Game23.impossible w.valid

private theorem compatible (g : Star u v) : (plan u v).Valid := by
  rcases g with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> unfold Spec.Valid plan <;> decide

private theorem disagreement (n : Nat) :
    bit 0 f n ≠ trueBit u v n ↔ ¬ (f n = 0 ↔ value u v n = 0) := by
  rw [ne_eq,Bool.eq_iff_iff]
  simp only [bit,trueBit,decide_eq_true_eq]

/-- Put a genuine trajectory and the true word on a panel. -/
private theorem board (g : Star u v) (hf : Follows u v a f)
    (hb : 108 ≤ b) (div : 36 ∣ b) (ha : a+v ≤ b)
    (later : b+96 ≤ m) (bad : ¬ (f m = 0 ↔ value u v m = 0)) :
    ∃ x : Panel (plan u v), x.base = b ∧ x.f = f ∧ x.g = value u v := by
  have hg := real_follows g.pos.1 g.pos.2 a
  refine ⟨⟨compatible g,b,div,hb,f,value u v,?_,?_⟩,rfl,rfl,rfl⟩
  · rintro n hn _ (rfl|rfl)
    · exact Tracks.zero_iff hf (Nat.le_trans ha hn)
    exact Tracks.zero_iff hg (Nat.le_trans ha hn)
  intro t ht
  change t ≤ 60+36 at ht
  apply Classical.byContradiction
  intro no
  have e : SameFrom f (value u v) (b+t) := history g.pos.1 g.pos.2 hf hg (by omega)
    (fun k hk => Classical.byContradiction (fun ne => no ⟨k,hk,ne⟩))
  exact bad (e m (by omega))

def Success (u v b d : Nat) (z : Kind) := ∀ j, j < 60 → Pass z u v (b+j) d

/-- The aligned block test works for every prediction. Only the sixty
tests themselves use the designated constant initial values. -/
theorem local_test (g : Star u v) (hf : Follows u v a f)
    (hb : 108 ≤ b) (div : 36 ∣ b) (ha : a+v ≤ b)
    (hd : 36 ≤ d) (ok : Success u v b d z) :
    SameFrom f (value u v) (b+d-d%36+96) := by
  intro m late
  apply Classical.byContradiction
  intro bad
  let y := b+36*(d/36)
  have y_eq : y = b+d-d%36 := by unfold y;omega
  have hm : y+96 ≤ m := by omega
  have hy : b ≤ y := by omega
  obtain ⟨p,pb,_,pg⟩ := board g hf hb div ha (by omega) bad
  obtain ⟨q,qb,qf,qg⟩ := board g hf (b := y) (by omega)
    (Nat.dvd_add div (Nat.dvd_mul_right _ _)) (by omega) hm bad
  apply impossible g
  refine ⟨p,q,rfl,pg,m,by omega,?_,d%36,Nat.mod_lt _ (by decide),z,?_⟩
  · intro j hj
    rw [pb]
    exact live g ((zero_tracks hf).restrict (show a ≤ b+j by omega)) (by omega)
      ((disagreement m).mpr bad)
  intro j hj
  rw [pb,qb,qf,qg,show y+(j+d%36) = b+j+d by omega]
  intro ne
  exact (ok j hj).transmit g hd (by omega)
    ((zero_tracks hf).restrict (by omega : a ≤ b+j))
    (zero_tracks (real_follows g.pos.1 g.pos.2 (b+j))) ((disagreement _).mpr ne)

private theorem base (g : Star u v) (a A : Nat) :
    ∃ b, 108 ≤ b ∧ 36 ∣ b ∧ a+v ≤ b ∧ A ≤ b ∧ b ≤ a+A+108 := by
  have le : v ≤ 4 := by unfold Star at g;omega
  let b := 36*((a+A+v+35)/36)
  have hd : 36 ∣ b := Nat.dvd_mul_right _ _
  by_cases h : 108 ≤ b
  · exact ⟨b,h,hd,by unfold b;omega,by unfold b;omega,by unfold b;omega⟩
  exact ⟨108,by omega,by decide,by unfold b at h;omega,by unfold b at h;omega,by omega⟩

/-- The type of comparison and the delay may both vary from one
aligned interval of starts to the next. -/
def Flexible (u v A T : Nat) : Prop :=
  ∀ b, 108 ≤ b → 36 ∣ b → A ≤ b →
    ∃ d z, 36 ≤ d ∧ d ≤ T ∧ Success u v b d z

theorem Flexible.correct (test : Flexible u v A T) (g : Star u v) :
    ZeroGuess u v (A+T+204) := by
  intro a
  obtain ⟨b,hb,div,ha,lo,hi⟩ := base g a A
  obtain ⟨d,z,hd,cap,ok⟩ := test b hb div lo
  have h := local_test g (guess_zero_legal g a).1 hb div ha hd ok
  exact h.later (by omega)

theorem Flexible.bound (test : Flexible u v A T) (g : Star u v) :
    PaperBound u v (deadline u (A+T+204)) := restore g (test.correct g)

/-- A common bound makes every test correct. The extra step covers
the comparison with a guess made at the following start. -/
theorem pass_of_bound {c : Nat} (g : Star u v) (hc : PaperBound u v c)
    (ha : v ≤ a) (hd : c+1 ≤ d) (z : Kind) : Pass z u v a d := by
  have truth (b : Nat) {j : Nat} (hj : Legal u v b (guess u v b j))
      (pos : b+c ≤ a+d) :
      bit 0 (guess u v b j) (a+d) = trueBit u v (a+d) := by
    unfold trueBit bit
    rw [hc.tail g.pos.1 g.pos.2 hj (Tracks.real_legal g.pos.1 g.pos.2 b) pos]
  unfold Pass
  rw [predict_zero g (by omega),truth a (guess_zero_legal g a) (by omega)]
  cases z with
  | truth => rfl
  | ones =>
    rw [other,predict_one g (by omega)]
    exact (truth a (guess_legal g.pos.1 g.pos.2 ha (Nat.le_refl _)) (by omega)).symm
  | next =>
    rw [other,predict_zero g (by omega)]
    exact (truth (a+1) (guess_zero_legal g _) (by omega)).symm

theorem uniform_iff_flexible (g : Star u v) (A : Nat) :
    (∃ c, PaperBound u v c) ↔ ∃ T, Flexible u v A T := by
  constructor
  · rintro ⟨c,hc⟩
    refine ⟨c+36,?_⟩
    intro b hb _ _
    have le : v ≤ 4 := by unfold Star at g;omega
    exact ⟨c+36,.truth,by omega,by omega,fun _ _ => pass_of_bound g hc (by omega) (by omega) _⟩
  rintro ⟨T,test⟩
  exact ⟨_,test.bound g⟩

def All (z : Kind) (u v d : Nat) := ∀ a, v ≤ a → Pass z u v a d

theorem All.bound (test : All z u v d) (g : Star u v) (hd : 36 ≤ d) :
    PaperBound u v (deadline u (d+204)) := by
  have le : v ≤ 4 := by unfold Star at g;omega
  have h : Flexible u v 0 d :=
    fun b hb _ _ => ⟨d,z,hd,by omega,fun _ _ => test _ (by omega)⟩
  simpa only [Nat.zero_add] using h.bound g

theorem uniform_iff (g : Star u v) (z : Kind) :
    (∃ c, PaperBound u v c) ↔ ∃ d, 36 ≤ d ∧ All z u v d := by
  constructor
  · rintro ⟨c,hc⟩
    exact ⟨c+36,by omega,fun _ ha => pass_of_bound g hc ha (by omega) z⟩
  rintro ⟨d,hd,test⟩
  exact ⟨_,test.bound g hd⟩

theorem uniform_iff_guess (g : Star u v) :
    (∃ c, PaperBound u v c) ↔
      ∃ d, 36 ≤ d ∧ ∀ a, v ≤ a →
        (guess u v a 0 (a+d) = 0 ↔ value u v (a+d) = 0) := by
  rw [uniform_iff g .truth]
  apply exists_congr
  intro d
  apply and_congr_right
  intro _
  apply forall_congr'
  intro a
  apply forall_congr'
  intro _
  rw [Pass,predict_zero g (by omega),other,Bool.eq_iff_iff]
  simp only [trueBit,bit,decide_eq_true_eq]

theorem uniform_iff_constants (g : Star u v) :
    (∃ c, PaperBound u v c) ↔
      ∃ d, 36 ≤ d ∧ ∀ a, v ≤ a →
        (guess u v a 0 (a+d) = 0 ↔ guess u v a 1 (a+d) = 0) := by
  rw [uniform_iff g .ones]
  apply exists_congr
  intro d
  apply and_congr_right
  intro _
  apply forall_congr'
  intro a
  apply forall_congr'
  intro _
  rw [Pass,predict_zero g (by omega),other,predict_one g (by omega),Bool.eq_iff_iff]
  simp only [bit,decide_eq_true_eq]

theorem uniform_iff_adjacent (g : Star u v) :
    (∃ c, PaperBound u v c) ↔
      ∃ d, 36 ≤ d ∧ ∀ a, v ≤ a →
        (guess u v a 0 (a+d) = 0 ↔ guess u v (a+1) 0 (a+d) = 0) := by
  rw [uniform_iff g .next]
  apply exists_congr
  intro d
  apply and_congr_right
  intro hd
  apply forall_congr'
  intro a
  apply forall_congr'
  intro _
  rw [Pass,predict_zero g (by omega),other,predict_zero g (by omega),Bool.eq_iff_iff]
  simp only [bit,decide_eq_true_eq]

end IMark.Long.OneBit
