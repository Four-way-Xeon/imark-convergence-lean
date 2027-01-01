import IMark.Research.OppositeFork
import IMark.Research.ThirdAffineClosed

/-!
# Exact classification for equal positive even orders of three

There is no coprimality assumption. Both subtractions have exact
three-adic order k where k is positive and even. Uniform convergence
holds exactly when both steps are odd, have the same residue modulo
four, and their sum is not divisible by 3^(k+2).
-/

namespace IMark.Long.Opposite

variable {A x y u v k h : Nat}

theorem Game.missing_all (g : Game A x y k h) : ∀ r, Miss A x y k h r := by
  let P := fun r => ¬Miss A x y k h r
  have res (m n : Nat) (eq : m%h=n%h) : P m → P n := by
    unfold P Miss
    rw [eq]
    exact id
  have := g.facts
  obtain ⟨l,r,d⟩ := ThirdAffine.closed (by omega : 0 < h) (by omega) g.reduced g.sum g.lt res
    (fun _ z no => z (g.spread (.inl rfl) no)) (fun _ z no => z (g.spread (.inr rfl) no))
    (fun _ z no => z (g.spread162 no))
  have c : Closed A x y k P :=
    ⟨l,r,d,fun n large row fn => Classical.byContradiction fun w => fn ⟨n,large,row,rfl,w⟩⟩
  exact fun i => Classical.byContradiction (c.empty g res i)

theorem Game.unrestricted (g : Game A x y k h) : ∃ c, PaperBound (A*x) (A*y) c := by
  obtain ⟨B,r⟩ := g.of_missing g.missing_all
  exact ⟨_,r.bound g⟩

theorem even_classification (pos : 0 < k) (even : 2 ∣ k) (lt : x < y)
    (ux : ¬3 ∣ x) (uy : ¬3 ∣ y) :
    (∃ c, PaperBound (3^k*x) (3^k*y) c) ↔
      x%2 = 1 ∧ y%2 = 1 ∧ y%4 = x%4 ∧ ¬9 ∣ x+y := by
  refine ⟨necessary pos even lt ux,?_⟩
  rintro ⟨ox,oy,eq,sum⟩
  by_cases d : x%3 = y%3
  · exact ⟨_,ThirdLayers.family pos lt ox ux (by omega)⟩
  have three : 3 ∣ x+y := by
    have r : x%3=1 ∧ y%3=2 ∨ x%3=2 ∧ y%3=1 := by omega
    rw [Nat.dvd_iff_mod_eq_zero,Nat.add_mod]
    rcases r with ⟨a,b⟩|⟨a,b⟩ <;> rw [a,b] <;> decide
  have six : x+y = 6*((x+y)/6) := by omega
  cases k with
  | zero => omega
  | succ k =>
    have g : Game (3^(k+1)) x y k ((x+y)/6) :=
      ⟨rfl,by omega,by omega,lt,ox,eq,ux,six,by omega⟩
    exact g.unrestricted

theorem equal_even_order (pos : 0 < k) (even : 2 ∣ k) (lt : u < v)
    (eu : ThirdLayers.Exact k u) (ev : ThirdLayers.Exact k v) :
    (∃ c, PaperBound u v c) ↔
      u%2 = 1 ∧ v%2 = 1 ∧ u%4 = v%4 ∧ ¬3^(k+2) ∣ u+v := by
  obtain ⟨⟨x,rfl⟩,ux⟩ := eu
  obtain ⟨⟨y,rfl⟩,uy⟩ := ev
  have p : 0 < 3^k := Nat.pow_pos (by decide)
  rw [Nat.pow_succ,Nat.mul_dvd_mul_iff_left p] at ux uy
  rw [even_classification pos even (Nat.lt_of_mul_lt_mul_left lt) ux uy]
  have fourth : 3^k%4=1 := by
    obtain ⟨t,e⟩ := even
    rw [e,Nat.pow_mul]
    clear e
    induction t with
    | zero => decide
    | succ t ih => rw [Nat.pow_succ,Nat.mul_mod,ih]
  have a : (3^k*x)%4 = x%4 := by rw [Nat.mul_mod,fourth,Nat.one_mul,Nat.mod_mod]
  have b : (3^k*y)%4 = y%4 := by rw [Nat.mul_mod,fourth,Nat.one_mul,Nat.mod_mod]
  rw [← Nat.mul_add,Nat.pow_add,Nat.mul_dvd_mul_iff_left p,show 3^2 = 9 by decide]
  omega

end IMark.Long.Opposite
