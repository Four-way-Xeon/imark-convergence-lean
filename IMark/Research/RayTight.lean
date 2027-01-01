import IMark.Research.OutcomeTransport
import IMark.Research.RayTightBound
import IMark.Research.RayTightData

/-!
# Sharper explicit transport bounds for both starred games

These bounds use exactly the original transition certificates. The
initial size threshold and the error are independent of the target.
The residue-dependent forms can use smaller constants than the two
uniform corollaries.
-/

namespace IMark.Long

namespace Front14

/-- The initial size and error bounds depend only on the heap modulo 30. -/
def sizeAt (x : Nat) := ledger.floor (rank 0 (x%30))
def feeAt (x : Nat) := ledger.error (rank 0 (x%30))

theorem limits (x : Nat) (he : config.Extra x) :
    1940315 ≤ sizeAt x ∧ feeAt x < sizeAt x ∧
    sizeAt x ≤ 47331650459 ∧ feeAt x ≤ 4870507268 := by
  have tab : ∀ r : Fin 30, rank 0 r ≤ 72 →
      1940315 ≤ ledger.floor (rank 0 r) ∧
      ledger.error (rank 0 r) < ledger.floor (rank 0 r) ∧
      ledger.floor (rank 0 r) ≤ 47331650459 ∧
      ledger.error (rank 0 r) ≤ 4870507268 := by decide +kernel
  exact tab ⟨x%30,by omega⟩ (init x he).2.2

/-- The scored transport estimate with the bound for the actual residue. -/
theorem reach (x n : Nat) (he : config.Extra x) (hx : sizeAt x ≤ x) (hn : x ≤ n) :
    ∃ y w j : Nat, n ≤ y ∧ y < 3457*n ∧ config.Extra y ∧ w ≤ 7 ∧
      2^w*y ≤ 3^j*(x+feeAt x) ∧ 3^j*x ≤ 2^w*y + 3^j*feeAt x := by
  obtain ⟨hl,hs,_⟩ := limits x he
  exact ledger.climb jump fixed init x n (feeAt x) (by omega) hn he hx
    (Nat.le_refl _) (by omega)

end Front14

namespace OutcomeLoss

/-- A single transport bound for all the nonordinary residues of the
first starred game. -/
theorem tight_transport14 (x n : Nat) (hx : 47331650459 ≤ x)
    (hxn : x ≤ n) (he : extra 1 4 x) :
    ∃ y w j : Nat, n ≤ y ∧ y < 3457*n ∧ extra 1 4 y ∧ w ≤ 7 ∧
      2^w*y ≤ 3^j*(x+4870507268) ∧ 3^j*x ≤ 2^w*y + 3^j*4870507268 := by
  obtain ⟨_,_,hf,hd⟩ := Front14.limits x he
  exact Front14.ledger.climb Front14.jump Front14.fixed Front14.init x n 4870507268
    (by omega) hxn he (Nat.le_trans hf hx) hd (by omega)

end OutcomeLoss

namespace Front23

/-- The initial size and error bounds depend only on the heap modulo 30. -/
def sizeAt (x : Nat) := ledger.floor (rank 0 (x%30))
def feeAt (x : Nat) := ledger.error (rank 0 (x%30))

theorem limits (x : Nat) (he : config.Extra x) :
    1940315 ≤ sizeAt x ∧ feeAt x < sizeAt x ∧
    sizeAt x ≤ 573872096 ∧ feeAt x ≤ 56900099 := by
  have tab : ∀ r : Fin 30, rank 0 r ≤ 72 →
      1940315 ≤ ledger.floor (rank 0 r) ∧
      ledger.error (rank 0 r) < ledger.floor (rank 0 r) ∧
      ledger.floor (rank 0 r) ≤ 573872096 ∧
      ledger.error (rank 0 r) ≤ 56900099 := by decide +kernel
  exact tab ⟨x%30,by omega⟩ (init x he).2.2

/-- The scored transport estimate with the bound for the actual residue. -/
theorem reach (x n : Nat) (he : config.Extra x) (hx : sizeAt x ≤ x) (hn : x ≤ n) :
    ∃ y w j : Nat, n ≤ y ∧ y < 3457*n ∧ config.Extra y ∧ w ≤ 7 ∧
      2^w*y ≤ 3^j*(x+feeAt x) ∧ 3^j*x ≤ 2^w*y + 3^j*feeAt x := by
  obtain ⟨hl,hs,_⟩ := limits x he
  exact ledger.climb jump fixed init x n (feeAt x) (by omega) hn he hx
    (Nat.le_refl _) (by omega)

end Front23

namespace OutcomeLoss

/-- A single transport bound for all the nonordinary residues of the
second starred game. -/
theorem tight_transport23 (x n : Nat) (hx : 573872096 ≤ x)
    (hxn : x ≤ n) (he : extra 2 3 x) :
    ∃ y w j : Nat, n ≤ y ∧ y < 3457*n ∧ extra 2 3 y ∧ w ≤ 7 ∧
      2^w*y ≤ 3^j*(x+56900099) ∧ 3^j*x ≤ 2^w*y + 3^j*56900099 := by
  obtain ⟨_,_,hf,hd⟩ := Front23.limits x he
  exact Front23.ledger.climb Front23.jump Front23.fixed Front23.init x n 56900099
    (by omega) hxn he (Nat.le_trans hf hx) hd (by omega)

end OutcomeLoss

end IMark.Long
