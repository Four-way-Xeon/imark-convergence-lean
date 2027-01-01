import IMark.Research.MaskBasis

/-!
# The exact minimum number of seed tests at each delay

At a fixed delay d one may choose the test seeds using d, before
seeing the blocker word. At delay 17 game (1,4) needs fewer seeds
than at 16 or 18. For all d ≥ 19 it needs five, and for all d ≥ 8
game (2,3) needs three.

These minima are for arbitrary external inputs. The test families
work for actual division inputs as well, but the lower bounds need
not transfer to them.
-/

namespace IMark.Long.MaskBasis

open Rank Device

def need (u d : Nat) :=
  if u = 1 then
    if d ≤ 10 then 2 else if d ≤ 14 ∨ d = 17 then 3 else if d ≤ 18 then 4 else 5
  else if d ≤ 7 then 2 else 3

/-- Explicit test sets, with one common set for the entire stable tail. -/
def choose (u d : Nat) : List Nat :=
  let small := if u = 1 then
    [[8,0],[4,0],[2,0],[1,0],[0,1],
      [1,4],[4,2],[2,1],[1,2],[6,1],
      [3,4],[4,5,10],[1,2,5],[4,1,6],[6,4,3],
      [7,8,4,6],[5,6,3,8],[6,3,5],[4,1,7,6]]
  else [[4,0],[2,0],[1,0],[0,2],[0,1],
      [2,1],[2,0],[1,4]]
  small.getD d (probes u)

/-- Pairwise disjoint classes that every detector must intersect.
For game (2,3) from delay 8 onwards we use a different obstruction. -/
private def classes (u d : Nat) : List Nat :=
  let early := if u = 1 then
    [[65280,255],[61680,3855],[52428,13107],[43690,21845],[85,65450],
      [3850,61680],[12336,52428],[17476,43690],[43690,17476],[16448,43690],
      [34952,20560],[85,41120,3850],[3850,68,41120],[12336,2570,68],[16448,17,2570],
      [34952,1280,12336,16448],[16448,12320,34952,1280],[68,34952,12320],[2570,41120,68,17]]
  else [[240,15],[204,51],[170,85],[3,252],[17,238],
      [84,170],[236,17],[170,84]]
  early.getD d [16448,17,41120,2570,1280]

private def group (u d s : Nat) := (classes u d).findIdx (fun m => m.testBit s)

variable {u v d : Nat} {S : List Nat}

set_option maxHeartbeats 6000000 in
private theorem checked (g : Star u v) :
    ∀ k : Fin (cutoff u+1),
      (choose u k.val).length = need u k.val ∧
      (∀ s ∈ choose u k.val, s < 2^v) ∧
      ∀ r ∈ Device.table u, shown u k.val r →
        ∀ i : Fin (2^v), ∃ j ∈ choose u k.val, r.mask.testBit j = r.mask.testBit i.val := by
  rcases g with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide +kernel

set_option maxHeartbeats 5000000 in
private theorem groups (g : Star u v) :
    ∀ k : Fin (cutoff u+1), u = 1 ∨ k.val < 8 →
      ∀ t : Fin (need u k.val), ∃ r ∈ Device.table u, shown u k.val r ∧
        (r.mask = (classes u k.val).getD t.val 0 ∨
          r.mask + (classes u k.val).getD t.val 0 = 2^(2^v)-1) ∧
        ∃ i : Fin (2^v), ((classes u k.val).getD t.val 0).testBit i.val = true ∧
          ∀ s : Fin (2^v),
          r.mask.testBit s.val = r.mask.testBit i.val → group u k.val s.val = t.val := by
  rcases g with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide +kernel

private theorem bad_pair :
    ∀ k : Fin (cutoff 2+1), 8 ≤ k.val → ∀ a b : Fin 8, ∃ r ∈ Device.table 2,
      shown 2 k.val r ∧ r.mask.testBit a.val = r.mask.testBit b.val ∧
        ∃ i : Fin 8, r.mask.testBit a.val ≠ r.mask.testBit i.val := by
  decide +kernel

private theorem pair {a : Nat} (ha : a ∈ S) (hn : S.length < 3) :
    ∃ i ∈ S, ∃ j ∈ S, ∀ s ∈ S, s = i ∨ s = j := by
  match S with
  | [] => simp at ha
  | [x] => exact ⟨x,by simp,x,by simp,by simp⟩
  | [x,y] => exact ⟨x,by simp,y,by simp,by simp⟩
  | _::_::_::_ => simp at hn; omega

private theorem lower_pair (k : Fin (cutoff 2+1)) (hk : 8 ≤ k.val)
    (h : Detects 2 3 k.val S) : need 2 k.val ≤ S.length := by
  obtain ⟨s,hs,_⟩ := h.2 (List.replicate k.val false) (by simp) 0 (by decide)
  rw [show need 2 k.val = 3 by unfold need; grind]
  apply Nat.le_of_not_lt
  intro hn
  obtain ⟨a,ha,b,hb,sub⟩ := pair hs hn
  obtain ⟨r,hr,occ,e,i,ne⟩ := bad_pair k hk ⟨a,h.1 _ ha⟩ ⟨b,h.1 _ hb⟩
  obtain ⟨j,hj,z⟩ := ((detects_iff (u := 2) (v := 3) (Or.inr ⟨rfl,rfl⟩)).mp h).2 r hr occ i
  apply ne
  rcases sub j hj with rfl|rfl
  · exact z
  exact e.trans z

private theorem lower (g : Star u v) (k : Fin (cutoff u+1))
    (h : Detects u v k.val S) : need u k.val ≤ S.length := by
  by_cases ha : u = 1 ∨ k.val < 8
  · have subset : List.range (need u k.val) ⊆ S.map (group u k.val) := by
      intro t ht
      obtain ⟨r,hr,occ,_,i,_,all⟩ := groups g k ha ⟨t,List.mem_range.mp ht⟩
      obtain ⟨j,hj,e⟩ := ((detects_iff g).mp h).2 r hr occ i
      exact List.mem_map.mpr ⟨j,hj,all ⟨j,h.1 _ hj⟩ e⟩
    simpa using List.nodup_range.length_le_of_subset subset
  rcases g with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · omega
  exact lower_pair k (by omega) h

private theorem extend (g : Star u v) (d : Nat) :
    need u d = need u (index u d).val ∧ choose u d = choose u (index u d).val := by
  by_cases e : d ≤ cutoff u
  · simp [index,Nat.min_eq_left e]
  have hi : (index u d).val = cutoff u := Nat.min_eq_right (by omega)
  rw [hi]
  rcases g with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · change ¬ d ≤ 30 at e
    have large : choose 1 d = probes 1 := by
      unfold choose
      rw [List.getD_eq_getElem?_getD,List.getElem?_eq_none (by simp; omega)] <;> rfl
    rw [large]
    exact ⟨by unfold need cutoff; grind,rfl⟩
  change ¬ d ≤ 14 at e
  have large : choose 2 d = probes 2 := by
    unfold choose
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_none (by simp; omega)] <;> rfl
  rw [large]
  exact ⟨by unfold need cutoff; grind,rfl⟩

/-- Exact optimum at every individual delay, even when the choice of
seeds is allowed to depend on that delay. -/
theorem optimal (g : Star u v) (d : Nat) :
    (choose u d).length = need u d ∧ Detects u v d (choose u d) ∧
      ∀ S, Detects u v d S → need u d ≤ S.length := by
  have bounded (S : List Nat) : Detects u v d S ↔ Detects u v (index u d).val S := by
    simp only [detects_iff g,lookup]
  obtain ⟨num,same⟩ := extend g d
  rw [num,same]
  have cert := checked g (index u d)
  exact ⟨cert.1,(bounded _).mpr ((detects_iff g).mpr cert.2),
    fun _ h => lower g _ ((bounded _).mp h)⟩

theorem lower14 (hd : 19 ≤ d) (h : Detects 1 4 d S) : 5 ≤ S.length := by
  have le := (optimal (u := 1) (v := 4) (Or.inl ⟨rfl,rfl⟩) d).2.2 S h
  rw [show need 1 d = 5 by unfold need; grind] at le
  exact le

theorem lower23 (hd : 8 ≤ d) (h : Detects 2 3 d S) : 3 ≤ S.length := by
  have le := (optimal (u := 2) (v := 3) (Or.inr ⟨rfl,rfl⟩) d).2.2 S h
  rw [show need 2 d = 3 by unfold need; grind] at le
  exact le

end IMark.Long.MaskBasis
