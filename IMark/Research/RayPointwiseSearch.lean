import IMark.Research.RayPointwiseLoop

/-!
# A terminating two-speed search for a repeated scale table

The two tables at levels k and 2k must meet by k=(M^M)^N. The size
bound occurs only in proofs. The compiled search keeps two tables,
advancing one once and the other twice per iteration. A positive
memory size is assumed throughout.
-/

namespace IMark.Driven.Driver

open IMark.Long.Complexity

variable {b N M i j : Nat} {F : Nat → Endo M}

private theorem vectors {α : Type} (h : 0 < M) (code : α → Fin M)
    (inj : ∀ x y, code x=code y → x=y) (n : Nat) :
    ∃ f : Vector α n → Fin (M^n), ∀ x y, f x=f y → x=y := by
  let digits (v : Vector α n) (k : Nat) := if hk : k < n then (code v[k]).val else 0
  have small (v : Vector α n) (k : Nat) : digits v k < M := by
    unfold digits
    split
    · exact (code _).isLt
    exact h
  refine ⟨fun v => ⟨pack M (digits v) n,pack_lt (small v) n⟩,?_⟩
  intro x y eq
  apply Vector.ext
  intro k hk
  have hit := unpack (small x) (small y) (congrArg Fin.val eq) k hk
  simp only [digits,dite_eq_left hk] at hit
  exact inj _ _ (Fin.ext hit)

def tableCount (N M : Nat) := (M^M)^N

private theorem encoding (hm : 0 < M) (N : Nat) :
    ∃ code : Table N M → Fin (tableCount N M), ∀ x y, code x=code y → x=y := by
  obtain ⟨row,inj⟩ := vectors hm (id : Fin M → Fin M) (fun _ _ e => e) M
  exact vectors (Nat.pow_pos hm) row inj N

variable (T : Driver b N M)

private def Future (k : Nat) : Prop :=
  ∃ t, k ≤ t ∧ t ≤ tableCount N M ∧ T.table (t+t) = T.table t

private theorem exists_meeting (hm : 0 < M) : T.Future 1 := by
  obtain ⟨encode,inj⟩ := encoding hm N
  obtain ⟨i,j,lt,hi,eq⟩ := Gaps.collision (fun t => encode (T.table t))
  let p := j-i
  have pos : 0 < p := by unfold p;omega
  have loop : T.table (i+p)=T.table i := by
    rw [show i+p=j by unfold p;omega]
    exact (inj _ _ eq).symm
  let t := p*(i/p+1)
  have grow : i < t := Nat.lt_mul_div_succ i pos
  have bound : t ≤ j := by
    have := Nat.mul_div_le i p
    unfold t p at *
    rw [Nat.mul_succ]
    omega
  have cycle : T.table (i+t)=T.table i := by
    unfold t
    rw [Nat.mul_comm p]
    exact T.loop loop _
  have step := T.table_shift cycle (t-i)
  rw [show i+t+(t-i)=t+t by omega,Nat.add_sub_of_le (by omega : i ≤ t)] at step
  exact ⟨t,by omega,by omega,step⟩

private theorem next_future (h : T.Future i) (no : T.table (i+i) ≠ T.table i) :
    T.Future (i+1) := by
  obtain ⟨t,lo,hi,yes⟩ := h
  have ne : t ≠ i := by intro e;subst t; contradiction
  exact ⟨t,by omega,hi,yes⟩

private def seek (i : Nat) (slow fast : Table N M) (pos : 0 < i)
    (left : slow=T.table i) (right : fast=T.table (i+i)) (future : T.Future i) :
    {k : Nat // 0 < k ∧ k ≤ tableCount N M ∧ T.table (k+k)=T.table k} :=
  if eq : fast=slow then
    ⟨i,pos,by obtain ⟨t,lo,hi,_⟩ := future;omega,right.symm.trans (eq.trans left)⟩
  else
    seek (i+1) (T.bump slow) (T.bump (T.bump fast)) (Nat.succ_pos _)
      (congrArg T.bump left)
      (by rw [show i+1+(i+1)=i+i+2 by omega];exact congrArg T.bump (congrArg T.bump right))
      (T.next_future future (fun e => eq (right.trans (e.trans left.symm))))
termination_by tableCount N M-i
decreasing_by
  have no : T.table (i+i) ≠ T.table i := fun e => eq (right.trans (e.trans left.symm))
  obtain ⟨t,lo,hi,_⟩ := T.next_future future no
  omega

/-- A positive period and a starting scale can be taken equal. -/
def meeting (hm : 0 < M) :=
  (T.seek 1 (T.table 1) (T.table 2) (by decide) rfl rfl (T.exists_meeting hm)).val

theorem meeting_spec (hm : 0 < M) :
    0 < T.meeting hm ∧ T.meeting hm ≤ tableCount N M ∧
      T.table (T.meeting hm+T.meeting hm)=T.table (T.meeting hm) :=
  (T.seek 1 (T.table 1) (T.table 2) (by decide) rfl rfl (T.exists_meeting hm)).property

/-- Total finite test, requiring no supplied period or search horizon. -/
def pointCheck (hm : 0 < M) :=
  let k := T.meeting hm
  T.pointAt k k

theorem pointCheck_iff (hm : 0 < M) (hb : 1 < b) (read : T.Reads hb F) :
    T.pointCheck hm = true ↔ Settles F :=
  T.point_decides hb read (T.meeting_spec hm).1 (T.meeting_spec hm).2.2

def factor (hm : 0 < M) := b^(T.meeting hm+M*T.meeting hm)

theorem linear_wait (hm : 0 < M) (hb : 1 < b) (read : T.Reads hb F)
    (yes : T.pointCheck hm = true) {n : Nat} (hn : 0 < n) :
    Reset F n (T.factor hm*n-n) := by
  have e := T.point_linear hb read (T.meeting_spec hm).1 (T.meeting_spec hm).2.2 yes hn
  rwa [Nat.max_self] at e

theorem permanent (hm : 0 < M) (hb : 1 < b) (read : T.Reads hb F)
    (no : T.pointCheck hm = false) {n : Nat} (hn : b^(T.meeting hm) ≤ n) :
    ∀ t, ¬ Reset F n t :=
  T.point_fails hb read (T.meeting_spec hm).1 (T.meeting_spec hm).2.2 no hn

end IMark.Driven.Driver
