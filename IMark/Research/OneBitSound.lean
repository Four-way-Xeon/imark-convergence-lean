import IMark.Research.OneBitModel

/-!
# Interpreting the one-bit test clauses

Every gate uses true division options. The flags in the second panel
count only outcome disagreements, without any information on the
positive nimbers. An inequality of two observations is encoded as a
true selector bit.
-/

namespace IMark.Long.OneBit.Witness

open Rank Rank.Transfer.Check SplitCount

variable {s : Spec} {i j k d l n : Nat} (w : Witness s)

private theorem multiple (hd : d=2 ∨ d=3) : d ∣ w.src.base :=
  Nat.dvd_trans (by rw [w.width];rcases hd with rfl|rfl <;> decide) w.src.aligned

theorem blocking_ok (j t : Nat) : Holds w.env (Plan.blocking s j t) := by
  unfold Plan.blocking
  split
  · rename_i hj
    have add (d : Nat) (hd : d=2 ∨ d=3) :
        d ∣ w.src.base+j+s.v ↔ d ∣ j+s.v := by
      rw [Nat.add_assoc]
      exact Nat.dvd_add_right (w.multiple hd)
    split
    · rw [holds_union,holds_union,holds_neg,w.read_gate hj,gates,block,decide_eq_false_iff_not]
      by_cases hit : 0 ∈ divValues s.u s.v (w.src.base+j+s.v)
      · rcases Tracks.gate_cases hit with ⟨d,z⟩|⟨d,z⟩
        · have dv := (add 2 (.inl rfl)).mp d
          left; right
          rwa [ite_eq_left dv,holds_pos,w.read_parent hj (.inl rfl) dv,decide_eq_true_eq]
        have dv := (add 3 (.inr rfl)).mp d
        right
        rwa [ite_eq_left dv,holds_pos,w.read_parent hj (.inr rfl) dv,decide_eq_true_eq]
      exact .inl (.inl (by simp [hit]))
    split
    · rename_i ht
      rw [holds_union,holds_neg,holds_pos,w.read_parent hj ht.1 ht.2,w.read_gate hj,
        gates,block,decide_eq_false_iff_not,decide_eq_true_eq]
      apply Classical.or_iff_not_imp_left.mpr
      intro hz
      right
      have := w.src.large
      have := ht.1
      exact List.mem_map.mpr ⟨_,mem_divisions.mpr
        ⟨t,by simp [ht.1],by omega,by omega,(add t ht.1).mpr ht.2,rfl⟩,
        Classical.byContradiction hz⟩
    exact holds_top
  exact holds_top

private theorem next_lt (h : Star s.u s.v) (hk : k < 2^s.v) (b : Bool) :
    step s.u s.v b k < 2^s.v := by
  let p := fromBits s.u s.v 0 (fun _ => b) k
  have e := (fromBits_tracks h (fun _ => b) 0 k).slide h (Nat.le_refl _)
  rw [fromBits_frame h hk] at e
  rw [← e]
  exact frame_lt h _ _

theorem move_ok (j k t : Nat) : Holds w.env (Plan.move s j k t) := by
  unfold Plan.move
  split
  · rename_i hj
    dsimp only
    rw [holds_union]
    have h := w.later
    by_cases ok : gates s.u s.v (w.src.base+j+s.v) = decide (2 ≤ t)
    · right
      have eq := OneBit.move w.star hj.2 (by omega : w.src.base+j+1 ≤ w.last)
      rw [ok] at eq
      have bound := next_lt w.star hj.2 (decide (2 ≤ t))
      split <;> simp only [holds_union,holds_neg,holds_pos,w.read_pick (Nat.le_of_lt hj.1) hj.2,
        w.read_pick hj.1 bound,eq] <;> grind
    left
    split <;> simp only [holds_neg,holds_pos,w.read_gate hj.1] <;> simp_all
  exact holds_top

private theorem matching (hj : j ≤ 60) (hv : l ≤ s.v)
    (same : ¬ Holds w.env (differs s.v j k l)) :
    ∀ p, p < l → k.testBit p = trueBit s.u s.v (w.src.base+j+(s.v-1-p)) := by
  induction l with
  | zero => intro p hp;omega
  | succ l ih =>
    intro p hp
    rw [differs,holds_union] at same
    by_cases e : p = l
    · subst p
      have := w.sizes
      have read := w.read_source (by omega : j+(s.v-1-l) < 64)
      rw [← Nat.add_assoc] at read
      simp only [Nat.add_assoc] at same
      rw [show w.src.base+j+(s.v-1-l) = w.src.base+(j+(s.v-1-l)) by omega,← read]
      cases f : k.testBit l <;> simp [f] at same <;> grind
    exact ih (by omega) (fun seen => same (.inl seen)) p (by omega)

theorem reference_ok (j k : Nat) : Holds w.env (Plan.reference s j k) := by
  unfold Plan.reference
  split
  · rename_i h
    rw [holds_union]
    by_cases miss : Holds w.env (differs s.v j k s.v)
    · exact .inr miss
    have same := w.matching h.1 (Nat.le_refl _) miss
    let a := w.src.base+j
    let p := trueBit s.u s.v
    have eq (i : Nat) (hi : i < s.v) : run s.u s.v a k (a+i) = p (a+i) := by
      have e := same (s.v-1-i) (by omega)
      rw [show s.v-1-(s.v-1-i)=i by omega] at e
      rw [run,fromBits,ite_eq_right (by omega),show a+s.v-1-(a+i)=s.v-1-i by omega]
      exact e
    have hp := fromBits_tracks w.star (gates s.u s.v) a k
    have ht : Tracks s.u s.v a (gates s.u s.v) p :=
      zero_tracks (real_follows w.star.pos.1 w.star.pos.2 a)
    have frame_eq : frame s.u (run s.u s.v a k) a = frame s.u p a := by
      have base := eq 0 (Nat.lt_trans w.star.pos.1 w.star.pos.2)
      rw [Nat.add_zero] at base
      rcases w.star with ⟨hu,hv⟩|⟨hu,hv⟩
      · rw [frame,ite_eq_left hu,frame,ite_eq_left hu,base,eq 1 (by omega),
          eq 2 (by omega),eq 3 (by omega)]
      rw [frame,ite_eq_right (by omega : ¬ s.u = 1),frame,
        ite_eq_right (by omega : ¬ s.u = 1),base,eq 1 (by omega),eq 2 (by omega)]
    have le : a ≤ w.last := by have := w.later; unfold a;omega
    have end_eq := same_of_frame w.star hp ht (Nat.le_refl _) le frame_eq _ (Nat.le_refl _)
    left
    rw [holds_neg,w.read_pick h.1 h.2,pickBit,bne_eq_false_iff_eq]
    exact end_eq
  exact holds_top

theorem live_ok (j : Nat) : Holds w.env (Plan.live s j) := by
  unfold Plan.live
  split
  · rename_i hj
    obtain ⟨k,hk,e⟩ := w.split j hj
    apply any_ok hk
    rwa [w.read_pick hj hk]
  exact holds_top

theorem test_ok (r j t : Nat) : Holds w.env (Plan.test s r j t) := by
  unfold Plan.test
  split
  · rename_i hj
    dsimp only
    rw [holds_union,holds_union,holds_neg,w.read_phase,decide_eq_false_iff_not,
      holds_neg,w.read_off (by omega),decide_eq_false_iff_not]
    by_cases e : w.shift = r
    case neg => exact .inl (.inl e)
    subst r
    by_cases h : w.dst.f (w.dst.base+(j+w.shift)) = 0 ↔ w.dst.g (w.dst.base+(j+w.shift)) = 0
    · exact .inl (.inr (not_not_intro h))
    right
    have eq := w.transfer j hj.2 h
    have high : 2^s.v-1 < 2^s.v := Nat.sub_lt (Nat.two_pow_pos _) (by decide)
    have low := Nat.two_pow_pos s.v
    have l := Nat.le_of_lt hj.2
    have tr : w.kind = .truth → w.env (pick j (2^s.v-1)) = false := by
      intro p
      rw [p] at eq
      rw [w.read_pick l high,pickBit,bne_eq_false_iff_eq]
      exact eq
    have on : w.kind = .ones → w.env (pick j (2^s.v-1)) = w.env (pick j 0) := by
      intro p
      rw [p] at eq
      rw [w.read_pick l high,w.read_pick l low,pickBit,pickBit]
      change run s.u s.v (w.src.base+j) (2^s.v-1) w.last = run s.u s.v (w.src.base+j) 0 w.last at eq
      rw [eq]
    have nxt : w.kind = .next →
        w.env (pick j (2^s.v-1)) = w.env (pick (j+1) (2^s.v-1)) := by
      intro p
      rw [p] at eq
      rw [w.read_pick l high,w.read_pick hj.2 high,pickBit,pickBit,Nat.add_succ]
      change run s.u s.v (w.src.base+j) (2^s.v-1) w.last =
        run s.u s.v (w.src.base+j+1) (2^s.v-1) w.last at eq
      rw [eq]
    split
    all_goals simp only [holds_union,holds_top,holds_pos,holds_neg,w.read_one,w.read_next,
      decide_eq_false_iff_not,decide_eq_true_eq]
    all_goals cases p : w.kind <;> grind
  exact holds_top

theorem valid (k : Nat) : Holds w.env (Plan.input s k) := by
  unfold Plan.input
  dsimp only
  split
  · exact w.src.play_ok _ _ _ _
  · exact after_clause w.src (w.dst.play_ok (fun q => w.aux (q-1)) _ _ _)
  · exact after_clause w.src (w.dst.compare_ok (fun q => w.aux (q-1)) _ _)
  · exact w.blocking_ok _ _
  · exact w.move_ok _ _ _
  · exact w.reference_ok _ _
  · exact w.live_ok _
  · exact w.test_ok _ _ _
  · apply any_ok w.small
    rw [w.read_phase,decide_eq_true_eq]

end IMark.Long.OneBit.Witness
