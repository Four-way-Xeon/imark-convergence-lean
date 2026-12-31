import IMark.Research.Transfer14DelayClause
import IMark.Research.Transfer14Model
import IMark.Research.TransferReverse

/-!
# Arithmetic for the 612-step diagram

Each active signal at relative index i refers to the absolute heap
(B + g*i)/d. The table of divisors is checked independently of the
resolution proof. The proof below also handles all inactive positions.
-/

namespace IMark.Long.Rank.Transfer.Delay

open Check

variable {a b i n m k d e t : Nat} {f : Nat → Nat}

abbrev G := value 1 4

/-- Necessary features of a counterexample. The final inequality refers
to the level-one indicator, independently of any higher values. -/
structure Witness where
  B : Nat
  start : Nat
  f : Nat → Nat
  last : Nat
  out : Nat
  aligned : 36 ∣ B
  size : 324 ≤ B
  initialized : start + 4 ≤ B
  rule : Follows 1 4 start f
  left : B+288 ≤ last
  right : last < B+324
  before : bit 0 f last ≠ bit 0 G last
  after : ∀ m, B+324 ≤ m → bit 0 f m = bit 0 G m
  late : B+611 ≤ out
  final : bit 1 f out ≠ bit 1 G out

def seen (d b n : Nat) := decide (d ∣ n) && bit b G (n/d)

def limit (t : Nat) :=
  if t < 6 then 620 else if t < 8 then 314 else if t < 46 then 208 else 27

def divisor (t : Nat) : Nat := (inner ++ outer)[(t-4)/2]?.getD 1
def modulus (t : Nat) : Nat := periods[t-46]?.getD 1

-- Lookup facts for the finite collection of divisors. A quotient's
-- numerical address has room for both the diagram and its initial lag.
private def shape (d : Nat) : Prop :=
  0 < d ∧ 0 < scale d ∧ 0 < period d ∧ scale d ∣ 36 ∧
  scale d * period d = d ∧
  (period d = 1 ∨ period d ∈ periods) ∧
  (∀ b : Fin 2, 4 ≤ tag d + b.val ∧ tag d + b.val < 46 ∧
      (tag d + b.val)%2 = b.val ∧ divisor (tag d + b.val) = d ∧
      611 / scale d + 4*period d < limit (tag d + b.val)) ∧
  (d ∈ inner → d ≤ 81 ∧
      ∀ k : Fin 4, 2 ≤ k.val →
        d*k.val ∈ inner ++ outer ∧ scale d ∣ scale (d*k.val)) ∧
  (d ∈ outer → 1 < period d)

private instance (d : Nat) : Decidable (shape d) := by unfold shape; infer_instance

private theorem shape_known (hd : d ∈ inner ++ outer) : shape d := by
  have h : (inner ++ outer).all (fun x => decide (shape x)) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp h _ hd)

theorem in_inner (hd : d ∈ inner) : d ∈ inner ++ outer :=
  List.mem_append.mpr (Or.inl hd)

theorem in_outer (hd : d ∈ outer) : d ∈ inner ++ outer :=
  List.mem_append.mpr (Or.inr hd)

theorem dims (hd : d ∈ inner ++ outer) : 0 < d ∧ 0 < scale d ∧ 0 < period d ∧
    scale d ∣ 36 ∧ scale d * period d = d := by
  have h := shape_known hd
  exact ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1⟩

theorem inner_small (hd : d ∈ inner) : d ≤ 81 :=
  ((shape_known (in_inner hd)).2.2.2.2.2.2.2.1 hd).1

theorem outer_period (hd : d ∈ outer) : 1 < period d :=
  (shape_known (in_outer hd)).2.2.2.2.2.2.2.2 hd

theorem child (hd : d ∈ inner) (hk : k = 2 ∨ k = 3) :
    d*k ∈ inner ++ outer ∧ scale d ∣ scale (d*k) :=
  ((shape_known (in_inner hd)).2.2.2.2.2.2.2.1 hd).2 ⟨k,by omega⟩ (by simp; omega)

namespace Witness
variable (x : Witness)

def atBase (d i : Nat) := x.B + scale d * i

def different (b i : Nat) := bit b x.f (x.B+i) != bit b G (x.B+i)

def cell (t i : Nat) : Bool :=
  if t < 2 then bit t x.f (x.B+i-4)
  else if t < 4 then x.different (t-2) i
  else if t < 46 then
    seen (divisor t) (t%2) (x.atBase (divisor t) i - 4*divisor t)
  else decide ((x.B/36+i) % modulus t ≠ 0)

def env (n : Nat) : Bool :=
  if n < 3721 then x.cell ((n-1)/620) ((n-1)%620)
  else if n < 4349 then x.cell (6+(n-3721)/314) ((n-3721)%314)
  else if n < 12253 then x.cell (8+(n-4349)/208) ((n-4349)%208)
  else x.cell (46+(n-12253)/27) ((n-12253)%27)

private theorem cell_eq {p q : Nat} (hp : p = t) (hq : q = i) :
    x.cell p q = x.cell t i := by rw [hp,hq]

private theorem env_addr (hi : i < limit t) : x.env (addr t i) = x.cell t i := by
  unfold addr env
  unfold limit at hi
  split at hi
  · rename_i h
    simp only [ite_eq_left h]
    split
    · exact cell_eq x (by omega) (by omega)
    · omega
  · rename_i h
    simp only [ite_eq_right h]
    split at hi
    · rename_i h'
      simp only [ite_eq_left h']
      split
      · omega
      split
      · exact cell_eq x (by omega) (by omega)
      · omega
    · rename_i h'
      simp only [ite_eq_right h']
      split at hi
      · rename_i h''
        simp only [ite_eq_left h'']
        split
        · omega
        split
        · omega
        split
        · exact cell_eq x (by omega) (by omega)
        · omega
      · rename_i h''
        simp only [ite_eq_right h'']
        split
        · omega
        split
        · omega
        split
        · omega
        · exact cell_eq x (by omega) (by omega)

theorem env_src (hd : d ∈ inner ++ outer) (hb : b < 2)
    (hi : i*scale d < 612) {j : Nat} (hj : j ≤ i+4*period d) :
    x.env (src d b j) = seen d b (x.atBase d j - 4*d) := by
  obtain ⟨lo,up,mod,r,sz⟩ := (shape_known hd).2.2.2.2.2.2.1 ⟨b,hb⟩
  change 4 ≤ tag d + b at lo
  change tag d + b < 46 at up
  change (tag d + b)%2 = b at mod
  change divisor (tag d + b) = d at r
  change 611 / scale d + 4*period d < limit (tag d + b) at sz
  have hs : i ≤ 611 / scale d :=
    (Nat.le_div_iff_mul_le (dims hd).2.1).mpr (by omega)
  rw [src, x.env_addr (by omega), cell, ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_left up, mod, r]

theorem env_now (hd : d ∈ inner ++ outer) (hb : b < 2) (hi : i*scale d < 612) :
    x.env (src d b (i+4*period d)) = seen d b (x.atBase d i) := by
  rw [x.env_src hd hb hi (by omega)]
  unfold atBase
  rw [Nat.mul_add, Nat.mul_left_comm (scale d) 4, (dims hd).2.2.2.2,
    ← Nat.add_assoc, Nat.add_sub_cancel]

theorem env_alt (hb : b < 2) (hi : i < 620) :
    x.env (alt b i) = bit b x.f (x.B+i-4) := by
  rw [alt, x.env_addr (by unfold limit; rw [ite_eq_left (by omega)]; exact hi),
    cell, ite_eq_left hb]

theorem env_diff (hb : b < 2) (hi : i < 612) :
    x.env (diff b i) = x.different b i := by
  rw [diff, x.env_addr (by unfold limit; rw [ite_eq_left (by omega)]; omega),
    cell, ite_eq_right (by omega), ite_eq_left (by omega), show 2+b-2 = b by omega]

theorem env_phase (he : e ∈ periods) (hi : i < e) :
    x.env (ph e i) = decide ((x.B/36+i)%e ≠ 0) := by
  have ok : periods.all (fun t =>
      decide (t ≤ 27 ∧ modulus (46+periods.idxOf t) = t)) = true := by decide +kernel
  obtain ⟨sz,hm⟩ := of_decide_eq_true (List.all_eq_true.mp ok e he)
  have hl : i < limit (46+periods.idxOf e) := by
    unfold limit
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    omega
  rw [ph, x.env_addr hl, cell, ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), hm]

theorem env_mark (hd : d ∈ inner ++ outer) (hp : 1 < period d) :
    x.env (mark d i) = decide (¬d ∣ x.atBase d i) := by
  have he : period d ∈ periods := by
    rcases (shape_known hd).2.2.2.2.2.1 with h|h
    · omega
    · exact h
  rw [mark, x.env_phase he (Nat.mod_lt _ (by omega)), Nat.add_mod_mod]
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq, decide_eq_true_eq]
  have hx := x.aligned
  simp only [inner, outer, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) |
    rfl|rfl|rfl|rfl|rfl|rfl <;> simp [atBase, inv, period, scale] at hp ⊢ <;> omega

theorem active_of_period (hd : d ∈ inner ++ outer) (hp : period d ≤ 1) :
    d ∣ x.atBase d i := by
  have h := dims hd
  have he := h.2.2.2.2
  rw [show period d = 1 by omega, Nat.mul_one] at he
  exact Nat.dvd_add (he ▸ Nat.dvd_trans h.2.2.2.1 x.aligned)
    ⟨i, by rw [he]⟩

private theorem up_eq (hd : d ∈ inner) (hk : k = 2 ∨ k = 3) (hb : b < 2)
    (hi : i*scale d < 612) :
    (up d k b i).any x.env = seen (d*k) b (x.atBase d i) := by
  obtain ⟨hs,hg⟩ := child hd hk
  have dh := dims (in_inner hd)
  have sh := dims hs
  let r := scale (d*k) / scale d
  have he : scale d * r = scale (d*k) := by
    rw [Nat.mul_comm]; exact Nat.div_mul_cancel hg
  simp only [up]
  split
  · rename_i h
    have hr : r ∣ i := Nat.dvd_of_mod_eq_zero h
    have heq : i / r * scale (d*k) = i * scale d := by
      rw [← he, Nat.mul_comm (scale d) r, ← Nat.mul_assoc, Nat.div_mul_cancel hr]
    simp only [List.any_cons, List.any_nil, Bool.or_false]
    rw [x.env_now hs hb (i := i/r) (by omega)]
    unfold atBase
    rw [Nat.mul_comm (scale (d*k)), heq, Nat.mul_comm (scale d)]
  · rename_i h
    have hf : ¬ (d*k) ∣ x.atBase d i := by
      intro ht
      have hn : scale (d*k) ∣ x.atBase d i := by
        apply Nat.dvd_trans _ ht
        exact ⟨period (d*k), sh.2.2.2.2.symm⟩
      have hm := (Nat.dvd_add_iff_right (Nat.dvd_trans sh.2.2.2.1 x.aligned)).mpr hn
      rw [← he] at hm
      exact h (Nat.mod_eq_zero_of_dvd (Nat.dvd_of_mul_dvd_mul_left dh.2.1 hm))
    simp [seen, hf]

theorem parents_eq (hd : d ∈ inner) (hb : b < 2) (hi : i*scale d < 612) :
    (parents d b i).any x.env =
      (seen (d*2) b (x.atBase d i) || seen (d*3) b (x.atBase d i)) := by
  rw [parents, List.any_append, x.up_eq hd (Or.inl rfl) hb hi,
    x.up_eq hd (Or.inr rfl) hb hi]

theorem at_one (i : Nat) : x.atBase 1 i = x.B+i := by
  change x.B + 1*i = x.B+i
  omega

theorem at_prev (hd : d ∈ inner ++ outer) :
    x.atBase d (i+3*period d) - 4*d = x.atBase d i - d := by
  unfold atBase
  rw [Nat.mul_add, Nat.mul_left_comm (scale d) 3, (dims hd).2.2.2.2]
  omega

end Witness
end IMark.Long.Rank.Transfer.Delay
