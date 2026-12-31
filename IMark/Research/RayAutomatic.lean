import IMark.Research.RankLift
import IMark.Research.Transfer14Tail
import IMark.Research.ComplexityAutomatic
import IMark.Research.ComplexityDriverStars

/-!
# Bases for the sparse outcome sequence

Under eventual avoidance of the multiples of five in either starred game,
the outcome sequence is automatic exactly in the positive powers of
three. The forward construction begins with the event recurrence.
The reverse argument deletes digits from a marked heap and uses
coprimality to bound the length of the unchanged suffix.
-/

namespace IMark.Long.RayAutomatic

open Complexity Rays Waves23 IMark.Driven

variable {P Q : Nat → Prop} {b d m n t N u v r s : Nat}

/-- The two labels are zero for a losing heap and one for a winning heap. -/
def labels (u v n : Nat) := if value u v n = 0 then 0 else 1

@[simp] theorem labels_zero (u v n : Nat) : labels u v n = 0 ↔ value u v n = 0 := by
  unfold labels
  split <;> simp_all

abbrev outcome := labels 2 3

@[simp] theorem outcome_zero (n : Nat) : outcome n = 0 ↔ value 2 3 n = 0 := by
  exact labels_zero 2 3 n

private def pair {u v : Nat} (x : Fin u) (y : Fin v) : Fin (u*v) :=
  ⟨x.val + u*y.val, pair_lt x.isLt y.isLt⟩

private theorem unpair {u v : Nat} {x x' : Fin u} {y y' : Fin v}
    (e : pair x y = pair x' y') : x = x' ∧ y = y' := by
  obtain ⟨a,b⟩ := pair_unique x.isLt x'.isLt (congrArg Fin.val e)
  exact ⟨Fin.ext a,Fin.ext b⟩

/-- A digit congruence which also works at the empty prefix. -/
private def Code (b : Nat) (P : Nat → Prop) : Prop :=
  ∃ N, ∃ c : Nat → Fin N,
    (∀ {m n}, c m = c n → (P m ↔ P n)) ∧
    ∀ {m n}, c m = c n → ∀ d < b, c (b*m+d) = c (b*n+d)

private theorem Code.combine (hp : Code b P) (hq : Code b Q) (op : Prop → Prop → Prop) :
    Code b (fun n => op (P n) (Q n)) := by
  obtain ⟨i,f,hf,uf⟩ := hp
  obtain ⟨j,g,hg,ug⟩ := hq
  refine ⟨i*j, fun n => pair (f n) (g n), ?_, ?_⟩
  · intro m n e
    obtain ⟨a,c⟩ := unpair e
    dsimp only
    rw [propext (hf a), propext (hg c)]
  · intro m n e d hd
    obtain ⟨a,c⟩ := unpair e
    dsimp only
    rw [uf a d hd,ug c d hd]

private theorem Code.and (hp : Code b P) (hq : Code b Q) :
    Code b (fun n => P n ∧ Q n) := hp.combine hq And

private theorem Code.or (hp : Code b P) (hq : Code b Q) :
    Code b (fun n => P n ∨ Q n) := hp.combine hq Or

private theorem Code.imp (hp : Code b P) (hq : Code b Q) :
    Code b (fun n => P n → Q n) := hp.combine hq (fun x y => x → y)

private theorem Code.neg (hp : Code b P) :
    Code b (fun n => ¬ P n) := hp.combine hp (fun x _ => ¬ x)

/-- Finite changes are handled by recording the exact short prefix. -/
private theorem Code.tail (hp : Code 3 P) (t : Nat) (same : ∀ n, t ≤ n → (Q n ↔ P n)) :
    Code 3 Q := by
  obtain ⟨i,f,hf,uf⟩ := hp
  let tag (n : Nat) : Fin (t+1) := ⟨min n t,by omega⟩
  refine ⟨(t+1)*i, fun n => pair (tag n) (f n), ?_, ?_⟩
  · intro m n e
    obtain ⟨a,c⟩ := unpair e
    have e' : min m t = min n t := congrArg Fin.val a
    by_cases h : m = n
    · rw [h]
    rw [same m (by omega), same n (by omega), hf c]
  · intro m n e d hd
    obtain ⟨a,c⟩ := unpair e
    have e' : min m t = min n t := congrArg Fin.val a
    have ht : tag (3*m+d) = tag (3*n+d) := by
      apply Fin.ext
      change min _ _ = min _ _
      omega
    dsimp only
    rw [ht,uf c d hd]

private theorem residue (hd : 0 < d) (r : Nat) : Code 3 (fun n => n%d = r) := by
  refine ⟨d, fun n => ⟨n%d,Nat.mod_lt _ hd⟩, ?_, ?_⟩
  · intro m n e
    have h : m%d = n%d := congrArg Fin.val e
    dsimp only
    rw [h]
  · intro m n e a _
    have h : m%d = n%d := congrArg Fin.val e
    apply Fin.ext
    change (3*m+a)%d = (3*n+a)%d
    rw [Nat.add_mod, Nat.mul_mod, h, ← Nat.mul_mod, ← Nat.add_mod]

private theorem divides (hd : 0 < d) : Code 3 (fun n => d ∣ n) := by
  exact (residue hd 0).tail 0 (fun _ _ => Nat.dvd_iff_mod_eq_zero)

/-- Reading one digit in long division updates the remainder and
appends one digit to the quotient. -/
private theorem long_division (hd : 0 < d) (ha : m < 3) (n : Nat) :
    (3*n+m)%d = (3*(n%d)+m)%d ∧
    (3*n+m)/d = 3*(n/d)+(3*(n%d)+m)/d ∧
    (3*(n%d)+m)/d < 3 := by
  have he : 3*n+m = 3*(n%d)+m+d*(3*(n/d)) := by
    have h := congrArg (3 * ·) (Nat.div_add_mod n d)
    rw [Nat.mul_add, Nat.mul_left_comm 3 d] at h
    omega
  rw [he, Nat.add_mul_mod_self_left, Nat.add_mul_div_left _ _ hd,
    Nat.div_lt_iff_lt_mul hd]
  have := Nat.mod_lt n hd
  omega

private theorem Code.divide (hp : Code 3 P) (hd : 0 < d) :
    Code 3 (fun n => P (n/d)) := by
  obtain ⟨i,f,hf,uf⟩ := hp
  let rem (n : Nat) : Fin d := ⟨n%d,Nat.mod_lt _ hd⟩
  refine ⟨d*i, fun n => pair (rem n) (f (n/d)), ?_, ?_⟩
  · intro m n e
    exact hf (unpair e).2
  · intro m n e a ha
    obtain ⟨r,c⟩ := unpair e
    have hr : m%d = n%d := congrArg Fin.val r
    obtain ⟨r₁,q₁,_⟩ := long_division hd ha m
    obtain ⟨r₂,q₂,hq⟩ := long_division hd ha n
    have hs : rem (3*m+a) = rem (3*n+a) := by
      apply Fin.ext
      change (3*m+a)%d = (3*n+a)%d
      rw [r₁,r₂,hr]
    dsimp only
    rw [hs,q₁,q₂,hr,uf c _ hq]

private theorem Code.next (hp : Code 3 P) : Code 3 (fun n => P (n+1)) := by
  obtain ⟨i,f,hf,uf⟩ := hp
  refine ⟨i*i, fun n => pair (f n) (f (n+1)), ?_, ?_⟩
  · intro m n e
    exact hf (unpair e).2
  · intro m n e a ha
    obtain ⟨c,c'⟩ := unpair e
    dsimp only
    rw [uf c a ha]
    by_cases h : a+1 < 3
    · rw [Nat.add_assoc, Nat.add_assoc (3*n) a 1, uf c _ h]
    rw [show 3*m+a+1 = 3*(m+1)+0 by omega, show 3*n+a+1 = 3*(n+1)+0 by omega,
      uf c' 0 (by decide)]

/-- Above the threshold the event bit propagates on a zero digit
and disappears on either nonzero digit. -/
private theorem events (h : ∀ n, t ≤ n → (P n ↔ 3 ∣ n ∧ P (n/3))) : Code 3 P := by
  classical
  let tag (n : Nat) : Fin (t+1) := ⟨min n t,by omega⟩
  let flag (n : Nat) : Fin 2 := if P n then 1 else 0
  have read {m n} (e : flag m = flag n) : P m ↔ P n := by
    by_cases a : P m <;> by_cases c : P n <;> simp [flag,a,c] at e ⊢
  refine ⟨(t+1)*2, fun n => pair (tag n) (flag n), ?_, ?_⟩
  · intro m n e
    exact read (unpair e).2
  · intro m n e d hd
    obtain ⟨a,c⟩ := unpair e
    have e' : min m t = min n t := congrArg Fin.val a
    by_cases he : m = n
    · rw [he]
    have ht : tag (3*m+d) = tag (3*n+d) := by
      apply Fin.ext
      change min _ _ = min _ _
      omega
    have hr : P (3*m+d) ↔ P (3*n+d) := by
      rw [h (3*m+d) (by omega), h (3*n+d) (by omega), show (3*m+d)/3 = m by omega,
        show (3*n+d)/3 = n by omega,read c]
      exact and_congr (by omega) Iff.rfl
    dsimp only
    rw [ht]
    simp only [flag,hr]

private theorem left (h : Law t) : Code 3 (fun n => L (5*n)) := by
  have ev := events h.even
  have odd := ev.and ((divides (by decide : 0 < 8)).and (ev.divide (by decide : 0 < 8)))
  have even := divides (by decide : 0 < 2)
  apply ((even.and (ev.divide (by decide : 0 < 2))).or
    (even.neg.and (odd.divide (by decide : 0 < 2)))).tail (2*t)
  intro n hn
  by_cases he : 2 ∣ n
  · simp only [he, true_and, not_true_eq_false, false_and, or_false]
    unfold event
    rw [show 10*(n/2) = 5*n by omega]
  · simp only [he, false_and, not_false_eq_true, true_and, false_or]
    rw [← h.odd _ (by omega), show 10*(n/2)+5 = 5*n by omega]

private theorem right (h : Law t) : Code 3 (fun n => R (5*n)) := by
  exact ((divides (by decide : 0 < 2)).and ((left h).divide (by decide : 0 < 2))).tail t h.right

private theorem two (h : Law t) : Code 3 (fun n => value 2 3 (5*n+2) = 0) := by
  have first := (divides (by decide : 0 < 2)).imp ((right h).divide (by decide : 0 < 2)).neg
  have last := (residue (by decide : 0 < 3) 2).imp ((left h).divide (by decide : 0 < 3)).next.neg
  exact ((left h).neg.and (first.and last)).tail t h.two

private theorem three (h : Law t) : Code 3 (fun n => value 2 3 (5*n+3) = 0) := by
  have first := (divides (by decide : 0 < 2)).neg.imp ((left h).divide (by decide : 0 < 2)).next.neg
  have last := (divides (by decide : 0 < 3)).imp ((right h).divide (by decide : 0 < 3)).neg
  exact ((right h).neg.and (first.and last)).tail t h.three

private theorem lane (d : Nat) (hp : Code 3 P) :
    Code 3 (fun n => n%5 = d ∧ P (n/5)) :=
  (residue (by decide) d).and (hp.divide (by decide))

/-- Assemble all five residue classes, restoring the exceptional prefix. -/
private theorem outcomes (h : Law t) : Code 3 (fun n => value 2 3 n = 0) := by
  have h₁ := lane 1 (right h)
  have h₂ := lane 2 (two h)
  have h₃ := lane 3 (three h)
  have h₄ := lane 4 (left h).next
  apply (h₁.or (h₂.or (h₃.or h₄))).tail (5*t)
  intro n hn
  dsimp only [R,L,Grid.leftBit]
  have cases : n%5 = 0 ∨ n%5 = 1 ∨ n%5 = 2 ∨ n%5 = 3 ∨ n%5 = 4 := by omega
  rcases cases with e | e | e | e | e
  · simp [e]
    have hz := h.center (n/5) (by omega)
    rwa [show 5*(n/5) = n by omega] at hz
  · simp [e, show 5*(n/5)+1 = n by omega]
  · simp [e, show 5*(n/5)+2 = n by omega]
  · simp [e, show 5*(n/5)+3 = n by omega]
  · simp [e, show 5*(n/5+1)-1 = n by omega]

open Rank.Phase14 in
private theorem outcomes14 (h : Tail.Law t) : Code 3 (fun n => value 1 4 n = 0) := by
  have ev := events h.triple
  have left14 : Code 3 Tail.left := (ev.neg.and ev.next.neg).tail t h.left_rule
  have doubled : Code 3 Tail.doubled :=
    ((divides (by decide : 0 < 2)).and (ev.divide (by decide : 0 < 2))).next
  have right14 : Code 3 Tail.right := doubled.neg.tail t h.right_rule
  apply ((lane 1 right14).or ((lane 3 ev.next).or (lane 4 left14.next))).tail (5*t)
  intro n hn
  dsimp only [Tail.right,Tail.left,Tail.event]
  have cases : n%5 = 0 ∨ n%5 = 1 ∨ n%5 = 2 ∨ n%5 = 3 ∨ n%5 = 4 := by omega
  rcases cases with e | e | e | e | e
  · simp [e]
    have hz := h.center (n/5) (by omega)
    rwa [show 5*(n/5) = n by omega] at hz
  · simp [e, show 5*(n/5)+1 = n by omega]
  · simp [e]
    have hz := h.right_off (n/5) (by omega)
    unfold Tail.mirror at hz
    rwa [show 5*(n/5)+2 = n by omega] at hz
  · simp [e, show 5*(n/5+1)-2 = n by omega]
  · simp [e, show 5*(n/5+1)-1 = n by omega]

private theorem coded (g : Rank.Star u v) (h : ¬ Rank.Pointwise u v) :
    Code 3 (fun n => value u v n = 0) := by
  rcases g with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · obtain ⟨_,law⟩ := Rank.Phase14.Tail.failure_iff.mp h
    exact outcomes14 law
  · obtain ⟨_,law⟩ := Rank.Phase23.failure_iff_rays.mp h
    exact outcomes law

/-- Grouping digits into blocks also allows an initial block of zeroes. -/
private theorem Code.power (hp : Code 3 P) (k : Nat) : Code (3^k) P := by
  obtain ⟨i,f,hf,uf⟩ := hp
  refine ⟨i,f,hf,?_⟩
  intro m n e
  induction k with
  | zero =>
    intro d hd
    simpa [show d = 0 by simpa using hd] using e
  | succ k ih =>
    intro d hd
    have hq : d/3 < 3^k := by
      rw [Nat.div_lt_iff_lt_mul (by decide)]
      rwa [Nat.pow_succ] at hd
    have eq (m : Nat) : 3^(k+1)*m+d = 3*(3^k*m+d/3)+d%3 := by
      rw [Nat.pow_succ',Nat.mul_add,Nat.mul_assoc,Nat.add_assoc,Nat.div_add_mod]
    rw [eq m,eq n]
    exact uf (ih _ hq) _ (by omega)

/-- Choose a representative of each reachable class. Unreachable states
may use the transitions and output of zero. -/
private theorem tables (hb : 1 < b) (hc : Code b (fun n => value u v n = 0)) :
    ∃ M, ∃ C : Candidate b M, C.Leading hb ∧ ∀ n, C.val hb n = labels u v n := by
  classical
  obtain ⟨M,f,hf,uf⟩ := hc
  let rep (i : Fin M) := if h : ∃ n, f n = i then h.choose else 0
  have rep_eq (n : Nat) : f (rep (f n)) = f n := by
    have h : ∃ k, f k = f n := ⟨n,rfl⟩
    simp only [rep,dite_eq_left h,h.choose_spec]
  let C : Candidate b M :=
    ⟨f 0, fun i d => f (b*rep i+d.val), fun i => labels u v (rep i)⟩
  have step (n : Nat) (d : Fin b) : C.step (f n) d = f (b*n+d.val) :=
    uf (rep_eq n) d.val d.isLt
  have run (n : Nat) : C.run hb n = f n := by
    induction n using Nat.strongRecOn with
    | ind n ih =>
      rw [Candidate.run]
      split
      · rename_i e
        subst n
        rfl
      · rw [ih (n/b) (Nat.div_lt_self (by omega) hb),step,Nat.div_add_mod]
  refine ⟨M,C,?_,?_⟩
  · change C.step (f 0) _ = f 0
    rw [step]
    simp
  · intro n
    rw [Candidate.val,run]
    change labels u v (rep (f n)) = labels u v n
    have e : value u v (rep (f n)) = 0 ↔ value u v n = 0 := hf (rep_eq n)
    simp only [labels,e]

private theorem power_tables (g : Rank.Star u v) (h : ¬ Rank.Pointwise u v)
    (hb : 1 < b) (hpow : ∃ k, b = 3^k) :
    ∃ M, ∃ C : Candidate b M, C.Leading hb ∧ ∀ n, C.val hb n = labels u v n := by
  obtain ⟨k,rfl⟩ := hpow
  exact tables hb ((coded g h).power k)

/-- No machine for the higher Grundy values is needed. -/
theorem automatic_of_power (g : Rank.Star u v) (h : ¬ Rank.Pointwise u v)
    (hb : 1 < b) (hpow : ∃ k, b = 3^k) : Automatic b (labels u v) := by
  obtain ⟨M,C,h₀,he⟩ := power_tables g h hb hpow
  exact ⟨M,⟨C.run hb,C.step,C.label,fun n _ d => C.advance hb h₀ n d,fun n _ => (he n).symm⟩⟩

/-- The sparse branch has finite negative certificates in all these
bases. This assertion of existence is conditional on the tail law. -/
theorem certificate_of_power (g : Rank.Star u v) (h : ¬ Rank.Pointwise u v)
    (hb : 1 < b) (hpow : ∃ k, b = 3^k) :
    ∃ M, ∃ C : Candidate b M, ∃ L, C.zeroVerdict hb g L = some false := by
  obtain ⟨M,C,h₀,he⟩ := power_tables g h hb hpow
  obtain ⟨L,answer,ha⟩ := (C.zero_conclusive hb g).mpr
    ⟨h₀,fun n => by rw [he,labels_zero]⟩
  refine ⟨M,C,L,?_⟩
  cases answer with
  | false => exact ha
  | true =>
    obtain ⟨c,hc⟩ := (C.zero_sound hb g ha).mp rfl
    apply False.elim
    apply h
    apply (Rank.pointwise_iff_each g).mpr
    intro a f hf
    exact ⟨a+c,fun _ hn => hc.tail g.pos.1 g.pos.2 hf (Tracks.real_legal g.pos.1 g.pos.2 a) hn⟩

/-- Delete digits while keeping the last k digits, the output, and the
residue modulo ten. The residue is recorded alongside the digit state. -/
private theorem shorter {f : Nat → Nat} (M : DigitMachine b N f) (hb : 1 < b)
    {k : Nat} (hn : b^(k+10*N) ≤ n) :
    ∃ m, b^k ≤ m ∧ m < n ∧ b^k ∣ n-m ∧ m%10 = n%10 ∧ f m = f n := by
  let x (i : Nat) := n/b^(k+i)
  let tag (n : Nat) : Fin 10 := ⟨n%10,by omega⟩
  obtain ⟨i,j,hij,hj,e⟩ := Gaps.collision (fun i => pair (tag (x i)) (M.state (x i)))
  obtain ⟨hr,hs⟩ := unpair e
  have hmod : x i%10 = x j%10 := congrArg Fin.val hr
  have hp (l : Nat) : 0 < b^l := Nat.pow_pos (by omega)
  have pos (l : Nat) (hl : l ≤ 10*N) : 0 < x l :=
    Nat.div_pos (Nat.le_trans (Nat.pow_le_pow_right (by omega : 0 < b)
      (Nat.add_le_add_left hl k)) hn) (hp _)
  have hjp := pos j hj
  have hip := pos i (by omega)
  have hlt : x j < x i := by
    have he : 1 < b^(j-i) := Nat.lt_of_le_of_lt (by omega) (Nat.lt_pow_self hb)
    have h := Nat.div_lt_self hip he
    unfold x at *
    rwa [Nat.div_div_eq_div_mul,← Nat.pow_add,Nat.add_assoc,
      Nat.add_sub_of_le (Nat.le_of_lt hij)] at h
  let p := b^(k+i)
  let r := n%p
  have split : p*x i+r = n := Nat.div_add_mod n p
  have hlow : b^k ≤ p := Nat.pow_le_pow_right (by omega) (by omega)
  have hy : p ≤ p*x j := Nat.le_mul_of_pos_right p hjp
  have hy' : p*x j < p*x i := Nat.mul_lt_mul_of_pos_left hlt (hp _)
  refine ⟨p*x j+r,by omega,by omega,?_,?_,?_⟩
  · rw [show n-(p*x j+r) = p*(x i-x j) by rw [Nat.mul_sub]; omega]
    exact Nat.dvd_mul_right_of_dvd (Nat.pow_dvd_pow b (by omega : k ≤ k+i)) _
  · have same : (p*x j+r)%10 = (p*x i+r)%10 := by
      rw [Nat.add_mod,Nat.mul_mod,← hmod,← Nat.mul_mod,← Nat.add_mod]
    rwa [split] at same
  · have same : f (p*x j+r) = f (p*x i+r) :=
      M.aligned_blocks hb hjp hip hs.symm (Nat.mod_lt n (hp (k+i)))
    rwa [split] at same

private theorem factor (hb : 1 < b) (hn : ¬ ∃ k, b = 3^k) :
    ∃ q, 1 < q ∧ q ∣ b ∧ Nat.Coprime q 3 := by
  induction b using Nat.strongRecOn with
  | ind b ih =>
    by_cases hd : 3 ∣ b
    · have h₃ : b ≠ 3 := fun e => hn ⟨1,by simpa using e⟩
      have h' : ¬ ∃ k, b/3 = 3^k := by
        rintro ⟨k,hk⟩
        exact hn ⟨k+1,by rw [Nat.pow_succ,← hk]; omega⟩
      obtain ⟨q,hq,hbq,hc⟩ := ih (b/3) (by omega) (by omega) h'
      exact ⟨q,hq,Nat.dvd_trans hbq ⟨3,by omega⟩,hc⟩
    · refine ⟨b,hb,Nat.dvd_refl _,?_⟩
      unfold Nat.Coprime
      rw [Nat.gcd_comm, Nat.gcd_rec]
      rcases (by omega : b%3 = 1 ∨ b%3 = 2) with e|e <;> rw [e] <;> decide

private structure Marks (u v t r s : Nat) : Prop where
  pos : 0 < t
  dense : ∀ N, 10*t+73 ≤ N →
    ∃ n, N ≤ n ∧ n < 6*N ∧ value u v n = 0 ∧ n%10 = r
  power : ∀ n, 10*t ≤ n → n%10 = r → value u v n = 0 →
    ∃ i, 3^i ∣ n+s ∧ n+s ≤ (30*t)*3^i

open Rank.Phase14 in
private theorem marks14 (h : Tail.Law t) : Marks 1 4 t 3 2 := by
  refine ⟨h.pos,?_,?_⟩
  · intro N hn
    obtain ⟨m,lo,hi,hz,hr⟩ := Later14.interval (N := N) (by omega)
    refine ⟨m,lo,hi,hz,?_⟩
    rcases hr with hd | hd
    · exact False.elim (h.center (m/5) (by omega) (by rwa [Nat.mul_div_cancel' hd]))
    exact hd
  · intro n hn hr hz
    have e : Tail.event ((n+2)/5) := by
      unfold Tail.event
      rwa [show 5*((n+2)/5)-2 = n by omega]
    obtain ⟨a,i,_,hu,_,he⟩ := (h.ray (by omega)).mp e
    have eq : n+2 = (5*a)*3^i := by rw [Nat.mul_assoc,← he]; omega
    rw [eq]
    exact ⟨i,Nat.dvd_mul_left _ _, Nat.mul_le_mul_right _ (by omega)⟩

private theorem large_power (h : Law t) (hn : 10*t ≤ n)
    (hr : n%10 = 9) (hz : value 2 3 n = 0) :
    ∃ i, 3^i ∣ n+1 ∧ n+1 ≤ (30*t)*3^i := by
  have e : event ((n+1)/10) := by
    change value 2 3 (10*((n+1)/10)-1) = 0
    rwa [show 10*((n+1)/10)-1 = n by omega]
  obtain ⟨r,i,_,hu,_,he⟩ := (h.ray (by omega)).mp e
  have eq : n+1 = (10*r)*3^i := by rw [Nat.mul_assoc,← he]; omega
  rw [eq]
  exact ⟨i,Nat.dvd_mul_left _ _, Nat.mul_le_mul_right _ (by omega)⟩

private theorem marks23 (h : Law t) : Marks 2 3 t 9 1 := by
  refine ⟨h.pos,?_,fun _ => large_power h⟩
  intro N hn
  obtain ⟨m,lo,hi,hz,hr⟩ := Later23.interval (N := N) (by omega)
  refine ⟨m,lo,hi,hz,?_⟩
  rcases hr with hd | hd
  · exact False.elim (h.center (m/5) (by omega) (by rwa [Nat.mul_div_cancel' hd]))
  exact hd

private theorem marks (g : Rank.Star u v) (h : ¬ Rank.Pointwise u v) :
    ∃ t r s, Marks u v t r s := by
  rcases g with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · obtain ⟨t,law⟩ := Rank.Phase14.Tail.failure_iff.mp h
    exact ⟨t,3,2,marks14 law⟩
  · obtain ⟨t,law⟩ := Rank.Phase23.failure_iff_rays.mp h
    exact ⟨t,9,1,marks23 law⟩

/-- Two distinct large events with a common k-digit suffix have a gap
divisible by both a large power of three and a power of any factor of
the base coprime to three. -/
private theorem distant (h : Marks u v t r s) {q k : Nat} (hq : q ∣ b) (hc : Nat.Coprime q 3)
    (hm : b^k ≤ m) (ht : 10*t ≤ b^k) (hlt : m < n) (hd : b^k ∣ n-m)
    (rm : m%10 = r) (rn : n%10 = r) (zm : value u v m = 0) (zn : value u v n = 0) :
    ∃ a, 0 < a ∧ b^k ≤ (30*t)*a ∧ q^k*a ≤ n-m := by
  obtain ⟨i,hi,ei⟩ := h.power _ (by omega) rm zm
  obtain ⟨j,hj,ej⟩ := h.power _ (by omega) rn zn
  refine ⟨3^min i j,Nat.pow_pos (by decide),?_,?_⟩
  · by_cases hle : i ≤ j
    · rw [Nat.min_eq_left hle]
      omega
    · rw [Nat.min_eq_right (by omega)]
      omega
  · apply Nat.le_of_dvd (by omega)
    apply (hc.pow k (min i j)).mul_dvd_of_dvd_of_dvd
    · exact Nat.dvd_trans ((Nat.pow_dvd_pow_iff (by
        have hk : k ≠ 0 := by
          intro e
          rw [e,Nat.pow_zero] at ht
          have := h.pos
          omega
        exact hk)).mpr hq) hd
    · rw [show n-m = (n+s)-(m+s) by omega]
      exact Nat.dvd_sub (Nat.dvd_trans (Nat.pow_dvd_pow _ (Nat.min_le_right i j)) hj)
        (Nat.dvd_trans (Nat.pow_dvd_pow _ (Nat.min_le_left i j)) hi)

/-- In a non-power base, shortening produces two events too close for
the common suffix. Only the elementary coprimality argument is needed. -/
theorem power_of_automatic (g : Rank.Star u v) (h : ¬ Rank.Pointwise u v)
    (hb : 1 < b) (ha : Automatic b (labels u v)) :
    ∃ k, b = 3^k := by
  apply Classical.byContradiction
  intro hn
  obtain ⟨q,hq,hdiv,hcop⟩ := factor hb hn
  obtain ⟨N,⟨M⟩⟩ := ha
  obtain ⟨t,r,s,law⟩ := marks g h
  let U := 6*b^(10*N)
  let k := U*(30*t)+10*t+73
  have hk : k < b^k := Nat.lt_pow_self hb
  have hle : b^k ≤ b^(k+10*N) := Nat.pow_le_pow_right (by omega) (by omega)
  have ht : 10*t+73 ≤ b^k := by unfold k at *; omega
  obtain ⟨n,lo,hi,hz,rn⟩ := law.dense (b^(k+10*N)) (by omega)
  obtain ⟨m,hm,hlt,hd,hrm,he⟩ := shorter M hb lo
  have zm : value u v m = 0 := (labels_zero u v m).mp (he.trans ((labels_zero u v n).mpr hz))
  obtain ⟨a,pa,size,gap⟩ := distant law hdiv hcop hm (by omega) hlt hd (hrm.trans rn) rn zm hz
  have huge : U*(30*t) < q^k := Nat.lt_of_le_of_lt
    (by unfold k; omega) (Nat.lt_pow_self hq)
  have upper : n < U*b^k := by
    unfold U
    rw [Nat.mul_assoc,← Nat.pow_add,Nat.add_comm (10*N)]
    exact hi
  have bound := Nat.mul_le_mul_left U size
  rw [← Nat.mul_assoc] at bound
  have := Nat.mul_lt_mul_of_pos_right huge pa
  omega

/-- Complete base classification when pointwise convergence fails. -/
theorem star_automatic (g : Rank.Star u v) (h : ¬ Rank.Pointwise u v) (hb : 1 < b) :
    Automatic b (labels u v) ↔ ∃ k, b = 3^k :=
  ⟨power_of_automatic g h hb,automatic_of_power g h hb⟩

/-- A conclusive certificate supplies an automaton for the two labels
by merging its nonzero outputs. This implication is unconditional. -/
theorem automatic_of_certificate (hb : 1 < b) (g : Rank.Star u v)
    {M L : Nat} {C : Candidate b M} {answer : Bool}
    (e : C.zeroVerdict hb g L = some answer) : Automatic b (labels u v) := by
  obtain ⟨h₀,hc⟩ := (C.zero_conclusive hb g).mp ⟨L,answer,e⟩
  refine ⟨M,⟨C.run hb,C.step,fun i => if C.label i = 0 then 0 else 1,
    fun n _ d => C.advance hb h₀ n d,?_⟩⟩
  intro n _
  change labels u v n = if C.val hb n = 0 then 0 else 1
  simp only [labels,hc]

theorem star_certificate (g : Rank.Star u v) (h : ¬ Rank.Pointwise u v) (hb : 1 < b) :
    (∃ M, ∃ C : Candidate b M, ∃ L, C.zeroVerdict hb g L = some false) ↔
      ∃ k, b = 3^k := by
  refine ⟨?_,certificate_of_power g h hb⟩
  rintro ⟨M,C,L,e⟩
  exact power_of_automatic g h hb (automatic_of_certificate hb g e)

theorem ternary_certificate (g : Rank.Star u v) (h : ¬ Rank.Pointwise u v) :
    ∃ M, ∃ C : Candidate 3 M, ∃ L, C.zeroVerdict (by decide) g L = some false :=
  certificate_of_power g h (by decide) ⟨1,rfl⟩

theorem automatic_iff (h : NoFive) (hb : 1 < b) :
    Automatic b outcome ↔ ∃ k, b = 3^k :=
  star_automatic (.inr ⟨rfl,rfl⟩) (Rank.Phase23.not_pointwise_iff.mpr h) hb

theorem certificate_iff (h : NoFive) (hb : 1 < b) (g : Rank.Star 2 3) :
    (∃ M, ∃ C : Candidate b M, ∃ L, C.zeroVerdict hb g L = some false) ↔
      ∃ k, b = 3^k :=
  star_certificate g (Rank.Phase23.not_pointwise_iff.mpr h) hb

end IMark.Long.RayAutomatic
