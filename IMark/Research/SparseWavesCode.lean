import IMark.Research.SparseWavesSwitch

/-!
# Independent binary choices with infinitely many readout positions

A common genuine prefix and common binary bridge precede all choices.
The i-th optional change is made at d(i)−b. Its value can be read
from the zero indicator at 3^j·d(i)−e for every j. In particular, a
finite string yields a play with only a finite modified initial segment.
The two division followers are always taken from that play itself.
-/

namespace IMark.Long.SparseWaves.Code

open scoped Classical

variable {u v a b e x i j K : Nat} {d f g : Nat → Nat} {P B s t : Nat → Prop}

def selected (d : Nat → Nat) (s : Nat → Prop) (x : Nat) :=
  ∃ i, s i ∧ x = d i

/-- Only selected positions can override a mex calculation once
the common initial segment and binary bridge have been written. -/
structure Controlled (u v a : Nat) (B : Nat → Prop) (f : Nat → Nat) : Prop where
  original : ∀ n, n < a → f n = value u v n
  bridge : ∀ n, a ≤ n → n < 3*a → f n = if ordinary u n then 0 else 1
  resume : ∀ n, 3*a ≤ n → ¬ B n → f n = mex ((moves u v n).map f)
  effect : ∀ n, B n → 3*a ≤ n ∧ f n = 1 ∧ mex ((moves u v n).map f) = 0

structure Encodes (u v a b e : Nat) (d : Nat → Nat) (s : Nat → Prop) (f : Nat → Nat) : Prop
    extends Controlled u v a (fun n => selected d s (n+b)) f where
  readout : ∀ i j, f (3^j*d i-e) = 0 ↔ s i
  avoid : ∀ n, a ≤ n → n%5 = 0 → f n ≠ 0

/-- For a finite input, the ordinary self-recursion resumes by a
threshold independent of the chosen bits. -/
theorem Encodes.tail (p : Encodes u v a b e d s f) (done : ∀ i, K ≤ i → ¬ s i)
    (mono : ∀ m n, m ≤ n → d m ≤ d n) :
    SelfTail u v (3*a+d K+1) f := by
  intro n hn
  apply p.resume _ (by omega)
  rintro ⟨i,si,eq⟩
  have low : i ≤ K := by
    by_cases hi : K ≤ i
    · exact False.elim (done i hi si)
    omega
  have := mono i K low
  omega

/-- One different bit precludes eventual agreement of the outcomes. -/
theorem Encodes.recover (p : Encodes u v a b e d s f) (q : Encodes u v a b e d t g)
    (pos : ∀ i, 0 < d i) (same : ∃ N, ∀ n, N ≤ n → (f n = 0 ↔ g n = 0)) :
    s = t := by
  obtain ⟨N,h⟩ := same
  funext i
  let j := N+e
  have large : j < 3^j*d i := Nat.lt_of_lt_of_le (Nat.lt_pow_self (by decide : 1 < 3))
    (Nat.le_mul_of_pos_right _ (pos i))
  exact propext <| (p.readout i j).symm.trans ((h _ (by unfold j at *; omega)).trans
    (q.readout i j))

private noncomputable def write (u v a : Nat) (B : Nat → Prop) (n : Nat) : Nat :=
  if n < a then value u v n else
  if n < 3*a then (if ordinary u n then 0 else 1) else
  if B n then 1 else mex ((moves u v n).attach.map fun q => write u v a B q.val)
termination_by n
decreasing_by exact smaller q.property

private theorem write_eq (u v a : Nat) (B : Nat → Prop) (n : Nat) :
    write u v a B n = if n < a then value u v n else
      if n < 3*a then (if ordinary u n then 0 else 1) else
      if B n then 1 else mex ((moves u v n).map (write u v a B)) := by
  rw [write]
  simp

private theorem control (hu : 0 < u) (hv : u < v) (ha : v ≤ a)
    (h : Response u v P B) (early : ∀ n, n < 3*a → (P n ↔ ordinary u n))
    (late : ∀ n, B n → 3*a ≤ n) :
    ∃ f, Controlled u v a B f ∧ ∀ n, a ≤ n → (f n = 0 ↔ P n) := by
  let f := write u v a B
  have eq (n : Nat) (hn : 3*a ≤ n) :
      f n = if B n then 1 else mex ((moves u v n).map f) := by
    simpa [show ¬ n < a by omega,show ¬ n < 3*a by omega] using write_eq u v a B n
  have inner (n : Nat) (hn : a ≤ n) (lt : n < 3*a) :
      f n = if ordinary u n then 0 else 1 := by
    simpa [show ¬ n < a by omega,lt] using write_eq u v a B n
  have vanish (n : Nat) (hn : 3*a ≤ n)
      (ih : ∀ m, m < n → a ≤ m → (f m = 0 ↔ P m)) :
      mex ((moves u v n).map f) = 0 ↔ Free u v P n := by
    have replace : Free u v P n ↔ Free u v (fun m => f m = 0) n := by
      simp only [Free,ih (n-u) (by omega) (by omega),ih (n-v) (by omega) (by omega),
        ih (n/2) (by omega) (by omega),ih (n/3) (by omega) (by omega)]
    rw [replace,mex_eq_zero_iff]
    simp [moves,IMark.moves,hu,show 0 < v by omega,show u ≤ n by omega,
      show v ≤ n by omega,divisions,Free,eq_comm]
    <;> grind
  have correct (n : Nat) : a ≤ n → (f n = 0 ↔ P n) := by
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro hn
      by_cases lt : n < 3*a
      · simp [inner n hn lt,early _ lt]
      rw [eq n (by omega),h.law n (by omega)]
      by_cases b : B n
      · simp [b]
      simpa [b] using vanish n (by omega) ih
  refine ⟨f,⟨?_,inner,?_,?_⟩,correct⟩
  · intro n hn
    simpa [hn] using write_eq u v a B n
  · intro n hn no
    rw [eq n hn,ite_eq_right no]
  · intro n b
    have hn := late n b
    exact ⟨hn,(eq n hn).trans (ite_eq_left b),
      (vanish n hn (fun m _ => correct m)).mpr (h.effective _ b).2⟩

private theorem decode {h : Nat → Nat} (p : Primitive h) (hK : 0 < K)
    (s : Nat → Prop) (i j : Nat) :
    Rays (selected (fun m => K*h m) s) (3^j*(K*h i)) ↔ s i := by
  constructor
  · rintro ⟨m,l,⟨w,sw,rfl⟩,e⟩
    have := p.distinct i w (unique_part hK (p.free _) (p.free _) ⟨j,rfl⟩ ⟨l,e⟩)
    rwa [this]
  · exact fun y => ⟨_,j,⟨i,y,rfl⟩,rfl⟩

private theorem minimum (h : ∀ i, 3*a+b ≤ d i)
    (p : Rays (selected d s) x) : 3*a+b ≤ x := by
  obtain ⟨m,j,⟨i,_,rfl⟩,rfl⟩ := p
  exact Nat.le_trans (h i) (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide)))

/-- Centres separated by 180, with the first one beyond the shared bridge. -/
def address14 (a i : Nat) := 15*(12*(a+i)+11)

/-- Centres separated by 90, with the first one beyond the shared bridge. -/
def address23 (a i : Nat) := 30*(3*(a+i)+1)

theorem encode14 (ha : 4 ≤ a) (s : Nat → Prop) :
    ∃ f, Encodes 1 4 a 6 2 (address14 a) s f := by
  let S := selected (address14 a) s
  have far (i : Nat) : 3*a+6 ≤ address14 a i := by unfold address14; omega
  have allowed : ∀ x, S x → x%180 = 165 := by
    rintro _ ⟨i,_,rfl⟩
    unfold address14
    omega
  have h := Four.rays allowed
  have form : Response 1 4 (Four.hit (Rays S)) (fun n => S (n+6)) := by
    have eq : Four.dropAt (Rays S) = fun n => S (n+6) := by
      funext n
      exact propext (Four.drops allowed n)
    rw [← eq]
    exact h.response
  have early (n : Nat) (lt : n < 3*a) : Four.hit (Rays S) n ↔ ordinary 1 n := by
    have none (y : Nat) (hy : y < 3*a+6) : ¬ Rays S y :=
      fun e => Nat.not_le_of_lt hy (minimum far e)
    simp [Four.hit,ordinary,Twice,none _ (by omega : (n+4)/2 < 3*a+6),
      none _ (by omega : n+2 < 3*a+6),none _ (by omega : n+1 < 3*a+6),
      none _ (by omega : n+6 < 3*a+6)]
  have late (n : Nat) (p : S (n+6)) : 3*a ≤ n := by
    obtain ⟨i,_,e⟩ := p
    have := far i
    omega
  obtain ⟨f,c,q⟩ := control (by decide) (by decide) ha form early late
  have prim : Primitive (fun i => 12*(a+i)+11) := by
    constructor <;> intros <;> omega
  refine ⟨f,c,?_,fun n hn m y => Four.no_five _ m ((q _ hn).mp y)⟩
  intro i j
  have big : address14 a i ≤ 3^j*address14 a i :=
    Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide))
  have := far i
  have res : (3^j*address14 a i-2)%5 = 3 := by
    have d : 5 ∣ 3^j*address14 a i := Nat.dvd_mul_left_of_dvd
      (by unfold address14; omega) _
    omega
  rw [q _ (by omega)]
  simp only [Four.hit,res,Nat.sub_add_cancel (by omega : 2 ≤ 3^j*address14 a i)]
  have result : Rays S (3^j*address14 a i) ↔ s i :=
    decode prim (by decide : 0 < 15) s i j
  simp [result]

private theorem anti {m : Nat} (hm : m = 2 ∨ m = 8)
    (p : Rays (selected (address23 a) s) x)
    (q : Rays (selected (address23 a) s) (m*x)) : False := by
  obtain ⟨y,j,⟨i,_,rfl⟩,e⟩ := p
  obtain ⟨z,l,⟨w,_,rfl⟩,g⟩ := q
  have h : Ray (30*(m*(3*(a+i)+1))) (m*x) := by
    rw [e]
    exact ⟨j,by unfold address23; ac_rfl⟩
  have f : Ray (30*(3*(a+w)+1)) (m*x) := ⟨l,g⟩
  have ne : ¬ 3 ∣ m*(3*(a+i)+1) := by rcases hm with rfl|rfl <;> omega
  have := unique_part (by decide : 0 < 30) ne (by omega) h f
  rcases hm with rfl|rfl <;> omega

theorem encode23 (ha : 3 ≤ a) (s : Nat → Prop) :
    ∃ f, Encodes 2 3 a 3 1 (address23 a) s f := by
  let S := selected (address23 a) s
  have far (i : Nat) : 3*a+3 ≤ address23 a i := by unfold address23; omega
  have h : Triple.Family (Rays S) := by
    refine ⟨?_,fun _ => Rays.next,fun _ => anti (.inl rfl),fun _ => anti (.inr rfl)⟩
    rintro _ ⟨m,j,⟨i,_,rfl⟩,rfl⟩
    exact ⟨Nat.dvd_mul_left_of_dvd (by unfold address23; omega) _,
      Nat.le_trans (by unfold address23; omega : 30 ≤ address23 a i)
        (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide)))⟩
  have form : Response 2 3 (Triple.hit (Rays S)) (fun n => S (n+3)) := by
    have eq : Triple.dropAt (Rays S) = fun n => S (n+3) := by
      funext n
      apply propext
      refine ⟨Rays.origin,fun o => ⟨Rays.first o,?_⟩⟩
      intro e
      obtain ⟨i,_,he⟩ := o
      unfold address23 at he
      have := h.shape _ e
      omega
    rw [← eq]
    exact h.response
  have early (n : Nat) (lt : n < 3*a) : Triple.hit (Rays S) n ↔ ordinary 2 n := by
    have none (y : Nat) (hy : y < 3*a+3) : ¬ Rays S y :=
      fun e => Nat.not_le_of_lt hy (minimum far e)
    have right (y : Nat) (hy : y < 3*a+3) : ¬ Twice (Rays S) y := fun p => none _ (by omega) p.2
    have off : ¬ Triple.Quad (Rays S) (n-2) := fun p => none _ (by omega) p.2
    simp [Triple.hit,ordinary,off,right _ (by omega : n-1 < 3*a+3),
      right _ (by omega : n-3 < 3*a+3),right _ (by omega : n+2 < 3*a+3),
      none _ (by omega : n-2 < 3*a+3),none _ (by omega : n+3 < 3*a+3),
      none _ (by omega : n+1 < 3*a+3)]
  have late (n : Nat) (p : S (n+3)) : 3*a ≤ n := by
    obtain ⟨i,_,e⟩ := p
    have := far i
    omega
  obtain ⟨f,c,q⟩ := control (by decide) (by decide) ha form early late
  have prim : Primitive (fun i => 3*(a+i)+1) := by
    constructor <;> intros <;> omega
  refine ⟨f,c,?_,fun n hn m y => Triple.no_five _ m ((q _ hn).mp y)⟩
  intro i j
  have big : address23 a i ≤ 3^j*address23 a i :=
    Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide))
  have := far i
  have res : (3^j*address23 a i-1)%5 = 4 := by
    have d : 5 ∣ 3^j*address23 a i := Nat.dvd_mul_left_of_dvd
      (by unfold address23; omega) _
    omega
  rw [q _ (by omega)]
  simp only [Triple.hit,res,Nat.sub_add_cancel (by omega : 1 ≤ 3^j*address23 a i)]
  have result : Rays S (3^j*address23 a i) ↔ s i :=
    decode prim (by decide : 0 < 30) s i j
  simp [result]

/-- Extend a finite string by an infinite suffix of zeros. -/
def bits {k : Nat} (x : Fin k → Bool) (n : Nat) : Prop :=
  ∃ h : n < k, x ⟨n,h⟩ = true

/-- A single common cutoff works for every one of the 2^k input strings. -/
def Book (u v a b e : Nat) (d : Nat → Nat) (k : Nat) : Prop :=
  ∃ F : (Fin k → Bool) → Nat → Nat,
    (∀ x, Encodes u v a b e d (bits x) (F x) ∧ SelfTail u v (3*a+d k+1) (F x)) ∧
    ∀ x y, (∃ N, ∀ n, N ≤ n → ((F x n = 0) ↔ (F y n = 0))) → x = y

private theorem assemble (pos : ∀ i, 0 < d i) (mono : ∀ i j, i ≤ j → d i ≤ d j)
    (all : ∀ s, ∃ f, Encodes u v a b e d s f) (k : Nat) : Book u v a b e d k := by
  let F (x : Fin k → Bool) := Classical.choose (all (bits x))
  have get (x : Fin k → Bool) : Encodes u v a b e d (bits x) (F x) :=
    Classical.choose_spec (all (bits x))
  refine ⟨F,fun x => ⟨get x,(get x).tail (fun i hi => ?_) mono⟩,?_⟩
  · rintro ⟨_,_⟩
    omega
  · intro x y he
    have eq := (get x).recover (get y) pos he
    funext i
    have read (z : Fin k → Bool) : bits z i.val ↔ z i = true :=
      ⟨fun h => by obtain ⟨_,e⟩ := h; exact e,fun p => ⟨i.isLt,p⟩⟩
    have : x i = true ↔ y i = true := by rw [← read,← read,eq]
    cases hx : x i <;> cases hy : y i <;> simp_all

theorem book14 (ha : 4 ≤ a) (k : Nat) : Book 1 4 a 6 2 (address14 a) k :=
  assemble (by unfold address14; intros; omega) (by unfold address14; intros; omega)
    (encode14 ha) k

theorem book23 (ha : 3 ≤ a) (k : Nat) : Book 2 3 a 3 1 (address23 a) k :=
  assemble (by unfold address23; intros; omega) (by unfold address23; intros; omega)
    (encode23 ha) k

end IMark.Long.SparseWaves.Code
