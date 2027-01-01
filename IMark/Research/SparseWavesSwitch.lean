import IMark.Research.SparseWavesResults

/-!
# One arbitrarily late change after a common restart

Both sequences match the genuine game below a and share the same
binary values through 3a−1. After that they use their own smaller
values for all moves. The only prescribed change at or after 3a is
one effective replacement of zero by one in the second sequence.
This comparison is distinct from the paper's guesses with common
external division values.
-/

namespace IMark.Long.SparseWaves

variable {u v a t d x r : Nat} {f g : Nat → Nat} {Z B : Nat → Prop}

structure Switch (u v a t : Nat) (f g : Nat → Nat) : Prop where
  original : ∀ n, n < a → f n = value u v n
  binary : ∀ n, a ≤ n → n < 3*a → f n ≤ 1
  allowed : 3*a ≤ t
  equal : ∀ n, n < t → g n = f n
  baseline : SelfTail u v (3*a) f
  modified : SelfTail u v (t+1) g
  ordinary : ∀ n, a ≤ n → (f n = 0 ↔ SparseWaves.ordinary u n)
  flip : f t = 0 ∧ g t = 1 ∧ mex ((moves u v t).map g) = 0

theorem switch_exists (hu : 0 < u) (hv : u < v) (ha : v ≤ a) (ht : 3*a ≤ t)
    (base : Response u v (ordinary u) (fun _ => False))
    (h : Response u v Z B) (alone : ∀ x, B x → x = t) (inject : B t)
    (old : ∀ n, n < t → (Z n ↔ ordinary u n)) (expected : ordinary u t) :
    ∃ f g, Switch u v a t f g ∧ ∀ n, a ≤ n → (g n = 0 ↔ Z n) := by
  obtain ⟨f,o,b,q,hf⟩ := base.restart_exists hu hv a (3*a) (by omega)
    (by omega) (fun _ _ p => p)
  let seed := fun n => if n = t then 1 else f n
  let g := restart u v (t+1) seed
  have shared (n : Nat) (hn : n < t) : g n = f n := by
    unfold g
    rw [restart,ite_eq_left (by omega)]
    exact ite_eq_right (by omega)
  have z := (hf t (by omega)).mpr expected
  have one : g t = 1 := by
    unfold g
    rw [restart,ite_eq_left (by omega)]
    simp [seed]
  have zero : mex ((moves u v t).map g) = 0 := by
    have eq : (moves u v t).map g = (moves u v t).map f := by
      apply List.map_congr_left
      intro x hx
      exact shared _ (smaller hx)
    rw [eq,← q t ht,z]
  refine ⟨f,g,⟨o,b,ht,shared,q,restart_tail _ _ _ _,hf,z,one,zero⟩,?_⟩
  apply h.restart_valid hu hv a (t+1) (by omega) (by omega)
    (fun n hn p => by have := alone n p; omega) seed
  intro n hn hi
  by_cases eq : n = t
  · subst n
    simp [seed,h.law _ (by omega : v ≤ t),inject]
  rw [old _ (by omega)]
  exact (show seed n = f n from ite_eq_right eq) ▸ hf n hn

private theorem asRays (d : Nat) : Ray d = Rays (fun y => y = d) := by
  funext x
  apply propext
  constructor
  · rintro ⟨i,e⟩
    exact ⟨d,i,rfl,e⟩
  · rintro ⟨y,i,rfl,e⟩
    exact ⟨i,e⟩

private theorem initial (e : Ray d x) : d ≤ x := by
  obtain ⟨i,rfl⟩ := e
  exact Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide))

private theorem distinct_scale {m : Nat} (hd : 0 < d) (hm : m = 2 ∨ m = 8)
    (e : Ray d x) (b : Ray d (m*x)) : False := by
  have a : Ray (d*m) (m*x) := by
    obtain ⟨i,rfl⟩ := e
    exact ⟨i,by ac_rfl⟩
  have ne : ¬ 3 ∣ m := by omega
  have one : Ray (d*1) (m*x) := by simpa using b
  have := unique_part hd ne (by decide) a one
  omega

namespace Four

private theorem pure : Response 1 4 (ordinary 1) (fun _ => False) := by
  have a : Family (fun _ => False) := ⟨fun _ h => False.elim h,fun _ h => h⟩
  have e : hit (fun _ => False) = ordinary 1 := by
    funext n
    simp [hit,ordinary,Twice]
  have p : dropAt (fun _ => False) = fun _ => False := by
    funext n
    simp [dropAt,Birth]
  rw [← p,← e]
  exact a.response

theorem single (ha : 4 ≤ a) (hd : d%180 = 165) (ht : 3*a ≤ d-6) :
    ∃ f g, Switch 1 4 a (d-6) f g ∧
      (∀ n, a ≤ n → (g n = 0 ↔ hit (Ray d) n)) ∧
      (∀ j : Nat, f (3^j*d-2) ≠ 0 ∧ g (3^j*d-2) = 0) ∧
      Loss (fun n => g n = 0) 2 := by
  have s : ∀ x, x = d → x%180 = 165 := by rintro _ rfl; exact hd
  have h : Family (Ray d) := by rw [asRays]; exact rays s
  have eq (x : Nat) : dropAt (Ray d) x ↔ x = d-6 := by
    rw [asRays,drops s]
    omega
  have before (n : Nat) (hn : n < d-6) : hit (Ray d) n ↔ ordinary 1 n := by
    have none (y : Nat) (hy : y < d) : ¬ Ray d y := fun e => Nat.not_le_of_lt hy (initial e)
    simp [hit,ordinary,Twice,none _ (by omega : (n+4)/2 < d),none _ (by omega : n+2 < d),
      none _ (by omega : n+1 < d),none _ (by omega : n+6 < d)]
  obtain ⟨f,g,w,z⟩ := switch_exists (by decide) (by decide) ha ht pure h.response
    (fun x => (eq x).mp) ((eq _).mpr rfl) before (by unfold ordinary; omega)
  refine ⟨f,g,w,z,?_,?_⟩
  · intro j
    have e : Ray d (3^j*d) := ⟨j,rfl⟩
    have := h.support e
    have := initial e
    rw [ne_eq,w.ordinary _ (by omega),z _ (by omega)]
    refine ⟨?_,.inr (.inl ⟨by omega,by rwa [Nat.sub_add_cancel (by omega)]⟩)⟩
    unfold SparseWaves.ordinary
    omega
  · have a₁ := ray_rate (by omega : 0 < d) (by omega)
    have a₂ : Rate (Twice (Ray d)) 1 :=
      (ray_rate (by omega : 0 < 2*d) (by omega)).congr (fun _ => (ray_scale (by decide)).symm)
    exact (h.loss a₁ a₂).transfer z

end Four

namespace Triple

private theorem pure : Response 2 3 (ordinary 2) (fun _ => False) := by
  have a : Family (fun _ => False) :=
    ⟨fun _ h => False.elim h,fun _ h => h,fun _ h => False.elim h,fun _ h => False.elim h⟩
  have e : hit (fun _ => False) = ordinary 2 := by
    funext n
    simp [hit,ordinary,Twice,Quad]
  have p : dropAt (fun _ => False) = fun _ => False := by
    funext n
    simp [dropAt,Birth]
  rw [← p,← e]
  exact a.response

theorem single (ha : 3 ≤ a) (hd : d%90 = 30) (ht : 3*a ≤ d-3) :
    ∃ f g, Switch 2 3 a (d-3) f g ∧
      (∀ n, a ≤ n → (g n = 0 ↔ hit (Ray d) n)) ∧
      (∀ j : Nat, f (3^j*d-1) ≠ 0 ∧ g (3^j*d-1) = 0) ∧
      Loss (fun n => g n = 0) 3 := by
  have h : Family (Ray d) := by
    refine ⟨?_,?_,fun _ => distinct_scale (by omega) (.inl rfl),
      fun _ => distinct_scale (by omega) (.inr rfl)⟩
    · rintro _ ⟨i,rfl⟩
      exact ⟨Nat.dvd_mul_left_of_dvd (by omega) _,
        Nat.le_trans (by omega : 30 ≤ d) (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide)))⟩
    · rw [asRays]
      exact fun _ => Rays.next
  have eq (x : Nat) : dropAt (Ray d) x ↔ x = d-3 := by
    constructor
    · rw [asRays]
      intro p
      have : x+3 = d := Rays.origin (S := fun y => y = d) (n := x+3) p
      omega
    · intro e
      have xd : x+3 = d := by omega
      unfold dropAt Birth
      rw [xd]
      exact ⟨⟨0,by simp⟩,fun z => by have := initial z; omega⟩
  have before (n : Nat) (hn : n < d-3) : hit (Ray d) n ↔ ordinary 2 n := by
    have none (y : Nat) (hy : y < d) : ¬ Ray d y := fun e => Nat.not_le_of_lt hy (initial e)
    have right (y : Nat) (hy : y < d) : ¬ Twice (Ray d) y := fun e => none _ (by omega) e.2
    have off : ¬ Quad (Ray d) (n-2) := fun e => none _ (by omega) e.2
    simp [hit,ordinary,off,right _ (by omega : n-1 < d),right _ (by omega : n-3 < d),
      right _ (by omega : n+2 < d),none _ (by omega : n-2 < d),
      none _ (by omega : n+3 < d),none _ (by omega : n+1 < d)]
  obtain ⟨f,g,w,z⟩ := switch_exists (by decide) (by decide) ha ht pure h.response
    (fun x => (eq x).mp) ((eq _).mpr rfl) before (by unfold ordinary; omega)
  refine ⟨f,g,w,z,?_,?_⟩
  · intro j
    have e : Ray d (3^j*d) := ⟨j,rfl⟩
    have := h.shape _ e
    have := initial e
    rw [ne_eq,w.ordinary _ (by omega),z _ (by omega)]
    refine ⟨?_,.inr (.inr (.inr ⟨by omega,by rwa [Nat.sub_add_cancel (by omega)]⟩))⟩
    unfold SparseWaves.ordinary
    omega
  · have a₁ := ray_rate (by omega : 0 < d) (by omega)
    have a₂ : Rate (Twice (Ray d)) 1 :=
      (ray_rate (by omega : 0 < 2*d) (by omega)).congr (fun _ => (ray_scale (by decide)).symm)
    have a₃ : Rate (Terminal (Ray d)) 1 := by
      refine (ray_rate (by omega : 0 < 4*d) (by omega)).congr ?_
      intro x
      rw [← ray_scale (by decide : 0 < 4)]
      refine ⟨fun p => ⟨p,?_⟩,fun p => p.1⟩
      intro u
      have q : Ray (d*4) x := by rw [Nat.mul_comm]; exact (ray_scale (by decide)).mp p
      have h₀ : Ray (d*1) x := by simpa using u
      have := unique_part (by omega) (by decide) (by decide) q h₀
      omega
    exact (h.loss a₁ a₂ a₃).transfer z

end Triple

end IMark.Long.SparseWaves
