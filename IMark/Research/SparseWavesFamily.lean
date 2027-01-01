import IMark.Research.SparseWavesLoss

/-!
# Choosing the centres explicitly

Use k unrelated rays in the first construction. For the second,
take a chain of k rays with successive ratio four, and optionally a
second chain consisting of the single ray starting at 210. All
primitive factors are congruent to one modulo three. This excludes
ratios two and eight even after any further triplings.
-/

namespace IMark.Long.SparseWaves

variable {x y i j k r s : Nat}

namespace Four

def factor (i : Nat) := 12*i+11
abbrev centres (k : Nat) := Bundle 15 factor k

theorem primitive : Primitive factor := by
  constructor <;> unfold factor <;> intros <;> omega

theorem allowed (k : Nat) : ∀ x, Origins 15 factor k x → x%180 = 165 := by
  rintro x ⟨i,_,rfl⟩
  unfold factor
  omega

theorem loss (k : Nat) : Loss (hit (centres k)) (2*k) :=
  (rays (allowed k)).loss (bundle_rate (by decide) (by decide) primitive k)
    ((bundle_rate (K := 2*15) (by decide) (by decide) primitive k).congr
      fun _ => twice_bundle.symm)

end Four

namespace Triple

def power (i : Nat) := 4^i

theorem power_mod (i : Nat) : power i % 3 = 1 := by
  unfold power
  induction i with
  | zero => decide
  | succ i ih => rw [Nat.pow_succ]; omega

theorem primitive : Primitive power := by
  refine ⟨fun _ => Nat.pow_pos (by decide),fun i => by have := power_mod i; omega,?_⟩
  intro i j e
  unfold power at e
  exact Nat.le_antisymm
    ((Nat.pow_le_pow_iff_right (by decide : 1 < 4)).mp (Nat.le_of_eq e))
    ((Nat.pow_le_pow_iff_right (by decide : 1 < 4)).mp (Nat.le_of_eq e.symm))

/-- The optional extra origin is 30·7. -/
def starts (k : Nat) (b : Bool) (x : Nat) :=
  Origins 30 power k x ∨ (b = true ∧ x = 30*7)

abbrev centres (k : Nat) (b : Bool) := Rays (starts k b)

variable {b : Bool}

theorem describe (k : Nat) (b : Bool) (x : Nat) :
    centres k b x ↔ Bundle 30 power k x ∨ b = true ∧ Ray (30*7) x := by
  constructor
  · rintro ⟨m,j,(o|⟨e,rfl⟩),z⟩
    · exact .inl ⟨m,j,o,z⟩
    exact .inr ⟨e,j,z⟩
  · rintro (⟨m,j,o,z⟩|⟨e,j,z⟩)
    · exact ⟨m,j,.inl o,z⟩
    exact ⟨_,j,.inr ⟨e,rfl⟩,z⟩

private theorem source (e : starts k b x) :
    ∃ t, t%3=1 ∧ x=30*t := by
  rcases e with ⟨i,_,rfl⟩|⟨_,rfl⟩
  · exact ⟨_,power_mod i,rfl⟩
  exact ⟨7,rfl,rfl⟩

private theorem repr (e : centres k b x) :
    ∃ t, t%3=1 ∧ Ray (30*t) x := by
  obtain ⟨m,j,h,p⟩ := e
  obtain ⟨t,ht,rfl⟩ := source h
  exact ⟨t,ht,j,p⟩

private theorem scale {d : Nat} (p : Ray (30*r) x) : Ray (30*(d*r)) (d*x) := by
  obtain ⟨j,rfl⟩ := p
  exact ⟨j,by ac_rfl⟩

private theorem off {d : Nat} (hd : d = 2 ∨ d = 8)
    (e : centres k b x) (f : centres k b (d*x)) : False := by
  obtain ⟨r,hr,a⟩ := repr e
  obtain ⟨s,hs,c⟩ := repr f
  have ne : ¬ 3 ∣ d*r := by rcases hd with rfl|rfl <;> omega
  have := unique_part (by decide : 0 < 30) ne (by omega) (scale a) c
  rcases hd with rfl|rfl <;> omega

theorem family (k : Nat) (b : Bool) : Family (centres k b) := by
  refine ⟨?_,fun _ e => Rays.next e,fun _ => off (.inl rfl),fun _ => off (.inr rfl)⟩
  intro x e
  obtain ⟨r,hr,j,rfl⟩ := repr e
  exact ⟨Nat.dvd_mul_left_of_dvd (Nat.dvd_mul_right _ _) _,
    Nat.le_trans (by omega : 30 ≤ 30*r) (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide)))⟩

theorem drops (k : Nat) (b : Bool) (x : Nat) :
    dropAt (centres k b) x ↔ starts k b (x+3) := by
  refine ⟨Rays.origin,fun h => ⟨Rays.first h,?_⟩⟩
  intro e
  obtain ⟨t,ht,o⟩ := source h
  have := (family k b).shape _ e
  omega

private theorem seven (i : Nat) : power i ≠ 7 := by
  unfold power
  cases i with
  | zero => decide
  | succ i => rw [Nat.pow_succ]; omega

private theorem rare (i : Nat) : power i ≠ 4*7 := by
  cases i with
  | zero => decide
  | succ i =>
    intro e
    unfold power at e
    rw [Nat.pow_succ'] at e
    exact seven i (Nat.eq_of_mul_eq_mul_left (by decide : 0 < 4) e)

private theorem disjoint {K : Nat} (hk : 0 < K) (a : Bundle K power k x)
    (c : Ray (K*7) x) : False := by
  obtain ⟨i,_,p⟩ := bundle_iff.mp a
  exact seven i (unique_part hk (primitive.free i) (by decide) p c)

theorem rate (k : Nat) (b : Bool) :
    Rate (centres k b) (k+b.toNat) := by
  have h := bundle_rate (K := 30) (by decide) (by decide) primitive k
  cases b with
  | false => exact h.congr (fun x => by simp [describe])
  | true =>
    have a := ray_rate (by decide : 0 < 30*7) (by decide)
    exact (h.union a (fun _ => disjoint (by decide))).congr (fun x => by simp [describe])

theorem rateB (k : Nat) (b : Bool) :
    Rate (Twice (centres k b)) (k+b.toNat) := by
  have h := bundle_rate (K := 2*30) (by decide) (by decide) primitive k
  cases b with
  | false => exact h.congr (fun x => by rw [← twice_bundle]; simp [Twice,describe])
  | true =>
    have a := ray_rate (by decide : 0 < 2*30*7) (by decide)
    refine (h.union a (fun _ => disjoint (by decide))).congr ?_
    intro x
    rw [← twice_bundle,Nat.mul_assoc,← ray_scale (by decide : 0 < 2),Twice,Twice,describe]
    grind

private theorem comparePower (a : Ray (30*power i) x) (c : Ray (30*power j) x) :
    i = j := primitive.distinct i j (unique_part (by decide) (primitive.free _) (primitive.free _) a c)

private theorem never_seven (p : Ray (30*power i) x) (q : Ray (30*7) x) :
    False := seven i (unique_part (by decide) (primitive.free _) (by decide) p q)

private theorem never_rare (p : Ray (30*power i) x) (q : Ray (30*(4*7)) x) :
    False := rare i (unique_part (by decide) (primitive.free _) (by decide) p q)

private theorem jump (p : Ray (30*power i) x) :
    Ray (30*power (i+1)) (4*x) := by
  rw [show power (i+1) = 4*power i by unfold power; rw [Nat.pow_succ']]
  exact scale p

theorem terminal_iff (hk : 0 < k) (b : Bool) (x : Nat) :
    Terminal (centres k b) x ↔
      Ray (30*power k) x ∨ b = true ∧ Ray (30*(4*7)) x := by
  constructor
  · rintro ⟨⟨d,u⟩,v⟩
    have ex := Nat.mul_div_cancel' d
    rcases (describe k b _).mp u with e|⟨e,p⟩
    · obtain ⟨i,l,q⟩ := bundle_iff.mp e
      have next := jump q
      rw [ex] at next
      by_cases fin : i+1 = k
      · exact .inl (fin ▸ next)
      exact False.elim (v ((describe k b x).mpr (.inl
        (bundle_iff.mpr ⟨i+1,by omega,next⟩))))
    · exact .inr ⟨e,by simpa only [ex] using scale (d := 4) p⟩
  · rintro (a|⟨e,p⟩)
    · have q := a
      rw [show power k = 4*power (k-1) by
        unfold power
        have eq : 4^((k-1)+1) = 4*4^(k-1) := Nat.pow_succ'
        rwa [Nat.sub_add_cancel hk] at eq,
        Nat.mul_left_comm 30 4,← ray_scale (by decide : 0 < 4)] at q
      refine ⟨⟨q.1,(describe k b _).mpr (.inl (bundle_iff.mpr
        ⟨k-1,by omega,q.2⟩))⟩,?_⟩
      intro w
      rcases (describe k b x).mp w with h|⟨_,v⟩
      · obtain ⟨i,l,z⟩ := bundle_iff.mp h
        have := comparePower a z
        omega
      exact never_seven a v
    · have q := p
      rw [Nat.mul_left_comm 30 4,← ray_scale (by decide : 0 < 4)] at q
      refine ⟨⟨q.1,(describe k b _).mpr (.inr ⟨e,q.2⟩)⟩,?_⟩
      intro w
      rcases (describe k b x).mp w with h|⟨_,v⟩
      · obtain ⟨i,_,z⟩ := bundle_iff.mp h
        exact never_rare z p
      have := unique_part (by decide : 0 < 30) (by decide) (by decide) p v
      omega

theorem rateTerminal (hk : 0 < k) (b : Bool) :
    Rate (Terminal (centres k b)) (1+b.toNat) := by
  have a := ray_rate (Nat.mul_pos (by decide : 0 < 30) (primitive.positive k))
    (Nat.dvd_mul_right_of_dvd (by decide : 15 ∣ 30) _)
  cases b with
  | false => exact a.congr (fun x => by rw [terminal_iff hk]; simp)
  | true =>
    have q := ray_rate (by decide : 0 < 30*(4*7)) (by decide)
    exact (a.union q (fun _ => never_rare)).congr (fun x => by rw [terminal_iff hk]; simp)

/-- A chain contributes two losses per event and one at its end.
Adding the isolated ray contributes exactly three more. -/
theorem loss (hk : 0 < k) (b : Bool) :
    Loss (hit (centres k b)) (2*k+1+3*b.toNat) := by
  have := (family k b).loss (rate k b) (rateB k b) (rateTerminal hk b)
  rwa [show 2*k+1+3*b.toNat = 2*(k+b.toNat)+(1+b.toNat) by omega]

end Triple

end IMark.Long.SparseWaves
