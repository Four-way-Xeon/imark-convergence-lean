import IMark.Research.OppositeLive

/-!
# A contradiction inside a closed collection of exceptional residues

Factor the step difference as 4^(b+1) d with 4 not dividing d.
Choose a large critical n=2t in the collection and consider the
odd unit 2·4^i·n+x. Its x-predecessor is nonzero by doubling.
Choose i=b or i=b+1 so that the y-predecessor is 4^(b+1) times
a unit congruent to two modulo four. It too is nonzero, forcing
the odd unit to be a zero, a contradiction.
-/

namespace IMark.Long.Opposite

variable {A x y k h b d n m : Nat} {P : Nat → Prop}

private theorem factor (a : Nat) (pos : 0 < a) :
    ∃ i t, ¬4 ∣ t ∧ a = 4^i*t := by
  induction a using Nat.strongRecOn with
  | ind a ih =>
    by_cases e : 4 ∣ a
    · obtain ⟨i,t,f,l⟩ := ih (a/4) (by omega) (by omega)
      exact ⟨i+1,t,f,by rw [Nat.pow_succ',Nat.mul_assoc,← l];omega⟩
    exact ⟨0,a,e,by simp⟩

private theorem position (g : Game A x y k h) (r M : Nat) (target : m=6 ∨ m=18) :
    ∃ n, M ≤ n ∧ n%h = r%h ∧ n%24 = m := by
  have := g.facts
  have inv : (h*h)%24=1 := by
    have table : ∀ i : Fin 24, i.val%2=1 → ¬3 ∣ i.val → (i.val*i.val)%24=1 :=
      by decide +kernel
    have eq := table ⟨h%24,by omega⟩ (by simp only;omega) (by simp only;omega)
    change (h%24*(h%24))%24 = 1 at eq
    rwa [Nat.mul_mod]
  let z := m+24-r%24
  let j := h*z+24*M
  have le : M ≤ h*j := Nat.le_trans (show M ≤ j by unfold j;omega)
    (Nat.le_mul_of_pos_left _ (by omega))
  refine ⟨r+h*j,by omega,by rw [Nat.add_mul_mod_self_left],?_⟩
  have a : (h*j)%24 = z%24 := by
    unfold j
    rw [Nat.mul_add,Nat.mul_left_comm h 24,Nat.add_mul_mod_self_left,← Nat.mul_assoc,
      Nat.mul_mod,inv,Nat.one_mul,Nat.mod_mod]
  rw [Nat.add_mod,a,Nat.add_mod_mod]
  unfold z
  omega

private theorem pick (g : Game A x y k h) (r M : Nat) (d4 : ¬4 ∣ d) :
    ∃ t, M ≤ t ∧ (2*t)%h = r%h ∧ (2*t)%12 = 6 ∧
      (d%2=1 → (t-d)%4 = 2 ∨ t < d) := by
  let v := if d%4=1 then 6 else 18
  obtain ⟨n,large,eq,phase⟩ := position g r (2*M) (m := v) (by unfold v;split <;> omega)
  unfold v at phase
  refine ⟨n/2,by omega,?_,?_,?_⟩
  · rw [show 2*(n/2)=n by split at phase <;> omega]
    exact eq
  · split at phase <;> omega
  split at phase <;> omega

private theorem conflict (c : Closed A x y k P) (g : Game A x y k h)
    (large : 3*cut A x y k ≤ n) (row : n%12=6) (live : P n)
    (i j : Nat) (eq : 2*(4^i*n)+x = 4^j*m+y)
    (size : startAt A x y k ≤ m) (par : m%4=2) : False := by
  have := g.facts
  have len : 4*y ≤ cut A x y k := by unfold cut;omega
  obtain ⟨z,e,d⟩ := c.even_powers g large row live i
  have l := Nat.le_mul_of_pos_left n (show 0 < 4^i from Nat.pow_pos (by decide))
  have no : ¬Z A x y (2*(4^i*n)) := fun bad => g.avoid (by omega) (.inl rfl) bad z
  have unit : ¬3 ∣ m := by
    intro dm
    have := Nat.dvd_mul_left_of_dvd dm (4^j)
    omega
  have win := c.odd g (by omega) (by omega) ((c.left _).mpr ((c.twice _).mpr e))
  rcases g.cause (by unfold cut at large;omega) (by omega) (by omega) win with l'|r
  · exact no (by simpa using l')
  rw [eq,Nat.add_sub_cancel] at r
  exact g.forbidden size unit par j r

theorem Closed.empty (c : Closed A x y k P) (g : Game A x y k h)
    (res : ∀ i j, i%h=j%h → P i → P j) (r : Nat) : ¬P r := by
  intro seed
  have := g.facts
  obtain ⟨b,d,d4,fac⟩ := factor ((y-x)/4) (by omega)
  have diff : 4^(b+1)*d + x = y := by
    rw [Nat.pow_succ',Nat.mul_assoc,← fac]
    omega
  obtain ⟨t,large,e,row,par⟩ := pick g r (3*cut A x y k+d) d4
  have live := res r (2*t) e.symm seed
  have nlarge : 3*cut A x y k ≤ 2*t := by omega
  unfold cut at large
  by_cases o : d%2=1
  · apply conflict c g nlarge row live b (b+1) (m := t-d) _ (by omega) (by have := par o;omega)
    have eq : 2*(4^b*(2*t)) = 4^(b+1)*t := by
      rw [Nat.pow_succ,Nat.mul_assoc,Nat.mul_left_comm 2 (4^b)]
      rw [show 2*(2*t)=4*t by omega]
    rw [eq,Nat.mul_sub_left_distrib]
    have le := Nat.mul_le_mul_left (4^(b+1)) (show d ≤ t by omega)
    omega
  apply conflict c g nlarge row live (b+1) (b+1) (m := 4*t-d) _ (by omega) (by omega)
  have eq : 2*(4^(b+1)*(2*t)) = 4^(b+1)*(4*t) := by
    rw [Nat.mul_left_comm 2 (4^(b+1)),show 2*(2*t)=4*t by omega]
  rw [eq,Nat.mul_sub_left_distrib]
  have le := Nat.mul_le_mul_left (4^(b+1)) (show d ≤ 4*t by omega)
  omega

end IMark.Long.Opposite
