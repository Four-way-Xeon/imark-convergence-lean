import IMark.Research.IntervalMatch

/-!
# Following a prediction through a block

At a fixed phase the next visit is t heaps later. A division move
can obstruct the layer under study only when the layer is zero.
That obstruction then gives a match immediately after it.
-/

namespace IMark.Driven.IntervalSteps.Clock

variable {R : Rules} {t d i n m j g k a b u : Nat} {f : Nat → Nat}

theorem stride (c : Clock R t d) (h : Layer R f a b j)
    {s r v : Nat} (high : b ≤ n) (eq : f n=j) (lo : s ≤ n)
    (init : (n-s)%t=r) (le : n≤v) (endp : (v-s)%t=r)
    (cap : v+1 ≤ u)
    (good : ∀ m, n<m → m≤v → (m-s)%t=r → j ≤ R.value m ∧
      (j ∈ R.inputs m → j=0 ∧ R.value (m+1)=0)) :
    Hit R f b u j ∨ f v=j := by
  have ht := c.size
  induction v using Nat.strongRecOn with
  | ind v ih =>
    by_cases e : v=n
    · exact .inr (e ▸ eq)
    have gap : n+t ≤ v := by
      by_cases s' : v<n+t
      · exact False.elim (phase_ne (by omega : n-s<v-s) (by omega) (init.trans endp.symm))
      omega
    have last : (v-t-s)%t=r := by
      rw [← Nat.add_mod_right (v-t-s) t, show v-t-s+t=v-s by omega,endp]
    rcases ih (v-t) (by omega) (by omega) last (by omega)
        (fun m l r' => good m l (by omega)) with p|p
    · exact .inl p
    obtain ⟨tr,gate⟩ := good v (by omega) (by omega) endp
    exact c.advance_or_hit h (by omega) p (by omega) cap tr gate

theorem before (c : Clock R t d) (i : Nat) : Before R t d i :=
  fun k _ => c.pattern k

theorem div_alpha (d i : Nat) : d ∣ alpha d i := by
  cases i with
  | zero => exact Nat.dvd_refl _
  | succ i => rw [alpha];exact Nat.dvd_mul_right _ _

theorem div_beta (t d i : Nat) : d ∣ beta t d i := by
  cases i <;> rw [beta] <;> exact Nat.dvd_mul_right _ _

theorem bare (c : Clock R t d) (div : d ∣ n) (p : 0<g) (sm : g≤t) :
    j ∉ R.inputs (n+g) := by
  intro mem
  obtain ⟨q,_,eq,_⟩ := c.input_iff.mp mem
  have step : d ∣ n+g := by rw [eq];exact Nat.dvd_mul_right _ _
  have := Nat.le_of_dvd p ((Nat.dvd_add_iff_right div).mpr step)
  have := c.large
  omega

theorem left_gate (c : Clock R t d) (l : start t d i ≤ m) (r : m<alpha d i)
    (ph : (m-start t d i)%t=g) (gt : j<g) (mem : j ∈ R.inputs m) :
    j=0 ∧ R.value (m+1)=0 := by
  have ht := c.size
  have sm := Nat.mod_lt (m-start t d i) (by omega : 0<t)
  have full : g+1=t := by
    rcases c.left_input (c.before i) l r mem with z|z
    · omega
    by_cases lt : g+1<t
    · rw [ph,Nat.mod_eq_of_lt lt] at z;omega
    omega
  have z : j=0 := by
    rcases c.left_input (c.before i) l r mem with z|z
    · omega
    rw [ph,full,Nat.mod_self] at z;exact z
  have eq : (m+1-start t d i)%t=0 := by
    rw [show m+1-start t d i=m-start t d i+1 by omega,← Nat.mod_add_mod,
      ph,full,Nat.mod_self]
  have lt : m+1<alpha d i := by
    by_cases e : m+1=alpha d i
    · rw [e,c.left_end] at eq;contradiction
    omega
  exact ⟨z,((c.pattern i).left _ (by omega) lt).trans eq⟩

theorem right_gate (c : Clock R t d) (l : alpha d (i+1)<m) (r : m<beta t d (i+1))
    (ph : (m-alpha d (i+1))%t=g-1) (gt : j<g) (sm : g<t)
    (mem : j ∈ R.inputs m) :
    j=0 ∧ R.value (m+1)=0 := by
  have ht := c.size
  have hd := c.large
  have eq : j=swap t g := by
    rcases c.right_input (c.pattern i) l r mem with z|z
    · omega
    rw [ph,show g-1+1=g by omega,Nat.mod_eq_of_lt sm] at z
    exact z
  have z : j=0 := by unfold swap at eq;repeat' first | omega | split at eq
  have lt : m+1<beta t d (i+1) := by
    by_cases e : m+1=beta t d (i+1)
    · obtain ⟨q,_,v,_⟩ := c.input_iff.mp mem
      have dv : d ∣ m := by rw [v];exact Nat.dvd_mul_right _ _
      have e1 : d ∣ m+1 := e.symm ▸ div_beta t d (i+1)
      have := Nat.le_of_dvd (by decide : 0<1) ((Nat.dvd_add_iff_right dv).mpr e1)
      omega
    omega
  refine ⟨z,?_⟩
  rw [(c.pattern (i+1)).right _ (by omega) lt,show m+1-alpha d (i+1)=m-alpha d (i+1)+1 by omega,
    ← Nat.mod_add_mod,ph,show g-1+1=g by omega,Nat.mod_eq_of_lt sm,← eq,z]

theorem right_score (gt : j<g) (sm : g<t) : j ≤ swap t (g-1) := by
  unfold swap
  repeat' first | omega | split

theorem left_last (c : Clock R t d) (i : Nat) (pos : 0<g) (sm : g<t) :
    (alpha d i+g-(t+1)-start t d i)%t=g := by
  have := c.widthA i
  refine Eq.trans (b := g%t) ?_ (Nat.mod_eq_of_lt sm)
  apply cancel (k := t+1)
  rw [show alpha d i+g-(t+1)-start t d i+(t+1)=alpha d i-start t d i+g by omega,
    ← Nat.mod_add_mod,c.left_end,show g+(t+1)=1+g+t by omega,Nat.add_mod_right]

theorem right_last (c : Clock R t d) (i : Nat) (pos : 0<g) (sm : g<t) :
    (beta t d i+g-t-alpha d i)%t=g-1 := by
  have := c.widthB i
  refine Eq.trans (b := (g-1)%t) ?_ (Nat.mod_eq_of_lt (by omega))
  apply cancel (k := t)
  rw [show beta t d i+g-t-alpha d i+t=beta t d i-alpha d i+g by omega,
    ← Nat.mod_add_mod,c.right_end, show g-1+t=t-1+g by omega]

end IMark.Driven.IntervalSteps.Clock
