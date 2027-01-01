import IMark.Research.RayBirthBalance
import IMark.Research.FirstWindow14
import IMark.Research.RankWeightExact
import IMark.Research.OutcomeTransport

/-!
# All extra losses project to odd marks

An intrinsic exception prevents a high-weight zone at a nearby
centre. An exact minimum then gives a bounded projection to a true
losing centre. Composing the old sixty-multiplier results with the
new rise certificate finishes the projection.
-/

namespace IMark.Long.Rank.Phase14.Exit

open OffsetGrid Waves14

def MapsTo (P Q : Nat → Prop) :=
  ∃ K : Nat, 0 < K ∧ ∀ x, K ≤ x → P x →
    ∃ y a b : Nat, Q y ∧ 0 < a ∧ a ≤ K ∧ 0 < b ∧ b ≤ K ∧
      a*x ≤ b*y+K ∧ b*y ≤ a*x+K

variable {P Q R : Nat → Prop}

theorem MapsTo.trans (f : MapsTo P Q) (g : MapsTo Q R) : MapsTo P R := by
  obtain ⟨D,d,f⟩ := f
  obtain ⟨E,e,g⟩ := g
  refine ⟨2*(D*E)+D+E,by omega,?_⟩
  intro x lo h
  obtain ⟨y,a,b,p,pa,ha,pb,hb,l,u⟩ := f x (by omega) h
  have high : E ≤ y := by
    apply Nat.le_of_not_gt
    intro bad
    have := Nat.mul_le_mul hb (Nat.le_of_lt bad)
    have := Nat.le_mul_of_pos_left x pa
    omega
  obtain ⟨z,c,t,q,pc,hc,pt,ht,l',u'⟩ := g y high p
  have ac := Nat.mul_le_mul ha hc
  have bt := Nat.mul_le_mul hb ht
  refine ⟨z,a*c,b*t,q,Nat.mul_pos pa pc,by omega,Nat.mul_pos pb pt,by omega,?_⟩
  have f₁ := Nat.mul_le_mul_left c l
  have f₂ := Nat.mul_le_mul_left c u
  have g₁ := Nat.mul_le_mul_left b l'
  have g₂ := Nat.mul_le_mul_left b u'
  rw [Nat.mul_add,Nat.mul_left_comm c a,Nat.mul_left_comm c b] at f₁ f₂
  rw [Nat.mul_add] at g₁ g₂
  have l₁ := Nat.mul_le_mul_left D hc
  rw [Nat.mul_comm D c] at l₁
  have l₂ := Nat.mul_le_mul_right E hb
  rw [Nat.mul_assoc a c,Nat.mul_assoc b t]
  omega

private theorem blocked_zone {n : Nat} (h : Zone (5*n) 12000)
    {x : Nat} (b : Bad x) (near : 5*n ≤ x+2 ∧ x ≤ 5*n+2) : False := by
  obtain ⟨z,r⟩ := b
  rcases r with r|r|r
  · have hi := h.high (5*n) (by omega) (by omega) rfl
    exact weight_pos.mp (by omega : 0 < weight 1 4 (5*n)) (by rwa [show 5*n=x by omega])
  · exact FirstEvent14.no_mirror (h.trim (by decide))
      (by rwa [show 5*n+2=x by omega])
  exact FirstEvent14.event_odd h (by rwa [show 5*n-2=x by omega]) (by omega)

theorem bad_centre : MapsTo Bad (fun m => Z (5*m)) := by
  refine ⟨120010,by decide,?_⟩
  intro x lo b
  let n := (x+2)/5
  have near : 5*n ≤ x+2 ∧ x ≤ 5*n+2 := by unfold n; omega
  have fail : ¬Zone (5*n) 12000 := fun h => blocked_zone h b near
  have low : ∃ y, 5*n ≤ y+60000 ∧ y ≤ 5*n+60000 ∧ y%5=0 ∧ weight 1 4 y < 12000 := by
    apply Classical.byContradiction
    intro no
    apply fail
    refine ⟨by omega,?_⟩
    intro y l u r
    exact Nat.le_of_not_gt fun w => no ⟨_,l,u,by omega,w⟩
  obtain ⟨y,l,u,r,w⟩ := low
  obtain ⟨i,j,m,t,z,eq,cost⟩ := minimum (Or.inl ⟨rfl,rfl⟩ : Star 1 4)
    (n := y) (Or.inl (by omega))
  let d := 2^i*3^j
  have pos : 0 < d := Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))
  have bound : d ≤ 24000 ∧ t ≤ 12000 := by
    unfold d
    rw [Nat.mul_add] at cost
    omega
  have dm : 5 ∣ m := by
    have cp : Nat.Coprime 5 (2^i*3^j) :=
      (Nat.Coprime.pow_right i (by decide : Nat.Coprime 5 2)).mul_right
        (Nat.Coprime.pow_right j (by decide : Nat.Coprime 5 3))
    apply cp.dvd_of_dvd_mul_left
    rw [Nat.mul_assoc]
    omega
  obtain ⟨k,rfl⟩ := dm
  rw [←Nat.mul_assoc (2^i) (3^j),←Nat.mul_assoc _ 5] at eq
  refine ⟨k,1,d*5,z,by decide,by decide,by omega,by omega,?_⟩
  change d*5*k+t*5=y at eq
  omega

private theorem thirty : MapsTo (fun m => Z (5*m)) (fun m => Z (30*m)) := by
  refine ⟨15552,by decide,?_⟩
  intro x lo p
  obtain ⟨r,m,_,cap,l,u,⟨k,rfl⟩,z⟩ := Train.six_short14 lo p
  have pos : 0 < Train.scale r := Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))
  have a := (Nat.div_lt_iff_lt_mul pos).mp (Nat.lt_succ_of_le l)
  rw [Nat.succ_mul,Nat.add_mul,Nat.mul_comm (6*k),←Nat.mul_assoc] at a
  have b := Nat.mul_le_mul_left (Train.scale r) u
  rw [Nat.mul_add,←Nat.mul_assoc] at b
  have := Nat.mul_div_le x (Train.scale r)
  rw [←Nat.mul_assoc] at z
  exact ⟨k,1,Train.scale r*6,z,by decide,by decide,by omega,by omega,by omega,by omega⟩

private theorem sixty : MapsTo (fun m => Z (30*m)) (fun m => Z (60*m)) := by
  refine ⟨9504,by decide,?_⟩
  intro x lo p
  obtain ⟨d,y,pos,cap,z,l,u⟩ := Train.sixty_of_thirty (Or.inl ⟨rfl,rfl⟩) lo p
  exact ⟨y,3,d,z,by decide,by decide,pos,by omega,by omega,by omega⟩

private theorem to_rise : MapsTo (fun m => Z (60*m)) Rise := by
  refine ⟨4320,by decide,?_⟩
  intro x lo p
  obtain ⟨y,q,_,_,s,mem,l,u⟩ := centre_rise (by omega) p
  have := slope_range mem
  rw [←Nat.mul_assoc] at l u
  exact ⟨y,s*60,18,q,by omega,by omega,by decide,by decide,by omega,by omega⟩

theorem bad_rise : MapsTo Bad Rise := ((bad_centre.trans thirty).trans sixty).trans to_rise

theorem extra_marked : MapsTo (OutcomeLoss.extra 1 4) Marked := by
  obtain ⟨K,pos,f⟩ := bad_rise
  refine ⟨K,pos,?_⟩
  rintro x lo ⟨no,z⟩
  by_cases r : x%10=3
  · exact ⟨x,1,1,⟨r,z⟩,by decide,pos,by decide,pos,by omega,by omega⟩
  unfold Matching.Ideal at no
  obtain ⟨y,a,b,q,h⟩ := f x lo ⟨z,by omega⟩
  exact ⟨y,a,b,⟨q.1,q.2.1⟩,h⟩

end IMark.Long.Rank.Phase14.Exit
