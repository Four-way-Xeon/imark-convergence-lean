import IMark.Research.InverseTail14Book

/-!
# Rigidity of the ordinary tail in the first inverse game

A loss five heaps to the left of a centre forces an unbounded chain
of losses at offsets 2 modulo 5, avoiding 2 modulo 30. After the first
step the exponent pair changes by at most two in each direction.
In particular it suffices to inspect these residues in one finite
multiplicative band, provided the test extends over every row.
-/

namespace IMark.Long.Inverse.Tail14

open Quiet TailCheck

def Mark (X : Plane) (i j : Int) (t : Nat) :=
  7 ≤ t ∧ good (t%30) = true ∧ X i j t = true

def Gap (X : Plane) (N : Nat) :=
  ∀ i j t, N < t → t ≤ 9*N → ¬Mark X i j t

def OrdinaryTail (X : Plane) :=
  ∃ N, ∀ i j t, N ≤ t → X i j t = ordinary 1 t

variable {X : Plane} {i j : Int} {m r k t N : Nat}

theorem good_iff (t : Nat) :
    good (t%30) = true ↔ t%5 = 2 ∧ t%30 ≠ 2 := by
  simp only [good,decide_eq_true_eq]
  omega

theorem begin_chain_local (h : Patch 1 4 X i j 3 190) (a : X i j 5 = true) :
    ∃ x y t, (x-i).natAbs ≤ 3 ∧ (y-j).natAbs ≤ 3 ∧ t ≤ 145 ∧ Mark X x y t := by
  obtain ⟨x,y,t,dx,dy,_,lo,_,hi,g,b⟩ := initial X i j 0 h a
  exact ⟨x,y,t,dx,dy,hi,lo,g,b⟩

theorem begin_chain (h : Law 1 4 X) (a : X i j 5 = true) :
    ∃ x y t, (x-i).natAbs ≤ 3 ∧ (y-j).natAbs ≤ 3 ∧ t ≤ 145 ∧ Mark X x y t :=
  begin_chain_local (Patch.of_law h) a

private theorem cover (b : good (t%30) = true) :
    ∃ m r k, m ≠ 0 ∧ t = m*k+r ∧ Valid 1 4 (step m r) := by
  rw [good_iff] at b
  have choices : t%30 = 7 ∨ t%30 = 12 ∨ t%30 = 17 ∨ t%30 = 22 ∨ t%30 = 27 := by omega
  rcases choices with h|h|h|h|h
  · have d : t%90 = 7 ∨ t%90 = 37 ∨ t%90 = 67 := by omega
    rcases d with e|e|e
    · have pair : t%180 = 7 ∨ t%180 = 97 := by omega
      rcases pair with f|f
      · exact ⟨180,7,t/180,by decide,by omega,next7⟩
      exact ⟨180,97,t/180,by decide,by omega,next97⟩
    · exact ⟨90,37,t/90,by decide,by omega,next37⟩
    · exact ⟨90,67,t/90,by decide,by omega,next67⟩
  · have d : t%90 = 12 ∨ t%90 = 42 ∨ t%90 = 72 := by omega
    rcases d with e|e|e
    · have pair : t%180 = 12 ∨ t%180 = 102 := by omega
      rcases pair with f|f
      · exact ⟨180,12,t/180,by decide,by omega,next12⟩
      exact ⟨180,102,t/180,by decide,by omega,next102⟩
    · exact ⟨90,42,t/90,by decide,by omega,next42⟩
    · exact ⟨90,72,t/90,by decide,by omega,next72⟩
  · have d : t%90 = 17 ∨ t%90 = 47 ∨ t%90 = 77 := by omega
    rcases d with e|e|e
    · have pair : t%180 = 17 ∨ t%180 = 107 := by omega
      rcases pair with f|f
      · exact ⟨180,17,t/180,by decide,by omega,next17⟩
      exact ⟨180,107,t/180,by decide,by omega,next107⟩
    · exact ⟨90,47,t/90,by decide,by omega,next47⟩
    · have pair : t%180 = 77 ∨ t%180 = 167 := by omega
      rcases pair with f|f
      · exact ⟨180,77,t/180,by decide,by omega,next77⟩
      exact ⟨180,167,t/180,by decide,by omega,next167⟩
  · have d : t%90 = 22 ∨ t%90 = 52 ∨ t%90 = 82 := by omega
    rcases d with e|e|e
    · exact ⟨90,22,t/90,by decide,by omega,next22⟩
    · exact ⟨90,52,t/90,by decide,by omega,next52⟩
    · exact ⟨90,82,t/90,by decide,by omega,next82⟩
  · have d : t%90 = 27 ∨ t%90 = 57 ∨ t%90 = 87 := by omega
    rcases d with e|e|e
    · exact ⟨90,27,t/90,by decide,by omega,next27⟩
    · exact ⟨90,57,t/90,by decide,by omega,next57⟩
    · exact ⟨90,87,t/90,by decide,by omega,next87⟩

theorem advance_local (h : Patch 1 4 X i j 3 (9*t+45)) (a : Mark X i j t) :
    ∃ x y z, (x-i).natAbs ≤ 2 ∧ (y-j).natAbs ≤ 2 ∧ 2*i+3*j < 2*x+3*y ∧
      4*t ≤ 3*z ∧ z ≤ 9*t ∧ Mark X x y z := by
  obtain ⟨m,r,k,nz,rfl,proof⟩ := cover a.2.1
  have hyp : Patch 1 4 X i j 3 (9*(step m r).m*k+(step m r).last+45) := by
    change Patch 1 4 X i j 3 (9*m*k+9*r+45)
    rwa [Nat.mul_assoc,← Nat.mul_add]
  obtain ⟨x,y,z,dx,dy,rise,lo,lt,hi,g,b⟩ := proof X i j k hyp a.2.2
  change z ≤ 9*m*k+9*r at hi
  rw [Nat.mul_assoc] at hi
  exact ⟨x,y,z,dx,dy,rise nz,lt,by omega,lo,g,b⟩

theorem advance (h : Law 1 4 X) (a : Mark X i j t) :
    ∃ x y z, (x-i).natAbs ≤ 2 ∧ (y-j).natAbs ≤ 2 ∧ 2*i+3*j < 2*x+3*y ∧
      4*t ≤ 3*z ∧ z ≤ 9*t ∧ Mark X x y z :=
  advance_local (Patch.of_law h) a

private structure PathBound (i j : Int) (t : Nat) (x y : Int) (z d : Nat) : Prop where
  left : (x-i).natAbs ≤ 2*d
  down : (y-j).natAbs ≤ 2*d
  rise : 2*i+3*j+(d:Int) ≤ 2*x+3*y
  upper : z ≤ 9^d*t

private theorem PathBound.join {x y p q : Int} {z w d e : Nat}
    (a : PathBound i j t x y z d) (b : PathBound x y z p q w e) :
    PathBound i j t p q w (d+e) := by
  obtain ⟨ai,aj,ar,au⟩ := a
  obtain ⟨bi,bj,br,bu⟩ := b
  refine ⟨by omega,by omega,by omega,?_⟩
  rw [Nat.add_comm d e,Nat.pow_add,Nat.mul_assoc]
  exact Nat.le_trans bu (Nat.mul_le_mul_left _ au)

/-- Either cross N early or double the offset in three steps. -/
private theorem jump (h : Patch 1 4 X i j 7 (9*N+45)) (a : Mark X i j t) (le : t ≤ N) :
    ∃ x y z d, 1 ≤ d ∧ d ≤ 3 ∧ PathBound i j t x y z d ∧ z ≤ 9*N ∧
      (N < z ∨ 2*t ≤ z) ∧ Mark X x y z := by
  obtain ⟨r,s,b,br,bs,bw,bl,bu,hb⟩ :=
    advance_local (h.shrink (by omega) (by omega) (by omega)) a
  by_cases big : N < b
  · exact ⟨r,s,b,1,by decide,by decide,⟨br,bs,by omega,bu⟩,by omega,.inl big,hb⟩
  obtain ⟨p,q,c,cp,cq,cw,cl,cu,hc⟩ :=
    advance_local (h.shrink (by omega) (by omega) (by omega)) hb
  by_cases high : N < c
  · exact ⟨p,q,c,2,by decide,by decide,
      ⟨by omega,by omega,by omega,by change c ≤ 81*t; omega⟩,by omega,.inl high,hc⟩
  obtain ⟨x,y,z,zx,zy,zw,zl,zu,hz⟩ :=
    advance_local (h.shrink (by omega) (by omega) (by omega)) hc
  exact ⟨x,y,z,3,by decide,by decide,
    ⟨by omega,by omega,by omega,by change z ≤ 729*t; omega⟩,by omega,.inr (by omega),hz⟩

private theorem cross (h : Patch 1 4 X i j (6*k+3) (9*N+45)) (a : Mark X i j t) (le : t ≤ N) (cap : N < 2^k*t) :
    ∃ x y z d, 1 ≤ d ∧ d ≤ 3*k ∧ PathBound i j t x y z d ∧ N < z ∧ z ≤ 9*N ∧ Mark X x y z := by
  induction k generalizing i j t with
  | zero => simp [Nat.not_lt_of_ge le] at cap
  | succ k ih =>
    obtain ⟨x,y,z,d,pos,size,go,hi,e,b⟩ :=
      jump (h.shrink (by omega) (by omega) (by omega)) a le
    by_cases done : N < z
    · exact ⟨x,y,z,d,pos,by omega,go,done,hi,b⟩
    have lo := e.resolve_left done
    rw [Nat.pow_succ,Nat.mul_assoc] at cap
    have dx := go.left
    have dy := go.down
    have sub : Patch 1 4 X x y (6*k+3) (9*N+45) := h.shrink (by omega) (by omega) (by omega)
    obtain ⟨p,q,w,n,_,small,out,lt,top,c⟩ := ih sub b (by omega)
      (Nat.lt_of_lt_of_le cap (Nat.mul_le_mul_left _ lo))
    exact ⟨p,q,w,d+n,by omega,by omega,go.join out,lt,top,c⟩

/-- Beyond the seed, d counts steps. Both the displacement and the
number of steps needed to cross N have logarithmic upper bounds. -/
theorem directed_band_local (h : Patch 1 4 X i j (6*N.log2+12) (9*N+45)) (a : X i j 5 = true) (large : 145 ≤ N) :
    ∃ x y z d, d ≤ 3*(N.log2+1) ∧ (x-i).natAbs ≤ 3+2*d ∧
      (y-j).natAbs ≤ 3+2*d ∧ 2*i+3*j+(d:Int) ≤ 2*x+3*y+15 ∧
      z ≤ 9^d*145 ∧ N < z ∧ z ≤ 9*N ∧ Mark X x y z := by
  obtain ⟨r,s,t,dr,ds,hi,b⟩ :=
    begin_chain_local (h.shrink (by omega) (by omega) (by omega)) a
  have pos : 0 < t := Nat.lt_of_lt_of_le (by decide) b.1
  have cap : N < 2^(N.log2+1)*t :=
    Nat.lt_of_lt_of_le Nat.lt_log2_self (Nat.le_mul_of_pos_right _ pos)
  obtain ⟨x,y,z,d,_,size,⟨dx,dy,rise,top⟩,lt,upper,c⟩ :=
    cross (h.shrink (by omega) (by omega) (by omega)) b (by omega : t ≤ N) cap
  exact ⟨x,y,z,d,size,by omega,by omega,by omega,
    Nat.le_trans top (Nat.mul_le_mul_left _ hi),lt,upper,c⟩

theorem directed_band (h : Law 1 4 X) (a : X i j 5 = true) (large : 145 ≤ N) :
    ∃ x y z d, d ≤ 3*(N.log2+1) ∧ (x-i).natAbs ≤ 3+2*d ∧
      (y-j).natAbs ≤ 3+2*d ∧ 2*i+3*j+(d:Int) ≤ 2*x+3*y+15 ∧
      z ≤ 9^d*145 ∧ N < z ∧ z ≤ 9*N ∧ Mark X x y z :=
  directed_band_local (Patch.of_law h) a large

theorem band (h : Law 1 4 X) (a : X i j 5 = true) (large : 145 ≤ N) :
    ∃ x y z, (x-i).natAbs ≤ 6*N.log2+9 ∧ (y-j).natAbs ≤ 6*N.log2+9 ∧
      N < z ∧ z ≤ 9*N ∧ Mark X x y z := by
  obtain ⟨x,y,z,d,size,dx,dy,_,_,lt,hi,b⟩ := directed_band h a large
  exact ⟨x,y,z,by omega,by omega,lt,hi,b⟩

/-- Neither a fixed offset cutoff nor a fixed height cutoff can hide a seed. -/
theorem escape (h : Law 1 4 X) (a : X i j 5 = true) (L : Int) (N : Nat) :
    ∃ x y t, L ≤ 2*x+3*y ∧ N < t ∧ Mark X x y t := by
  let k := (L+15-(2*i+3*j)).toNat
  let B := max (max N 145) (9^k*145)
  have big : 145 ≤ B := by unfold B; omega
  obtain ⟨x,y,z,d,_,_,_,rise,top,lt,_,b⟩ := directed_band h a big
  have more : k < d := by
    apply Nat.lt_of_not_ge
    intro le
    have ex := Nat.mul_le_mul_right 145 (Nat.pow_le_pow_right (by decide : 0 < 9) le)
    unfold B at lt
    omega
  exact ⟨x,y,z,by unfold k at more; omega,by unfold B at lt; omega,b⟩

private theorem outside (a : Mark X i j t) : X i j t ≠ ordinary 1 t := by
  obtain ⟨_,r,b⟩ := a
  rw [good_iff] at r
  intro eq
  have q := eq.symm.trans b
  unfold ordinary at q
  have := of_decide_eq_true q
  omega

theorem gap_iff (h : Law 1 4 X) (large : 145 ≤ N) : Gap X N ↔ Five X := by
  constructor
  · intro gap i j
    cases e : X i j 5
    · rfl
    obtain ⟨x,y,z,_,_,lt,hi,b⟩ := band h e large
    exact (gap x y z lt hi b).elim
  intro q i j t lt _ a
  exact outside a (left (.inl ⟨rfl,rfl⟩) h q (by omega) _ _)

theorem tail_iff (h : Law 1 4 X) : OrdinaryTail X ↔ Five X := by
  constructor
  · rintro ⟨N,tail⟩
    apply (gap_iff h (Nat.le_max_left 145 N)).mp
    intro i j t lo _ a
    exact outside a (tail i j t (by omega))
  intro q
  exact ⟨4,fun i j _ ht => left (.inl ⟨rfl,rfl⟩) h q ht i j⟩

theorem upper_iff (h : Law 1 4 X) :
    (∃ (L : Int) (N : Nat), ∀ x y z, L ≤ 2*x+3*y → N < z → ¬Mark X x y z) ↔ Five X := by
  constructor
  · rintro ⟨L,N,absent⟩ i j
    cases e : X i j 5
    · rfl
    obtain ⟨x,y,z,top,lo,b⟩ := escape h e L N
    exact (absent x y z top lo b).elim
  intro q
  refine ⟨0,4,?_⟩
  intro i j t _ ht a
  exact outside a (left (.inl ⟨rfl,rfl⟩) h q (by omega) _ _)

theorem complete : Law 1 4 X ∧ OrdinaryTail X ↔
    X = plain14 := by
  rw [← complete14]
  exact ⟨fun a => ⟨a.1,(tail_iff a.1).mp a.2⟩,fun a => ⟨a.1,(tail_iff a.1).mpr a.2⟩⟩

open Rank

variable {n q : Nat}

private theorem size (hq : 0 < q) (large : 145 ≤ N) (height : 7*N.log2+14 ≤ n)
    (hi : i.natAbs ≤ 6*N.log2+12) (j : Int) :
    9*N+49 < center n q i j := by
  have lower : N.log2+1+1 ≤ ((n:Int)+i).toNat := by omega
  have a := Nat.pow_le_pow_right (by decide : 0 < 2) lower
  rw [Nat.pow_succ] at a
  have b := Nat.lt_log2_self (n := N)
  have d := Nat.mul_le_mul_right (2^((n:Int)+i).toNat) (by omega : 5 ≤ 5*q)
  have e := Nat.le_mul_of_pos_right (5*q*2^((n:Int)+i).toNat)
    (Nat.pow_pos (n := ((n:Int)+j).toNat) (by decide : 0 < 3))
  unfold center
  omega

/-- An explicit finite box inside a true sample. No limiting array is assumed. -/
theorem actual_patch (hq : 0 < q) (large : 145 ≤ N) (height : 7*N.log2+14 ≤ n) :
    Patch 1 4 (picture 1 4 n q) 0 0 (6*N.log2+12) (9*N+45) := by
  intro i j t hi hj ht
  rw [Int.sub_zero] at hi hj
  have big := size hq large height hi j
  have two : center n q i j = 2*center n q (i-1) j := by
    unfold center
    rw [show ((n:Int)+i).toNat = ((n:Int)+(i-1)).toNat+1 by omega,Nat.pow_succ]
    ac_rfl
  have three : center n q i j = 3*center n q i (j-1) := by
    unfold center
    rw [show ((n:Int)+j).toNat = ((n:Int)+(j-1)).toNat+1 by omega,Nat.pow_succ]
    ac_rfl
  have input : block 1 4 0 (center n q i j-t) = gate (picture 1 4 n q) i j t := by
    rw [blocked (by omega),gate]
    have e2 : 2 ∣ center n q i j-t ↔ 2 ∣ t := by omega
    have e3 : 3 ∣ center n q i j-t ↔ 3 ∣ t := by omega
    simp only [e2,e3,picture]
    congr 1
    · by_cases even : 2 ∣ t
      · rw [show (center n q i j-t)/2 = center n q (i-1) j-t/2 by omega]
      simp [even]
    by_cases div : 3 ∣ t
    · rw [show (center n q i j-t)/3 = center n q i (j-1)-t/3 by omega]
    simp [div]
  have play := zero_tracks (real_follows (u := 1) (v := 4) (by decide) (by decide) 0)
    (center n q i j-t) (by omega)
  unfold Rule
  rw [← input]
  unfold picture
  rwa [Nat.sub_sub,Nat.sub_sub] at play

/-- At any sufficiently divisible centre, a loss five heaps to its left
forces another loss in the indicated band at a nearby pair of exponents. -/
theorem actual_band (hq : 0 < q) (large : 145 ≤ N) (height : 7*N.log2+14 ≤ n)
    (hit : value 1 4 (5*6^n*q-5) = 0) :
    ∃ (x y : Int) (t : Nat), x.natAbs ≤ 6*N.log2+9 ∧ y.natAbs ≤ 6*N.log2+9 ∧
      N < t ∧ t ≤ 9*N ∧ t%5 = 2 ∧ t%30 ≠ 2 ∧ t < center n q x y ∧
      value 1 4 (center n q x y-t) = 0 := by
  have a : picture 1 4 n q 0 0 5 = true := by
    simpa only [picture,bit,origin,decide_eq_true_eq] using hit
  obtain ⟨x,y,t,d,nsteps,dx,dy,_,_,lo,hi,_,good,b⟩ :=
    directed_band_local (actual_patch hq large height) a large
  rw [Int.sub_zero] at dx dy
  have room := size (i := x) hq large height (by omega) y
  obtain ⟨mod5,mod30⟩ := (good_iff _).mp good
  exact ⟨x,y,t,by omega,by omega,lo,hi,mod5,mod30,by omega,of_decide_eq_true b⟩

end IMark.Long.Inverse.Tail14
