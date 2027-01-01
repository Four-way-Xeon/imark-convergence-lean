import IMark.Research.ResetWord

/-!
# Small fixed test sets for the two Boolean subtraction rules

Allow any shared sequence of blocking bits. A seed is the packed
binary history, with the newest entry in the low bit. For every
finite blocking word the two displayed sets of seeds realize every
possible output at the first position of the resulting frame.

A row records the truth table of one such output as a function of
the input seed. Its two successors are the preimages obtained by
prepending a false or true blocking bit. Lists of 69 and 14 rows
suffice. Each row also records the exact lengths for which it occurs.
These sets of rows stabilize at lengths 30 and 14 respectively.
Both forward closure and backward attainability are checked.
-/

namespace IMark.Long.MaskBasis

open Rank

def probes (u : Nat) : List Nat := if u = 1 then [0,3,5,6,8] else [1,2,4]

def out (u v : Nat) (w : List Bool) (s : Nat) := (feed u v s w).testBit (v-1)

/-- Every seed has the same single output as some seed in S.
The representative is allowed to depend on the word and the seed. -/
def Detects (u v d : Nat) (S : List Nat) :=
  (∀ s ∈ S, s < 2^v) ∧ ∀ w : List Bool, w.length = d →
    ∀ s, s < 2^v → ∃ j ∈ S, out u v w j = out u v w s

namespace Device

structure Row where
  mask : Nat
  off : Nat
  onBit : Nat
  times : Nat

private def rows1 : List Row := [
  ⟨65280,61680,61680,1⟩,⟨61680,52428,52428,2146388482⟩,⟨52428,43690,43690,2145293316⟩,
  ⟨43690,85,0,2147462408⟩,⟨85,3850,3855,2147441168⟩,⟨0,0,0,2147483632⟩,
  ⟨3850,12337,12336,2147398688⟩,⟨3855,13107,13107,2147398688⟩,⟨12337,17732,17733,2147313728⟩,
  ⟨12336,17476,17476,2147313728⟩,⟨13107,21845,21845,2147313728⟩,⟨17732,47786,47802,2147143808⟩,
  ⟨17733,48042,48059,2147143808⟩,⟨17476,43690,43690,2147209856⟩,⟨21845,65450,65535,2147209856⟩,
  ⟨47786,16469,16448,2146803968⟩,⟨47802,17493,17476,2147330304⟩,⟨48042,20565,20560,2146803968⟩,
  ⟨48059,21845,21845,2147330304⟩,⟨65450,61685,61680,2146936064⟩,⟨65535,65535,65535,2147483392⟩,
  ⟨16469,36746,36751,2146124288⟩,⟨16448,34952,34952,2146124288⟩,⟨17493,44970,44975,2147176960⟩,
  ⟨20565,53130,53199,2146124288⟩,⟨20560,52360,52428,2146124288⟩,⟨61685,53198,53199,2146388480⟩,
  ⟨36746,12337,12336,2144764928⟩,⟨36751,13107,13107,2144764928⟩,⟨34952,0,0,2144764928⟩,
  ⟨44970,12405,12336,2146870272⟩,⟨44975,13175,13107,2146870272⟩,⟨53130,45233,45232,2144764928⟩,
  ⟨53199,48059,48059,2145293312⟩,⟨52360,41120,41120,2144764928⟩,⟨53198,47803,47802,2145293312⟩,
  ⟨12405,20302,20303,2146256896⟩,⟨13175,24415,24415,2146256896⟩,⟨45233,17732,17733,2142046208⟩,
  ⟨45232,17476,17476,2142046208⟩,⟨41120,68,0,2142046208⟩,⟨47803,17749,17733,2143102976⟩,
  ⟨20302,47803,47802,2145030144⟩,⟨20303,48059,48059,2145030144⟩,⟨24415,65467,65535,2145030144⟩,
  ⟨68,2570,2570,2136608768⟩,⟨17749,49066,49087,2138722304⟩,⟨65467,62965,62965,2142576640⟩,
  ⟨2570,17,0,2125733888⟩,⟨49066,28789,28784,2129960960⟩,⟨49087,30583,30583,2129960960⟩,
  ⟨62965,65518,65535,2137669632⟩,⟨17,1280,1285,2103984128⟩,⟨28789,53198,53199,2112438272⟩,
  ⟨28784,52428,52428,2112438272⟩,⟨30583,65535,65535,2112438272⟩,⟨65518,64255,64250,2127855616⟩,
  ⟨1280,12320,12336,2060484608⟩,⟨1285,13090,13107,2060484608⟩,⟨64255,53215,53199,2108227584⟩,
  ⟨64250,52445,52428,2108227584⟩,⟨12320,16452,16448,1973485568⟩,⟨13090,20565,20560,1973485568⟩,
  ⟨53215,49083,49087,2068971520⟩,⟨52445,44970,44975,2068971520⟩,⟨16452,35466,35466,1799487488⟩,
  ⟨49083,30069,30069,1990459392⟩,⟨35466,17,0,1451491328⟩,⟨30069,65518,65535,1833435136⟩]

private def rows2 : List Row := [
  ⟨240,204,204,1⟩,⟨204,170,170,2⟩,⟨170,3,0,31108⟩,
  ⟨3,17,17,29448⟩,⟨0,0,0,32760⟩,⟨17,84,85,30480⟩,
  ⟨84,236,238,28192⟩,⟨85,252,255,28192⟩,⟨236,170,170,23616⟩,
  ⟨238,171,170,31936⟩,⟨252,238,238,23616⟩,⟨255,255,255,32704⟩,
  ⟨171,19,17,31104⟩,⟨19,85,85,29440⟩]

def table (u : Nat) := if u = 1 then rows1 else rows2

def cutoff (u : Nat) := if u = 1 then 30 else 14

abbrev shown (u d : Nat) (r : Row) := r.times.testBit (min d (cutoff u)) = true

private def next (r : Row) (b : Bool) := if b then r.onBit else r.off

variable {u v d : Nat}

private theorem first (g : Star u v) :
    (∃ r ∈ table u, shown u 0 r) ∧ ∀ r ∈ table u, shown u 0 r →
      ∀ i : Fin (2^v), r.mask.testBit i.val = i.val.testBit (v-1) := by
  rcases g with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide +kernel

private theorem step_bound (g : Star u v) :
    ∀ i : Fin (2^v), ∀ b : Bool, step u v b i.val < 2^v := by
  rcases g with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide +kernel

set_option maxHeartbeats 7000000 in
private theorem closed (g : Star u v) :
    ∀ r ∈ table u, ∀ b : Bool,
      (∃ q ∈ table u, q.mask = next r b ∧
        ∀ k : Fin (cutoff u+1), shown u k.val r → shown u (k.val+1) q) ∧
      ∀ i : Fin (2^v), (next r b).testBit i.val = r.mask.testBit (step u v b i.val) := by
  rcases g with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide +kernel

set_option maxHeartbeats 25000000 in
private theorem backwards (g : Star u v) :
    ∀ r ∈ table u, ∀ k : Fin (cutoff u+1), shown u (k.val+1) r →
      ∃ p ∈ table u, (r.mask = p.off ∨ r.mask = p.onBit) ∧ shown u k.val p := by
  rcases g with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide +kernel

def index (u d : Nat) : Fin (cutoff u+1) := ⟨min d (cutoff u),by omega⟩

theorem lookup (u d : Nat) (r : Row) :
    shown u (index u d).val r ↔ shown u d r := by
  simp [shown,index]

private theorem lookup_succ (u d : Nat) (r : Row) :
    shown u ((index u d).val+1) r ↔ shown u (d+1) r := by
  unfold shown index
  rw [show min (min d (cutoff u) + 1) (cutoff u) = min (d+1) (cutoff u) by omega]

theorem represented (g : Star u v) (w : List Bool) :
    ∃ r ∈ table u, shown u w.length r ∧ ∀ i, i < 2^v → out u v w i = r.mask.testBit i := by
  induction w with
  | nil =>
    obtain ⟨r,hr,showing⟩ := (first g).1
    exact ⟨r,hr,showing,fun i hi => ((first g).2 r hr showing ⟨i,hi⟩).symm⟩
  | cons b w ih =>
    obtain ⟨r,hr,showing,e⟩ := ih
    obtain ⟨⟨q,hq,h,fwd⟩,link⟩ := closed g r hr b
    refine ⟨q,hq,(lookup_succ u w.length q).mp
      (fwd _ ((lookup u w.length r).mpr showing)),?_⟩
    intro i hi
    change out u v w (step u v b i) = q.mask.testBit i
    rw [e _ (step_bound g ⟨i,hi⟩ b),h]
    exact (link ⟨i,hi⟩).symm

theorem realize (g : Star u v) (d : Nat) :
    ∀ r ∈ table u, shown u d r → ∃ w : List Bool, w.length = d ∧
      ∀ i, i < 2^v → out u v w i = r.mask.testBit i := by
  induction d with
  | zero =>
    intro r hr showing
    exact ⟨[],rfl,fun i hi => ((first g).2 r hr showing ⟨i,hi⟩).symm⟩
  | succ d ih =>
    intro r hr showing
    obtain ⟨p,hp,step,occ⟩ := backwards g r hr (index u d) ((lookup_succ _ _ r).mpr showing)
    obtain ⟨w,hw,e⟩ := ih p hp ((lookup u d p).mp occ)
    obtain ⟨b,hb⟩ : ∃ b, r.mask = next p b := by
      rcases step with h|h
      · exact ⟨false,h⟩
      exact ⟨true,h⟩
    refine ⟨b::w,by rw [List.length_cons,hw],?_⟩
    intro i hi
    change out u v w (Rank.step u v b i) = _
    rw [e _ (step_bound g ⟨i,hi⟩ b),hb]
    exact ((closed g p hp b).2 ⟨i,hi⟩).symm

end Device

open Device

variable {u v d : Nat} {S : List Nat}

theorem detects_iff (g : Star u v) :
    Detects u v d S ↔ (∀ s ∈ S, s < 2^v) ∧ ∀ r ∈ Device.table u, shown u d r →
      ∀ i : Fin (2^v), ∃ j ∈ S, r.mask.testBit j = r.mask.testBit i.val := by
  constructor
  · intro h
    refine ⟨h.1,?_⟩
    intro r hr occ i
    obtain ⟨w,hw,e⟩ := realize g d r hr occ
    obtain ⟨j,hj,eq⟩ := h.2 w hw i.val i.isLt
    exact ⟨j,hj,by rwa [← e _ (h.1 _ hj),← e _ i.isLt]⟩
  rintro ⟨small,cover⟩
  refine ⟨small,?_⟩
  intro w hw i hi
  obtain ⟨r,hr,occ,e⟩ := represented g w
  rw [hw] at occ
  obtain ⟨j,hj,same⟩ := cover r hr occ ⟨i,hi⟩
  exact ⟨j,hj,by rw [e _ (small _ hj),e _ hi]; exact same⟩

theorem stable (g : Star u v) (hd : cutoff u ≤ d) :
    Detects u v d S ↔ Detects u v (cutoff u) S := by
  simp only [detects_iff g,shown,Nat.min_eq_right hd,Nat.min_self]

set_option maxHeartbeats 5000000 in
private theorem cover (g : Star u v) :
    ∀ r ∈ Device.table u, ∀ i : Fin (2^v), ∃ j ∈ probes u, r.mask.testBit j = r.mask.testBit i.val := by
  rcases g with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide +kernel

theorem small (g : Star u v) : ∀ s ∈ probes u, s < 2^v := by
  rcases g with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide +kernel

theorem detects (g : Star u v) (d : Nat) : Detects u v d (probes u) :=
  (detects_iff g).mpr ⟨small g,fun r hr _ => cover g r hr⟩

end IMark.Long.MaskBasis
