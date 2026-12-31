import Std

/-!
# Rank and boundary data of finite transformations

A composition of maps on a finite set can only lose rank. When all the
component ranks agree, the rank is preserved exactly when each adjacent
pair is compatible. In that case only the two extreme maps are needed to
recover the kernel and the image of the composition.
-/

namespace IMark.Driven

abbrev Endo (M : Nat) := Fin M → Fin M

namespace Endo

variable {M : Nat} {f g f' g' : Endo M}

def image (f : Endo M) : List (Fin M) :=
  (List.finRange M).filter fun z => (List.finRange M).any fun x => f x == z

@[simp] theorem in_image {z : Fin M} : z ∈ image f ↔ ∃ x, f x = z := by
  simp [image]

theorem nodup (f : Endo M) : (image f).Nodup :=
  List.Pairwise.filter _ (List.nodup_finRange M)

def rank (f : Endo M) : Nat := (image f).length

theorem rank_le (f : Endo M) : rank f ≤ M := by
  have sub : image f ⊆ List.finRange M := fun _ _ => List.mem_finRange _
  simpa [rank] using (nodup f).length_le_of_subset sub

theorem rank_one (f : Endo M) :
    rank f ≤ 1 ↔ ∀ x y, f x = f y := by
  constructor
  · intro h x y
    apply Classical.byContradiction
    intro hn
    have hp : [f x, f y].Nodup := by simp [hn]
    have sub : [f x, f y] ⊆ image f := by
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · exact in_image.mpr ⟨x,rfl⟩
      · have e := List.mem_singleton.mp hz
        exact in_image.mpr ⟨y,e.symm⟩
    have hle := hp.length_le_of_subset sub
    simp only [List.length_cons, List.length_nil] at hle
    unfold rank at h
    omega
  · intro h
    by_cases hm : 0 < M
    · have sub : image f ⊆ [f ⟨0,hm⟩] := by
        intro z hz
        obtain ⟨x,rfl⟩ := in_image.mp hz
        exact List.mem_singleton.mpr (h x _)
      exact (nodup f).length_le_of_subset sub
    · exact Nat.le_trans (rank_le _) (by omega)

/-- Two boundary invariants, insensitive to permutations of output names
for the kernel or permutations of inputs for the image. -/
def SameKer (f g : Endo M) : Prop := ∀ x y, f x = f y ↔ g x = g y

def SameImg (f g : Endo M) : Prop := ∀ z, z ∈ image f ↔ z ∈ image g

def Compatible (f g : Endo M) : Prop :=
  ∀ x ∈ image f, ∀ y ∈ image f, g x = g y → x = y

theorem transfer (h : Compatible f g) (hi : SameImg f f') (hk : SameKer g g') :
    Compatible f' g' :=
  fun x hx y hy he => h x ((hi x).mpr hx) y ((hi y).mpr hy) ((hk x y).mpr he)

theorem rank_last (f g : Endo M) : rank (g ∘ f) ≤ rank g := by
  apply (nodup _).length_le_of_subset
  intro z hz
  obtain ⟨x,rfl⟩ := in_image.mp hz
  exact in_image.mpr ⟨f x,rfl⟩

theorem rank_first (f g : Endo M) : rank (g ∘ f) ≤ rank f := by
  have hs : image (g ∘ f) ⊆ (image f).map g := by
    intro z hz
    obtain ⟨x,rfl⟩ := in_image.mp hz
    exact List.mem_map.mpr ⟨f x,in_image.mpr ⟨x,rfl⟩,rfl⟩
  simpa [rank] using (nodup _).length_le_of_subset hs

theorem same_img (h : rank (g ∘ f) = rank g) : SameImg (g ∘ f) g := by
  intro z
  constructor
  · rintro hz
    obtain ⟨x,rfl⟩ := in_image.mp hz
    exact in_image.mpr ⟨f x,rfl⟩
  · intro hz
    apply Classical.byContradiction
    intro hn
    have hs : image (g ∘ f) ⊆ (image g).erase z := by
      intro t ht
      obtain ⟨x,rfl⟩ := in_image.mp ht
      exact (nodup g).mem_erase_iff.mpr ⟨fun e => hn (in_image.mpr ⟨x,e⟩),
        in_image.mpr ⟨f x,rfl⟩⟩
    have he := (nodup _).length_le_of_subset hs
    rw [List.length_erase_of_mem hz] at he
    have hp := List.length_pos_of_mem hz
    unfold rank at h
    omega

theorem compatible_iff : Compatible f g ↔ rank (g ∘ f) = rank f := by
  constructor
  · intro h
    have nd : ((image f).map g).Nodup := by
      rw [List.nodup_iff_pairwise_ne, List.pairwise_map]
      exact List.Pairwise.imp_of_mem (fun hx hy hn e => hn (h _ hx _ hy e)) (nodup f)
    have hs : (image f).map g ⊆ image (g ∘ f) := by
      intro t ht
      obtain ⟨z,hz,rfl⟩ := List.mem_map.mp ht
      obtain ⟨x,rfl⟩ := in_image.mp hz
      exact in_image.mpr ⟨x,rfl⟩
    exact Nat.le_antisymm (rank_first _ _) (by simpa [rank] using nd.length_le_of_subset hs)
  · intro h x hx y hy he
    apply Classical.byContradiction
    intro hn
    have hs : image (g ∘ f) ⊆ ((image f).erase x).map g := by
      intro t ht
      obtain ⟨a,rfl⟩ := in_image.mp ht
      apply List.mem_map.mpr
      by_cases e : f a = x
      · exact ⟨y, (List.mem_erase_of_ne (Ne.symm hn)).mpr hy,
          by rw [Function.comp_apply, e, he]⟩
      · exact ⟨f a, (List.mem_erase_of_ne e).mpr (in_image.mpr ⟨a,rfl⟩), rfl⟩
    have hle := (nodup _).length_le_of_subset hs
    rw [List.length_map, List.length_erase_of_mem hx] at hle
    have hp := List.length_pos_of_mem hx
    unfold rank at h
    omega

theorem same_ker (h : rank (g ∘ f) = rank f) : SameKer (g ∘ f) f := by
  intro x y
  exact ⟨compatible_iff.mpr h _ (in_image.mpr ⟨x,rfl⟩) _ (in_image.mpr ⟨y,rfl⟩),
    congrArg g⟩

end Endo

open Endo

variable {M i n r : Nat} {F : Nat → Endo M}

/-- Apply maps in increasing digit order, starting at digit zero. -/
def chain (F : Nat → Endo M) : Nat → Endo M
  | 0 => id
  | n+1 => F n ∘ chain F n

theorem chain_le (F : Nat → Endo M) (hi : i ≤ n) :
    rank (chain F (n+1)) ≤ rank (chain F (i+1)) := by
  induction n with
  | zero => rw [show i = 0 by omega]; exact Nat.le_refl _
  | succ n ih =>
    by_cases he : i = n+1
    · rw [he]; exact Nat.le_refl _
    change rank (F (n+1) ∘ chain F (n+1)) ≤ _
    exact Nat.le_trans (rank_first _ _) (ih (by omega))

theorem chain_component (F : Nat → Endo M) (hi : i < n) :
    rank (chain F n) ≤ rank (F i) := by
  cases n with
  | zero => omega
  | succ n =>
    refine Nat.le_trans (chain_le F (show i ≤ n by omega)) ?_
    rw [chain]
    exact rank_last _ _

theorem chain_img (h : rank (chain F (n+1)) = rank (F n)) :
    SameImg (chain F (n+1)) (F n) := by
  rw [chain] at h ⊢
  exact same_img h

theorem chain_ker (h : rank (chain F (n+1)) = rank (F 0)) :
    SameKer (chain F (n+1)) (F 0) := by
  induction n with
  | zero => exact fun _ _ => Iff.rfl
  | succ n ih =>
    change rank (F (n+1) ∘ chain F (n+1)) = _ at h
    change SameKer (F (n+1) ∘ chain F (n+1)) _
    have h₁ := rank_first (chain F (n+1)) (F (n+1))
    have h₂ := chain_component F (show 0 < n+1 by omega)
    exact fun x y => Iff.trans (same_ker (by omega) x y) (ih (by omega) x y)

/-- If every component has rank r, the composition has rank r exactly
when each pair of adjacent components is compatible. -/
theorem chain_iff (hr : ∀ i ≤ n, rank (F i) = r) :
    rank (chain F (n+1)) = r ↔ ∀ i < n, Compatible (F i) (F (i+1)) := by
  induction n with
  | zero => simpa [chain] using hr 0 (Nat.le_refl _)
  | succ n ih =>
    have hprev := ih (fun i hi => hr i (by omega))
    change rank (F (n+1) ∘ chain F (n+1)) = r ↔ _
    constructor
    · intro h i hi
      have h₁ := rank_first (chain F (n+1)) (F (n+1))
      have h₂ := chain_component F (show n < n+1 by omega)
      have eq : rank (chain F (n+1)) = r := by have := hr n (by omega); omega
      by_cases he : i = n
      · subst i
        exact transfer (compatible_iff.mpr (h.trans eq.symm))
          (chain_img (eq.trans (hr n (by omega)).symm)) (fun _ _ => Iff.rfl)
      · exact hprev.mp eq i (by omega)
    · intro h
      have eq := hprev.mpr fun i hi => h i (by omega)
      have hi := chain_img (eq.trans (hr n (by omega)).symm)
      have hc : Compatible (chain F (n+1)) (F (n+1)) :=
        transfer (h n (by omega)) (fun z => (hi z).symm) (fun _ _ => Iff.rfl)
      exact (compatible_iff.mp hc).trans eq

end IMark.Driven
