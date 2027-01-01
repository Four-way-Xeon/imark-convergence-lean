import IMark.Research.WaitReader

/-!
# Explicit catalogues of finite state spaces

The digit readers below use transformations as states. A catalogue gives
a full list and an equality test for such states, with no oracle for
function equality. Lists need not be duplicate-free.
-/

namespace IMark.Driven.Joint

structure Catalogue (α : Type) where
  items : List α
  complete : ∀ x, x ∈ items
  eq : DecidableEq α

namespace Catalogue

variable {α β : Type}

def fin (n : Nat) : Catalogue (Fin n) :=
  ⟨List.finRange n, List.mem_finRange, inferInstance⟩

def option (X : Catalogue α) : Catalogue (Option α) where
  items := none :: X.items.map some
  complete x := by
    cases x with
    | none => simp
    | some x => exact .tail _ (List.mem_map.mpr ⟨x,X.complete x,rfl⟩)
  eq := by
    letI := X.eq
    infer_instance

def prod (X : Catalogue α) (Y : Catalogue β) : Catalogue (α × β) where
  items := X.items.flatMap fun x => Y.items.map (x, ·)
  complete p := List.mem_flatMap.mpr
    ⟨p.1, X.complete p.1, List.mem_map.mpr ⟨p.2,Y.complete p.2,rfl⟩⟩
  eq := by
    letI := X.eq
    letI := Y.eq
    infer_instance

private def fill [DecidableEq α] (ys : List β) (initial : α → β) :
    List α → List (α → β)
  | [] => [initial]
  | x::xs => (fill ys initial xs).flatMap fun f =>
      ys.map fun y a => if a = x then y else f a

private theorem fill_complete [DecidableEq α] (Y : Catalogue β)
    (initial f : α → β) (xs : List α) :
    ∃ g ∈ fill Y.items initial xs, ∀ x ∈ xs, g x = f x := by
  induction xs with
  | nil => exact ⟨initial, by simp [fill], by simp⟩
  | cons x xs ih =>
    obtain ⟨g,mem,ok⟩ := ih
    refine ⟨fun a => if a = x then f x else g a, ?_, ?_⟩
    · rw [fill]
      exact List.mem_flatMap.mpr
        ⟨g,mem,List.mem_map.mpr ⟨f x, Y.complete _, rfl⟩⟩
    intro a ha
    change (if a = x then f x else g a) = f a
    split
    · next e => rw [e]
    · next ne => exact ok a ((List.mem_cons.mp ha).resolve_left ne)

def arrow (X : Catalogue α) (Y : Catalogue β) (initial : α → β) :
    Catalogue (α → β) where
  items := @fill α β X.eq Y.items initial X.items
  complete f := by
    letI := X.eq
    obtain ⟨g,hg,ok⟩ := fill_complete Y initial f X.items
    rwa [← show g = f from funext (fun x => ok x (X.complete x))]
  eq f g := by
    letI := Y.eq
    let same := X.items.all (fun a => decide (f a = g a))
    exact if h : same = true then
      isTrue (funext fun x => of_decide_eq_true ((List.all_eq_true.mp h) x (X.complete x)))
    else isFalse (fun e => h (List.all_eq_true.mpr (fun x _ => decide_eq_true (congrFun e x))))

end Catalogue

end IMark.Driven.Joint
