import IMark.Research.RayFifthBlocks

/-!
# Two surviving outputs at the moving boundary

Let u be the smaller step and j=2u−1. At height h≥3, start updating
at u·d^h. After j blocks there are two classes of possible memories.
Inside the next block skip its first j subblocks and continue in its
subblock with index j, numbered from zero. The letter repeats there
and the two classes stay distinct through every descent. The first
output in the terminal block distinguishes them by 2 versus 3.
-/

namespace IMark.Driven.Fifth

def jump (t : Kind) := 2*u t-1
def mark (t : Kind) := u t+jump t
def active (t : Kind) := child t 0 (mark t)

theorem digits : ∀ t : Kind, 0 < jump t ∧ jump t<6 ∧ mark t<6 ∧
    child t (active t) (jump t)=active t ∧ out t (active t)=0 := by decide +kernel

theorem root : ∀ t : Kind, child t 0 1=1 ∧ child t 0 2=2 ∧ child t 0 3=3 ∧
    child t 0 4=4 := by decide +kernel

def entry (t : Kind) (p : Level) (q : Code) : Code :=
  if u t=1 then effect t p 1 q else effect t p 4 (effect t p 3 (effect t p 2 q))

private def masks : Vector (Vector (Nat × Nat) 8) 4 := #v[
  #v[(0x9,0x80),(0x2002,0x1000),(0x21,0x40),(0x2008,0x800),(0x22,0x4000),(0x9,0x80),(0x2002,0x1000),(0x21,0x40)],
  #v[(0x9,0x80),(0x202,0x100),(0x21,0x40),(0x208,0x10),(0x22,0x4),(0x9,0x80),(0x202,0x100),(0x21,0x40)],
  #v[(0x40,0x100),(0x4,0x1),(0x80,0x10),(0x8,0x200),(0x20,0x2),(0x40,0x100),(0x4,0x1),(0x80,0x10)],
  #v[(0x40,0x100),(0x4,0x1),(0x80,0x10),(0x8,0x200),(0x20,0x2),(0x40,0x100),(0x4,0x1),(0x80,0x10)]]

def kept (t : Kind) (p : Level) (b : Bool) (q : Code) : Bool :=
  let row := (masks.get t).get p
  (if b then row.2 else row.1).testBit q.val

private def starts : Vector (Vector (Code × Code) 8) 4 := #v[
  #v[(0,0),(0,0),(15,4),(15,14),(15,7),(15,21),(15,22),(15,4)],
  #v[(0,0),(0,0),(10,4),(10,2),(10,7),(10,8),(10,13),(10,4)],
  #v[(0,0),(0,0),(0,13),(13,0),(13,7),(1,13),(13,1),(0,13)],
  #v[(0,0),(0,0),(0,13),(13,0),(13,7),(1,13),(13,1),(0,13)]]

def seed (t : Kind) (p : Level) (b : Bool) : Raw t :=
  let row := (starts.get t).get p
  decode t (if b then row.2 else row.1)

theorem high {i : Nat} (hi : 2 ≤ i) : 2 ≤ (level i).val := by
  have r : ∀ p : Level, 2 ≤ (up (up p)).val := by decide +kernel
  rw [show i=i-2+1+1 by omega,level,level]
  exact r _

theorem enters : ∀ t : Kind, ∀ p : Level, 2 ≤ p.val → ∀ q : Code,
    ∃ b : Bool, kept t p b (entry t p q)=true := by decide +kernel

theorem seeds : ∀ t : Kind, ∀ p : Level, 2 ≤ p.val → ∀ b : Bool,
    kept t p b (entry t p (encode t (seed t p b)))=true ∧
    ∀ j : Fin 4, j.val < v t → (game t 0).atDigit (seed t p b) j.val ≤ 2 :=
  by decide +kernel

theorem down : ∀ t : Kind, ∀ p : Level, ∀ b : Bool, ∀ q : Code,
    kept t (up p) b q=true → kept t p b (compose t p (active t) q (jump t))=true :=
  by decide +kernel

def terminal (t : Kind) (q : Code) : Raw t :=
  Nat.repeat (plain t) (v t-1) (gate t 0 (decode t q))

def common (t : Kind) : Raw t := plain t (terminal t (if u t=1 then 0 else 6))

theorem ends : ∀ t : Kind, ∀ b : Bool, ∀ q : Code, kept t 0 b q=true →
    (game t 0).atDigit (terminal t q) 0=(if b then 3 else 2) ∧
    plain t (terminal t q)=common t := by decide +kernel

end IMark.Driven.Fifth
