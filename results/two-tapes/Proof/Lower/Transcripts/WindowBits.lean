module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Prod

@[expose] public section

/-! Finite words and the exact projections used by the window-list argument. -/

namespace TwoTapes.WindowList

/-- Bits indexed by a coordinate type. -/
abbrev Word (I : Type*) := I → Bool

/-- A length-`n` binary word. -/
abbrev Bits (n : Nat) := Word (Fin n)

/-- A bit string of any length at most the stated budget. -/
abbrev BoundedWord (budget : Nat) := Σ k : Fin (budget + 1), Bits k.val

/-- Restriction along the actual embedding, with its chosen order. -/
def restrict {I J : Type*} (e : I ↪ J) (x : Word J) : Word I :=
  fun a => x (e a)

/-- A legal start of a full length-`l` window in an `N`-bit word. -/
abbrev WindowStart (N l : Nat) := { a : Fin N // a.val + l ≤ N }

/-- The address of a window offset in the full source word. -/
def WindowStart.addr {N l : Nat} (a : WindowStart N l) (u : Fin l) : Fin N :=
  ⟨a.val.val + u.val, (Nat.add_lt_add_left u.isLt a.val.val).trans_le a.property⟩

/-- Read the whole window, without assuming which of its bits are guessed. -/
def window {N l : Nat} (a : WindowStart N l) (x : Bits N) : Bits l :=
  fun u => x (a.addr u)

/-- The half-open windows are disjoint as intervals of actual word coordinates. -/
def DisjointWindows {N l s : Nat} (a : Fin s → WindowStart N l) : Prop :=
  Pairwise fun i j => (a i).val.val + l ≤ (a j).val.val ∨
    (a j).val.val + l ≤ (a i).val.val

/-- One valid guess: a choice of distinct offsets and one bit per offset. -/
structure Guess (l v : Nat) where
  offsets : Fin v ↪ Fin l
  proposed : Bits v

/-- Each guess tests its own chosen offsets. -/
def Guess.observed {l v : Nat} (g : Guess l v) (w : Bits l) : Bits v :=
  restrict g.offsets w

/-- Number of disagreements at the selected offsets, not elsewhere in the window. -/
def Guess.disagreements {l v : Nat} (g : Guess l v) (w : Bits l) : Nat :=
  (Finset.univ.filter fun i : Fin v => g.proposed i ≠ g.observed w i).card

/-- Cardinality of a finite event, without a decidability restriction on the caller. -/
noncomputable def countWhere {Ω : Type*} [Fintype Ω] (P : Ω → Prop) : Nat := by
  classical
  exact Fintype.card { x : Ω // P x }

end TwoTapes.WindowList
