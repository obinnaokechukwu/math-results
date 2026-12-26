module
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Finset.Sigma
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Data.List.OfFn
public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Basic.Real.Basic

@[expose] public section

open scoped BigOperators Pointwise

namespace SharpSparseBases

universe u v

variable {h d : ℕ}

abbrev Tuple (α : Fin h → Type u) := ∀ i, α i

abbrev Box (α : Fin h → Type u) := ∀ i, Finset (α i)

def boxTuples {α : Fin h → Type u} (B : Box α) : Finset (Tuple α) :=
  Fintype.piFinset B

def outputs {α : Fin h → Type u} {A : Type v} [DecidableEq A]
    (T : Tuple α → A) (B : Box α) : Finset A := (boxTuples B).image T

def Covers {α : Fin h → Type u} {A : Type v} [DecidableEq A]
    (T : Tuple α → A) (B : Box α) (S : Finset A) : Prop := S ⊆ outputs T B

def weightedCost {α : Fin h → Type u} (w : Fin h → ℝ) (B : Box α) : ℝ :=
  ∑ i, w i*(B i).card

def unitCost {α : Fin h → Type u} (B : Box α) : ℕ := ∑ i,(B i).card

def commonBox {A : Type u} (B : Finset A) : Box (fun _ : Fin h ↦ A) := fun _ ↦ B

structure LatinTable (α : Fin h → Type u) (A : Type u) where
  map : Tuple α → A
  coordinate_bijective : ∀ (i : Fin h) (t : Tuple α),
    Function.Bijective (fun x : α i ↦ map (Function.update t i x))

structure SolvedTable (X A : Type u) (Z : Fin d → Type u) (Last : Type u) where
  F : X → A → Tuple Z → Last
  injective_row : ∀ a z, Function.Injective (fun x ↦ F x a z)
  injective_target : ∀ x z, Function.Injective (fun a ↦ F x a z)
  injective_middle : ∀ x a z (i : Fin d),
    Function.Injective (fun y : Z i ↦ F x a (Function.update z i y))

namespace LatinTable

variable {α : Fin h→Type u} {A : Type u} (T : LatinTable α A)

end LatinTable

end SharpSparseBases

