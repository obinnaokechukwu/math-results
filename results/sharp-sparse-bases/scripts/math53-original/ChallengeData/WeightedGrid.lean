module
public import ChallengeData.WeightedThinning
public import ChallengeData.WitnessProbability
public import Mathlib.Data.Nat.Log
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

@[expose] public section

open scoped BigOperators

namespace SharpSparseBases

universe u v

section Multiplicity

variable {C Cell : Type u} [Fintype C] [DecidableEq Cell]

def MarkedCells (E : C→Finset Cell) : Finset Cell := Finset.univ.biUnion E

end Multiplicity

section Grid

variable {d : ℕ} {X C Y : Type u} {Z : Fin d→Type u}
  [Fintype X] [DecidableEq X] [Fintype C] [DecidableEq C] [Fintype Y] [DecidableEq Y]
  [∀ i,Fintype (Z i)] [∀ i,DecidableEq (Z i)]

abbrev GridTuple (Z : Fin d→Type u) := ∀ i,Z i

abbrev GridCell (X Y : Type u) (Z : Fin d→Type u) := X × GridTuple Z × Y

abbrev GridIndex (b : Fin d→ℕ) := ∀ i,Fin (b i)

abbrev GridDraw (Z : Fin d→Type u) (b : Fin d→ℕ) := ∀ i,Fin (b i)→Z i

structure PartialGridLatin (E : C→Finset (GridCell X Y Z)) : Prop where
  last_unique : ∀ c x z y y', (x,z,y)∈E c → (x,z,y')∈E c → y=y'
  row_unique : ∀ c x x' z y, (x,z,y)∈E c → (x',z,y)∈E c → x=x'
  middle_unique : ∀ c x y z z' (i : Fin d), (x,z,y)∈E c → (x,z',y)∈E c →
    (∀ j, j≠i → z j=z' j) → z i=z' i

def gridValue {b : Fin d→ℕ} (g : GridDraw Z b) (u : GridIndex b) : GridTuple Z :=
  fun i=>g i (u i)

def rawRowSites {b : Fin d→ℕ} (F : Finset (GridCell X Y Z)) (g : GridDraw Z b) (x : X) :
    Finset (GridIndex b × Y) :=
  Finset.univ.filter (fun p=>(x,gridValue g p.1,p.2)∈F)

structure RetainedGrid {b : Fin d→ℕ} (F : Finset (GridCell X Y Z)) (g : GridDraw Z b) where
  sites : X→Finset (GridIndex b × Y)
  sub_raw : ∀ x,sites x⊆rawRowSites F g x
  unique_column : ∀ x,Set.InjOn Prod.snd (sites x : Set (GridIndex b × Y))

def GridRowColumns {b : Fin d→ℕ} {F : Finset (GridCell X Y Z)} {g : GridDraw Z b}
    (G : RetainedGrid F g) (x : X) : Finset Y := (G.sites x).image Prod.snd

end Grid

section Trim

variable {I : Type u} {Y : Type v} [DecidableEq I] [DecidableEq Y]

end Trim

section Retention

variable {d : ℕ} {X C Y : Type u} {Z : Fin d→Type u}
  [Fintype X] [DecidableEq X] [Fintype C] [DecidableEq C] [Fintype Y] [DecidableEq Y]
  [∀ i,Fintype (Z i)] [∀ i,DecidableEq (Z i)]

end Retention

section UniformGrid

variable {d : ℕ} {Z : Fin d→Type u} [∀ i,Fintype (Z i)] [∀ i,DecidableEq (Z i)]
  [∀ i,Nonempty (Z i)] {b : Fin d→ℕ}

end UniformGrid

section CollisionMoments

variable {d : ℕ} {X C Y : Type u} {Z : Fin d→Type u}
  
  [∀ i,Fintype (Z i)] [∀ i,Nonempty (Z i)] {b : Fin d→ℕ}

end CollisionMoments

end SharpSparseBases

