module
public import ChallengeData.WeightedGrid
import Mathlib.Tactic

@[expose] public section

namespace SharpSparseBases

universe u

variable {d : ℕ} {X Y C : Type u} {Z : Fin d→Type u}

abbrev GridAxisValue (X Y : Type u) (Z : Fin d→Type u) := X ⊕ (Y ⊕ (Σ i,Z i))

def gridCellTuple (p : GridCell X Y Z) : Fin (d+2)→GridAxisValue X Y Z :=
  Fin.cases (.inl p.1) (Fin.lastCases (.inr (.inl p.2.2)) (fun i=>.inr (.inr ⟨i,p.2.1 i⟩)))

def gridDelete (i : Fin (d+2)) (p : GridCell X Y Z) :=
  deleteCoordinate i (gridCellTuple p)

end SharpSparseBases

