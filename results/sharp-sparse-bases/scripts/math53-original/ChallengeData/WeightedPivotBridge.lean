module
public import ChallengeData.WeightedGridCoincidences
public import ChallengeData.WeightedPivot
import Mathlib.Tactic

@[expose] public section

open scoped BigOperators

namespace SharpSparseBases

universe u

variable {d : ℕ} {X Y C : Type u} {Z : Fin d→Type u}
  [Fintype Y] [DecidableEq Y] [DecidableEq X] [Fintype C]
  [∀ i,DecidableEq (Z i)] {b : Fin d→ℕ}

end SharpSparseBases

