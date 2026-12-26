module
public import ChallengeData.WeightedGridMatching
import all ChallengeData.WitnessProbability
import Mathlib.Tactic

@[expose] public section

open scoped BigOperators

namespace SharpSparseBases

universe u

variable {d : ℕ} {X Y C : Type u} {Z : Fin d→Type u}
  [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype C]
  [∀ i,Fintype (Z i)] [∀ i,DecidableEq (Z i)] [∀ i,Nonempty (Z i)] {b : Fin d→ℕ}

end SharpSparseBases

