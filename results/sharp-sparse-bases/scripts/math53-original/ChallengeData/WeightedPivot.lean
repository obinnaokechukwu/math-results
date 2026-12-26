module
public import ChallengeData.WeightedGrid
public import ChallengeData.WitnessRetention
public import ChallengeData.UnweightedPivot
import all ChallengeData.WitnessProbability
import Mathlib.Tactic

@[expose] public section

open scoped BigOperators

namespace SharpSparseBases

universe u

section Pivot

variable {X Y I : Type u} [DecidableEq X]
  [Fintype Y] [DecidableEq Y] [Fintype I] [DecidableEq I]

end Pivot

section WeightedSampling

variable {X Y C : Type u} {d : ℕ} {Z : Fin d→Type u}
  [Fintype C] [DecidableEq Y] [DecidableEq X] [∀ i,DecidableEq (Z i)]

end WeightedSampling

end SharpSparseBases

