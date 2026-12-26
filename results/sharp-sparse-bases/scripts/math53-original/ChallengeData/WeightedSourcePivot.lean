module
public import ChallengeData.WeightedPivotAsymptotic
public import ChallengeData.WeightedSourceGrid
import Mathlib.Tactic

@[expose] public section

open Filter Topology

open scoped BigOperators

namespace SharpSparseBases.WeightedAsymptotic.Parameters

variable {d : ℕ} (P : Parameters d)

section Actual

universe u

variable {X Y C : Type u} {Z : Fin d→Type u}
  [Fintype Y] [DecidableEq Y] [DecidableEq X] [Fintype C]
  [∀ i,DecidableEq (Z i)]

end Actual

end SharpSparseBases.WeightedAsymptotic.Parameters

