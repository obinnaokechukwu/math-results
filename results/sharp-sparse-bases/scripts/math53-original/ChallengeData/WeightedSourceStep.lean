module
public import ChallengeData.WeightedCompleteStep
public import ChallengeData.WeightedCoverRestriction
import Mathlib.Tactic

@[expose] public section

open scoped BigOperators

namespace SharpSparseBases.WeightedAsymptotic.Parameters

variable {d : ℕ} (P : Parameters d)

variable {X C : Type} {Z : Fin d→Type} {N : ℕ}
  [Fintype X] [DecidableEq X] [Fintype C] [DecidableEq C]
  [∀ i,Fintype (Z i)] [∀ i,DecidableEq (Z i)] [∀ i,Nonempty (Z i)]

end SharpSparseBases.WeightedAsymptotic.Parameters

