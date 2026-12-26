module
public import ChallengeData.WeightedOrdinaryEnvelope
public import ChallengeData.WeightedGridBridge

@[expose] public section

open scoped BigOperators

namespace SharpSparseBases.WeightedAsymptotic.Parameters

open WeightedMarked WeightedGreedy

variable {d N:ℕ} (P:Parameters d)

variable {X C:Type} {Z:Fin d→Type}
  [Fintype X] [DecidableEq X] [Fintype C] [DecidableEq C]
  [∀i,DecidableEq (Z i)]

end SharpSparseBases.WeightedAsymptotic.Parameters

