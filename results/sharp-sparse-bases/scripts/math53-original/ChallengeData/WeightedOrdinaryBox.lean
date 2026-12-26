module
public import ChallengeData.WeightedActualOrdinary
public import ChallengeData.WeightedCostEnvelope
public import ChallengeData.WeightedCoverAssembly
import all ChallengeData.WitnessGreedy
import all ChallengeData.WeightedGreedy

@[expose] public section

open Filter Topology

open scoped BigOperators

namespace SharpSparseBases

open WeightedMarked WeightedGreedy WeightedAsymptotic

namespace WeightedAsymptotic.Parameters

variable {d N:ℕ} (P:Parameters d)

variable {X C:Type} {Z:Fin d→Type}
  [Fintype X] [DecidableEq X] [Fintype C] [DecidableEq C]
  [∀i,DecidableEq (Z i)]

end WeightedAsymptotic.Parameters

end SharpSparseBases

