module
public import ChallengeData.WitnessPrivateDraw
import all ChallengeData.WitnessGreedy
import all ChallengeData.WitnessProbability

@[expose] public section

namespace SharpSparseBases

universe u v

variable {I : Type u} {α : I→Type v} [Fintype I] [DecidableEq I]
  [∀ i,Fintype (α i)] [∀ i,Nonempty (α i)]

end SharpSparseBases

