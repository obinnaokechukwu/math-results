module
public import ChallengeData.WitnessPrivateDraw
import all ChallengeData.WitnessGreedy
import all ChallengeData.WitnessProbability

@[expose] public section

namespace SharpSparseBases

universe u v w

variable {I : Type u} {α : I → Type v} {T : Type w}

variable [DecidableEq I] [DecidableEq T]

end SharpSparseBases

