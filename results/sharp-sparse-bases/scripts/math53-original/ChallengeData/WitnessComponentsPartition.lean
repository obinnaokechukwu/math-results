module
public import ChallengeData.WitnessEdgeCount
public import ChallengeData.WitnessIndependence
import all ChallengeData.WitnessProbability
import all ChallengeData.WitnessGreedy

@[expose] public section

namespace SharpSparseBases

universe u v w

variable {I : Type u} {T : Type v} [DecidableEq I] [DecidableEq T]

end SharpSparseBases

