module
public import ChallengeData.UnweightedColoredEdges
public import ChallengeData.WitnessMatchingEnumeration
public import ChallengeData.WitnessRetention
import all ChallengeData.WitnessGreedy
import all ChallengeData.WitnessProbability

@[expose] public section

namespace SharpSparseBases

open WeightedMarked

universe u v

variable {U : Type u} {V : Type v} [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V]

variable {n b k : ℕ}

end SharpSparseBases

