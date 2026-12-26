module
public import ChallengeData.WitnessMatchPartition
public import ChallengeData.WeightedMatchPolynomial
public import ChallengeData.WitnessProbability
import all ChallengeData.WitnessProbability
import all ChallengeData.WitnessGreedy

@[expose] public section

namespace SharpSparseBases

open WeightedMarked

universe u v

variable {U : Type u} {V : Type v} [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V]

variable {b k n : ℕ}

end SharpSparseBases

