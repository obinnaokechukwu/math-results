module
public import ChallengeData.WitnessDiagonalCount
public import ChallengeData.WitnessPositionAverage

@[expose] public section

namespace SharpSparseBases

open WeightedMarked

universe u v

variable {U : Type u} {V : Type v} [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V]

variable {n b k : ℕ}

end SharpSparseBases

