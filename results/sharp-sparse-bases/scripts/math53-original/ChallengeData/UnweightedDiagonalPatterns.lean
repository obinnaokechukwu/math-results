module
public import ChallengeData.WitnessDiagonalPatterns
public import ChallengeData.UnweightedDiagonalScalar
import all ChallengeData.WitnessProbability
import all ChallengeData.WitnessGreedy

@[expose] public section

namespace SharpSparseBases

open WeightedMarked

universe u

variable {A X Last : Type u} [DecidableEq A] {d b k : ℕ} {Z : Fin d→Type u}

end SharpSparseBases

