module
public import ChallengeData.UnweightedDiagonalScalar
public import ChallengeData.UnweightedWitness

@[expose] public section

namespace SharpSparseBases

open WeightedMarked

universe u

variable {A : Type u} [Fintype A] [DecidableEq A] {k : ℕ}

end SharpSparseBases

