module
public import ChallengeData.WitnessAxisPattern

@[expose] public section

namespace SharpSparseBases

open WeightedMarked

universe u v

variable {U : Type u} {V : Type v} [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V]

variable {b k n : ℕ}

end SharpSparseBases

