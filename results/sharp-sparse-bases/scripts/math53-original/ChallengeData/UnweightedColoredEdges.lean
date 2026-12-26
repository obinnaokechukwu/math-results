module
public import ChallengeData.UnweightedJointBound
public import ChallengeData.WitnessAxisPattern

@[expose] public section

namespace SharpSparseBases

open WeightedMarked

universe u

variable {A : Type u} {d b k : ℕ} [DecidableEq A]

variable (w₁ w₂ : UnweightedWitness A d b k)

end SharpSparseBases

