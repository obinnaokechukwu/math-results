module
public import ChallengeData.UnweightedClosed
public import ChallengeData.WitnessComponentsPartition
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

namespace SharpSparseBases

universe u

variable {A X Last : Type u} {d b k : ℕ} {Z : Fin d→Type u} [DecidableEq A]

variable (w₁ w₂ : UnweightedWitness A d b k)

end SharpSparseBases

