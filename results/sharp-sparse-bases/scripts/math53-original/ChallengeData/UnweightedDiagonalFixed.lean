module
public import ChallengeData.UnweightedDiagonalPatterns
public import ChallengeData.UnweightedInjectionAverage

@[expose] public section

namespace SharpSparseBases

open WeightedMarked

universe u

variable {A X Last : Type u} [DecidableEq A] {d b k : ℕ} {Z : Fin d→Type u}

variable [∀ i,Fintype (Z i)] [∀ i,Nonempty (Z i)] [Fintype Last] [Nonempty Last] [DecidableEq Last]

end SharpSparseBases

