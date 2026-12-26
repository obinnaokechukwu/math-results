module
public import ChallengeData.WeightedFiniteGreedy
public import ChallengeData.WeightedGridCoincidences

@[expose] public section

open scoped BigOperators

namespace SharpSparseBases

open WeightedMarked WeightedGreedy

section

variable {X C : Type} {d N:ℕ} {Z:Fin d→Type}
  [Fintype X] [DecidableEq X] [Fintype C] [DecidableEq C]
  [∀i,Fintype (Z i)] [∀i,DecidableEq (Z i)]

end

end SharpSparseBases

