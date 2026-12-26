module
public import ChallengeData.PrimeConsumers
public import ChallengeData.SparseBoxConsequences
public import ChallengeData.WeightedGridThinning

@[expose] public section

open Filter Topology Real

open scoped BigOperators

namespace SharpSparseBases

universe u

variable {d : ℕ} {X A Y : Type u} {Z : Fin d→Type u}
  [Fintype X] [∀ i,Fintype (Z i)] [DecidableEq X] [DecidableEq Y] [∀ i,DecidableEq (Z i)]

end SharpSparseBases

