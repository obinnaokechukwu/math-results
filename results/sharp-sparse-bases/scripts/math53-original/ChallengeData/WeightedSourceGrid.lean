module
public import ChallengeData.WeightedGridAsymptotic
public import ChallengeData.WeightedParameters
import Mathlib.Tactic

@[expose] public section

open Filter Topology

open scoped BigOperators

namespace SharpSparseBases.WeightedAsymptotic.Parameters

variable {d : ℕ} (P : Parameters d)

universe u

variable {X Y C : Type u} {Z : Fin d→Type u}
  [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype C]
  [∀ i,Fintype (Z i)] [∀ i,DecidableEq (Z i)] [∀ i,Nonempty (Z i)]

end SharpSparseBases.WeightedAsymptotic.Parameters

