module
public import ChallengeData.WeightedCoverAssembly
public import ChallengeData.WeightedSourceGrid
import Mathlib.Tactic

@[expose] public section

open scoped BigOperators

namespace SharpSparseBases.WeightedAsymptotic.Parameters

universe u

variable {d : ℕ} (P : Parameters d)

variable {X Y C : Type u} {Z : Fin d→Type u}
  [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype C]
  [∀ i,Fintype (Z i)] [∀ i,DecidableEq (Z i)] [∀ i,Nonempty (Z i)]

end SharpSparseBases.WeightedAsymptotic.Parameters

