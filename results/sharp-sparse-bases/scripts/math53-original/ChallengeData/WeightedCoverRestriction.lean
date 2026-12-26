module
public import ChallengeData.WeightedCoverAssembly
import Mathlib.Tactic

@[expose] public section

namespace SharpSparseBases

universe u

variable {d : ℕ} {X Y C : Type u} {Z : Fin d→Type u}
  [DecidableEq C] [DecidableEq X] [DecidableEq Y] [∀ i,DecidableEq (Z i)]

end SharpSparseBases

