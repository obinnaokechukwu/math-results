module
public import ChallengeData.WeightedGrid
import all ChallengeData.WitnessProbability
import Mathlib.Tactic

@[expose] public section

open scoped BigOperators

namespace SharpSparseBases

universe u

variable {d : ℕ} {X Y : Type u} {Z : Fin d→Type u}
  [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  [∀ i,Fintype (Z i)] [∀ i,DecidableEq (Z i)] [∀ i,Nonempty (Z i)] {b : Fin d→ℕ}

section Within

noncomputable local instance (p : Prop) : Decidable p := Classical.propDecidable p

variable {C : Type u} [Fintype C]

abbrev CrossIndex (b : Fin d→ℕ) (Y : Type u) := GridIndex b×GridIndex b×Y

end Within

end SharpSparseBases

