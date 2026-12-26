module
public import ChallengeData.WeightedLogScale
public import ChallengeData.CountingLower
import Mathlib.Tactic

@[expose] public section

open Filter Topology

open scoped BigOperators

namespace SharpSparseBases.WeightedAsymptotic

variable {d : ℕ}

noncomputable def budgetLambda (N m : ℝ) (t : Fin (d+1)→ℝ) : ℝ :=
  Real.log (N*Real.log N/(m*∏ i,t i))

end SharpSparseBases.WeightedAsymptotic

