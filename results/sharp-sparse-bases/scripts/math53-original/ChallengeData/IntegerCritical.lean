module
public import ChallengeData.IntegerUpper

@[expose] public section

open Filter Topology Real

namespace SharpSparseBases

noncomputable def criticalIntegerScale (N : ℕ) : ℝ :=
  (N:ℝ)^((1:ℝ)/2)*log (log (N:ℝ))/log (N:ℝ)

end SharpSparseBases

