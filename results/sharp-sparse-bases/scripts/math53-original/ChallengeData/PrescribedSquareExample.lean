module
public import ChallengeData.PrescribedBudgetLowerLimit
public import ChallengeData.PrescribedBudgetUpper
public import ChallengeData.SolvedGridBridge

@[expose] public section

open Filter Topology Real

open scoped BigOperators

namespace SharpSparseBases.WeightedAsymptotic

noncomputable def squareColumnRaw (a N : ℝ) : ℝ := N^((1:ℝ)/2)/(log N)^a

noncomputable def squareColumnCap (a N : ℝ) : ℕ := ⌊squareColumnRaw a N⌋₊

end SharpSparseBases.WeightedAsymptotic

