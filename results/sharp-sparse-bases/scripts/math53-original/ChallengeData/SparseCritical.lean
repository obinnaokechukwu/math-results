module
public import ChallengeData.SparseFullTableConclusions
public import ChallengeData.SparseBalanced

@[expose] public section

namespace SharpSparseBases

open Real Filter Topology

open scoped Pointwise

universe u

noncomputable def criticalScale (h : ℕ) (N : ℝ) : ℝ :=
  N^((1:ℝ)/h)*log (log N)/log N

noncomputable def worstCostsAtMost {A : Type u} [Fintype A] (m : ℕ)
    (cost : Finset A→ℕ) : ℕ := (smallLists A m).sup cost

end SharpSparseBases

