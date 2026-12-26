module
public import ChallengeData.WeightedOrdering

@[expose] public section

open scoped BigOperators

namespace SharpSparseBases.WeightedMarked

noncomputable def nuStar (N b k T ell:ℕ) : ℝ :=
  (k:ℝ)*b.choose k*((ell:ℝ)/N)*((T:ℝ)/N)^(k-1)

noncomputable def tauScale (N b k T:ℕ) : ℝ := (N:ℝ)/((b-k+1:ℕ)*T)

end SharpSparseBases.WeightedMarked

