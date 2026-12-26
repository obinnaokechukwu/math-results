module
public import ChallengeData.WitnessAxisPattern

@[expose] public section

namespace SharpSparseBases

open WeightedMarked

universe u v

variable {U : Type u} {V : Type v} [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V]

noncomputable def matchingFamily : Finset (Finset (U×V)) :=
  by classical exact Finset.univ.filter isMatching

noncomputable def matchingPolynomial (w : U×V→ℝ) : ℝ :=
  ∑ M∈matchingFamily,∏ p∈M,w p

end SharpSparseBases

