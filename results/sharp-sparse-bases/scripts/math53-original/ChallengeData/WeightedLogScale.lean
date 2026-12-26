module
public import ChallengeData.WeightedFiniteGreedy
public import ChallengeData.CountingAsymptotics

@[expose] public section

open Filter Topology

open scoped BigOperators

namespace SharpSparseBases.WeightedAsymptotic

def LogScale (N f:ℕ→ℝ) (a:ℝ) : Prop :=
  (∀ᶠ n in atTop,0<f n) ∧ Tendsto (fun n=>Real.log (f n)/Real.log (N n)) atTop (𝓝 a)

end SharpSparseBases.WeightedAsymptotic

