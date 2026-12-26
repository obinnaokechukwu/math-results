module
public import ChallengeData.PrescribedBudget
import Mathlib.Tactic

@[expose] public section

open Filter Topology

open scoped BigOperators

namespace SharpSparseBases.WeightedAsymptotic

variable {d : ℕ}

def BudgetRange (N m : ℕ→ℝ) (t : Fin (d+1)→ℕ→ℝ) : Prop :=
  Tendsto N atTop atTop ∧ LogScale N m (1/(d+2:ℕ)) ∧
  (∀ i,∀ᶠ n in atTop,0<t i n) ∧
  Tendsto (fun n=>budgetLambda (N n) (m n) (fun i=>t i n)) atTop atTop ∧
  Tendsto (fun n=>budgetLambda (N n) (m n) (fun i=>t i n)/Real.log (N n)) atTop (𝓝 0) ∧
  Tendsto (fun n=>(∑ i,t i n)/(m n*budgetLambda (N n) (m n) (fun i=>t i n)/Real.log (N n))) atTop (𝓝 0)

end SharpSparseBases.WeightedAsymptotic

