module
public import ChallengeData.CountingAsymptotics
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public section

namespace SharpSparseBases

open Real Filter Topology

open scoped BigOperators

universe u

noncomputable def sparseU (h : ℕ) (N m : ℝ) : ℝ :=
  log (N^((h:ℝ)⁻¹)*log N/m)

noncomputable def sparseValue (h : ℕ) (N m : ℝ) : ℝ :=
  (h:ℝ)^2/(h-1:ℕ)*m*sparseU h N m/log N

def otherCost {h : ℕ} {α : Fin h→Type u} (row : Fin h) (B : Box α) : ℕ :=
  ∑ i∈Finset.univ.erase row, (B i).card

end SharpSparseBases

