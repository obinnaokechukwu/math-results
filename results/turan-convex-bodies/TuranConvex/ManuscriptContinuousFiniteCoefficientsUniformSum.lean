module
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

public section
open Set
open scoped BigOperators
namespace TuranConvex

/-- Compactness bounds the actual continuous finite coefficient family
in its finite absolute coefficient sum, with a single real constant. -/
theorem manuscript_continuous_finite_coefficients_uniform_sum
    {S : Type*} [TopologicalSpace S] [CompactSpace S]
    {r : ℕ} (q : S → Fin (r+1) → ℝ)
    (hq : ∀ j, Continuous (fun θ => q θ j)) :
    ∃ C ≥ 0, ∀ θ : S, (∑ j : Fin (r+1), |q θ j|) ≤ C := by
  let J (θ : S) : ℝ := ∑ j : Fin (r+1), |q θ j|
  have hJ : Continuous J := continuous_finsetSum _ (fun j _ => (hq j).abs)
  obtain ⟨C₀,hC₀⟩ := (isCompact_range hJ).bddAbove
  let C := max C₀ 0
  exact ⟨C,le_max_right _ _,fun θ => (hC₀ ⟨θ,rfl⟩).trans (le_max_left _ _)⟩

end TuranConvex
