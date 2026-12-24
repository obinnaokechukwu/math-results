module
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith

public section
namespace TuranConvex

theorem compareShapeVariation_uniformSupportValueBound
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E]
    (F : ℝ → E → ℝ) (F₀ : E → ℝ)
    (hF₀ : ContinuousOn F₀ (Metric.sphere (0:E) 1))
    (hconv : ∀ ε > 0, ∃ δ > 0, ∀ s : ℝ, s ≠ 0 → |s| < δ →
      ∀ θ ∈ Metric.sphere (0:E) 1, |F s θ-F₀ θ| < ε) :
    ∃ B : ℝ, 0 ≤ B ∧ ∃ δ > 0, ∀ s : ℝ, s ≠ 0 → |s| < δ →
      ∀ θ ∈ Metric.sphere (0:E) 1, |F s θ| ≤ B := by
  have hc := isCompact_sphere (0:E) (1:ℝ)
  have hnorm : ContinuousOn (fun θ => ‖F₀ θ‖) (Metric.sphere (0:E) 1) := hF₀.norm
  obtain ⟨B,hB⟩ := (hc.image_of_continuousOn hnorm).bddAbove
  obtain ⟨δ,hδ,hunif⟩ := hconv 1 zero_lt_one
  refine ⟨max B 0+1, add_nonneg (le_max_right _ _) zero_le_one, δ,hδ, ?_⟩
  intro s hs hsmall θ hθ
  have hb : ‖F₀ θ‖ ≤ B := hB ⟨θ,hθ,rfl⟩
  have hw := dist_triangle (F s θ) (F₀ θ) 0
  simp only [dist_eq_norm, sub_zero, Real.norm_eq_abs] at hw hb
  linarith only [hw,hb,hunif s hs hsmall θ hθ,le_max_left B (0:ℝ)]

end TuranConvex
