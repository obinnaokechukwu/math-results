module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Topology.Order.Compact

public section

namespace TuranConvex

theorem compareShapeVariation_unitSphereGradient_compactControls
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E]
    (G : E → E) (hG : ContinuousOn G (Metric.sphere (0 : E) 1)) :
    (∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ Metric.sphere (0 : E) 1, ‖G x‖ ≤ M) ∧
    (∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ x ∈ Metric.sphere (0 : E) 1, ∀ y ∈ Metric.sphere (0 : E) 1,
        ‖x-y‖ < δ → ‖G x-G y‖ < ε) := by
  have hc := isCompact_sphere (0 : E) (1 : ℝ)
  constructor
  · have hn : ContinuousOn (fun x => ‖G x‖) (Metric.sphere (0 : E) 1) := hG.norm
    obtain ⟨M, hM⟩ := (hc.image_of_continuousOn hn).bddAbove
    refine ⟨max M 0, le_max_right _ _, ?_⟩
    intro x hx
    exact (hM ⟨x, hx, rfl⟩).trans (le_max_left _ _)
  · intro ε he
    obtain ⟨δ, hδ, h⟩ := Metric.uniformContinuousOn_iff.mp
      (hc.uniformContinuousOn_of_continuous hG) ε he
    refine ⟨δ, hδ, ?_⟩
    intro x hx y hy hxy
    simpa only [dist_eq_norm] using h x hx y hy (by simpa only [dist_eq_norm] using hxy)

end TuranConvex
