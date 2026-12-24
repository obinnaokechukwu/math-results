module
public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
public import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

public section
open Metric
open scoped InnerProductSpace

namespace TuranConvex

theorem compareShapeVariation_unitSphere_isometryTransitive
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (x y : sphere (0:E) 1) : ∃ Q : E ≃ₗᵢ[ℝ] E, Q (x:E) = (y:E) := by
  have hx : ‖(x:E)‖ = 1 := by
    simpa only [mem_sphere,dist_eq_norm,sub_zero] using x.property
  have hy : ‖(y:E)‖ = 1 := by
    simpa only [mem_sphere,dist_eq_norm,sub_zero] using y.property
  exact ⟨_, Submodule.reflection_sub (hx.trans hy.symm)⟩

end TuranConvex
