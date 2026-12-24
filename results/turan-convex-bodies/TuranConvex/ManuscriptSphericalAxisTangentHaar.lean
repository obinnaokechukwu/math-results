module
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Analysis.InnerProductSpace.LinearMap
import TuranConvex.ManuscriptSphericalAxisTangentIsometry
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

open MeasureTheory

namespace TuranConvex

/-- Genuine product Haar measure on the actual axial/transverse chart.
The transverse dimension is exactly one less than the ambient dimension,
including the one-dimensional transverse case. -/
public theorem manuscript_spherical_axis_tangent_haar
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (θ : E) (hθ : ‖θ‖ = 1) :
    let W := LinearMap.ker ((innerSL ℝ θ).toLinearMap)
    Module.finrank ℝ W + 1 = Module.finrank ℝ E ∧
    ∃ e : WithLp 2 (ℝ × W) ≃ₗᵢ[ℝ] E,
      (∀ (r : ℝ) (v : W), e (WithLp.toLp 2 (r,v)) = r • θ + (v:E)) ∧
      (∀ x : E, (e.symm x).fst = inner ℝ θ x ∧
        ((e.symm x).snd:E) = x - (inner ℝ θ x) • θ) ∧
      MeasurePreserving (fun p : ℝ × W => e (WithLp.toLp 2 p))
        ((volume : Measure ℝ).prod (volume : Measure W)) volume := by
  intro W
  let n : E →ₗ[ℝ] ℝ := (innerSL ℝ θ).toLinearMap
  have hself : inner ℝ θ θ = 1 := by rw [real_inner_self_eq_norm_sq,hθ,one_pow]
  have hSurj : Function.Surjective n := by
    intro t
    refine ⟨t • θ,?_⟩
    change inner ℝ θ (t • θ) = t
    rw [real_inner_smul_right,hself,mul_one]
  have hn := n.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hSurj,finrank_top,Module.finrank_self] at hn
  have hRank : Module.finrank ℝ W+1 = Module.finrank ℝ E :=
    (Nat.add_comm _ _).trans hn
  obtain ⟨e,he,he'⟩ := manuscript_spherical_axis_tangent_isometry θ hθ
  exact ⟨hRank,e,he,he',e.measurePreserving.comp (WithLp.volume_preserving_toLp ℝ W)⟩

end TuranConvex
