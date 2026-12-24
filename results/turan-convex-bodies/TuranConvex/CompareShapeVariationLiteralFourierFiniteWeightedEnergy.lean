module
public import TuranConvex.CompareShapeVariationLiteralFourierContinuousBounded

open MeasureTheory

namespace TuranConvex

public theorem compareShapeVariation_literalFourier_finite_weighted_energy
    {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℂ)
    (w : EuclideanSpace ℝ (Fin d) → ℝ) (hf : Integrable f) (hw : Integrable w) :
    Integrable (fun ξ => w ξ * ‖compareShapeVariation_manuscriptLiteralFourier f ξ‖^2) := by
  let F := compareShapeVariation_manuscriptLiteralFourier f
  let M := ∫ x, ‖f x‖
  have hF := compareShapeVariation_literalFourier_continuous_bounded f hf
  have hG : Continuous (fun ξ => ‖F ξ‖ ^ 2) := hF.1.norm.pow 2
  refine (hw.norm.mul_const (M^2)).mono' (hw.aestronglyMeasurable.mul
    hG.aestronglyMeasurable) ?_
  refine ae_of_all _ fun ξ => ?_
  have hsq : ‖F ξ‖ ^ 2 ≤ M^2 := pow_le_pow_left₀ (norm_nonneg _) (hF.2 ξ) _
  change ‖w ξ * ‖F ξ‖ ^ 2‖ ≤ ‖w ξ‖ * M^2
  rw [norm_mul, Real.norm_of_nonneg (sq_nonneg ‖F ξ‖)]
  exact mul_le_mul_of_nonneg_left hsq (norm_nonneg _)
end TuranConvex
