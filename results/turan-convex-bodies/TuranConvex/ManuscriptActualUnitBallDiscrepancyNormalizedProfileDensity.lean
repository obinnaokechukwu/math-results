module
public import TuranConvex.ManuscriptUnitBallSignedProjectionDensity
public import Mathlib.MeasureTheory.Measure.OpenPos
import TuranConvex.ManuscriptScalarSignedProjectionNormalization

open MeasureTheory Set Metric

namespace TuranConvex

public theorem manuscript_actual_unit_ball_discrepancy_normalized_profile_density
    {d : ℕ} (e : EuclideanSpace ℝ (Fin (d+1))) (he : ‖e‖ = 1)
    (D : EuclideanSpace ℝ (Fin (d+1)) → ℂ) (hD : Integrable D)
    (hS : tsupport D ⊆ closedBall 0 1)
    (u : ℝ → ℂ) (hu : Function.Even u) (η : ℝ)
    (hDNorm : (∫ x, ‖D x‖) ≤
      (volume : Measure (EuclideanSpace ℝ (Fin (d+1)))).real (closedBall 0 1) * Real.sqrt η)
    (hDF : ∀ ξ, compareShapeVariation_manuscriptLiteralFourier D ξ =
      (↑((volume : Measure (EuclideanSpace ℝ (Fin (d+1)))).real (closedBall 0 1)) : ℂ) *
        u ‖ξ‖) :
    ∃ ρ : ℝ → ℂ, Integrable ρ ∧ Function.support ρ ⊆ Icc (-1) 1 ∧
      (∫ s, ‖ρ s‖) ≤ Real.sqrt η ∧ manuscript_scalar_negative_fourier ρ = u := by
  let E := EuclideanSpace ℝ (Fin (d+1))
  let μ : Measure E := volume
  let b := μ.real (closedBall (0 : E) 1)
  have hb : 0 < b := ENNReal.toReal_pos
    (measure_closedBall_pos μ (0 : E) zero_lt_one).ne'
    ((isCompact_closedBall (0 : E) 1).measure_lt_top (μ := μ)).ne
  obtain ⟨H,hH,hHS,hBound,hLine⟩ := manuscript_unit_ball_signed_projection_density e he D hD hS
  have hF (t : ℝ) : manuscript_scalar_negative_fourier H t = (↑b : ℂ) * u t := by
    have ht : ‖t • e‖ = |t| := by rw [norm_smul,he,mul_one,Real.norm_eq_abs]
    have hAbs : u |t| = u t := by
      rcases le_or_gt 0 t with ht' | ht'
      · rw [abs_of_nonneg ht']
      · rw [abs_of_neg ht']
        exact hu t
    calc
      _ = compareShapeVariation_manuscriptLiteralFourier D (t • e) := (hLine t).symm
      _ = (↑b : ℂ) * u ‖t • e‖ := hDF _
      _ = _ := by rw [ht,hAbs]
  exact manuscript_scalar_signed_projection_normalization H u hH hHS b hb η
    (hBound.trans hDNorm) hF

end TuranConvex
