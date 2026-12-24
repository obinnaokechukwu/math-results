module
public import TuranConvex.CompareShapeVariationManuscriptLiteralFourierPairing
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Module
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import TuranConvex.ManuscriptActualIndicatorProfileRealBallNormalizedAE

open MeasureTheory Set Metric
open scoped ENNReal

namespace TuranConvex

public theorem manuscript_actual_indicator_profile_real_ball_normalized_ae_export
    {d : ℕ} (K : Set (EuclideanSpace ℝ (Fin (d+1)))) (hK : IsCompact K)
    (hSym : ∀ x ∈ K, -x ∈ K)
    (hb : 0 < (volume : Measure (EuclideanSpace ℝ (Fin (d+1)))).real K)
    (hh : ∀ θ : sphere (0 : EuclideanSpace ℝ (Fin (d+1))) 1,
      0 < sSup ((fun y => inner ℝ (θ : EuclideanSpace ℝ (Fin (d+1))) y) '' K)) :
    let E := EuclideanSpace ℝ (Fin (d+1))
    let μ : Measure E := volume
    let ν := μ.toSphere
    let σ := (ν univ)⁻¹ • ν
    let S := closedBall (0 : E) 1
    let b := μ.real S
    let Θ := compareShapeVariation_manuscriptLiteralFourier
      (K.indicator (fun _ : E => (↑((μ.real K)⁻¹) : ℂ)))
    let h := fun θ : sphere (0 : E) 1 => sSup ((fun y => inner ℝ (θ : E) y) '' K)
    ∀ᵐ θ : sphere (0 : E) 1 ∂σ,
      ∃ U : E → ℂ, tsupport U ⊆ S ∧ Integrable U ∧ MemLp U 2 μ ∧
        (∀ x, (U x).im = 0) ∧
        (∀ L : E ≃ₗᵢ[ℝ] E, (U ∘ L) =ᵐ[μ] U) ∧
        (∫ x, U x ∂μ) = (b : ℂ) ∧
        ∀ ξ, compareShapeVariation_manuscriptLiteralFourier U ξ =
          (b : ℂ) * Θ ((‖ξ‖ / h θ) • (θ : E)) := by
  exact manuscript_actual_indicator_profile_real_ball_normalized_ae K hK hSym hb hh

end TuranConvex
