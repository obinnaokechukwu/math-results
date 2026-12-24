module
public import TuranConvex.CompareShapeVariationManuscriptLiteralFourierPairing
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import TuranConvex.ManuscriptOriginalEuclideanFrequencyEquiv
import TuranConvex.ManuscriptOriginalLiteralFourierLinearTransport
import TuranConvex.ManuscriptOriginalLinearVolumeTransfer

open MeasureTheory

namespace TuranConvex

public theorem manuscript_original_literal_fourier_gap_linear_invariant
    {d : ℕ} (L : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d))
    (f g : EuclideanSpace ℝ (Fin d) → ℂ) :
    (∫ ξ, ‖compareShapeVariation_manuscriptLiteralFourier (fun x => f (L.symm x)) ξ -
      compareShapeVariation_manuscriptLiteralFourier (fun x => g (L.symm x)) ξ‖) =
    ∫ ξ, ‖compareShapeVariation_manuscriptLiteralFourier f ξ -
      compareShapeVariation_manuscriptLiteralFourier g ξ‖ := by
  let E := EuclideanSpace ℝ (Fin d)
  let μ : Measure E := volume
  let c := |LinearMap.det (L : E →ₗ[ℝ] E)|
  have hc : c ≠ 0 := abs_ne_zero.mpr (LinearEquiv.isUnit_det' L.toLinearEquiv).ne_zero
  have hc0 : 0 ≤ c := abs_nonneg _
  obtain ⟨T,hInner,hDet⟩ := manuscript_original_euclidean_frequency_equiv_exists L
  let W := fun ξ : E => ‖compareShapeVariation_manuscriptLiteralFourier f ξ -
      compareShapeVariation_manuscriptLiteralFourier g ξ‖
  have hRec : |LinearMap.det (T.symm : E →ₗ[ℝ] E)| = c⁻¹ := by
    have H : LinearMap.det (T.symm : E →ₗ[ℝ] E) = (LinearMap.det (T : E →ₗ[ℝ] E))⁻¹ :=
      LinearEquiv.det_coe_symm T.toLinearEquiv
    rw [H,hDet,abs_inv]
  have hInt : (∫ ξ : E, W (T ξ) ∂μ) = c⁻¹ * ∫ ξ : E, W ξ ∂μ := by
    have H := manuscript_original_linear_volume_comp_symm_integral T.symm W
    simpa only [ContinuousLinearEquiv.symm_symm, hRec, smul_eq_mul] using H
  calc
    _ = ∫ ξ : E, c*W (T ξ) ∂μ := by
      apply integral_congr_ae
      exact ae_of_all μ fun ξ => by
        change ‖compareShapeVariation_manuscriptLiteralFourier (fun x => f (L.symm x)) ξ -
          compareShapeVariation_manuscriptLiteralFourier (fun x => g (L.symm x)) ξ‖ =
          c*W (T ξ)
        rw [manuscript_original_literal_fourier_linear_transport L T hInner f ξ,
          manuscript_original_literal_fourier_linear_transport L T hInner g ξ,
          ← mul_sub,Complex.norm_mul,Complex.norm_real,Real.norm_of_nonneg hc0]
    _ = c*(∫ ξ : E, W (T ξ) ∂μ) := integral_const_mul _ _
    _ = _ := by rw [hInt,← mul_assoc,mul_inv_cancel₀ hc,one_mul]

end TuranConvex
