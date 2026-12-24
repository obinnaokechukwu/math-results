module
public import TuranConvex.CompareShapeVariationManuscriptLiteralFourierPairing
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import TuranConvex.ManuscriptOriginalLinearVolumeTransfer
import Mathlib.Analysis.Complex.Basic

open MeasureTheory

namespace TuranConvex

public theorem manuscript_original_literal_fourier_linear_transport
    {d : ℕ} (L T : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d))
    (hInner : ∀ x ξ, inner ℝ (L x) ξ = inner ℝ x (T ξ))
    (f : EuclideanSpace ℝ (Fin d) → ℂ) (ξ : EuclideanSpace ℝ (Fin d)) :
    compareShapeVariation_manuscriptLiteralFourier (fun x => f (L.symm x)) ξ =
      ((|LinearMap.det (L : EuclideanSpace ℝ (Fin d) →ₗ[ℝ]
        EuclideanSpace ℝ (Fin d))| : ℝ) : ℂ) *
      compareShapeVariation_manuscriptLiteralFourier f (T ξ) := by
  let E := EuclideanSpace ℝ (Fin d)
  let c := |LinearMap.det (L : E →ₗ[ℝ] E)|
  let W := fun x : E => Complex.exp ((↑(-inner ℝ (L x) ξ) : ℂ)*Complex.I)*f x
  have hW : (∫ x, W x) = compareShapeVariation_manuscriptLiteralFourier f (T ξ) := by
    apply integral_congr_ae
    exact ae_of_all volume fun x => by
      change Complex.exp ((↑(-inner ℝ (L x) ξ) : ℂ)*Complex.I)*f x =
        Complex.exp ((↑(-inner ℝ x (T ξ)) : ℂ)*Complex.I)*f x
      rw [hInner x ξ]
  calc
    _ = ∫ x : E, W (L.symm x) := by
      apply integral_congr_ae
      exact ae_of_all volume fun x => by
        change Complex.exp ((↑(-inner ℝ x ξ) : ℂ)*Complex.I)*f (L.symm x) =
          Complex.exp ((↑(-inner ℝ (L (L.symm x)) ξ) : ℂ)*Complex.I)*f (L.symm x)
        rw [L.apply_symm_apply]
    _ = c • ∫ x, W x := manuscript_original_linear_volume_comp_symm_integral L W
    _ = _ := by rw [hW,Complex.real_smul]

end TuranConvex
