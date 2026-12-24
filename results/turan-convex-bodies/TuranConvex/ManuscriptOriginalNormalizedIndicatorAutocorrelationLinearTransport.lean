module
public import TuranConvex.CompareShapeVariationLiteralAutocorrelationShear
public import TuranConvex.ManuscriptOriginalLinearVolumeTransfer
import Mathlib.Analysis.Complex.Basic

open MeasureTheory Set
open scoped ComplexConjugate

namespace TuranConvex

public theorem manuscript_original_normalized_indicator_autocorrelation_linear_transport
    {d : ℕ} (L : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d))
    (K : Set (EuclideanSpace ℝ (Fin d))) (x : EuclideanSpace ℝ (Fin d)) :
    let E := EuclideanSpace ℝ (Fin d)
    let μ : Measure E := volume
    let J := L '' K
    ((μ.real J : ℂ)⁻¹) *
      compareShapeVariation_literalAutocorrelation (J.indicator (fun _ : E => (1 : ℂ))) x =
    ((μ.real K : ℂ)⁻¹) *
      compareShapeVariation_literalAutocorrelation (K.indicator (fun _ : E => (1 : ℂ))) (L.symm x) := by
  intro E μ J
  let u := K.indicator (fun _ : E => (1 : ℂ))
  let v := J.indicator (fun _ : E => (1 : ℂ))
  let W := fun y : E => u (y+L.symm x) * conj (u y)
  let c := |LinearMap.det (L : E →ₗ[ℝ] E)|
  have hc : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr
    (abs_ne_zero.mpr (LinearEquiv.isUnit_det' L.toLinearEquiv).ne_zero)
  have hi (y : E) : v y = u (L.symm y) := by
    change J.indicator (fun _ : E => (1 : ℂ)) y =
      K.indicator (fun _ : E => (1 : ℂ)) (L.symm y)
    by_cases hy : L.symm y ∈ K
    · have hJ : y ∈ J := ⟨L.symm y,hy,L.apply_symm_apply y⟩
      rw [indicator_of_mem hJ,indicator_of_mem hy]
    · have hJ : y ∉ J := by
        rintro ⟨z,hz,rfl⟩
        exact hy (by simpa only [L.symm_apply_apply] using hz)
      rw [indicator_of_notMem hJ,indicator_of_notMem hy]
  have hAuto : compareShapeVariation_literalAutocorrelation v x =
      (c : ℂ)*compareShapeVariation_literalAutocorrelation u (L.symm x) := by
    change (∫ y : E, v (y+x)*conj (v y) ∂μ) = (c : ℂ)*∫ y : E, W y ∂μ
    calc
      _ = ∫ y : E, W (L.symm y) ∂μ := by
        apply integral_congr_ae
        exact ae_of_all μ fun y => by
          change v (y+x)*conj (v y) = u (L.symm y+L.symm x)*conj (u (L.symm y))
          rw [hi (y+x),hi y,map_add]
      _ = c • ∫ y : E, W y ∂μ := manuscript_original_linear_volume_comp_symm_integral L W
      _ = _ := by rw [Complex.real_smul]
  have hVol : μ.real J = c*μ.real K := manuscript_original_linear_volume_image L K
  change ((μ.real J : ℂ)⁻¹)*compareShapeVariation_literalAutocorrelation v x =
    ((μ.real K : ℂ)⁻¹)*compareShapeVariation_literalAutocorrelation u (L.symm x)
  rw [hVol,Complex.ofReal_mul,hAuto,mul_inv]
  calc
    _ = ((c : ℂ)⁻¹*(c : ℂ))*
        ((μ.real K : ℂ)⁻¹*compareShapeVariation_literalAutocorrelation u (L.symm x)) := by ac_rfl
    _ = _ := by rw [inv_mul_cancel₀ hc,one_mul]

end TuranConvex
