module
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

open MeasureTheory Set

namespace TuranConvex

public theorem manuscript_original_linear_volume_image
    {d : ℕ} (L : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d))
    (K : Set (EuclideanSpace ℝ (Fin d))) :
    (volume : Measure (EuclideanSpace ℝ (Fin d))).real (L '' K) =
      |LinearMap.det (L : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))| *
        (volume : Measure (EuclideanSpace ℝ (Fin d))).real K := by
  let E := EuclideanSpace ℝ (Fin d)
  let μ : Measure E := volume
  let c := |LinearMap.det (L : E →ₗ[ℝ] E)|
  have H : μ (L '' K) = ENNReal.ofReal c * μ K :=
    μ.addHaar_image_continuousLinearEquiv L K
  change (μ (L '' K)).toReal = c * (μ K).toReal
  rw [H,ENNReal.toReal_mul,ENNReal.toReal_ofReal (abs_nonneg _)]

public theorem manuscript_original_linear_volume_comp_symm_integral
    {d : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (L : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d))
    (g : EuclideanSpace ℝ (Fin d) → V) :
    (∫ x, g (L.symm x)) =
      |LinearMap.det (L : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))| • ∫ x, g x := by
  let E := EuclideanSpace ℝ (Fin d)
  let μ : Measure E := volume
  let M := L.symm.toHomeomorph.toMeasurableEquiv
  let c := |LinearMap.det (L : E →ₗ[ℝ] E)|
  have hdet : LinearMap.det (L.symm : E →ₗ[ℝ] E) ≠ 0 :=
    (LinearEquiv.isUnit_det' L.symm.toLinearEquiv).ne_zero
  have hMap : Measure.map M μ = ENNReal.ofReal c • μ := by
    change Measure.map (L.symm : E →ₗ[ℝ] E) μ = _
    rw [MeasureTheory.Measure.map_linearMap_addHaar_eq_smul_addHaar μ hdet]
    have hd : LinearMap.det (L.symm : E →ₗ[ℝ] E) = (LinearMap.det (L : E →ₗ[ℝ] E))⁻¹ :=
      LinearEquiv.det_coe_symm L.toLinearEquiv
    rw [hd,inv_inv]
  change (∫ x, g (M x) ∂μ) = c • ∫ x, g x ∂μ
  rw [← integral_map_equiv M g,hMap,integral_smul_measure,ENNReal.toReal_ofReal (abs_nonneg _)]

end TuranConvex
