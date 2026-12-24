module
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

open MeasureTheory
open scoped ENNReal

namespace TuranConvex

public theorem manuscript_actual_euclidean_positive_dilation_integral
    {d : ℕ} (F : EuclideanSpace ℝ (Fin d) → ℝ) (a : ℝ) (ha : 0 < a) :
    ((∫ x, F (a • x)) = (a^d)⁻¹ * ∫ x, F x) ∧
    (Integrable F → Integrable (fun x => F (a • x))) := by
  let E := EuclideanSpace ℝ (Fin d)
  let μ : Measure E := volume
  let L : E ≃ᵐ E := {
    toFun := fun x => a • x
    invFun := fun x => a⁻¹ • x
    left_inv := by
      intro x
      change a⁻¹ • (a • x) = x
      rw [smul_smul,inv_mul_cancel₀ ha.ne',one_smul]
    right_inv := by
      intro x
      change a • (a⁻¹ • x) = x
      rw [smul_smul,mul_inv_cancel₀ ha.ne',one_smul]
    measurable_toFun := (continuous_const_smul a).measurable
    measurable_invFun := (continuous_const_smul a⁻¹).measurable }
  have hMap : Measure.map L μ = ENNReal.ofReal ((a^d)⁻¹) • μ := by
    change Measure.map (fun x : E => a • x) μ = _
    rw [Measure.map_addHaar_smul μ ha.ne',finrank_euclideanSpace_fin,
      abs_of_nonneg (inv_nonneg.mpr (pow_nonneg ha.le d))]
  constructor
  · calc
      (∫ x, F (a • x) ∂μ) = ∫ y, F y ∂(Measure.map L μ) :=
        (integral_map_equiv L F).symm
      _ = (a^d)⁻¹ * ∫ x, F x ∂μ := by
        rw [hMap,integral_smul_measure,ENNReal.toReal_ofReal (inv_nonneg.mpr (pow_nonneg ha.le d)),
          smul_eq_mul]
  · intro hF
    apply (integrable_map_equiv L F).mp
    rw [hMap]
    exact hF.smul_measure ENNReal.ofReal_ne_top

end TuranConvex
