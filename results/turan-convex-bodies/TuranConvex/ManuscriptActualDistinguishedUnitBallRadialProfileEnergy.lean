module
public import TuranConvex.CompareShapeVariationManuscriptLiteralFourierPairing
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import TuranConvex.ManuscriptActualIndicatorProfileEnergiesForDefect
import TuranConvex.CompareShapeVariationLiteralFourierContinuousBounded
import TuranConvex.ManuscriptLpTwoFromNormSquare
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.NormNum

open MeasureTheory Set Metric

namespace TuranConvex

public theorem manuscript_actual_distinguished_unit_ball_radial_profile_energy (d : ℕ) :
    let E := EuclideanSpace ℝ (Fin (d+1))
    let μ : Measure E := volume
    let B := closedBall (0 : E) 1
    let b := μ.real B
    let S := sphere (0 : E) 1
    let e : S := ⟨EuclideanSpace.basisFun (Fin (d+1)) ℝ 0, by
      rw [mem_sphere,dist_zero_right]
      exact (EuclideanSpace.basisFun (Fin (d+1)) ℝ).norm_eq_one 0⟩
    let Φ := fun t : ℝ => Complex.ofReal b⁻¹ *
      compareShapeVariation_manuscriptLiteralFourier (B.indicator (fun _ : E => (1 : ℂ))) (t • e.val)
    Continuous Φ ∧ MemLp (fun ξ : E => Φ ‖ξ‖) 2 μ ∧
      Integrable (fun ξ : E => ‖Φ ‖ξ‖‖^2) μ ∧
      (b*((2*Real.pi)^(d+1))⁻¹)*∫ ξ : E, ‖Φ ‖ξ‖‖^2 ∂μ = 1 := by
  intro E μ B b S e Φ
  have hB : IsCompact B := isCompact_closedBall _ _
  have h := manuscript_actual_indicator_profile_energies_for_defect B hB
    (closedBall_subset_closedBall (by norm_num : (1/2 : ℝ) ≤ 1))
    (closedBall_subset_closedBall (by norm_num : (1 : ℝ) ≤ 2))
  have hΦI : Integrable (fun ξ : E => ‖Φ ‖ξ‖‖^2) μ := h.2.2.2.2.1
  have hΦ₁ : (b*((2*Real.pi)^(d+1))⁻¹)*∫ ξ : E, ‖Φ ‖ξ‖‖^2 ∂μ = 1 := h.2.2.2.2.2.1
  let D := B.indicator (fun _ : E => (1 : ℂ))
  have hDI : Integrable D μ :=
    (integrable_indicator_iff hB.measurableSet).2 (integrableOn_const hB.measure_lt_top.ne)
  have hΦC : Continuous Φ := continuous_const.mul
    ((compareShapeVariation_literalFourier_continuous_bounded D hDI).1.comp
      (continuous_id.smul continuous_const))
  have hΦM : MemLp (fun ξ : E => Φ ‖ξ‖) 2 μ :=
    manuscript_memLp_two_of_integrable_norm_sq _ (hΦC.comp continuous_norm).aestronglyMeasurable hΦI
  exact ⟨hΦC,hΦM,hΦI,hΦ₁⟩

end TuranConvex
