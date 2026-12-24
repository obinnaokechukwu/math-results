module
public import TuranConvex.ManuscriptUnitBallRestrictedDiscrepancyDomain
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import TuranConvex.ManuscriptFiniteMeasureL1L2Cauchy

open MeasureTheory Set Metric

namespace TuranConvex

public theorem manuscript_unit_ball_discrepancy_L1_energy
    {n : ℕ} (D : EuclideanSpace ℝ (Fin (n+1)) → ℂ)
    (hS : tsupport D ⊆ closedBall 0 1) (hD₂ : MemLp D 2 volume)
    (η : ℝ)
    (hE : (∫ x, ‖D x‖^2) ≤
      (volume : Measure (EuclideanSpace ℝ (Fin (n+1)))).real (closedBall 0 1) * η) :
    (∫ x, ‖D x‖) ≤
      (volume : Measure (EuclideanSpace ℝ (Fin (n+1)))).real (closedBall 0 1) * Real.sqrt η := by
  let E := EuclideanSpace ℝ (Fin (n+1))
  let μ : Measure E := volume
  let S := closedBall (0 : E) 1
  let m := μ.restrict S
  let b := μ.real S
  obtain ⟨hFin,hD,hMass,hNorm,hSq⟩ :=
    manuscript_unit_ball_restricted_discrepancy_domain D hS hD₂
  let _ : IsFiniteMeasure m := hFin
  have hC := manuscript_finite_measure_L1_L2_cauchy m D hD
  have hb : 0 ≤ b := ENNReal.toReal_nonneg
  change m.real univ = b at hMass
  change (∫ x, ‖D x‖ ∂m) = (∫ x, ‖D x‖ ∂μ) at hNorm
  change (∫ x, ‖D x‖^2 ∂m) = (∫ x, ‖D x‖^2 ∂μ) at hSq
  rw [hMass,hNorm,hSq] at hC
  calc
    _ ≤ Real.sqrt (∫ x, ‖D x‖^2 ∂μ) * Real.sqrt b := hC
    _ ≤ Real.sqrt (b*η) * Real.sqrt b := by
      exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hE) (Real.sqrt_nonneg b)
    _ = b * Real.sqrt η := by
      rw [Real.sqrt_mul hb, mul_right_comm, Real.mul_self_sqrt hb]

end TuranConvex
