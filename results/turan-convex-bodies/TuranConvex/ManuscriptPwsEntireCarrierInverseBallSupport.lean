module
public import TuranConvex.ManuscriptPwsCarrierRealTrace
public import TuranConvex.ManuscriptPwsActualRegularizedFamilyInverseHalfspace
import TuranConvex.ManuscriptPwsChartedCarrierPhysicalRegularization
import TuranConvex.ManuscriptPwsOrientedOrthonormalChart
import TuranConvex.ManuscriptPwsExteriorFromHalfspaces

open MeasureTheory Set

namespace TuranConvex

public theorem manuscript_pws_entire_carrier_inverse_ae_zero_outside_unit_ball
    {d : ℕ} (A : (Fin (d+1) → ℂ) → ℂ) (hA : AnalyticOnNhd ℂ A univ)
    (hf₂ : MemLp (manuscript_pws_carrier_real_trace A) 2 volume)
    {C : ℝ} (hC : 0 ≤ C)
    (hTube : ∀ (x y : EuclideanSpace ℝ (Fin (d+1))),
      let z : Fin (d+1) → ℂ := fun j => (x j : ℂ) + Complex.I * (y j : ℂ)
      ‖A z‖ ≤ C * (1 + ‖z‖) * Real.exp ‖y‖) :
    (manuscript_literalFourier_actual_Lp2_equiv (d+1)).symm
      (hf₂.toLp (manuscript_pws_carrier_real_trace A)) =ᵐ[
        (volume : Measure (EuclideanSpace ℝ (Fin (d+1)))).restrict {x | 1 < ‖x‖}]
      (fun _ => 0) :=
  manuscript_pws_ball_exterior_ae_zero_from_strict_halfspaces _
    (fun e he _a ha =>
      let b := Classical.choose (manuscript_pws_exists_oriented_orthonormal_chart e he)
      let hb := (Classical.choose_spec (manuscript_pws_exists_oriented_orthonormal_chart e he)).2.1
      let h := manuscript_pws_charted_carrier_physical_regularization A b e hb hA hC hTube
      manuscript_pws_oriented_inverse_zero_from_actual_regularized_family e ha b
        (manuscript_pws_carrier_real_trace A)
        (manuscript_pws_carrier_real_trace_continuous A hA).stronglyMeasurable hf₂ h.1 h.2)

end TuranConvex
