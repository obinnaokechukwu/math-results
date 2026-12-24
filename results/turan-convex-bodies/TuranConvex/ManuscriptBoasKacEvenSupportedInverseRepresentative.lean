module
public import TuranConvex.ManuscriptActualInverseOrthogonalCommutation
public import TuranConvex.ManuscriptBoasKacActualCarrierAdmissible
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TuranConvex.ManuscriptBoasKacEvenTraceRotation
import TuranConvex.ManuscriptPwsFiniteClosedSupportRepresentative

open MeasureTheory Set
open scoped ENNReal

namespace TuranConvex

public theorem manuscript_boas_actual_even_inverse_supported_rotational_representative
    {d : ℕ} (g : ℝ → ℂ)
    (hE : MemLp (manuscript_pws_carrier_real_trace
      (manuscript_boas_kac_even_radial_carrier d g)) 2 volume)
    (hZeros : (manuscript_literalFourier_actual_Lp2_equiv d).symm
      (hE.toLp (manuscript_pws_carrier_real_trace
        (manuscript_boas_kac_even_radial_carrier d g))) =ᵐ[
          (volume : Measure (EuclideanSpace ℝ (Fin d))).restrict {x | 1 < ‖x‖}]
        (fun _ => 0)) :
    let E := EuclideanSpace ℝ (Fin d)
    let S := Metric.closedBall (0 : E) 1
    let f := manuscript_pws_carrier_real_trace (manuscript_boas_kac_even_radial_carrier d g)
    let v := (manuscript_literalFourier_actual_Lp2_equiv d).symm (hE.toLp f)
    let G := S.indicator (fun x => v x)
    G =ᵐ[volume] (fun x => v x) ∧ tsupport G ⊆ S ∧ Integrable G ∧ MemLp G 2 volume ∧
      ∀ L : E ≃ₗᵢ[ℝ] E, (G ∘ L) =ᵐ[volume] G := by
  let E := EuclideanSpace ℝ (Fin d)
  let S := Metric.closedBall (0 : E) 1
  let f := manuscript_pws_carrier_real_trace (manuscript_boas_kac_even_radial_carrier d g)
  let v := (manuscript_literalFourier_actual_Lp2_equiv d).symm (hE.toLp f)
  have hS : Sᶜ = {x : E | 1 < ‖x‖} := by
    ext x
    change (¬ dist x 0 ≤ 1) ↔ 1 < ‖x‖
    rw [dist_zero_right, not_le]
  have hV : (fun x => v x) =ᵐ[(volume : Measure E).restrict Sᶜ] (fun _ => 0) := by
    rw [hS]
    exact hZeros
  have hFinite : (volume : Measure E) S ≠ ∞ := measure_closedBall_lt_top.ne
  obtain ⟨hAE, hSupp, hI, hLp⟩ := manuscript_finite_closed_support_representative S
    Metric.isClosed_closedBall.measurableSet Metric.isClosed_closedBall hFinite
    (fun x => v x) (Lp.memLp v) hV
  refine ⟨hAE, hSupp, hI, hLp, ?_⟩
  intro L
  exact manuscript_ae_preserving_symmetry_of_representative L.measurePreserving hAE
    (manuscript_actual_inverse_preserves_orthogonal_ae_invariance L f hE
      (Filter.EventuallyEq.of_eq (manuscript_boas_actual_even_trace_orthogonal g L)))

end TuranConvex
