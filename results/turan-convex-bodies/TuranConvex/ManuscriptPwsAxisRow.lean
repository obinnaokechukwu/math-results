module
public import TuranConvex.ManuscriptPwsAxisWeightIntegral

open MeasureTheory

namespace TuranConvex

public theorem manuscript_pws_integrable_row_of_axis_weight
    (F : ℝ → ℂ) (hF : Continuous F) (L : ℝ)
    (hB : ∀ x, ‖F x‖ ≤ L * manuscript_pws_axis_weight x) :
    Integrable F ∧
      ‖∫ x, F x‖ ≤ L * (∫ x : ℝ, manuscript_pws_axis_weight x) := by
  have h := manuscript_pws_axis_weight_integrable.const_mul L
  refine ⟨h.mono' hF.aestronglyMeasurable (ae_of_all _ hB), ?_⟩
  rw [← integral_const_mul]
  exact norm_integral_le_of_norm_le h (ae_of_all _ hB)

end TuranConvex
