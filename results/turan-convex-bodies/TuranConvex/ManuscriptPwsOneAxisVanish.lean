module
public import TuranConvex.ManuscriptPwsHorizontalShift
public import TuranConvex.ManuscriptPwsAxisRow
import TuranConvex.ManuscriptPwsAxisSides
import TuranConvex.ManuscriptPwsAxisExponentialTail

open MeasureTheory

namespace TuranConvex

public theorem manuscript_real_axis_integral_zero_of_upper_strip_decay
    (F D : ℂ → ℂ) (hF : ∀ z, HasDerivAt F (D z) z) (hD : Continuous D)
    {C δ : ℝ} (hC : 0 ≤ C) (hδ : 0 < δ)
    (hb : ∀ x t : ℝ, 0 ≤ t →
      ‖F ((x : ℂ) + (t : ℂ) * Complex.I)‖ ≤
        (C * (1+t) * Real.exp (-δ*t)) * manuscript_pws_axis_weight x) :
    (∫ x : ℝ, F (x : ℂ)) = 0 :=
  let hFc : Continuous F := continuous_iff_continuousAt.mpr fun z => (hF z).continuousAt
  let row := fun (t : ℝ) (ht : 0 ≤ t) =>
    manuscript_pws_integrable_row_of_axis_weight
      (fun x : ℝ => F ((x : ℂ) + (t : ℂ) * Complex.I))
      (hFc.comp (Complex.continuous_ofReal.add continuous_const))
      (C * (1+t) * Real.exp (-δ*t)) (fun x => hb x t ht)
  let h0 : Integrable (fun x : ℝ => F (x : ℂ)) := by
    simpa only [Complex.ofReal_zero, zero_mul, add_zero] using (row 0 le_rfl).1
  manuscript_pws_constant_from_exponential_bounds_zero
    (∫ x : ℝ, F (x : ℂ)) C (∫ x : ℝ, manuscript_pws_axis_weight x) hδ
    (fun t ht =>
      let hside := manuscript_pws_axis_sides_vanish F hC hδ ht hb
      let hshift := manuscript_horizontal_shift_of_vanishing_sides F D hF hD t h0
        (row t ht).1 (Classical.choose hside) (Classical.choose_spec hside).1
        (Classical.choose_spec hside).2
      (le_of_eq (congrArg (fun z : ℂ => ‖z‖) hshift.symm)).trans (row t ht).2)

end TuranConvex
