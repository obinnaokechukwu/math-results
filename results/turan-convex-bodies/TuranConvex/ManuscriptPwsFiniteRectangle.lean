module
public import TuranConvex.ManuscriptPwsRectanglePathFTC
import TuranConvex.ManuscriptPwsRectangleSwap

open MeasureTheory

namespace TuranConvex

public theorem manuscript_finite_rectangle_of_complex_derivative
    (F D : ℂ → ℂ) (hF : ∀ z, HasDerivAt F (D z) z) (hD : Continuous D)
    (a b c d : ℝ) :
    (∫ x in a..b, F ((x : ℂ) + (d : ℂ) * Complex.I)) -
      (∫ x in a..b, F ((x : ℂ) + (c : ℂ) * Complex.I)) =
      (∫ y in c..d, (F ((b : ℂ) + (y : ℂ) * Complex.I) -
        F ((a : ℂ) + (y : ℂ) * Complex.I)) * Complex.I) :=
  manuscript_rectangle_join_iterated_identities
    (fun x y : ℝ => F ((x : ℂ) + (y : ℂ) * Complex.I))
    (fun x y : ℝ => D ((x : ℂ) + (y : ℂ) * Complex.I) * Complex.I)
    ((continuous_iff_continuousAt.mpr fun z => (hF z).continuousAt).comp
      manuscript_rectangle_coordinate_continuous)
    ((hD.comp manuscript_rectangle_coordinate_continuous).mul continuous_const)
    a b c d (fun x => manuscript_rectangle_vertical_FTC F D hF hD x c d)
    (fun y => manuscript_rectangle_horizontal_FTC_times_I F D hF hD y a b)

end TuranConvex
