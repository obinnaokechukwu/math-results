module
public import TuranConvex.ManuscriptPwsRectangleRealDeriv
public import TuranConvex.ManuscriptPwsRectangleFTC

open MeasureTheory

namespace TuranConvex

public theorem manuscript_rectangle_coordinate_continuous :
    Continuous (fun p : ℝ × ℝ => (p.1 : ℂ) + (p.2 : ℂ) * Complex.I) :=
  (Complex.continuous_ofReal.comp continuous_fst).add
    ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const)

public theorem manuscript_rectangle_vertical_FTC
    (F D : ℂ → ℂ) (hF : ∀ z, HasDerivAt F (D z) z) (hD : Continuous D)
    (x c d : ℝ) :
    (∫ y in c..d, D ((x : ℂ) + (y : ℂ) * Complex.I) * Complex.I) =
      F ((x : ℂ) + (d : ℂ) * Complex.I) - F ((x : ℂ) + (c : ℂ) * Complex.I) :=
  manuscript_continuous_real_path_FTC _ _ (manuscript_complex_vertical_real_path_deriv F D hF x)
    ((hD.comp (manuscript_rectangle_coordinate_continuous.comp
      (continuous_const.prodMk continuous_id))).mul continuous_const) c d

public theorem manuscript_rectangle_horizontal_FTC_times_I
    (F D : ℂ → ℂ) (hF : ∀ z, HasDerivAt F (D z) z) (hD : Continuous D)
    (y a b : ℝ) :
    (∫ x in a..b, D ((x : ℂ) + (y : ℂ) * Complex.I) * Complex.I) =
      (F ((b : ℂ) + (y : ℂ) * Complex.I) - F ((a : ℂ) + (y : ℂ) * Complex.I)) * Complex.I :=
  (manuscript_continuous_real_path_FTC _ _
    (fun x => (manuscript_complex_horizontal_real_path_deriv F D hF x y).mul_const Complex.I)
    ((hD.comp (manuscript_rectangle_coordinate_continuous.comp
      (continuous_id.prodMk continuous_const))).mul continuous_const) a b).trans
    (sub_mul _ _ _).symm

end TuranConvex
