module
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

open MeasureTheory

namespace TuranConvex

public theorem manuscript_continuous_real_path_FTC
    (f f' : ℝ → ℂ) (h : ∀ x, HasDerivAt f (f' x) x) (hc : Continuous f')
    (a b : ℝ) :
    (∫ x in a..b, f' x) = f b - f a :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ => h x) (hc.intervalIntegrable a b)

end TuranConvex
