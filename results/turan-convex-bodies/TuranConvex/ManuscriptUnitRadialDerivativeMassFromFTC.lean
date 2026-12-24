module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith

open Set MeasureTheory
namespace TuranConvex

/-- The one-dimensional unit radial mass identity from an exact
derivative and the endpoint values. In the inner-layer application
the analytic cutoff rows produce every hypothesis. -/
public theorem manuscript_unit_radial_derivative_mass_from_FTC
    (C D : ℝ → ℝ)
    (hCD : ∀ r : ℝ, HasDerivAt C (-D r) r)
    (hDC : Continuous D) (hC0 : C 0=1) (hC1 : C 1=0) :
    (∫ r in Ioc (0:ℝ) 1, D r)=1 := by
  have hFTC : (∫ r in (0:ℝ)..1, -D r)=C 1-C 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => hCD r)
      (hDC.neg.intervalIntegrable 0 1)
  rw [hC1,hC0,intervalIntegral.integral_neg,intervalIntegral.integral_of_le zero_le_one] at hFTC
  linarith only [hFTC]

end TuranConvex
