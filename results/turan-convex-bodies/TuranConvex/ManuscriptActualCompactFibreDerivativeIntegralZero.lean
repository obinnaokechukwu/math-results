module

public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

open Set MeasureTheory Filter
namespace TuranConvex

/-- The actual compact fibre derivative integral vanishes by one-dimensional
FTC with integrable derivative, zero endpoint values and zero derivative off
the compact interval. No derivative continuity is needed. -/
public theorem manuscript_actual_compact_fibre_derivative_integral_zero
    (f D : ℝ → ℂ) (R : ℝ) (hRpos : 0 < R)
    (hFD : ∀ r : ℝ, HasDerivAt f (D r) r)
    (hI : Integrable D (volume : Measure ℝ))
    (hFn : f (-R) = 0) (hFp : f R = 0)
    (hOut : ∀ r : ℝ, R ≤ |r| → D r = 0) :
    (∫ r : ℝ, D r ∂(volume : Measure ℝ)) = 0 := by
  have hab : -R≤R := (neg_nonpos.mpr hRpos.le).trans hRpos.le
  have hInterval : IntervalIntegrable D volume (-R) R :=
    hI.intervalIntegrable
  have hFTC : (∫ r in (-R:ℝ)..R, D r)=f R-f (-R) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => hFD r) hInterval
  rw [hFp,hFn,sub_self,
    intervalIntegral.integral_of_le hab] at hFTC
  have hRestr : (∫ r : ℝ, D r) =
      ∫ r in Ioc (-R) R, D r := by
    rw [← integral_indicator (measurableSet_Ioc : MeasurableSet (Ioc (-R) R))]
    apply integral_congr_ae
    apply Filter.Eventually.of_forall
    intro r
    by_cases hr : r∈Ioc (-R) R
    · rw [indicator_of_mem hr]
    · rw [indicator_of_notMem hr]
      have hAbs : R≤|r| := by
        by_cases hLeft : r≤-R
        · rw [abs_of_nonpos (hLeft.trans (neg_nonpos.mpr hRpos.le))]
          simpa only [neg_neg] using neg_le_neg hLeft
        · have hRight : R<r :=
            lt_of_not_ge (fun h => hr ⟨lt_of_not_ge hLeft,h⟩)
          exact hRight.le.trans (le_abs_self r)
      exact hOut r hAbs
  exact hRestr.trans hFTC

end TuranConvex
