module
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass

open Set Metric MeasureTheory

namespace TuranConvex

/-- Exact additive-Haar change of variables for the actual star chart.
The origin is removed before applying ordinary differentiability, and
added back on both sides using its true null mass. No curved surface
measure or derivative at the homogeneous map's origin is assumed. -/
public theorem manuscript_star_chart_addHaar_integral
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (μ : Measure E) [μ.IsAddHaarMeasure] [NullSingletonClass μ]
    (X : Set E) (T : E → E) (A : E → E →L[ℝ] E)
    (hT : Function.Injective T) (h0 : T 0 = 0)
    (hImage : T '' closedBall (0:E) 1 = X)
    (hD : ∀ x : E, x ≠ 0 → HasFDerivAt T (A x) x)
    (f : E → F) :
    (∫ x in X, f x ∂μ) =
      ∫ x in closedBall (0:E) 1, |(A x).det| • f (T x) ∂μ := by
  let B := closedBall (0:E) 1
  let U := B \ ({0} : Set E)
  have hU : MeasurableSet U := measurableSet_closedBall.diff (measurableSet_singleton _)
  have hd (x : E) (hx : x ∈ U) : HasFDerivWithinAt T (A x) U x :=
    (hD x hx.2).hasFDerivWithinAt
  have hU' : T '' U = X \ ({0} : Set E) := by
    change T '' (B \ ({0} : Set E)) = _
    rw [Set.image_sdiff hT, hImage, image_singleton, h0]
  have hJ := integral_image_eq_integral_abs_det_fderiv_smul μ hU hd hT.injOn f
  rw [hU'] at hJ
  have H0 : μ ({0} : Set E) = 0 := measure_singleton (0:E)
  calc
    _ = ∫ x in X \ ({0} : Set E), f x ∂μ :=
      setIntegral_congr_set (sdiff_null_ae_eq_self H0).symm
    _ = ∫ x in U, |(A x).det| • f (T x) ∂μ := hJ
    _ = _ := setIntegral_congr_set (sdiff_null_ae_eq_self H0)

end TuranConvex
