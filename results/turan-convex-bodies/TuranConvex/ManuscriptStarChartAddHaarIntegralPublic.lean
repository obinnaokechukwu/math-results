module
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass
public import Mathlib.Topology.Algebra.Module.Determinant
import TuranConvex.ManuscriptStarChartAddHaarIntegral

open Set Metric MeasureTheory

namespace TuranConvex

/-- The verified ordinary star change of variables through a public
interface without the Besicovitch and inverse-function implementation. -/
public theorem manuscript_star_chart_addHaar_integral_public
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
  exact manuscript_star_chart_addHaar_integral μ X T A hT h0 hImage hD f

end TuranConvex
