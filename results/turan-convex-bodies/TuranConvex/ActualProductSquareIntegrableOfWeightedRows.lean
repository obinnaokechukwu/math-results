module
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Analysis.Complex.Norm
import Mathlib.MeasureTheory.Measure.WithDensity

open MeasureTheory
open scoped ENNReal

namespace TuranConvex

/-- A strictly positive angular weight cannot conceal a nonintegrable
frequency slice. A genuine unweighted angular square integral and weighted
almost-everywhere slice-integrability together give product integrability. -/
public theorem actual_product_square_integrable_of_weighted_rows
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) [SFinite μ] [SFinite ν]
    (w : X → ℝ≥0∞) (hw : Measurable w) (hwpos : ∀ x, w x ≠ 0)
    (f : X × Y → ℂ) (hf : AEStronglyMeasurable f (μ.prod ν))
    (hrow : ∀ᵐ x ∂μ.withDensity w, Integrable (fun y => ‖f (x,y)‖^2) ν)
    (hang : Integrable (fun x => ∫ y, ‖f (x,y)‖^2 ∂ν) μ) :
    Integrable (fun z => ‖f z‖^2) (μ.prod ν) := by
  have hrows : ∀ᵐ x ∂μ, Integrable (fun y => ‖f (x,y)‖^2) ν := by
    filter_upwards [(ae_withDensity_iff hw).mp hrow] with x hx
    exact hx (hwpos x)
  apply (integrable_prod_iff (hf.norm.pow 2)).mpr
  refine ⟨hrows,?_⟩
  change Integrable (fun x => ∫ y, |‖f (x,y)‖ ^ 2| ∂ν) μ
  refine hang.congr (ae_of_all _ fun x => ?_)
  apply integral_congr_ae
  exact ae_of_all _ fun y => (abs_of_nonneg (sq_nonneg (‖f (x,y)‖ : ℝ))).symm

end TuranConvex
