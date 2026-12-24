module
public import TuranConvex.ManuscriptRealKernelCorrelationOneScale
public import Mathlib.MeasureTheory.Function.L1Space.Integrable

open MeasureTheory

namespace TuranConvex

public theorem manuscript_generic_real_kernel_correlation_zero
    {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℂ)
    (hf : MemLp f 2 volume)
    (K : EuclideanSpace ℝ (Fin d) → ℝ)
    (hK : Integrable (fun x => (K x : ℂ)))
    (hz : ∀ η, (∫ y, (K (y - η) : ℂ) * f y) = 0) :
    (∫ x, K x • compareShapeVariation_literalAutocorrelation f x) = 0 :=
  manuscript_real_kernel_correlation_zero_one_scale f hf.aestronglyMeasurable
    (MemLp.integrable_norm_pow (p := (2 : ℕ)) hf (by decide)) K hK hz

end TuranConvex
