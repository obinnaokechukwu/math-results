module
public import Turan.Standalone.PoissonLpPairing
public import TuranConvex.CompareShapeVariationEuclideanL2Translation
public import TuranConvex.PoissonL2ShiftRep
public import TuranConvex.CompareShapeVariationLiteralAutocorrelationShear

open MeasureTheory
open scoped ComplexConjugate

namespace TuranConvex

public theorem compareShapeVariation_literalAutocorrelation_l2_continuous
    {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℂ) (hf : MemLp f 2 volume) :
    Continuous (compareShapeVariation_literalAutocorrelation f) := by
  let E := EuclideanSpace ℝ (Fin d)
  let μ : Measure E := volume
  let g : E → ℂ := fun x => conj (f x)
  let U := poissonL2Shift f hf
  let J (u : Lp ℂ 2 μ) := ∫ x, u x * g x ∂μ
  have hg : MemLp g 2 μ := by
    refine hf.congr_norm (Complex.conjCLE.continuous.comp_aestronglyMeasurable hf.aestronglyMeasurable) ?_
    exact ae_of_all _ fun x => (Complex.norm_conj (f x)).symm
  have hU : Continuous U := compareShapeVariation_euclideanL2Translate_continuous f hf
  have hJ : Continuous J := TuranLiteralPoisson.lp_two_literal_product_integral_continuous g hg
  have heq : J ∘ U = compareShapeVariation_literalAutocorrelation f := by
    funext t
    change (∫ x, U t x * g x ∂μ) = ∫ x, f (x+t) * conj (f x) ∂μ
    apply integral_congr_ae
    filter_upwards [poissonL2Shift_rep f hf t] with x hx
    exact congrArg (fun z : ℂ => z * g x) hx
  rw [← heq]
  exact hJ.comp hU
end TuranConvex
