module
public import TuranConvex.CompareShapeVariationManuscriptLiteralFourierPairing
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Turan.Standalone.PoissonRealNegation

open MeasureTheory Set Metric
open scoped ComplexConjugate

namespace TuranConvex

public theorem manuscript_literalFourier_even
    {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℂ) (hf : Function.Even f) :
    Function.Even (compareShapeVariation_manuscriptLiteralFourier f) := by
  let E := EuclideanSpace ℝ (Fin d)
  let e := (Homeomorph.neg E).toMeasurableEquiv
  have hm : MeasurePreserving e (volume : Measure E) volume := by
    refine ⟨e.measurable, ?_⟩
    change Measure.map (fun x : E => -x) volume = volume
    have hn : |((-1 : ℝ) ^ Module.finrank ℝ E)⁻¹| = 1 := by
      rw [abs_inv, abs_pow, abs_neg, abs_one, one_pow, inv_one]
    simpa only [neg_one_smul, hn, ENNReal.ofReal_one, one_smul] using
      (Measure.map_addHaar_smul (volume : Measure E) (r := -1) (neg_ne_zero.mpr one_ne_zero))
  intro ξ
  let P (x : E) := Complex.exp ((↑(-inner ℝ x ξ) : ℂ) * Complex.I) * f x
  have hI := hm.integral_comp' P
  change (∫ x, P (-x)) = ∫ x, P x at hI
  unfold compareShapeVariation_manuscriptLiteralFourier
  refine Eq.trans (integral_congr_ae (ae_of_all _ fun x => ?_)) hI
  change Complex.exp ((↑(-inner ℝ x (-ξ)) : ℂ) * Complex.I) * f x =
    Complex.exp ((↑(-inner ℝ (-x) ξ) : ℂ) * Complex.I) * f (-x)
  rw [hf x, inner_neg_left, inner_neg_right]

public theorem manuscript_even_signed_ray_integral (f : ℝ → ℂ) (he : Function.Even f) :
    (∫ x, f x) = (2 : ℝ) • ∫ x in Ioi (0 : ℝ), f x := by
  by_cases hp : IntegrableOn f (Ioi (0 : ℝ))
  · have hfun : (fun x : ℝ => f (-x)) = f := funext he
    have hn : IntegrableOn (fun x : ℝ => f (-x)) (Ioi (0 : ℝ)) := by rw [hfun]; exact hp
    rw [(TuranLiteralPoisson.real_integral_split_by_negation f hp hn).2, hfun, two_smul]
  · have hwhole : ¬ Integrable f := fun H => hp H.integrableOn
    rw [integral_undef hwhole, integral_undef hp, smul_zero]

end TuranConvex
