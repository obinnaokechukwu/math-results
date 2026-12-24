module
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import TuranConvex.CompareShapeVariationManuscriptLiteralFourierPairing
import TuranConvex.CompareShapeVariationLiteralFourierContinuousBounded
import TuranConvex.ManuscriptBoasKacWeightedProfileL1

open MeasureTheory Set

namespace TuranConvex

public theorem manuscript_original_physical_good_line_spectrum_integrable
    {d : ℕ} (f : EuclideanSpace ℝ (Fin (d+1)) → ℂ) (hf : Integrable f)
    (e : EuclideanSpace ℝ (Fin (d+1))) (h : ℝ) :
    let F := fun t : ℝ => compareShapeVariation_manuscriptLiteralFourier f ((t/h) • e)
    let W := fun t : ℝ => (F t).re
    (∀ t, (F t).im = 0) → (∀ t, 0 ≤ W t) → Function.Even W →
      IntegrableOn (fun t : ℝ => t^d * W t) (Ioi 0) →
      Integrable W ∧ (∀ t, (W t : ℂ) = F t) ∧ (∀ t, ‖(W t : ℂ)‖ ≤ ∫ x, ‖f x‖) := by
  intro F W hIm hNon hEven hWeight
  have hEq (t : ℝ) : (W t : ℂ) = F t := by
    apply Complex.ext
    · exact Complex.ofReal_re _
    · exact (Complex.ofReal_im _).trans (hIm t).symm
  obtain ⟨hFc,hFB⟩ := compareShapeVariation_literalFourier_continuous_bounded f hf
  have hS : Continuous (fun t : ℝ => t/h) :=
    (continuous_id : Continuous (id : ℝ → ℝ)).div_const h
  have hE : Continuous (fun _ : ℝ => e) := continuous_const
  have hRay : Continuous (fun t : ℝ => (t/h) • e) := hS.smul hE
  have hC : Continuous W := Complex.continuous_re.comp (hFc.comp hRay)
  have hL1 : Integrable W := manuscript_weighted_even_line_integrable d W hC hNon hEven hWeight
  refine ⟨hL1,hEq,?_⟩
  intro t
  exact (congrArg norm (hEq t)).trans_le (hFB ((t/h) • e))

end TuranConvex
