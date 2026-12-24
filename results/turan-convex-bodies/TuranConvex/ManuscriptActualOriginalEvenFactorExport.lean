module
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import TuranConvex.CompareShapeVariationManuscriptLiteralFourierPairing
public import TuranConvex.ManuscriptBoasKacActualCarrierAdmissible
import TuranConvex.ManuscriptActualOriginalGoodLineEvenRealBallNormalized

open MeasureTheory Set
open scoped BigOperators ComplexConjugate Pointwise

namespace TuranConvex

public theorem manuscript_actual_original_even_factor_export
    {d : ℕ} (K : Set (EuclideanSpace ℝ (Fin (d+1)))) (hK : IsCompact K)
    (hSym : ∀ y ∈ K, -y ∈ K)
    (e : EuclideanSpace ℝ (Fin (d+1))) (he : ‖e‖ = 1)
    (hbar : 0 < sSup ((fun y => inner ℝ e y) '' K))
    (f : EuclideanSpace ℝ (Fin (d+1)) → ℂ)
    (hf : Continuous f) (hComp : HasCompactSupport f)
    (hSupp : Function.support f ⊆ (2 : ℝ) • K)
    (hF0 : compareShapeVariation_manuscriptLiteralFourier f 0 = 1) :
    let h := sSup ((fun y => inner ℝ e y) '' K)
    let F := fun t : ℝ => compareShapeVariation_manuscriptLiteralFourier f ((t/h) • e)
    let W := fun t : ℝ => (F t).re
    (∀ t, (F t).im = 0) → (∀ t, 0 ≤ W t) → Function.Even W →
      IntegrableOn (fun t : ℝ => t^d * W t) (Ioi 0) →
    ∃ g : ℝ → ℂ, Function.support g ⊆ Icc (-1) 1 ∧ Integrable g ∧ MemLp g 2 volume ∧
      (∫ s : ℝ, g s) = 1 ∧
      (∀ t : ℝ, F t =
        ((‖∫ s : ℝ, g s * Complex.exp ((-(s*t) : ℝ) * Complex.I)‖^2 : ℝ) : ℂ)) ∧
      let E := EuclideanSpace ℝ (Fin (d+1))
      let S := Metric.closedBall (0 : E) 1
      let b := (volume : Measure E).real S
      let T := manuscript_pws_carrier_real_trace (manuscript_boas_kac_even_radial_carrier (d+1) g)
      ∃ U : E → ℂ, tsupport U ⊆ S ∧ Integrable U ∧ MemLp U 2 volume ∧
        (∀ x, (U x).im = 0) ∧
        (∀ L : E ≃ₗᵢ[ℝ] E, (U ∘ L) =ᵐ[volume] U) ∧
        ∀ ξ, compareShapeVariation_manuscriptLiteralFourier U ξ = (b : ℂ) * ((T ξ).re : ℂ) := by
  exact manuscript_actual_original_good_line_even_real_ball_normalized K hK hSym
    e he hbar f hf hComp hSupp hF0

end TuranConvex
