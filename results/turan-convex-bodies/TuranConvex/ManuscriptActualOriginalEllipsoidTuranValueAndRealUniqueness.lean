module
public import TuranConvex.ManuscriptActualComplexAndRealTuranMasses
public import TuranConvex.CompareShapeVariationLiteralAutocorrelationShear
public import Mathlib.Analysis.Convex.Basic
import TuranConvex.ManuscriptActualOriginalEuclideanUnitBallValueAndRealUniqueness
import TuranConvex.ManuscriptActualOriginalTuranValueAndRatioLinearInvariant
import TuranConvex.ManuscriptOriginalLinearVolumeTransfer
import TuranConvex.ManuscriptOriginalRealCompetitiveLinearTransport
import TuranConvex.ManuscriptOriginalNormalizedIndicatorAutocorrelationLinearTransport

open MeasureTheory Set Metric

namespace TuranConvex

public theorem manuscript_actual_original_ellipsoid_turan_value_and_real_uniqueness
    {d : ℕ} (L : EuclideanSpace ℝ (Fin (d+1)) ≃L[ℝ] EuclideanSpace ℝ (Fin (d+1))) :
    let E := EuclideanSpace ℝ (Fin (d+1))
    let μ : Measure E := volume
    let B := closedBall (0 : E) 1
    let K := L '' B
    let CK := fun x : E => ((μ.real K : ℂ)⁻¹) *
      compareShapeVariation_literalAutocorrelation (K.indicator (fun _ : E => (1 : ℂ))) x
    manuscriptComplexTuranValue K = μ.real K ∧
      ∀ f : E → ℝ, ManuscriptRealTuranAdmissible K f → μ.real K ≤ ∫ x, f x →
        ∀ x : E, (f x : ℂ) = CK x := by
  intro E μ B K CK
  let b := μ.real B
  let CB := fun x : E => ((b : ℂ)⁻¹) *
    compareShapeVariation_literalAutocorrelation (B.indicator (fun _ : E => (1 : ℂ))) x
  let c := |LinearMap.det (L : E →ₗ[ℝ] E)|
  have hBall := manuscript_actual_original_euclidean_unit_ball_value_and_real_uniqueness d
  have hB : IsCompact B := isCompact_closedBall _ _
  have hCv : Convex ℝ B := convex_closedBall _ _
  have hSym : ∀ x ∈ B, -x ∈ B := by
    intro x hx
    change -x ∈ closedBall (0 : E) 1
    rw [mem_closedBall,dist_zero_right,norm_neg]
    exact mem_closedBall_zero_iff.mp hx
  have hInt : (interior B).Nonempty :=
    ⟨0,interior_maximal ball_subset_closedBall isOpen_ball (mem_ball_self zero_lt_one)⟩
  have hVol : μ.real K = c*b := manuscript_original_linear_volume_image L B
  have hScale : manuscriptComplexTuranValue K = c*manuscriptComplexTuranValue B :=
    (manuscript_actual_original_turan_value_and_ratio_linear_invariant L B hB hCv hSym hInt).1
  have hbVal : manuscriptComplexTuranValue B = b := hBall.1
  refine ⟨(hScale.trans (congrArg (fun t : ℝ => c*t) hbVal)).trans hVol.symm,?_⟩
  intro f hf hMass x
  have hBack : L.symm '' K = B := by
    change L.symm '' (L '' B) = B
    rw [Set.image_image]
    change ((L.symm : E → E) ∘ (L : E → E)) '' B = B
    have H : L.symm ∘ L = id := funext (fun y => L.symm_apply_apply y)
    rw [H,Set.image_id]
  have hTransport := manuscript_original_real_competitive_linear_transport L.symm K f hf hMass
  rw [hBack,ContinuousLinearEquiv.symm_symm] at hTransport
  let u := fun y : E => f (L y)
  have hU : ManuscriptRealTuranAdmissible B u := hTransport.1
  have hUM : b ≤ ∫ y : E, u y ∂μ := hTransport.2
  have H : (u (L.symm x) : ℂ) = CB (L.symm x) := hBall.2 u hU hUM (L.symm x)
  change (f (L (L.symm x)) : ℂ) = CB (L.symm x) at H
  rw [L.apply_symm_apply] at H
  exact H.trans (manuscript_original_normalized_indicator_autocorrelation_linear_transport L B x).symm

end TuranConvex
