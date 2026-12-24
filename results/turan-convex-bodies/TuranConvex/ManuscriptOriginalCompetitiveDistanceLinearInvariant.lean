module
public import TuranConvex.CompareShapeVariationLiteralAutocorrelationShear
public import TuranConvex.CompareShapeVariationManuscriptLiteralFourierPairing
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import TuranConvex.ManuscriptOriginalLiteralFourierGapLinearInvariant
import TuranConvex.ManuscriptOriginalNormalizedIndicatorAutocorrelationLinearTransport

open MeasureTheory Set

namespace TuranConvex

public theorem manuscript_original_competitive_distance_linear_invariant
    {d : ℕ} (L : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d))
    (K : Set (EuclideanSpace ℝ (Fin d))) (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    let E := EuclideanSpace ℝ (Fin d)
    let μ : Measure E := volume
    let κ := ((2*Real.pi)^d)⁻¹
    let CK := fun (J : Set E) (x : E) => ((μ.real J : ℂ)⁻¹) *
      compareShapeVariation_literalAutocorrelation (J.indicator (fun _ : E => (1 : ℂ))) x
    let dK := fun (J : Set E) (v : E → ℝ) =>
      κ * ∫ ξ : E, ‖compareShapeVariation_manuscriptLiteralFourier (fun x => (v x : ℂ)) ξ -
        compareShapeVariation_manuscriptLiteralFourier (CK J) ξ‖ ∂μ
    let u := fun x : E => f (L.symm x)
    dK (L '' K) u = dK K f ∧
      sSup (range (fun x : E => ‖(u x : ℂ)-CK (L '' K) x‖)) =
        sSup (range (fun x : E => ‖(f x : ℂ)-CK K x‖)) := by
  intro E μ κ CK dK u
  have hCK (x : E) : CK (L '' K) x = CK K (L.symm x) :=
    manuscript_original_normalized_indicator_autocorrelation_linear_transport L K x
  have hCKFun : CK (L '' K) = (fun x : E => CK K (L.symm x)) := funext hCK
  constructor
  · change κ * (∫ ξ : E, ‖compareShapeVariation_manuscriptLiteralFourier
        (fun x => (u x : ℂ)) ξ - compareShapeVariation_manuscriptLiteralFourier (CK (L '' K)) ξ‖ ∂μ) =
        κ * ∫ ξ : E, ‖compareShapeVariation_manuscriptLiteralFourier
          (fun x => (f x : ℂ)) ξ - compareShapeVariation_manuscriptLiteralFourier (CK K) ξ‖ ∂μ
    rw [hCKFun]
    exact congrArg (fun z : ℝ => κ*z)
      (manuscript_original_literal_fourier_gap_linear_invariant L (fun x => (f x : ℂ)) (CK K))
  · apply congrArg sSup
    ext a
    constructor
    · rintro ⟨x,rfl⟩
      refine ⟨L.symm x,?_⟩
      change ‖(f (L.symm x) : ℂ)-CK K (L.symm x)‖ = ‖(u x : ℂ)-CK (L '' K) x‖
      rw [hCK]
    · rintro ⟨x,rfl⟩
      refine ⟨L x,?_⟩
      change ‖(f (L.symm (L x)) : ℂ)-CK (L '' K) (L x)‖ = ‖(f x : ℂ)-CK K x‖
      rw [hCK,L.symm_apply_apply]

end TuranConvex
