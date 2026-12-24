module
public import TuranConvex.CompareShapeVariationManuscriptLiteralFourierPairing
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
import TuranConvex.ManuscriptSameUnitBallNormalizedDifference

open MeasureTheory Set Metric

namespace TuranConvex

public theorem manuscript_same_unit_ball_normalized_zero_mass_difference
    {d : ℕ} (U V a ψ : EuclideanSpace ℝ (Fin d) → ℂ) (b : ℝ)
    (hUS : tsupport U ⊆ closedBall 0 1) (hVS : tsupport V ⊆ closedBall 0 1)
    (hU₁ : Integrable U) (hV₁ : Integrable V) (hU₂ : MemLp U 2 volume) (hV₂ : MemLp V 2 volume)
    (hUR : ∀ x, (U x).im = 0) (hVR : ∀ x, (V x).im = 0)
    (hUL : ∀ L : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d),
      (U ∘ L) =ᵐ[volume] U)
    (hVL : ∀ L : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d),
      (V ∘ L) =ᵐ[volume] V)
    (hU : ∀ ξ, compareShapeVariation_manuscriptLiteralFourier U ξ = (b : ℂ) * a ξ)
    (hV : ∀ ξ, compareShapeVariation_manuscriptLiteralFourier V ξ = (b : ℂ) * ψ ξ) (hOrigin : a 0 = ψ 0) :
    let W := fun x => U x - V x
    tsupport W ⊆ closedBall 0 1 ∧ Integrable W ∧ MemLp W 2 volume ∧
      (∀ x, (W x).im = 0) ∧
      (∀ L : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d),
        (W ∘ L) =ᵐ[volume] W) ∧
      (∫ x, W x) = 0 ∧
      ∀ ξ, compareShapeVariation_manuscriptLiteralFourier W ξ = (b : ℂ) * (a ξ - ψ ξ) := by
  intro W
  obtain ⟨hS,h₁,h₂,hR,hL,hFT⟩ :=
    manuscript_same_unit_ball_normalized_difference_representative U V a ψ b
      hUS hVS hU₁ hV₁ hU₂ hV₂ hUR hVR hUL hVL hU hV
  have h0 := hFT 0
  rw [hOrigin, sub_self, mul_zero] at h0
  change (∫ x : EuclideanSpace ℝ (Fin d),
    Complex.exp ((↑(-inner ℝ x (0 : EuclideanSpace ℝ (Fin d))) : ℂ) * Complex.I) * W x) = 0 at h0
  have hW0 : (∫ x, W x) = 0 := by
    simpa only [inner_zero_right, neg_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_mul] using h0
  exact ⟨hS,h₁,h₂,hR,hL,hW0,hFT⟩

end TuranConvex
