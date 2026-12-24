module
public import TuranConvex.CompareShapeVariationManuscriptLiteralFourierPairing
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
import TuranConvex.LiteralFourierLinearity

open MeasureTheory Set Metric

namespace TuranConvex

public theorem manuscript_same_unit_ball_normalized_difference_representative
    {d : ℕ} (U V a ψ : EuclideanSpace ℝ (Fin d) → ℂ) (b : ℝ)
    (hUS : tsupport U ⊆ closedBall 0 1) (hVS : tsupport V ⊆ closedBall 0 1)
    (hU₁ : Integrable U) (hV₁ : Integrable V) (hU₂ : MemLp U 2 volume) (hV₂ : MemLp V 2 volume)
    (hUR : ∀ x, (U x).im = 0) (hVR : ∀ x, (V x).im = 0)
    (hUL : ∀ L : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d),
      (U ∘ L) =ᵐ[volume] U)
    (hVL : ∀ L : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d),
      (V ∘ L) =ᵐ[volume] V)
    (hU : ∀ ξ, compareShapeVariation_manuscriptLiteralFourier U ξ = (b : ℂ) * a ξ)
    (hV : ∀ ξ, compareShapeVariation_manuscriptLiteralFourier V ξ = (b : ℂ) * ψ ξ) :
    let W := fun x => U x - V x
    tsupport W ⊆ closedBall 0 1 ∧ Integrable W ∧ MemLp W 2 volume ∧
      (∀ x, (W x).im = 0) ∧
      (∀ L : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d),
        (W ∘ L) =ᵐ[volume] W) ∧
      ∀ ξ, compareShapeVariation_manuscriptLiteralFourier W ξ = (b : ℂ) * (a ξ - ψ ξ) := by
  intro W
  refine ⟨?_,hU₁.sub hV₁,hU₂.sub hV₂,?_,?_,?_⟩
  · apply closure_minimal _ isClosed_closedBall
    intro x hx
    by_contra hn
    have hu0 : U x = 0 := by
      by_contra hp
      exact hn (hUS (subset_closure (Function.mem_support.mpr hp)))
    have hv0 : V x = 0 := by
      by_contra hp
      exact hn (hVS (subset_closure (Function.mem_support.mpr hp)))
    exact (Function.mem_support.mp hx) (by change U x - V x = 0; rw [hu0,hv0,sub_zero])
  · intro x
    change (U x - V x).im = 0
    rw [Complex.sub_im,hUR x,hVR x,sub_zero]
  · intro L
    filter_upwards [hUL L,hVL L] with x hu hv
    change U (L x) = U x at hu
    change V (L x) = V x at hv
    change U (L x) - V (L x) = U x - V x
    rw [hu,hv]
  · intro ξ
    have H := literalFourier_add_const_mul U V hU₁ hV₁ (-1 : ℂ) ξ
    have Hf : (fun x => U x + (-1 : ℂ) * V x) = W := by
      funext x
      change U x + (-1 : ℂ) * V x = U x - V x
      rw [neg_one_mul,sub_eq_add_neg]
    rw [Hf,neg_one_mul,← sub_eq_add_neg,hU ξ,hV ξ,← mul_sub] at H
    exact H

end TuranConvex
