module
public import TuranConvex.CompareShapeVariationManuscriptLiteralFourierPairing
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
import TuranConvex.ManuscriptLiteralFourierMemLpActual
import Mathlib.MeasureTheory.Function.LpSeminorm.Monotonicity
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul

open MeasureTheory

namespace TuranConvex

public theorem manuscript_actual_scaled_literal_Fourier_real_memLp
    {d : ℕ} (U : EuclideanSpace ℝ (Fin d) → ℂ) (hU₁ : Integrable U)
    (hU₂ : MemLp U 2 volume) (c : ℂ) (w : EuclideanSpace ℝ (Fin d) → ℂ)
    (hw : ∀ ξ, c * compareShapeVariation_manuscriptLiteralFourier U ξ = w ξ) :
    MemLp (fun ξ => (w ξ).re) 2 volume := by
  have H := (manuscript_literal_Fourier_memLp_actual U hU₁ hU₂).const_mul c
  rw [show (fun ξ => c * compareShapeVariation_manuscriptLiteralFourier U ξ) = w
    from funext hw] at H
  exact H.re

end TuranConvex
