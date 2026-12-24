module
public import TuranConvex.ManuscriptLiteralFourierInversePositiveActual
public import TuranConvex.ManuscriptLiteralFourierActualLpEquiv
public import Mathlib.MeasureTheory.Function.LpSpace.Basic

open MeasureTheory

namespace TuranConvex

public theorem manuscript_actual_normalized_literal_fourier_inversion_ae
    {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℂ)
    (hf₁ : Integrable f) (hf₂ : MemLp f 2 volume)
    (hF₁ : Integrable (fun x =>
      (↑((Real.sqrt ((2*Real.pi)^d))⁻¹) : ℂ) *
        compareShapeVariation_manuscriptLiteralFourier f x))
    (hF₂ : MemLp (fun x =>
      (↑((Real.sqrt ((2*Real.pi)^d))⁻¹) : ℂ) *
        compareShapeVariation_manuscriptLiteralFourier f x) 2 volume) :
    let C := (↑((Real.sqrt ((2*Real.pi)^d))⁻¹) : ℂ)
    let F := fun x => C * compareShapeVariation_manuscriptLiteralFourier f x
    f =ᵐ[volume] (fun x => C *
      ∫ ξ, Complex.exp ((↑(inner ℝ ξ x) : ℂ) * Complex.I) * F ξ) := by
  let C := (↑((Real.sqrt ((2*Real.pi)^d))⁻¹) : ℂ)
  let F := fun x => C * compareShapeVariation_manuscriptLiteralFourier f x
  let u := hf₂.toLp f
  let v := hF₂.toLp F
  let T := manuscript_literalFourier_actual_Lp2_isometry d
  let Q := manuscript_literalFourier_actual_Lp2_equiv d
  have huv : T u = v := Lp.ext
    ((manuscript_literalFourier_actual_Lp2_isometry_rep d f hf₁ hf₂).trans
      hF₂.coeFn_toLp.symm)
  have hqu : Q u = v :=
    (manuscript_literalFourier_actual_Lp2_equiv_apply d u).trans huv
  have hvu : Q.symm v = u := (congrArg Q.symm hqu.symm).trans (Q.symm_apply_apply u)
  have hfun : (fun x => (Q.symm v) x) = (fun x => u x) :=
    congrArg (fun w : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) => fun x => w x) hvu
  exact hf₂.coeFn_toLp.symm.trans
    ((Filter.EventuallyEq.of_eq hfun.symm).trans
      (manuscript_literalFourier_actual_Lp2_inverse_rep F hF₁ hF₂))

end TuranConvex
