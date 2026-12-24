module
public import TuranConvex.ManuscriptLiteralFourierActualLpEquiv
public import TuranConvex.CompareShapeVariationLiteralFourierContinuousBounded
public import Mathlib.MeasureTheory.Measure.OpenPos
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

open MeasureTheory

namespace TuranConvex

public theorem manuscript_actual_inverse_representative_normalized_forward_pointwise
    {d : ℕ} (f u : EuclideanSpace ℝ (Fin d) → ℂ)
    (hf : Continuous f) (hf₂ : MemLp f 2 volume)
    (hu₁ : Integrable u) (hu₂ : MemLp u 2 volume)
    (hrep : u =ᵐ[volume] (manuscript_literalFourier_actual_Lp2_equiv d).symm (hf₂.toLp f)) :
    ∀ x, (↑((Real.sqrt ((2*Real.pi)^d))⁻¹) : ℂ) *
      compareShapeVariation_manuscriptLiteralFourier u x = f x := by
  let G := manuscript_literalFourier_actual_Lp2_equiv d
  let v := G.symm (hf₂.toLp f)
  let K := fun x => (↑((Real.sqrt ((2*Real.pi)^d))⁻¹) : ℂ) *
    compareShapeVariation_manuscriptLiteralFourier u x
  have hEq : hu₂.toLp u = v :=
    Lp.ext (hu₂.coeFn_toLp.trans hrep)
  have hInv : manuscript_literalFourier_actual_Lp2_isometry d (hu₂.toLp u) = hf₂.toLp f := by
    rw [hEq]
    exact manuscript_literalFourier_actual_Lp2_isometry_apply_equiv_symm d _
  have hK : Continuous K :=
    continuous_const.mul (compareShapeVariation_literalFourier_continuous_bounded u hu₁).1
  have hAE : K =ᵐ[volume] f :=
    (manuscript_literalFourier_actual_Lp2_isometry_rep d u hu₁ hu₂).symm.trans
      ((Filter.EventuallyEq.of_eq (congrArg (fun q : Lp ℂ 2 volume => (fun x => q x)) hInv)).trans
        hf₂.coeFn_toLp)
  exact congrFun ((hK.ae_eq_iff_eq volume hf).1 hAE)

end TuranConvex
