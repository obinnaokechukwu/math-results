module
public import Turan.Standalone.PoissonEuclideanNormalized
public import TuranConvex.CompareShapeVariationLiteralFourierWeightedPairing
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

open MeasureTheory

namespace TuranLiteralPoisson

public theorem poisson_actual_weighted_energy_identity
    {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℂ) (hf : Integrable f)
    (a : ℝ) (ha : 0 < a) :
    ((∫ ξ, weight a ξ *
        ‖TuranConvex.compareShapeVariation_manuscriptLiteralFourier f ξ‖^2) : ℂ) =
      (((2 * Real.pi)^d : ℝ) : ℂ) *
        ∫ x, ((a^d)⁻¹ * unitDensity (a⁻¹ • x)) •
          TuranConvex.compareShapeVariation_literalAutocorrelation f x := by
  let H := TuranConvex.compareShapeVariation_literalAutocorrelation f
  let F := TuranConvex.compareShapeVariation_manuscriptLiteralFourier f
  let C : ℝ := (2 * Real.pi)^d
  let P (x : EuclideanSpace ℝ (Fin d)) : ℝ := (a^d)⁻¹ * unitDensity (a⁻¹ • x)
  have hw := (weight_fourier_product a ha (0 : EuclideanSpace ℝ (Fin d))).1
  have h := TuranConvex.compareShapeVariation_literalFourier_weighted_energy_pairing f (weight a) hf hw
  change (∫ ξ, (weight a ξ : ℂ) * (‖F ξ‖ : ℂ)^2) = (C : ℂ) * ∫ x, P x • H x
  refine h.trans ?_
  calc
    _ = ∫ x, (C : ℂ) * (P x • H x) := by
      apply integral_congr_ae
      refine ae_of_all _ fun x => ?_
      change TuranConvex.compareShapeVariation_manuscriptLiteralFourier
        (fun ξ => (weight a ξ : ℂ)) x * H x = (C : ℂ) * (P x • H x)
      have hx : TuranConvex.compareShapeVariation_manuscriptLiteralFourier
          (fun ξ => (weight a ξ : ℂ)) x = Complex.ofReal (C * P x) :=
        weight_fourier_normalized a ha x
      calc
        _ = Complex.ofReal (C * P x) * H x := congrArg (fun z : ℂ => z * H x) hx
        _ = _ := by simp only [Complex.ofReal_mul, Complex.real_smul, mul_assoc]
    _ = _ := integral_const_mul _ _
end TuranLiteralPoisson
