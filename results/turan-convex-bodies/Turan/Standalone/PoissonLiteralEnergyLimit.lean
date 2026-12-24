module
public import Turan.Standalone.PoissonPhysicalWeightedIdentity
public import Turan.Standalone.PoissonWeight
public import TuranConvex.CompareShapeVariationLiteralFourierFiniteWeightedEnergy
public import TuranConvex.CompareShapeVariationLiteralNormalizedApproxIdentity
public import Turan.Standalone.PoissonMonotoneEnergy

open Filter MeasureTheory
open scoped Topology BigOperators

namespace TuranLiteralPoisson

public theorem literal_fourier_energy_of_actual_autocorrelation
    {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℂ) (hf : Integrable f)
    (hc : Continuous (TuranConvex.compareShapeVariation_literalAutocorrelation f))
    (B : ℝ)
    (hB : ∀ x, ‖TuranConvex.compareShapeVariation_literalAutocorrelation f x‖ ≤ B) :
    Integrable (fun ξ => ‖TuranConvex.compareShapeVariation_manuscriptLiteralFourier f ξ‖^2) ∧
    (∫ ξ, ‖TuranConvex.compareShapeVariation_manuscriptLiteralFourier f ξ‖^2) =
      (2 * Real.pi)^d * (TuranConvex.compareShapeVariation_literalAutocorrelation f 0).re := by
  let E := EuclideanSpace ℝ (Fin d)
  let H := TuranConvex.compareShapeVariation_literalAutocorrelation f
  let F := TuranConvex.compareShapeVariation_manuscriptLiteralFourier f
  let C : ℝ := (2 * Real.pi)^d
  let a := poissonScale
  let g (n : ℕ) (ξ : E) : ℝ := weight (a n) ξ * ‖F ξ‖^2
  let G (ξ : E) : ℝ := ‖F ξ‖^2
  have ha (n : ℕ) : 0 < a n := poissonScale_pos_tendsto.1 n
  have ha0 : Tendsto a atTop (𝓝 0) := poissonScale_pos_tendsto.2
  have hW (r : ℝ) (ξ : E) : 0 ≤ weight r ξ := (weight_pos_mono_tendsto ξ).1 r
  have hF := TuranConvex.compareShapeVariation_literalFourier_continuous_bounded f hf
  have hG : Continuous G := hF.1.norm.pow 2
  have hGn (ξ : E) : 0 ≤ G ξ := sq_nonneg _
  have hgi (n : ℕ) : Integrable (g n) := by
    have hwi := (weight_fourier_product (a n) (ha n) (0 : E)).1
    have hwi' : Integrable (weight (a n) : E → ℝ) := by
      have hwEq (ξ : E) : ‖(weight (a n) ξ : ℂ)‖ = weight (a n) ξ := by
        rw [Complex.norm_real, Real.norm_of_nonneg (hW (a n) ξ)]
      exact hwi.norm.congr (ae_of_all _ hwEq)
    exact TuranConvex.compareShapeVariation_literalFourier_finite_weighted_energy
      f (weight (a n)) hf hwi'
  have hgm (ξ : E) : Monotone (fun n => g n ξ) := by
    intro n m hnm
    exact mul_le_mul_of_nonneg_right ((weight_pos_mono_tendsto ξ).2.1 hnm) (hGn ξ)
  have hgl (ξ : E) : Tendsto (fun n => g n ξ) atTop (𝓝 (G ξ)) := by
    simpa only [g, a, one_mul] using ((weight_pos_mono_tendsto ξ).2.2).mul_const (G ξ)
  have hφn (x : E) : 0 ≤ unitDensity x := by
    unfold unitDensity
    refine Finset.prod_nonneg fun i _ => ?_
    exact div_nonneg (div_nonneg zero_le_one (add_nonneg zero_le_one (sq_nonneg (x i)))) Real.pi_pos.le
  let J (n : ℕ) : ℂ := ∫ x, (((a n)^d)⁻¹ * unitDensity ((a n)⁻¹ • x)) • H x
  have hj : Tendsto J atTop (𝓝 (H 0)) :=
    TuranConvex.compareShapeVariation_literalKernel_approxIdentity
      unitDensity unitDensity_mass.1 hφn unitDensity_mass.2
      H hc.stronglyMeasurable hc.continuousAt B hB a ha ha0
  have heq (n : ℕ) : Complex.ofReal (∫ ξ, g n ξ) = (C : ℂ) * J n := by
    have hcast : Complex.ofReal (∫ ξ, g n ξ) =
        ∫ ξ, Complex.ofReal (g n ξ) :=
      (integral_complex_ofReal (f := g n)).symm
    refine hcast.trans ?_
    simp only [g, Complex.ofReal_mul, Complex.ofReal_pow]
    exact poisson_actual_weighted_energy_identity f hf (a n) (ha n)
  have hval : Tendsto (fun n => ∫ ξ, g n ξ) atTop (𝓝 (C * (H 0).re)) := by
    let V (n : ℕ) := (C : ℂ) * J n
    have hv : Tendsto V atTop (𝓝 ((C : ℂ) * H 0)) := hj.const_mul (C : ℂ)
    have hr : Tendsto (Complex.re ∘ V) atTop (𝓝 (((C : ℂ) * H 0).re)) :=
      (Complex.continuous_re.tendsto _).comp hv
    have hlim : (((C : ℂ) * H 0).re) = C * (H 0).re := by
      rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    rw [hlim] at hr
    refine hr.congr fun n => ?_
    change (V n).re = ∫ ξ, g n ξ
    rw [show V n = Complex.ofReal (∫ ξ, g n ξ) from (heq n).symm, Complex.ofReal_re]
  exact integrable_nonnegative_limit_of_integrals hgi hG.aestronglyMeasurable
    (fun n ξ => mul_nonneg (hW _ _) (hGn ξ)) hGn hgm hgl hval
end TuranLiteralPoisson
