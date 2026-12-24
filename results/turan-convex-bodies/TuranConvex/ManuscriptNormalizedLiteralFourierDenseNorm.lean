module
public import TuranConvex.ManuscriptLiteralFourierDenseLinearMap
public import TuranConvex.ManuscriptLpTwoNormSquare
public import TuranConvex.ManuscriptParsevalNormFactor

open MeasureTheory

namespace TuranConvex

@[expose] public noncomputable def manuscript_normalized_literalFourier_dense_linear_map
    (d : ℕ)
    (hF : ∀ f : EuclideanSpace ℝ (Fin d) → ℂ, Integrable f → MemLp f 2 volume →
      MemLp (compareShapeVariation_manuscriptLiteralFourier f) 2 volume) :
    manuscript_Lp2_integrable_submodule (volume : Measure (EuclideanSpace ℝ (Fin d))) →ₗ[ℂ]
      Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
  (↑((Real.sqrt ((2 * Real.pi)^d))⁻¹) : ℂ) • manuscript_literalFourier_dense_linear_map d hF

public theorem manuscript_normalized_literalFourier_dense_linear_map_norm
    (d : ℕ)
    (hF : ∀ f : EuclideanSpace ℝ (Fin d) → ℂ, Integrable f → MemLp f 2 volume →
      MemLp (compareShapeVariation_manuscriptLiteralFourier f) 2 volume)
    (hP : ∀ f : EuclideanSpace ℝ (Fin d) → ℂ, Integrable f → MemLp f 2 volume →
      (∫ x, ‖f x‖^2) =
        ((2 * Real.pi)^d)⁻¹ * ∫ ξ, ‖compareShapeVariation_manuscriptLiteralFourier f ξ‖^2)
    (u : manuscript_Lp2_integrable_submodule
      (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    ‖manuscript_normalized_literalFourier_dense_linear_map d hF u‖ =
      ‖u.val‖ := by
  let C : ℝ := (2*Real.pi)^d
  let v := manuscript_literalFourier_dense_linear_map d hF u
  let f := fun x => u.val x
  have h₁ : Integrable f volume :=
    (manuscript_Lp2_mem_integrable_submodule_iff volume u.val).mp u.property
  have h₂ : MemLp f 2 volume := Lp.memLp u.val
  have hv : ‖v‖^2 = ∫ ξ, ‖compareShapeVariation_manuscriptLiteralFourier f ξ‖^2 := by
    rw [manuscript_Lp2_norm_sq_eq_integral]
    apply integral_congr_ae
    filter_upwards [manuscript_literalFourier_dense_linear_map_rep d hF u] with x hx
    exact congrArg (fun z : ℂ => ‖z‖^2) hx
  have hC : 0 < C := pow_pos (mul_pos zero_lt_two Real.pi_pos) d
  have hp : ‖u.val‖^2 = C⁻¹ * ‖v‖^2 := by
    rw [manuscript_Lp2_norm_sq_eq_integral, hv]
    exact hP f h₁ h₂
  change ‖(↑((Real.sqrt C)⁻¹) : ℂ) • v‖ = ‖u.val‖
  rw [norm_smul, Complex.norm_real,
    Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg C))]
  exact manuscript_parseval_factor_converts_norm C _ _ hC (norm_nonneg _) (norm_nonneg _) hp

public theorem manuscript_normalized_literalFourier_dense_linear_map_apply
    (d : ℕ)
    (hF : ∀ f : EuclideanSpace ℝ (Fin d) → ℂ, Integrable f → MemLp f 2 volume →
      MemLp (compareShapeVariation_manuscriptLiteralFourier f) 2 volume)
    (u : manuscript_Lp2_integrable_submodule
      (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    manuscript_normalized_literalFourier_dense_linear_map d hF u =
      (↑((Real.sqrt ((2 * Real.pi)^d))⁻¹) : ℂ) •
        manuscript_literalFourier_dense_linear_map d hF u := by
  rw [manuscript_normalized_literalFourier_dense_linear_map, LinearMap.smul_apply]

end TuranConvex
