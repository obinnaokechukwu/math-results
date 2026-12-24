module
public import TuranConvex.ManuscriptNormalizedLiteralFourierDenseNorm
public import TuranConvex.ManuscriptLpTwoDenseExtension

open MeasureTheory

namespace TuranConvex

public noncomputable def manuscript_normalized_literalFourier_Lp2_extension
    (d : ℕ)
    (hF : ∀ f : EuclideanSpace ℝ (Fin d) → ℂ, Integrable f → MemLp f 2 volume →
      MemLp (compareShapeVariation_manuscriptLiteralFourier f) 2 volume)
    (hP : ∀ f : EuclideanSpace ℝ (Fin d) → ℂ, Integrable f → MemLp f 2 volume →
      (∫ x, ‖f x‖^2) =
        ((2 * Real.pi)^d)⁻¹ * ∫ ξ, ‖compareShapeVariation_manuscriptLiteralFourier f ξ‖^2) :
    Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) →ₗᵢ[ℂ]
      Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
  manuscript_extend_integrable_Lp2_map volume
    (manuscript_normalized_literalFourier_dense_linear_map d hF)
    (manuscript_normalized_literalFourier_dense_linear_map_norm d hF hP)

public theorem manuscript_normalized_literalFourier_Lp2_extension_rep
    (d : ℕ)
    (hF : ∀ f : EuclideanSpace ℝ (Fin d) → ℂ, Integrable f → MemLp f 2 volume →
      MemLp (compareShapeVariation_manuscriptLiteralFourier f) 2 volume)
    (hP : ∀ f : EuclideanSpace ℝ (Fin d) → ℂ, Integrable f → MemLp f 2 volume →
      (∫ x, ‖f x‖^2) =
        ((2 * Real.pi)^d)⁻¹ * ∫ ξ, ‖compareShapeVariation_manuscriptLiteralFourier f ξ‖^2)
    (g : EuclideanSpace ℝ (Fin d) → ℂ) (hg₁ : Integrable g) (hg₂ : MemLp g 2 volume) :
    manuscript_normalized_literalFourier_Lp2_extension d hF hP (hg₂.toLp g) =ᵐ[volume]
      (fun x => (↑((Real.sqrt ((2*Real.pi)^d))⁻¹) : ℂ) *
        compareShapeVariation_manuscriptLiteralFourier g x) := by
  let E := EuclideanSpace ℝ (Fin d)
  let μ : Measure E := volume
  let D := manuscript_Lp2_integrable_submodule μ
  let u : D := ⟨hg₂.toLp g,
    (manuscript_Lp2_mem_integrable_submodule_iff μ (hg₂.toLp g)).mpr
      (hg₁.congr hg₂.coeFn_toLp.symm)⟩
  let c : ℂ := ↑((Real.sqrt ((2*Real.pi)^d))⁻¹)
  let raw := manuscript_literalFourier_dense_linear_map d hF u
  have he₀ : manuscript_normalized_literalFourier_Lp2_extension d hF hP (hg₂.toLp g) =
      manuscript_normalized_literalFourier_dense_linear_map d hF u := by
    change manuscript_extend_integrable_Lp2_map μ
      (manuscript_normalized_literalFourier_dense_linear_map d hF)
      (manuscript_normalized_literalFourier_dense_linear_map_norm d hF hP) u.val =
        manuscript_normalized_literalFourier_dense_linear_map d hF u
    exact manuscript_extend_integrable_Lp2_map_apply μ
      (manuscript_normalized_literalFourier_dense_linear_map d hF)
      (manuscript_normalized_literalFourier_dense_linear_map_norm d hF hP) u
  have he : manuscript_normalized_literalFourier_Lp2_extension d hF hP (hg₂.toLp g) = c • raw :=
    he₀.trans (manuscript_normalized_literalFourier_dense_linear_map_apply d hF u)
  have hraw := manuscript_literalFourier_dense_linear_map_rep d hF u
  have hcong := manuscript_literalFourier_congr_ae _ _ hg₂.coeFn_toLp
  rw [he]
  filter_upwards [Lp.coeFn_smul c raw, hraw] with x hs hr
  change (c • raw) x = c * raw x at hs
  change raw x = compareShapeVariation_manuscriptLiteralFourier
    (fun y => (hg₂.toLp g) y) x at hr
  change (c • raw) x = c * compareShapeVariation_manuscriptLiteralFourier g x
  rw [hs, hr, hcong]

end TuranConvex
