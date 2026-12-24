module
public import TuranConvex.ManuscriptActualOriginalC1ShapeFromLittleOReferencePaths
public import TuranConvex.ManuscriptActualOriginalC1ReferencePathsExist

open MeasureTheory Set Metric
open scoped ENNReal Pointwise ComplexConjugate
namespace TuranConvex

/-- The original C¹ shape theorem, with no supplied reference provider:
the genuine finite polynomial spectral centre and its geometric identity
give the original comparison fields and their actual little-o rates. -/
public theorem manuscript_actual_original_C1_shape
    {d : ℕ}
    (K : ℝ → Set (EuclideanSpace ℝ (Fin (d+1))))
    (F : ℝ → EuclideanSpace ℝ (Fin (d+1)) → ℝ)
    (F₀ : EuclideanSpace ℝ (Fin (d+1)) → ℝ)
    (G : ℝ → EuclideanSpace ℝ (Fin (d+1)) → EuclideanSpace ℝ (Fin (d+1)))
    (G₀ : EuclideanSpace ℝ (Fin (d+1)) → EuclideanSpace ℝ (Fin (d+1))) :
    let E := EuclideanSpace ℝ (Fin (d+1))
    let S := sphere (0:E) 1
    let μ : Measure E := volume
    let κ := ((2*Real.pi)^(d+1))⁻¹
    let D_K := fun s (f : E → ℝ) =>
      let Ff := compareShapeVariation_manuscriptLiteralFourier (fun x => (f x : ℂ))
      let CK := fun x : E => ((μ.real (K s) : ℂ)⁻¹) *
        compareShapeVariation_literalAutocorrelation ((K s).indicator (fun _ : E => (1 : ℂ))) x
      κ * ∫ ξ : E, ‖Ff ξ-compareShapeVariation_manuscriptLiteralFourier CK ξ‖ ∂μ
    (∀ s : ℝ, s ≠ 0 → IsCompact (K s) ∧ Convex ℝ (K s) ∧
      (∀ z ∈ K s, -z ∈ K s) ∧ (interior (K s)).Nonempty) →
    (∀ s : ℝ, s ≠ 0 → ∀ x : E, ‖x‖ = 1 → inner ℝ (G s x) x = 0) →
    (∀ s : ℝ, s ≠ 0 → ∀ x : E, ‖x‖ = 1 → HasFDerivAt
      (fun v : LinearMap.ker ((innerSL ℝ x).toLinearMap) =>
        F s ((v : E) + Real.sqrt (1-‖(v : E)‖^2) • x))
      ((innerSL ℝ (G s x)).comp (LinearMap.ker ((innerSL ℝ x).toLinearMap)).subtypeL) 0) →
    ContinuousOn F₀ S → ContinuousOn G₀ S →
    (∀ ε > 0, ∃ δ > 0, ∀ s : ℝ, s ≠ 0 → |s| < δ →
      ∀ x ∈ S, |F s x-F₀ x| < ε) →
    (∀ ε > 0, ∃ δ > 0, ∀ s : ℝ, s ≠ 0 → |s| < δ →
      ∀ x ∈ S, ‖G s x-G₀ x‖ < ε) →
    (∀ s : ℝ, s ≠ 0 → ∀ x : E, ‖x‖ = 1 →
      sSup ((fun z : E => inner ℝ z x) '' K s) = 1+s*F s x) →
    (∀ s : ℝ, s ≠ 0 → ContinuousOn (G s) S) →
    ∀ ε > 0, ∃ a > 0, ∀ s : ℝ, s ≠ 0 → |s| < a →
      let V := manuscriptComplexTuranValue (K s)/μ.real (K s)-1
      0 ≤ V ∧ V ≤ ε*s^2 ∧
      ∀ f : E → ℝ, ManuscriptRealTuranAdmissible (K s) f → μ.real (K s) ≤ ∫ x, f x →
        D_K s f ≤ ε* |s| := by
  intro E S μ κ D_K hK htan hF hFc hGc hv hg hSupport hGcont
  exact manuscript_actual_original_C1_shape_from_little_o_reference_paths K F F₀ G G₀
    hK htan hF hFc hGc hv hg hSupport hGcont
    (manuscript_actual_original_C1_reference_paths_exist K F F₀ G G₀
      hK htan hF hFc hGc hv hg hSupport hGcont)

end TuranConvex
