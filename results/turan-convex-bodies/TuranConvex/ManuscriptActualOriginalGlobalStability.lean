module
public import TuranConvex.ManuscriptRealTuranAdmissible
public import TuranConvex.CompareShapeVariationLiteralAutocorrelationShear
public import TuranConvex.CompareShapeVariationManuscriptLiteralFourierPairing
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import TuranConvex.ManuscriptActualOriginalUniformDistanceLeDK
import TuranConvex.ManuscriptActualOriginalGlobalSpectralStability

open MeasureTheory Set Metric
open scoped Pointwise

namespace TuranConvex

public theorem manuscript_actual_original_global_stability
    {d : ℕ} (K : Set (EuclideanSpace ℝ (Fin (d+1)))) (hK : IsCompact K)
    (hConv : Convex ℝ K) (hEven : ∀ x ∈ K, -x ∈ K) (hInt : (interior K).Nonempty)
    (f : EuclideanSpace ℝ (Fin (d+1)) → ℝ) (hf : ManuscriptRealTuranAdmissible K f)
    (hCompetitive : (volume : Measure (EuclideanSpace ℝ (Fin (d+1)))).real K ≤ ∫ x, f x) :
    let E := EuclideanSpace ℝ (Fin (d+1))
    let μ : Measure E := volume
    let b := μ.real (closedBall (0 : E) 1)
    let H := fun y : E => sSup ((fun z : E => inner ℝ z y) '' K)
    let polarK : Set E := {y | H y ≤ 1}
    let p := μ.real K * μ.real polarK / b^2
    let CK := fun x : E => ((μ.real K : ℂ)⁻¹) *
      compareShapeVariation_literalAutocorrelation (K.indicator (fun _ : E => (1 : ℂ))) x
    let F := compareShapeVariation_manuscriptLiteralFourier (fun x : E => (f x : ℂ))
    let dK := ((2*Real.pi)^(d+1))⁻¹ *
      ∫ ξ : E, ‖F ξ - compareShapeVariation_manuscriptLiteralFourier CK ξ‖ ∂μ
    sSup (range (fun x : E => ‖(f x : ℂ)-CK x‖)) ≤ dK ∧
      dK ≤ 4 * Real.sqrt (1-p) := by
  intro E μ b H polarK p CK F dK
  have hFirst : sSup (range (fun x : E => ‖(f x : ℂ)-CK x‖)) ≤ dK :=
    (manuscript_actual_original_uniform_distance_le_dK K hK hConv hEven hInt f hf).2
  have hp : p = μ.real K * manuscriptStabilityPolarMass K :=
    mul_div_assoc (μ.real K) (μ.real polarK) (b^2)
  refine ⟨hFirst,?_⟩
  rw [hp]
  exact manuscript_actual_original_global_spectral_stability K hK hConv hEven hInt f hf hCompetitive

end TuranConvex
