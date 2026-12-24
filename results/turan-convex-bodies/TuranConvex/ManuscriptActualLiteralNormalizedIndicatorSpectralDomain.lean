module
public import TuranConvex.CompareShapeVariationLiteralAutocorrelationShear
public import TuranConvex.CompareShapeVariationManuscriptLiteralFourierPairing
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import TuranConvex.ManuscriptActualNormalizedIndicatorRealCompetitive
import TuranConvex.ManuscriptActualRealAdmissibleSpectralDomain

open MeasureTheory Set Metric

namespace TuranConvex

public theorem manuscript_actual_literal_normalized_indicator_spectral_domain
    {d : ℕ} (K : Set (EuclideanSpace ℝ (Fin (d+1)))) (hK : IsCompact K)
    (hConv : Convex ℝ K) (hEven : ∀ x ∈ K, -x ∈ K)
    (hV : 0 < (volume : Measure (EuclideanSpace ℝ (Fin (d+1)))).real K) :
    let E := EuclideanSpace ℝ (Fin (d+1))
    let μ : Measure E := volume
    let CK := fun x : E => ((μ.real K : ℂ)⁻¹) *
      compareShapeVariation_literalAutocorrelation (K.indicator (fun _ : E => (1 : ℂ))) x
    let G := compareShapeVariation_manuscriptLiteralFourier CK
    Continuous CK ∧ Integrable CK μ ∧ MemLp CK 2 μ ∧ Integrable G μ := by
  intro E μ CK G
  let c : E → ℝ := fun x => (CK x).re
  have hC := manuscript_actual_normalized_indicator_real_competitive K hK hConv hEven hV
  have hCK : CK = fun x : E => (c x : ℂ) := hC.1
  have hD := manuscript_actual_real_admissible_spectral_domain K hK c hC.2.1
  change Continuous CK ∧ Integrable CK μ ∧ MemLp CK 2 μ ∧
    Integrable (compareShapeVariation_manuscriptLiteralFourier CK) μ
  rw [hCK]
  exact ⟨hD.1,hD.2.1,hD.2.2.1,hD.2.2.2.2.2.2.1⟩

end TuranConvex
