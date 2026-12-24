module
public import TuranConvex.ManuscriptRealTuranAdmissible
public import TuranConvex.CompareShapeVariationManuscriptLiteralFourierPairing
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import TuranConvex.ManuscriptActualRealPDLiteralFourierIntegrableMass
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Function.LpSpace.Indicator

open MeasureTheory

namespace TuranConvex

public theorem manuscript_actual_real_admissible_spectral_domain
    {d : ℕ} (K : Set (EuclideanSpace ℝ (Fin (d+1)))) (hK : IsCompact K)
    (f : EuclideanSpace ℝ (Fin (d+1)) → ℝ) (hf : ManuscriptRealTuranAdmissible K f) :
    let E := EuclideanSpace ℝ (Fin (d+1))
    let μ : Measure E := volume
    let g := fun x : E => (f x : ℂ)
    let F := compareShapeVariation_manuscriptLiteralFourier g
    Continuous g ∧ Integrable g μ ∧ MemLp g 2 μ ∧
    Function.Even F ∧ (∀ ξ, (F ξ).im = 0) ∧ (∀ ξ, 0 ≤ (F ξ).re) ∧
    Integrable F μ ∧ (∫ ξ, (F ξ).re ∂μ) = (2*Real.pi)^(d+1) := by
  intro E μ g F
  have hs := manuscript_turan_admissible_has_compact_support K hK f hf
  obtain ⟨hc,hpd,hzero,_⟩ := hf
  have hi : Integrable f μ := hc.integrable_of_hasCompactSupport hs
  have h₂ : MemLp f 2 μ := hc.memLp_of_hasCompactSupport hs
  have hFourier := manuscript_actual_real_PD_literal_fourier_integrable_mass f hc hi hzero hpd
  exact ⟨Complex.continuous_ofReal.comp hc,hi.ofReal,h₂.ofReal,hFourier⟩

end TuranConvex
