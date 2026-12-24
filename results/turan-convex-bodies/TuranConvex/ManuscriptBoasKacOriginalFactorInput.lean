module
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import TuranConvex.CompareShapeVariationManuscriptLiteralFourierPairing
import TuranConvex.ManuscriptBoasKacActualOriginalGoodLinePD
import TuranConvex.ManuscriptBoasKacOriginalPhysicalGoodLineSpectrum
import TuranConvex.ManuscriptBoasKacBoundedRealSpectrumL2
import TuranConvex.ManuscriptBoasKacActualProfileHermitian
import TuranConvex.ManuscriptBoasKacRealLinePointwiseFourierInversion
import TuranConvex.ManuscriptBoasKacOriginalBodyStripAndProfileDomain
import TuranConvex.CompareShapeVariationLiteralFourierContinuousBounded

open MeasureTheory Set
open scoped BigOperators ComplexConjugate Pointwise

namespace TuranConvex

public theorem manuscript_boaskac_actual_original_good_line_factor_input
    {d : ℕ} (K : Set (EuclideanSpace ℝ (Fin (d+1)))) (hK : IsCompact K)
    (hSym : ∀ y ∈ K, -y ∈ K)
    (e : EuclideanSpace ℝ (Fin (d+1))) (he : ‖e‖ = 1)
    (hbar : 0 < sSup ((fun y => inner ℝ e y) '' K))
    (f : EuclideanSpace ℝ (Fin (d+1)) → ℂ)
    (hf : Continuous f) (hComp : HasCompactSupport f)
    (hSupp : Function.support f ⊆ (2 : ℝ) • K)
    (hF0 : compareShapeVariation_manuscriptLiteralFourier f 0 = 1) :
    let h := sSup ((fun y => inner ℝ e y) '' K)
    let F := fun t : ℝ => compareShapeVariation_manuscriptLiteralFourier f ((t/h) • e)
    let W := fun t : ℝ => (F t).re
    (∀ t, (F t).im = 0) → (∀ t, 0 ≤ W t) → Function.Even W →
      IntegrableOn (fun t : ℝ => t^d * W t) (Ioi 0) →
    (∀ t : ℝ, (W t : ℂ) = F t) ∧ Continuous W ∧ W 0 = 1 ∧
    ∃ B : (ℝ × (Fin d → ℝ)) ≃ᵐ (EuclideanSpace ℝ (Fin (d+1))),
      let φ := fun s : ℝ => h • ∫ y : Fin d → ℝ, f (B (h*s,y))
      Continuous φ ∧ (∀ s : ℝ, 2 ≤ |s| → φ s = 0) ∧
      (∀ s : ℝ, φ (-s) = conj (φ s)) ∧
      (∀ t : ℝ, (W t : ℂ) = ∫ s : ℝ, φ s * Complex.exp ((-(s*t) : ℝ) * Complex.I)) ∧
      ∀ (N : ℕ) (s : Fin N → ℝ) (v : Fin N → ℂ),
        0 ≤ (∑ i : Fin N, ∑ j : Fin N, v i * conj (v j) * φ (s i - s j)).re := by
  intro h F W hIm hNon hEven hWeight
  obtain ⟨B,_,_,hφC,hZ,hFourier,hPD⟩ :=
    manuscript_actual_original_good_line_projected_profile_PD
      K hK hSym e he hbar f hf hComp hSupp hIm hNon hEven hWeight
  let φ (s : ℝ) := h • ∫ y : Fin d → ℝ, f (B (h*s,y))
  obtain ⟨_,hφ₁,hφ₂⟩ := manuscript_original_continuous_projected_profile_L1_L2 φ hφC hZ
  have hf₁ : Integrable f := hf.integrable_of_hasCompactSupport hComp
  obtain ⟨hW₁,hEq,hM⟩ :=
    manuscript_original_physical_good_line_spectrum_integrable f hf₁ e h hIm hNon hEven hWeight
  obtain ⟨hWc₁,hWc₂⟩ :=
    manuscript_bounded_integrable_real_profile_complex_L1_L2 W hW₁ (∫ x, ‖f x‖) hM
  have hInv := manuscript_actual_real_line_literal_fourier_inversion_everywhere
    φ (fun t => (W t : ℂ)) hφC hφ₁ hφ₂ hWc₁ hWc₂ hFourier
  have hInv' (s : ℝ) : φ s = (↑((2*Real.pi)⁻¹) : ℂ) *
      ∫ t : ℝ, Complex.exp ((t*s : ℝ) * Complex.I) * (W t : ℂ) := by
    rw [hInv s]
    apply congrArg (fun z : ℂ => (↑((2*Real.pi)⁻¹) : ℂ) * z)
    apply integral_congr_ae
    exact ae_of_all _ fun t => mul_comm _ _
  have hHerm := manuscript_real_spectrum_literal_inverse_hermitian φ W ((2*Real.pi)⁻¹) hInv'
  have hFc := (compareShapeVariation_literalFourier_continuous_bounded f hf₁).1
  have hS : Continuous (fun t : ℝ => t/h) :=
    (continuous_id : Continuous (id : ℝ → ℝ)).div_const h
  have hRay : Continuous (fun t : ℝ => (t/h) • e) := by
    change Continuous ((fun t : ℝ => t/h) • (fun _ : ℝ => e))
    exact hS.smul (continuous_const : Continuous (fun _ : ℝ => e))
  have hWC : Continuous W := by
    have HC := Complex.continuous_re.comp (hFc.comp hRay)
    change Continuous (Complex.re ∘ (compareShapeVariation_manuscriptLiteralFourier f ∘
      (fun t : ℝ => (t/h) • e)))
    exact HC
  have hW0 : W 0 = 1 := by
    change (compareShapeVariation_manuscriptLiteralFourier f ((0/h) • e)).re = 1
    rw [zero_div,zero_smul,hF0,Complex.one_re]
  exact ⟨hEq,hWC,hW0,B,hφC,hZ,hHerm,hFourier,hPD⟩

end TuranConvex
