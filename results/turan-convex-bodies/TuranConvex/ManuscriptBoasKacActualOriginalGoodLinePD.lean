module
public import TuranConvex.ManuscriptBoasKacOriginalCompactLineProfile
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import TuranConvex.ManuscriptBoasKacOriginalPhysicalGoodLineSpectrum
import TuranConvex.ManuscriptBoasKacBoundedRealSpectrumL2
import TuranConvex.ManuscriptBoasKacActualLiteralProfilePD

open MeasureTheory Set
open scoped Pointwise ComplexConjugate BigOperators

namespace TuranConvex

public theorem manuscript_actual_original_good_line_projected_profile_PD
    {d : ℕ} (K : Set (EuclideanSpace ℝ (Fin (d+1)))) (hK : IsCompact K)
    (hSym : ∀ y ∈ K, -y ∈ K)
    (e : EuclideanSpace ℝ (Fin (d+1))) (he : ‖e‖ = 1)
    (hbar : 0 < sSup ((fun y => inner ℝ e y) '' K))
    (f : EuclideanSpace ℝ (Fin (d+1)) → ℂ)
    (hf : Continuous f) (hComp : HasCompactSupport f)
    (hSupp : Function.support f ⊆ (2 : ℝ) • K) :
    let h := sSup ((fun y => inner ℝ e y) '' K)
    let F := fun t : ℝ => compareShapeVariation_manuscriptLiteralFourier f ((t/h) • e)
    let W := fun t : ℝ => (F t).re
    (∀ t, (F t).im = 0) → (∀ t, 0 ≤ W t) → Function.Even W →
    IntegrableOn (fun t : ℝ => t^d * W t) (Ioi 0) →
    ∃ B : (ℝ × (Fin d → ℝ)) ≃ᵐ (EuclideanSpace ℝ (Fin (d+1))),
      MeasurePreserving B volume volume ∧
      (∀ p : ℝ × (Fin d → ℝ), inner ℝ e (B p) = p.1) ∧
      let φ := fun s : ℝ => h • ∫ y : Fin d → ℝ, f (B (h*s,y))
      Continuous φ ∧ (∀ s : ℝ, 2 ≤ |s| → φ s = 0) ∧
      (∀ t : ℝ, (W t : ℂ) = ∫ s : ℝ, φ s * Complex.exp ((-(s*t) : ℝ) * Complex.I)) ∧
      ∀ (N : ℕ) (s : Fin N → ℝ) (v : Fin N → ℂ),
        0 ≤ (∑ i : Fin N, ∑ j : Fin N, v i * conj (v j) * φ (s i - s j)).re := by
  intro h F W hIm hNon hEven hWeight
  obtain ⟨B,hB,hB₀,hφC,_,hφ₁,hφ₂,hZ,hLine⟩ :=
    manuscript_actual_original_body_line_projection_compact K hK hSym e he hbar f hf hComp hSupp
  let φ (s : ℝ) := h • ∫ y : Fin d → ℝ, f (B (h*s,y))
  obtain ⟨hW₁,hEq,hM⟩ :=
    manuscript_original_physical_good_line_spectrum_integrable f
      (hf.integrable_of_hasCompactSupport hComp) e h hIm hNon hEven hWeight
  obtain ⟨hWc₁,hWc₂⟩ := manuscript_bounded_integrable_real_profile_complex_L1_L2
    W hW₁ (∫ x, ‖f x‖) hM
  have hFourier (t : ℝ) : (W t : ℂ) =
      ∫ s : ℝ, φ s * Complex.exp ((-(s*t) : ℝ) * Complex.I) :=
    (hEq t).trans (hLine t)
  exact ⟨B,hB,hB₀,hφC,hZ,hFourier,
    manuscript_actual_literal_profile_positive_definite_from_spectrum φ W
      hφC hφ₁ hφ₂ hW₁ hWc₁ hWc₂ hNon hFourier⟩

end TuranConvex
