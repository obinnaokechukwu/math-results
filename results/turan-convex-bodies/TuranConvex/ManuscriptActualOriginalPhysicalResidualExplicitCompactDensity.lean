module
public import TuranConvex.ManuscriptActualOriginalPhysicalResidualReproducingFormula
import TuranConvex.ManuscriptReproducedSpectrumExplicitCompactDensity

open MeasureTheory Set
open scoped Pointwise

namespace TuranConvex

public theorem manuscript_actual_original_physical_residual_explicit_compact_density
    {d : ℕ} (K : Set (EuclideanSpace ℝ (Fin (d+1)))) (hK : IsCompact K)
    (hSym : ∀ x ∈ K, -x ∈ K)
    (hb : 0 < (volume : Measure (EuclideanSpace ℝ (Fin (d+1)))).real K)
    (e : EuclideanSpace ℝ (Fin (d+1))) (he : ‖e‖ = 1)
    (hh : 0 < sSup ((fun y => inner ℝ e y) '' K))
    (f : EuclideanSpace ℝ (Fin (d+1)) → ℂ)
    (hf : Continuous f) (hComp : HasCompactSupport f)
    (hSupp : Function.support f ⊆ (2 : ℝ) • K)
    (g : ℝ → ℂ) (hg : Integrable g) (hgS : Function.support g ⊆ Icc (-1) 1) :
    let E := EuclideanSpace ℝ (Fin (d+1))
    let μ : Measure E := volume
    let θ := K.indicator (fun _ : E => (↑((μ.real K)⁻¹) : ℂ))
    let h := sSup ((fun y => inner ℝ e y) '' K)
    let F := fun t => compareShapeVariation_manuscriptLiteralFourier f ((t/h) • e)
    let ψ := fun t => compareShapeVariation_manuscriptLiteralFourier θ ((t/h) • e)
    let c := manuscript_scalar_negative_fourier g
    let a := fun t => (((c t+c (-t))/2 : ℂ).re : ℂ)
    let R := fun t => F t - (a t)^2 + (a t - ψ t)^2
    let χ := fun s => (manuscript_residual_spectral_plateau s : ℂ)
    let B : ℂ := ↑((2*Real.pi)⁻¹)
    let r := fun s => B * (χ s * (∫ x : ℝ, R x * Complex.exp ((x*s : ℝ) * Complex.I)))
    Integrable R → Integrable r ∧ Function.support r ⊆ Icc (-4) 4 ∧
      (∫ s : ℝ, ‖r s‖) ≤ ‖B‖ * (∫ x : ℝ, ‖R x‖) * (∫ s : ℝ, ‖χ s‖) ∧
      ∀ t, R t = manuscript_scalar_negative_fourier r t := by
  intro E μ θ h F ψ c a R χ B r hR
  have hχ : Integrable χ := manuscript_residual_spectral_plateau_literal_fourier_admissible.1
  have hχS : Function.support χ ⊆ Icc (-4 : ℝ) 4 := by
    intro s hs
    apply manuscript_residual_spectral_plateau_properties.2.1
    exact Function.mem_support.mpr (fun hz => (Function.mem_support.mp hs) (by
      change (manuscript_residual_spectral_plateau s : ℂ) = 0
      rw [hz,Complex.ofReal_zero]))
  exact manuscript_reproduced_spectrum_explicit_compact_density R χ
    manuscript_residual_reproducing_kernel B 4 hR hχ hχS (fun _ => rfl)
    (manuscript_actual_original_physical_residual_reproducing_formula
      K hK hSym hb e he hh f hf hComp hSupp g hg hgS)

end TuranConvex
