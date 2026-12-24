module
public import TuranConvex.ManuscriptActualOriginalPhysicalResidualCompactDensityExport
public import Mathlib.Analysis.Analytic.Basic
import TuranConvex.ManuscriptCompactScalarProfileAnalytic
import Mathlib.Tactic.NormNum

open MeasureTheory Set
open scoped Pointwise

namespace TuranConvex

public theorem manuscript_actual_original_physical_residual_analytic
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
    Integrable R → AnalyticAt ℝ R 0 := by
  intro E μ θ h F ψ c a R hR
  let χ := fun s => (manuscript_residual_spectral_plateau s : ℂ)
  let B : ℂ := ↑((2*Real.pi)⁻¹)
  let r := fun s => B * (χ s * (∫ x : ℝ, R x * Complex.exp ((x*s : ℝ) * Complex.I)))
  have H : Integrable r ∧ Function.support r ⊆ Icc (-4) 4 ∧
      (∫ s : ℝ, ‖r s‖) ≤ ‖B‖ * (∫ x : ℝ, ‖R x‖) * (∫ s : ℝ, ‖χ s‖) ∧
      ∀ t, R t = manuscript_scalar_negative_fourier r t :=
    manuscript_actual_original_physical_residual_compact_density_export
      K hK hSym hb e he hh f hf hComp hSupp g hg hgS hR
  rw [show R = manuscript_scalar_negative_fourier r from funext H.2.2.2]
  exact manuscript_compact_scalar_profile_analytic r 4 (by norm_num) H.1 H.2.1

end TuranConvex
