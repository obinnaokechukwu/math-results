module
public import TuranConvex.CompareShapeVariationManuscriptLiteralFourierPairing
public import TuranConvex.ManuscriptResidualSpectralPlateau
public import TuranConvex.ManuscriptScalarL1ConvolutionAndFourier
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import TuranConvex.ManuscriptActualOriginalPhysicalResidualExplicitCompactDensity

open MeasureTheory Set
open scoped Pointwise

namespace TuranConvex

public theorem manuscript_actual_original_physical_residual_compact_density_export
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
  exact manuscript_actual_original_physical_residual_explicit_compact_density
    K hK hSym hb e he hh f hf hComp hSupp g hg hgS

end TuranConvex
