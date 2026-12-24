module
public import TuranConvex.ManuscriptActualResidualPhysicalProjectionDensities
public import TuranConvex.ManuscriptActualScalarResidualLiteralReproduction
import TuranConvex.ManuscriptActualCompactEvenRealFactorScalarDensity

open MeasureTheory Set
open scoped Pointwise

namespace TuranConvex

public theorem manuscript_actual_original_physical_residual_reproducing_formula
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
    ∀ t : ℝ, (∫ y : ℝ, R (t-y) * manuscript_residual_reproducing_kernel y) = R t := by
  intro E μ θ h F ψ c a R t
  obtain ⟨φ,η,hφ₁,hη₁,hφS,hηS,hφF,hηF⟩ :=
    manuscript_actual_residual_original_physical_projection_densities
      K hK hSym hb e he hh f hf hComp hSupp
  obtain ⟨ha₁,haS,haF⟩ := manuscript_actual_compact_even_real_factor_scalar_density g hg hgS
  let gE := fun x => (2 : ℂ)⁻¹ * (g x + g (-x))
  let γ := fun x => ((gE x).re : ℂ)
  let P := fun x => manuscript_scalar_negative_fourier φ x -
    (manuscript_scalar_negative_fourier γ x)^2 +
      (manuscript_scalar_negative_fourier γ x - manuscript_scalar_negative_fourier η x)^2
  have hφ (x : ℝ) : manuscript_scalar_negative_fourier φ x = F x := hφF x
  have hη (x : ℝ) : manuscript_scalar_negative_fourier η x = ψ x := hηF x
  have hγ (x : ℝ) : manuscript_scalar_negative_fourier γ x = a x := haF x
  have hField (x : ℝ) : P x = R x := by
    change manuscript_scalar_negative_fourier φ x - (manuscript_scalar_negative_fourier γ x)^2 +
      (manuscript_scalar_negative_fourier γ x - manuscript_scalar_negative_fourier η x)^2 =
        F x - (a x)^2 + (a x - ψ x)^2
    rw [hφ,hγ,hη]
  have H : (∫ y : ℝ, P (t-y) * manuscript_residual_reproducing_kernel y) = P t :=
    manuscript_actual_scalar_residual_literal_reproduction φ γ η hφ₁ ha₁ hη₁ hφS haS hηS t
  simp_rw [hField] at H
  exact H

end TuranConvex
