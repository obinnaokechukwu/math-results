module
public import TuranConvex.ManuscriptResidualReproducingKernelLiteralInverse
public import TuranConvex.ManuscriptActualScalarDiscrepancyCompactDensity
import TuranConvex.ManuscriptScalarCompactCarrierReproducingFourier

open MeasureTheory Set

namespace TuranConvex

public theorem manuscript_actual_scalar_residual_literal_reproduction
    (f a ψ : ℝ → ℂ) (hf : Integrable f) (ha : Integrable a) (hψ : Integrable ψ)
    (hfS : Function.support f ⊆ Icc (-2) 2)
    (haS : Function.support a ⊆ Icc (-1) 1) (hψS : Function.support ψ ⊆ Icc (-1) 1) :
    let R := fun t => manuscript_scalar_negative_fourier f t -
      (manuscript_scalar_negative_fourier a t)^2 +
      (manuscript_scalar_negative_fourier a t - manuscript_scalar_negative_fourier ψ t)^2
    ∀ t : ℝ, (∫ y : ℝ, R (t-y) * manuscript_residual_reproducing_kernel y) = R t := by
  intro R t
  let χ := fun s => (manuscript_residual_spectral_plateau s : ℂ)
  let u := fun x => a x - ψ x
  let r := fun x => f x - manuscript_scalar_L1_convolution a a x +
    manuscript_scalar_L1_convolution u u x
  obtain ⟨hr,hrS,hR⟩ := manuscript_actual_scalar_discrepancy_compact_density f a ψ hf ha hψ hfS haS hψS
  have hR' (x : ℝ) : manuscript_scalar_negative_fourier r x = R x := hR x
  obtain ⟨hk,_hkB,hInv⟩ := manuscript_residual_reproducing_kernel_literal_inverse
  have hFlat (x : ℝ) (hx : x ∈ Function.support r) : χ x = 1 := by
    change (manuscript_residual_spectral_plateau x : ℂ) = 1
    rw [manuscript_residual_spectral_plateau_properties.2.2 x (hrS hx), Complex.ofReal_one]
  have H := manuscript_scalar_compact_carrier_reproducing_fourier r
    manuscript_residual_reproducing_kernel χ hr hk hInv hFlat t
  simp_rw [hR'] at H
  exact H

end TuranConvex
