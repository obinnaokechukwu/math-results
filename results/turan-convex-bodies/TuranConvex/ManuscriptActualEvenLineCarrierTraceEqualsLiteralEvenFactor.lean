module
public import TuranConvex.ManuscriptBoasKacActualCarrierAdmissible
public import TuranConvex.ManuscriptScalarL1ConvolutionAndFourier
import TuranConvex.ManuscriptScalarFourierCompactDensityParityFactors
import TuranConvex.ManuscriptBoasKacLineDensitySplit
import TuranConvex.ManuscriptBoasKacLineReflection
import TuranConvex.ManuscriptBoasKacLineSupport
import TuranConvex.ManuscriptPwsActualRadialCarrierRealAxis
import Mathlib.Tactic.Ring

open MeasureTheory Set FormalMultilinearSeries
open scoped BigOperators

namespace TuranConvex

public theorem manuscript_actual_even_line_carrier_trace_equals_literal_even_factor
    (d : ℕ) (g : ℝ → ℂ) (hg : Integrable g) (hgS : Function.support g ⊆ Icc (-1) 1)
    (ξ : EuclideanSpace ℝ (Fin d)) :
    let c := manuscript_scalar_negative_fourier g
    let T := manuscript_pws_carrier_real_trace (manuscript_boas_kac_even_radial_carrier d g)
    T ξ = (c ‖ξ‖ + c (-‖ξ‖))/2 := by
  intro c T
  let S := Icc (-1 : ℝ) 1
  let μ := (volume : Measure ℝ).restrict S
  let F := fun z : ℂ => ∫ x, g x * Complex.exp (((-(x : ℂ))*Complex.I)*z) ∂μ
  let gE := fun x : ℝ => (2 : ℂ)⁻¹ * (g x + g (-x))
  let A := ofScalarsSum (E := ℂ) (fun n => manuscript_scalar_fourier_moment_coefficient μ gE (2*n))
  have hμ : ∀ᵐ x ∂μ, |x| ≤ 1 := manuscript_boas_kac_line_support
  have hNeg : MeasurePreserving (fun x : ℝ => -x) μ μ := manuscript_boas_kac_line_reflection
  obtain ⟨hgE,_hgO,hFE,_hFO,hEven,_hOdd⟩ :=
    manuscript_boas_kac_line_density_split μ g hg.integrableOn hμ hNeg
  have hAS := ((manuscript_scalar_fourier_compact_density_parity_factors μ gE hgE hμ).1 hEven).1
  have hA (z : ℂ) : (2 : ℂ)⁻¹ * (F z + F (-z)) = A (z^2) :=
    (hFE z).symm.trans (hAS z)
  have hReal (t : ℝ) : F (t : ℂ) = c t := by
    change (∫ x in S, g x * Complex.exp (((-(x : ℂ))*Complex.I)*(t : ℂ))) =
      ∫ x : ℝ, g x * Complex.exp ((-(x*t) : ℝ)*Complex.I)
    rw [← integral_indicator measurableSet_Icc]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    by_cases hx : x ∈ S
    · rw [indicator_of_mem hx]
      change g x * Complex.exp (((-(x : ℂ))*Complex.I)*(t : ℂ)) =
        g x * Complex.exp ((-(x*t) : ℝ)*Complex.I)
      have H : (((-(x : ℂ))*Complex.I)*(t : ℂ)) = ((-(x*t) : ℝ)*Complex.I) := by
        simp only [Complex.ofReal_neg,Complex.ofReal_mul]
        ring
      rw [H]
    · rw [indicator_of_notMem hx]
      have h0 : g x = 0 := by
        by_contra h
        exact hx (hgS h)
      change 0 = g x * Complex.exp ((-(x*t) : ℝ)*Complex.I)
      rw [h0,zero_mul]
  have hT : T ξ = A ((‖ξ‖ : ℂ)^2) := by
    change A (∑ j : Fin d, ((ξ j : ℝ) : ℂ)^2) = _
    rw [manuscript_radial_square_on_real_carrier]
  have hCast : F (-((‖ξ‖ : ℝ) : ℂ)) = c (-‖ξ‖) := by
    rw [← Complex.ofReal_neg, hReal]
  rw [hT, ← hA, hCast, hReal, div_eq_mul_inv, mul_comm (2 : ℂ)⁻¹]

end TuranConvex
