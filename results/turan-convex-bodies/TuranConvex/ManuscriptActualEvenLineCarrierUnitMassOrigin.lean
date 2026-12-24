module
public import TuranConvex.ManuscriptBoasKacActualCarrierAdmissible
public import TuranConvex.ManuscriptScalarFourierMomentRadius
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import TuranConvex.ManuscriptBoasKacLineReflection
import TuranConvex.ManuscriptPwsActualRadialCarrierRealAxis

open MeasureTheory Set
open FormalMultilinearSeries
open scoped BigOperators

namespace TuranConvex

public theorem manuscript_actual_even_line_carrier_unit_mass_at_origin
    (d : ℕ) (g : ℝ → ℂ)
    (hSupp : Function.support g ⊆ Icc (-1) 1) (hg : Integrable g)
    (hg0 : (∫ x : ℝ, g x) = 1) :
    manuscript_pws_carrier_real_trace (manuscript_boas_kac_even_radial_carrier d g)
      (0 : EuclideanSpace ℝ (Fin d)) = 1 := by
  let μ := volume.restrict (Icc (-1 : ℝ) 1)
  let gE := fun x : ℝ => (2 : ℂ)⁻¹ * (g x + g (-x))
  let c := manuscript_scalar_fourier_moment_coefficient μ gE
  have hInt : (∫ x : ℝ, g x ∂μ) = 1 := by
    change (∫ x : ℝ, g x ∂volume.restrict (Icc (-1 : ℝ) 1)) = 1
    rw [← integral_indicator measurableSet_Icc]
    have he : (Icc (-1 : ℝ) 1).indicator g = g := by
      funext x
      by_cases hx : x ∈ Icc (-1 : ℝ) 1
      · exact indicator_of_mem hx _
      · have h0 : g x = 0 := by
          by_contra hn
          exact hx (hSupp hn)
        rw [indicator_of_notMem hx,h0]
    rw [he,hg0]
  have hNeg : MeasurePreserving (fun x : ℝ => -x) μ μ := manuscript_boas_kac_line_reflection
  have hgμ : Integrable g μ := hg.integrableOn
  have hgN : Integrable (fun x : ℝ => g (-x)) μ := hNeg.integrable_comp_of_integrable hgμ
  let L : ℝ ≃ₗᵢ[ℝ] ℝ := LinearIsometryEquiv.neg ℝ
  have hN : (∫ x : ℝ, g (-x) ∂μ) = 1 :=
    (hNeg.integral_comp' (f := L.toMeasurableEquiv) g).trans hInt
  have hE : (∫ x : ℝ, gE x ∂μ) = 1 := by
    change (∫ x : ℝ, (2 : ℂ)⁻¹ * (g x + g (-x)) ∂μ) = 1
    rw [integral_const_mul, integral_add hgμ hgN, hInt, hN, ← two_mul, mul_one,
      inv_mul_cancel₀ two_ne_zero]
  have hZ : (∑ j : Fin d, (((0 : EuclideanSpace ℝ (Fin d)) j : ℂ)^2)) = 0 := by
    rw [manuscript_radial_square_on_real_carrier, norm_zero, Complex.ofReal_zero]
    exact zero_pow (by decide : (2 : ℕ) ≠ 0)
  change ofScalarsSum (E := ℂ) (fun n => c (2*n))
      (∑ j : Fin d, (((0 : EuclideanSpace ℝ (Fin d)) j : ℂ)^2)) = 1
  rw [hZ,ofScalarsSum_zero]
  change c (2*0) * 1 = 1
  rw [Nat.mul_zero, mul_one]
  change (∫ x, gE x * ((-(x:ℂ))*Complex.I)^0 ∂μ) / (Nat.factorial 0 : ℂ) = 1
  simpa only [pow_zero,mul_one,Nat.factorial_zero,Nat.cast_one,div_one] using hE

end TuranConvex
