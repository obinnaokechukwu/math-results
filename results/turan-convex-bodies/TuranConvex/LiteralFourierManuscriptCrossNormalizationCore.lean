module
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.Analysis.Complex.Norm
import Mathlib.Tactic.Ring

open MeasureTheory
open scoped ComplexConjugate

namespace TuranConvex

public theorem manuscript_normalize_real_cross_integral
    {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (U Q F G : X → ℂ)
    (hP : Integrable (fun x => U x * conj (Q x)) μ)
    (hJ : Integrable (fun ξ => F ξ * conj (G ξ)) μ)
    (K : ℝ) (he : (∫ x, U x * conj (Q x) ∂μ) =
      Complex.ofReal K * ∫ ξ, F ξ * conj (G ξ) ∂μ)
    (b : ℝ) (hb : b ≠ 0) :
    (b * K) * (∫ ξ, (Complex.ofReal (b⁻¹) * F ξ * conj (Complex.ofReal (b⁻¹) * G ξ)).re ∂μ) =
      b⁻¹ * ∫ x, (U x * conj (Q x)).re ∂μ := by
  let J (ξ : X) := F ξ * conj (G ξ)
  have hRe1 : (∫ x, (U x * conj (Q x)).re ∂μ) = (∫ x, U x * conj (Q x) ∂μ).re := integral_re hP
  have hRe2 : (∫ ξ, (J ξ).re ∂μ) = (∫ ξ, J ξ ∂μ).re := integral_re hJ
  have hReal : (∫ x, (U x * conj (Q x)).re ∂μ) = K * ∫ ξ, (J ξ).re ∂μ := by
    rw [hRe1, hRe2]
    have hc := congrArg Complex.re he
    change (∫ x, U x * conj (Q x) ∂μ).re = (Complex.ofReal K * ∫ ξ, J ξ ∂μ).re at hc
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hc
    exact hc
  have hScale :
      (∫ ξ, (Complex.ofReal (b⁻¹) * F ξ * conj (Complex.ofReal (b⁻¹) * G ξ)).re ∂μ) =
      (b⁻¹ * b⁻¹) * ∫ ξ, (J ξ).re ∂μ := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    refine ae_of_all _ fun ξ => ?_
    change (Complex.ofReal (b⁻¹) * F ξ * conj (Complex.ofReal (b⁻¹) * G ξ)).re =
      (b⁻¹ * b⁻¹) * (J ξ).re
    have h : Complex.ofReal (b⁻¹) * F ξ * conj (Complex.ofReal (b⁻¹) * G ξ) =
        Complex.ofReal (b⁻¹ * b⁻¹) * J ξ := by
      rw [map_mul, Complex.conj_ofReal, Complex.ofReal_mul]
      dsimp only [J]
      ring
    rw [h, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  change (b * K) * (∫ ξ, (Complex.ofReal (b⁻¹) * F ξ *
    conj (Complex.ofReal (b⁻¹) * G ξ)).re ∂μ) = _
  rw [hScale, hReal]
  calc
    _ = (b * (b⁻¹ * b⁻¹)) * (K * ∫ ξ, (J ξ).re ∂μ) := by ring
    _ = _ := by
      have hh : b * (b⁻¹ * b⁻¹) = b⁻¹ := by rw [← mul_assoc b, mul_inv_cancel₀ hb, one_mul]
      rw [hh]

end TuranConvex
