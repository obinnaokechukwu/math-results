module
public import TuranConvex.ManuscriptScalarL1ConvolutionAndFourier
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

open MeasureTheory Set

namespace TuranConvex

public theorem manuscript_scalar_signed_projection_normalization
    (H u : ℝ → ℂ) (hH : Integrable H) (hS : Function.support H ⊆ Icc (-1) 1)
    (b : ℝ) (hb : 0 < b) (η : ℝ) (hE : (∫ s, ‖H s‖) ≤ b * Real.sqrt η)
    (hF : ∀ t, manuscript_scalar_negative_fourier H t = (↑b : ℂ) * u t) :
    ∃ ρ : ℝ → ℂ, Integrable ρ ∧ Function.support ρ ⊆ Icc (-1) 1 ∧
      (∫ s, ‖ρ s‖) ≤ Real.sqrt η ∧ manuscript_scalar_negative_fourier ρ = u := by
  let ρ := fun s : ℝ => ((↑b⁻¹ : ℂ) * H s)
  have hρ : Integrable ρ := hH.const_mul _
  have hρS : Function.support ρ ⊆ Icc (-1) 1 := by
    intro s hs
    apply hS
    apply Function.mem_support.mpr
    intro h0
    apply Function.mem_support.mp hs
    change (↑b⁻¹ : ℂ) * H s = 0
    rw [h0,mul_zero]
  have hMass : (∫ s, ‖ρ s‖) = b⁻¹ * ∫ s, ‖H s‖ := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    exact ae_of_all _ (fun s => by
      change ‖(↑b⁻¹ : ℂ) * H s‖ = b⁻¹ * ‖H s‖
      rw [Complex.norm_mul,Complex.norm_real,Real.norm_of_nonneg (inv_nonneg.mpr hb.le)])
  refine ⟨ρ,hρ,hρS,?_,?_⟩
  · rw [hMass]
    exact (mul_le_mul_of_nonneg_left hE (inv_nonneg.mpr hb.le)).trans_eq
      (by rw [← mul_assoc,inv_mul_cancel₀ hb.ne',one_mul])
  · funext t
    have he : manuscript_scalar_negative_fourier ρ t =
        (↑b⁻¹ : ℂ) * manuscript_scalar_negative_fourier H t := by
      change (∫ s : ℝ, ρ s * Complex.exp ((-(s*t) : ℝ) * Complex.I)) =
        (↑b⁻¹ : ℂ) * ∫ s : ℝ, H s * Complex.exp ((-(s*t) : ℝ) * Complex.I)
      rw [← integral_const_mul]
      exact integral_congr_ae (ae_of_all _ (fun s => mul_assoc _ _ _))
    rw [he,hF,← mul_assoc,← Complex.ofReal_mul,inv_mul_cancel₀ hb.ne',Complex.ofReal_one,one_mul]

end TuranConvex
