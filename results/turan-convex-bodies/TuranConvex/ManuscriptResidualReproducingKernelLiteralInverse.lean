module
public import TuranConvex.ManuscriptResidualSpectralPlateauFourierAdmissible
import TuranConvex.ManuscriptBoasKacRealLinePointwiseFourierInversion

open MeasureTheory

namespace TuranConvex

@[expose] public noncomputable def manuscript_residual_reproducing_kernel (t : ℝ) : ℂ :=
  (↑((2*Real.pi)⁻¹) : ℂ) *
    manuscript_scalar_negative_fourier (fun s => (manuscript_residual_spectral_plateau s : ℂ)) t

public theorem manuscript_residual_reproducing_kernel_literal_inverse :
    Integrable manuscript_residual_reproducing_kernel ∧
      (∀ t, ‖manuscript_residual_reproducing_kernel t‖ ≤ 6 * ‖(↑((2*Real.pi)⁻¹) : ℂ)‖) ∧
      ∀ s : ℝ, (manuscript_residual_spectral_plateau s : ℂ) =
        ∫ t : ℝ, manuscript_residual_reproducing_kernel t * Complex.exp ((t*s : ℝ) * Complex.I) := by
  let χ := fun s : ℝ => (manuscript_residual_spectral_plateau s : ℂ)
  let W := manuscript_scalar_negative_fourier χ
  let B : ℂ := ↑((2*Real.pi)⁻¹)
  obtain ⟨hχ₁,hχ₂,hχC,_hWC,hW₁,hW₂,hB⟩ := manuscript_residual_spectral_plateau_literal_fourier_admissible
  have hK : Integrable manuscript_residual_reproducing_kernel := hW₁.const_mul B
  refine ⟨hK,?_,?_⟩
  · intro t
    change ‖B * W t‖ ≤ 6 * ‖B‖
    rw [Complex.norm_mul, mul_comm (6 : ℝ)]
    exact mul_le_mul_of_nonneg_left (hB t).1 (norm_nonneg _)
  · intro s
    have H := manuscript_actual_real_line_literal_fourier_inversion_everywhere χ W
      hχC hχ₁ hχ₂ hW₁ hW₂ (fun _ => rfl) s
    calc
      (manuscript_residual_spectral_plateau s : ℂ) =
          B * (∫ t : ℝ, W t * Complex.exp ((t*s : ℝ) * Complex.I)) := H
      _ = ∫ t : ℝ, B * (W t * Complex.exp ((t*s : ℝ) * Complex.I)) :=
        (integral_const_mul B _).symm
      _ = ∫ t : ℝ, manuscript_residual_reproducing_kernel t * Complex.exp ((t*s : ℝ) * Complex.I) :=
        integral_congr_ae (ae_of_all _ fun t => by
          change B * (W t * Complex.exp ((t*s : ℝ) * Complex.I)) =
            (B * W t) * Complex.exp ((t*s : ℝ) * Complex.I)
          rw [mul_assoc])

end TuranConvex
