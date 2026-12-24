module
public import TuranConvex.ManuscriptResidualSpectralPlateauFourierAdmissible
import Mathlib.Tactic.NormNum

namespace TuranConvex

public theorem manuscript_actual_explicit_cutoff_kernel_uniform_bound :
    let C : ℂ := ↑((2*Real.pi)⁻¹)
    let B := 6 * ‖C‖
    let k := fun t =>
      C * manuscript_scalar_negative_fourier (fun s => (manuscript_residual_spectral_plateau s : ℂ)) t
    0 ≤ B ∧ ∀ t : ℝ, ‖k t‖ ≤ B := by
  intro C B k
  refine ⟨mul_nonneg (show 0 ≤ (6 : ℝ) from by norm_num) (norm_nonneg _),?_⟩
  intro t
  let W := manuscript_scalar_negative_fourier (fun s => (manuscript_residual_spectral_plateau s : ℂ))
  have hW : ‖W t‖ ≤ 6 :=
    (manuscript_residual_spectral_plateau_literal_fourier_admissible.2.2.2.2.2.2 t).1
  change ‖C * W t‖ ≤ 6 * ‖C‖
  rw [Complex.norm_mul,mul_comm (6 : ℝ)]
  exact mul_le_mul_of_nonneg_left hW (norm_nonneg _)

end TuranConvex
