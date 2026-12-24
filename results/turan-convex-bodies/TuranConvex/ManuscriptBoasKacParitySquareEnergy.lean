module
public import Mathlib.Analysis.Complex.Norm
import Mathlib.Tactic.Ring

namespace TuranConvex

public theorem manuscript_boas_kac_parity_square_energy (a b : ℂ) :
    ‖(2 : ℂ)⁻¹ * (a + b)‖^2 + ‖(2 : ℂ)⁻¹ * (a - b)‖^2 =
      (‖a‖^2 + ‖b‖^2) / 2 := by
  have h : (2 : ℂ)⁻¹ = (((2 : ℝ)⁻¹ : ℝ) : ℂ) := (Complex.ofReal_inv (2 : ℝ)).symm
  rw [h]
  simp only [Complex.sq_norm, Complex.normSq_mul, Complex.normSq_ofReal]
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im]
  ring

public theorem manuscript_boas_kac_even_odd_line_square_dominance
    (F : ℂ → ℂ) (W : ℝ → ℝ)
    (hF : ∀ r : ℝ, ‖F (r : ℂ)‖^2 = W r)
    (hW : Function.Even W) :
    ∀ r : ℝ,
      ‖(2 : ℂ)⁻¹ * (F (r : ℂ) + F (-(r : ℂ)))‖^2 ≤ W r ∧
      ‖(2 : ℂ)⁻¹ * (F (r : ℂ) - F (-(r : ℂ)))‖^2 ≤ W r := by
  intro r
  have H := manuscript_boas_kac_parity_square_energy (F (r : ℂ)) (F (-(r : ℂ)))
  rw [hF r, ← Complex.ofReal_neg, hF (-r), hW r, ← two_mul, mul_div_cancel_left₀ _ two_ne_zero] at H
  rw [Complex.ofReal_neg] at H
  refine ⟨?_, ?_⟩
  · rw [← H]
    exact le_add_of_nonneg_right (sq_nonneg (‖(2 : ℂ)⁻¹ * (F (r : ℂ) - F (-(r : ℂ)))‖ : ℝ))
  · rw [← H]
    exact le_add_of_nonneg_left (sq_nonneg (‖(2 : ℂ)⁻¹ * (F (r : ℂ) + F (-(r : ℂ)))‖ : ℝ))

end TuranConvex
