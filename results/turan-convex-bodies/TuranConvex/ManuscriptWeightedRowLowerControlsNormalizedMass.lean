module
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Ring

open MeasureTheory Set

namespace TuranConvex

public theorem manuscript_weighted_row_lower_controls_normalized_mass
    {S : Type*} [MeasurableSpace S] (ω : Measure S) (L : S → ℝ)
    (b κ p J : ℝ) (hb : 0 < b) (hLI : Integrable L ω)
    (hEq : (∫ θ : S, L θ ∂ω) = J) (hω : ω.real univ = p / b)
    (hLL : ∀ᵐ θ ∂ω, 1 ≤ (b*κ)*L θ) :
    p / b^2 ≤ κ*J := by
  have h1 : Integrable (fun _ : S => (1 : ℝ)) ω :=
    (hLI.const_mul (b*κ)).mono' aestronglyMeasurable_const
      (hLL.mono (fun θ H => by
        change ‖(1 : ℝ)‖ ≤ (b*κ)*L θ
        rwa [norm_one]))
  have H : (∫ _θ : S, (1 : ℝ) ∂ω) ≤ ∫ θ : S, (b*κ)*L θ ∂ω :=
    integral_mono_ae h1 (hLI.const_mul (b*κ)) hLL
  rw [integral_const,smul_eq_mul,mul_one,integral_const_mul,hEq,hω,mul_assoc] at H
  have H' : b*(p/b^2) ≤ b*(κ*J) := by
    calc
      _ = p / b := by
        rw [pow_two,div_eq_mul_inv,mul_inv,div_eq_mul_inv]
        calc
          _ = (b*b⁻¹)*(p*b⁻¹) := by ac_rfl
          _ = _ := by rw [mul_inv_cancel₀ hb.ne',one_mul]
      _ ≤ _ := H
  exact le_of_mul_le_mul_left H' hb

end TuranConvex
