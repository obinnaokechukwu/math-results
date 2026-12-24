module
public import TuranConvex.ManuscriptAmbientLiteralFourierSeries
public import TuranConvex.ManuscriptAmbientLocalRayRule
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.Complex.Basic

open MeasureTheory

namespace TuranConvex

public theorem manuscript_actual_integrable_compact_Fourier_directional_jet_moment
    {d : ℕ} (U : EuclideanSpace ℝ (Fin d) → ℂ) (hU : Integrable U)
    (B : ℝ) (hS : ∀ x, U x ≠ 0 → ‖x‖ ≤ B)
    (e : EuclideanSpace ℝ (Fin d)) (n : ℕ) :
    iteratedDeriv n (fun t : ℝ => compareShapeVariation_manuscriptLiteralFourier U (t • e)) 0 =
      ∫ x, U x * ((↑(-inner ℝ x e) : ℂ) * Complex.I)^n := by
  have H := (manuscript_ambient_literal_fourier_has_series U hU B hS).hasFPowerSeriesAt
  rw [manuscript_ambient_series_unscaled_ray_at_zero H e n,
    manuscript_ambient_fourier_moment_diagonal U hU B hS n e,Complex.real_smul,
    Complex.ofReal_natCast,← integral_const_mul]
  have hn : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  apply integral_congr_ae
  exact ae_of_all _ (fun x => by
    let a := ((↑(-inner ℝ x e) : ℂ) * Complex.I)^n
    change (n.factorial : ℂ) * (U x * (a / (n.factorial : ℂ))) = U x * a
    rw [div_eq_mul_inv]
    calc
      _ = U x * a * ((n.factorial : ℂ) * (n.factorial : ℂ)⁻¹) := by ac_rfl
      _ = _ := by rw [mul_inv_cancel₀ hn,mul_one])

end TuranConvex
