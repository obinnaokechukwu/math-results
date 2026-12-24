module
public import TuranConvex.ManuscriptBoasKacDirectionalProjectionFubini
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Function.LocallyIntegrable

open MeasureTheory

namespace TuranConvex

public theorem manuscript_actual_same_chart_directional_power_moment
    {d : ℕ} (e : EuclideanSpace ℝ (Fin (d+1)))
    (B : (ℝ × (Fin d → ℝ)) ≃ᵐ (EuclideanSpace ℝ (Fin (d+1))))
    (hB : MeasurePreserving B volume volume)
    (hB₀ : ∀ p : ℝ × (Fin d → ℝ), inner ℝ e (B p) = p.1)
    (D : EuclideanSpace ℝ (Fin (d+1)) → ℂ)
    (hD : Continuous D) (hDS : HasCompactSupport D) (n : ℕ) :
    let H := fun s : ℝ => ∫ y : Fin d → ℝ, D (B (s,y))
    (∫ s : ℝ, H s * ((-(s : ℂ))*Complex.I)^n) =
      ∫ x, D x * ((-(inner ℝ e x : ℂ))*Complex.I)^n := by
  intro H
  let L := fun x => inner ℝ e x
  let W := fun x => D x * ((-(L x : ℂ))*Complex.I)^n
  have hL : Continuous L := continuous_const.inner continuous_id
  have hW : Integrable W :=
    (hD.mul (((Complex.continuous_ofReal.comp hL).neg.mul continuous_const).pow n)).integrable_of_hasCompactSupport hDS.mul_right
  have hF := manuscript_actual_directional_phase_fubini e B hB hB₀ W hW 0
  simp only [zero_mul,neg_zero,Complex.ofReal_zero,Complex.exp_zero,mul_one] at hF
  have hInner (s : ℝ) : (∫ y : Fin d → ℝ, W (B (s,y))) =
      H s * ((-(s : ℂ))*Complex.I)^n := by
    change _ = (∫ y : Fin d → ℝ, D (B (s,y))) * ((-(s : ℂ))*Complex.I)^n
    rw [← integral_mul_const]
    exact integral_congr_ae (ae_of_all _ (fun y => by
      change D (B (s,y)) * ((-(inner ℝ e (B (s,y)) : ℂ))*Complex.I)^n =
        D (B (s,y)) * ((-(s : ℂ))*Complex.I)^n
      rw [hB₀ (s,y)]))
  calc
    _ = ∫ s : ℝ, ∫ y : Fin d → ℝ, W (B (s,y)) :=
      integral_congr_ae (ae_of_all _ (fun s => (hInner s).symm))
    _ = _ := hF.symm

end TuranConvex
