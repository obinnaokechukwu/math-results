module
public import TuranConvex.ManuscriptBoasKacDirectionalProjectionFubini
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import TuranConvex.ManuscriptFiberNormIntegralBound

open MeasureTheory

namespace TuranConvex

public theorem manuscript_actual_signed_chart_L1_contraction
    {d : ℕ} (e : EuclideanSpace ℝ (Fin (d+1)))
    (B : (ℝ × (Fin d → ℝ)) ≃ᵐ (EuclideanSpace ℝ (Fin (d+1))))
    (hB : MeasurePreserving B volume volume)
    (hB₀ : ∀ p : ℝ × (Fin d → ℝ), inner ℝ e (B p) = p.1)
    (D : EuclideanSpace ℝ (Fin (d+1)) → ℂ) (hD : Integrable D) :
    let H := fun s : ℝ => ∫ y : Fin d → ℝ, D (B (s,y))
    Integrable H ∧ (∫ s, ‖H s‖) ≤ ∫ x, ‖D x‖ := by
  intro H
  let G := fun p : ℝ × (Fin d → ℝ) => D (B p)
  have hG : Integrable G ((volume : Measure ℝ).prod (volume : Measure (Fin d → ℝ))) :=
    hB.integrable_comp_of_integrable hD
  have hH : Integrable H := hG.integral_prod_left
  have hN : Integrable (fun s : ℝ => ∫ y : Fin d → ℝ, ‖D (B (s,y))‖) :=
    hG.integral_norm_prod_left
  have hF := manuscript_actual_directional_phase_fubini e B hB hB₀
    (fun x => (↑‖D x‖ : ℂ)) hD.norm.ofReal 0
  simp only [zero_mul,neg_zero,Complex.ofReal_zero,Complex.exp_zero,mul_one,
    integral_complex_ofReal] at hF
  have hEq : (∫ x, ‖D x‖) = ∫ s : ℝ, ∫ y : Fin d → ℝ, ‖D (B (s,y))‖ :=
    Complex.ofReal_injective hF
  refine ⟨hH,?_⟩
  calc
    (∫ s, ‖H s‖) ≤ ∫ s : ℝ, ∫ y : Fin d → ℝ, ‖D (B (s,y))‖ :=
      manuscript_fiber_norm_integral_bound volume volume
        (fun s : ℝ => fun y : Fin d → ℝ => D (B (s,y))) hH.norm hN
    _ = ∫ x, ‖D x‖ := hEq.symm

end TuranConvex
