module
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Analysis.Complex.Exponential
import TuranConvex.ManuscriptBoasKacProjectionJacobian
import TuranConvex.ManuscriptBoasKacDirectionalProductChart
import TuranConvex.ManuscriptBoasKacDirectionalProjectionFubini

open MeasureTheory

namespace TuranConvex

public theorem manuscript_actual_directional_projected_line_fourier
    {d : ℕ} (e : EuclideanSpace ℝ (Fin (d+1))) (he : ‖e‖ = 1)
    (h : ℝ) (hh : 0 < h)
    (f : EuclideanSpace ℝ (Fin (d+1)) → ℂ) (hf : Integrable f) :
    ∃ B : (ℝ × (Fin d → ℝ)) ≃ᵐ (EuclideanSpace ℝ (Fin (d+1))),
      MeasurePreserving B volume volume ∧
      (∀ p : ℝ × (Fin d → ℝ), inner ℝ e (B p) = p.1) ∧
      ∀ t : ℝ,
        (∫ x, f x * Complex.exp ((-(inner ℝ x ((t / h) • e)) : ℝ) * Complex.I)) =
          ∫ s : ℝ, (h • ∫ y : Fin d → ℝ, f (B (h*s,y))) *
            Complex.exp ((-(t*s) : ℝ) * Complex.I) := by
  obtain ⟨B, hB, hB₀⟩ := manuscript_actual_directional_product_chart e he
  refine ⟨B, hB, hB₀, ?_⟩
  intro t
  let P (r : ℝ) : ℂ := ∫ y : Fin d → ℝ, f (B (r,y))
  calc
    _ = ∫ x, f x * Complex.exp ((-((t / h) * inner ℝ e x) : ℝ) * Complex.I) := by
      apply integral_congr_ae
      exact ae_of_all _ (fun x => by
        change f x * Complex.exp ((-(inner ℝ x ((t / h) • e)) : ℝ) * Complex.I) =
          f x * Complex.exp ((-((t / h) * inner ℝ e x) : ℝ) * Complex.I)
        rw [real_inner_smul_right, real_inner_comm e x])
    _ = ∫ r : ℝ, P r * Complex.exp ((-((t / h)*r) : ℝ) * Complex.I) :=
      manuscript_actual_directional_phase_fubini e B hB hB₀ f hf (t / h)
    _ = ∫ s : ℝ, h • (P (h*s) * Complex.exp ((-(t*s) : ℝ) * Complex.I)) :=
      manuscript_directional_projection_real_jacobian P h t hh
    _ = _ := by
      apply integral_congr_ae
      exact ae_of_all _ (fun s => by
        change h • (P (h*s) * Complex.exp ((-(t*s) : ℝ) * Complex.I)) =
          (h • P (h*s)) * Complex.exp ((-(t*s) : ℝ) * Complex.I)
        exact (smul_mul_assoc _ _ _).symm)

end TuranConvex
