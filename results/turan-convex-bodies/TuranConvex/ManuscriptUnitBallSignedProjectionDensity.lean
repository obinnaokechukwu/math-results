module
public import TuranConvex.ManuscriptScalarL1ConvolutionAndFourier
public import TuranConvex.CompareShapeVariationManuscriptLiteralFourierPairing
import TuranConvex.ManuscriptBoasKacActualProjectedLineFourier
import TuranConvex.ManuscriptActualSignedChartL1Contraction

open MeasureTheory Set Metric

namespace TuranConvex

public theorem manuscript_unit_ball_signed_projection_density
    {d : ℕ} (e : EuclideanSpace ℝ (Fin (d+1))) (he : ‖e‖ = 1)
    (D : EuclideanSpace ℝ (Fin (d+1)) → ℂ) (hD : Integrable D)
    (hS : tsupport D ⊆ closedBall 0 1) :
    ∃ H : ℝ → ℂ, Integrable H ∧ Function.support H ⊆ Icc (-1) 1 ∧
      (∫ t, ‖H t‖) ≤ (∫ x, ‖D x‖) ∧
      ∀ t : ℝ, compareShapeVariation_manuscriptLiteralFourier D (t • e) =
        manuscript_scalar_negative_fourier H t := by
  obtain ⟨B,hB,hB₀,hLine⟩ :=
    manuscript_actual_directional_projected_line_fourier e he 1 zero_lt_one D hD
  let H := fun s : ℝ => ∫ y : Fin d → ℝ, D (B (s,y))
  obtain ⟨hH,hNorm⟩ := manuscript_actual_signed_chart_L1_contraction e B hB hB₀ D hD
  refine ⟨H,hH,?_,hNorm,?_⟩
  · intro s hs
    by_contra hn
    have hZero (y : Fin d → ℝ) : D (B (s,y)) = 0 := by
      by_contra hDy
      have hBall := hS (subset_tsupport D hDy)
      have hSize : ‖B (s,y)‖ ≤ 1 := by
        have hDist := mem_closedBall.mp hBall
        rwa [dist_zero_right] at hDist
      have hInner := abs_real_inner_le_norm e (B (s,y))
      rw [hB₀ (s,y),he,one_mul] at hInner
      exact hn (abs_le.mp (hInner.trans hSize))
    have H0 : H s = 0 := by
      change (∫ y : Fin d → ℝ, D (B (s,y))) = 0
      rw [show (fun y : Fin d → ℝ => D (B (s,y))) = (fun _ => 0) from funext hZero,
        integral_zero]
    exact (Function.mem_support.mp hs) H0
  · intro t
    have ht := hLine t
    simp only [div_one,one_mul,one_smul] at ht
    rw [compareShapeVariation_manuscriptLiteralFourier,manuscript_scalar_negative_fourier]
    calc
      _ = ∫ x, D x * Complex.exp ((-(inner ℝ x (t • e)) : ℝ) * Complex.I) :=
        integral_congr_ae (ae_of_all _ (fun x => mul_comm _ _))
      _ = ∫ s : ℝ, H s * Complex.exp ((-(t*s) : ℝ) * Complex.I) := ht
      _ = _ := by
        apply integral_congr_ae
        exact ae_of_all _ (fun s => by
          change H s * Complex.exp ((-(t*s) : ℝ) * Complex.I) =
            H s * Complex.exp ((-(s*t) : ℝ) * Complex.I)
          rw [mul_comm t s])

end TuranConvex
