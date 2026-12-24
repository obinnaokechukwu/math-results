module
public import TuranConvex.CompareShapeVariationManuscriptLiteralFourierPairing
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import TuranConvex.ManuscriptBoasKacActualProjectedLineFourier
import TuranConvex.ManuscriptActualSignedChartL1Contraction
import TuranConvex.ManuscriptActualSameChartDirectionalPowerMoment
import TuranConvex.ManuscriptUnitSupportedScalarFourierExactMoment
import Mathlib.MeasureTheory.Function.LocallyIntegrable

open MeasureTheory Set Metric

namespace TuranConvex

public theorem manuscript_actual_compact_physical_Fourier_directional_exact_moment
    {d : ℕ} (e : EuclideanSpace ℝ (Fin (d+1))) (he : ‖e‖ = 1)
    (D : EuclideanSpace ℝ (Fin (d+1)) → ℂ)
    (hD : Continuous D) (hDC : HasCompactSupport D) (hS : tsupport D ⊆ closedBall 0 1)
    (n : ℕ) :
    iteratedDeriv n (fun t : ℝ => compareShapeVariation_manuscriptLiteralFourier D (t • e)) 0 =
      ∫ x, D x * ((-(inner ℝ e x : ℂ))*Complex.I)^n := by
  have hDI : Integrable D := hD.integrable_of_hasCompactSupport hDC
  obtain ⟨B,hB,hB₀,hLine⟩ :=
    manuscript_actual_directional_projected_line_fourier e he 1 zero_lt_one D hDI
  let H := fun s : ℝ => ∫ y : Fin d → ℝ, D (B (s,y))
  have hHI : Integrable H := (manuscript_actual_signed_chart_L1_contraction e B hB hB₀ D hDI).1
  have hHS : Function.support H ⊆ Icc (-1) 1 := by
    intro s hs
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
  have hFT : (fun t : ℝ => compareShapeVariation_manuscriptLiteralFourier D (t • e)) =
      manuscript_scalar_negative_fourier H := by
    funext t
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
  rw [hFT,manuscript_unit_supported_scalar_Fourier_exact_moment H hHI hHS]
  exact manuscript_actual_same_chart_directional_power_moment e B hB hB₀ D hD hDC n

end TuranConvex
