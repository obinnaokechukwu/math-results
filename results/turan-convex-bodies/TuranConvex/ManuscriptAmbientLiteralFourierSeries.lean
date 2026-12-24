module
public import TuranConvex.ManuscriptAmbientFourierMoments
public import TuranConvex.CompareShapeVariationManuscriptLiteralFourierPairing
public import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.DominatedConvergence

open MeasureTheory Filter FormalMultilinearSeries
open scoped ENNReal InnerProductSpace

namespace TuranConvex

/-- The true unscaled ambient Fourier transform has the literal compact
carrier moment series, not a separate choice of one-dimensional series. -/
public theorem manuscript_ambient_literal_fourier_has_series {d : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → ℂ) (hf : Integrable f)
    (B : ℝ) (hS : ∀ x, f x ≠ 0 → ‖x‖ ≤ B) :
    HasFPowerSeriesOnBall (compareShapeVariation_manuscriptLiteralFourier f)
      (manuscriptAmbientFourierMoments f) 0 ⊤ := by
  let E := EuclideanSpace ℝ (Fin d)
  let p := manuscriptAmbientFourierMoments f
  have hR : p.radius = ⊤ :=
    (manuscript_ambient_fourier_moments_bound_and_radius_top f hf B hS).2
  have hEq (ξ : E) :
      compareShapeVariation_manuscriptLiteralFourier f ξ = p.sum ξ := by
    let A := ∫ x, ‖f x‖
    let z := fun x : E => (↑(-inner ℝ x ξ) : ℂ) * Complex.I
    let H : ℕ → E → ℂ := fun n x => f x * ((z x)^n/(n.factorial:ℂ))
    let b (n : ℕ) : ℝ := (B*‖ξ‖)^n/(n.factorial:ℝ)
    have hz (x : E) : ‖z x‖ ≤ ‖x‖*‖ξ‖ := by
      change ‖(↑(-inner ℝ x ξ) : ℂ) * Complex.I‖ ≤ _
      rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_neg]
      exact abs_real_inner_le_norm x ξ
    have hbound (n : ℕ) (x : E) : ‖H n x‖ ≤ ‖f x‖*b n := by
      by_cases hzero : f x = 0
      · simp [H,hzero]
      · have hzx : ‖z x‖ ≤ B*‖ξ‖ :=
          (hz x).trans (mul_le_mul_of_nonneg_right (hS x hzero) (norm_nonneg _))
        change ‖f x * ((z x)^n/(n.factorial:ℂ))‖ ≤ ‖f x‖*b n
        rw [norm_mul, norm_div, norm_pow, Complex.norm_natCast]
        exact mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hzx n)
            (Nat.cast_nonneg _)) (norm_nonneg _)
    have hn (n : ℕ) : Integrable (fun x => ‖f x‖*b n) := hf.norm.mul_const _
    have hI (n : ℕ) : Integrable (H n) := by
      have hC : Continuous (fun x : E => (z x)^n) := by
        dsimp only [z]
        fun_prop
      exact (hn n).mono' (hf.aestronglyMeasurable.mul (hC.div_const _).aestronglyMeasurable)
        (ae_of_all volume (hbound n))
    have hsum : Summable (fun n : ℕ => ∫ x, ‖H n x‖) := by
      have hM : Summable (fun n : ℕ => A*b n) :=
        (Real.summable_pow_div_factorial (B*‖ξ‖)).mul_left A
      refine Summable.of_nonneg_of_le (fun n => integral_nonneg (fun x => norm_nonneg _))
        (fun n => ?_) hM
      have Hn := integral_mono_ae (hI n).norm (hn n) (ae_of_all volume (hbound n))
      rwa [integral_mul_const] at Hn
    have hPoint (x : E) : (∑' n, H n x) = f x * Complex.exp (z x) := by
      change (∑' n : ℕ, f x * ((z x)^n/(n.factorial:ℂ))) = _
      rw [tsum_mul_left, Complex.exp_eq_exp_ℂ, (NormedSpace.expSeries_div_hasSum_exp (z x)).tsum_eq]
    calc
      compareShapeVariation_manuscriptLiteralFourier f ξ = ∫ x, ∑' n, H n x := by
        unfold compareShapeVariation_manuscriptLiteralFourier
        refine integral_congr_ae (ae_of_all volume ?_)
        intro x
        exact (mul_comm _ _).trans (hPoint x).symm
      _ = ∑' n, ∫ x, H n x := (integral_tsum_of_summable_integral_norm hI hsum).symm
      _ = p.sum ξ := by
        unfold FormalMultilinearSeries.sum
        apply tsum_congr
        intro n
        exact (manuscript_ambient_fourier_moment_diagonal f hf B hS n ξ).symm
  have hOn := p.hasFPowerSeriesOnBall
    (show 0 < p.radius by rw [hR]; exact ENNReal.zero_lt_top)
  rw [hR] at hOn
  have hff : compareShapeVariation_manuscriptLiteralFourier f = p.sum := funext hEq
  exact (congrArg (fun g : E → ℂ => HasFPowerSeriesOnBall g p 0 ⊤) hff).mpr hOn

end TuranConvex
