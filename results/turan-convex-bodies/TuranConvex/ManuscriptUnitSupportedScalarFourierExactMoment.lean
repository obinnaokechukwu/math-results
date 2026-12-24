module
public import TuranConvex.ManuscriptScalarComplexPowerSeriesRealLineJet
public import TuranConvex.ManuscriptScalarL1ConvolutionAndFourier
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import TuranConvex.ManuscriptScalarFourierCompactDensitySeries
import Mathlib.Tactic.Ring

open MeasureTheory Set FormalMultilinearSeries
open scoped ENNReal

namespace TuranConvex

public theorem manuscript_unit_supported_scalar_Fourier_exact_moment
    (f : ℝ → ℂ) (hf : Integrable f) (hS : Function.support f ⊆ Icc (-1) 1)
    (n : ℕ) :
    iteratedDeriv n (manuscript_scalar_negative_fourier f) 0 =
      ∫ s : ℝ, f s * ((-(s : ℂ)) * Complex.I)^n := by
  let S := Icc (-1 : ℝ) 1
  let μ := (volume : Measure ℝ).restrict S
  have hμ : Integrable f μ := hf.integrableOn
  have hBound : ∀ᵐ s ∂μ, |s| ≤ 1 :=
    (ae_restrict_iff' measurableSet_Icc).2 (ae_of_all _ (fun _ h => abs_le.mpr h))
  have hzero (x : ℝ) (hx : x ∉ S) : f x = 0 := by
    by_contra hn
    exact hx (hS (Function.mem_support.mpr hn))
  let L := Complex.ofRealCLM
  let F := fun z : ℂ => ∫ x, f x * Complex.exp (((-(x : ℂ)) * Complex.I) * z) ∂μ
  let c := manuscript_scalar_fourier_moment_coefficient μ f
  have hSeries : HasFPowerSeriesOnBall F (ofScalars ℂ c) 0 ⊤ :=
    (manuscript_scalar_fourier_compact_density_series μ f hμ hBound).2
  have hLine : manuscript_scalar_negative_fourier f = F ∘ L := by
    funext t
    change (∫ x : ℝ, f x * Complex.exp ((-(x*t) : ℝ) * Complex.I)) =
      ∫ x, f x * Complex.exp (((-(x : ℂ)) * Complex.I) * (t : ℂ)) ∂μ
    calc
      _ = ∫ x, f x * Complex.exp ((-(x*t) : ℝ) * Complex.I) ∂μ :=
        (setIntegral_eq_integral_of_forall_compl_eq_zero
          (fun x hx => by rw [hzero x hx,zero_mul])).symm
      _ = _ := by
        apply integral_congr_ae
        exact ae_of_all _ (fun x => by
          change f x * Complex.exp ((-(x*t) : ℝ) * Complex.I) =
            f x * Complex.exp (((-(x : ℂ)) * Complex.I) * (t : ℂ))
          congr 2
          simp only [Complex.ofReal_neg,Complex.ofReal_mul]
          ring)
  have hFact : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  have hL1 : L 1 = 1 := by
    change Complex.ofRealCLM 1 = 1
    rw [Complex.ofRealCLM_apply,Complex.ofReal_one]
  rw [hLine,manuscript_scalar_complex_power_series_real_line_jet F c L ⊤ hSeries,
    hL1,one_pow,one_mul]
  change (n.factorial : ℂ) * ((∫ x, f x * ((-(x : ℂ))*Complex.I)^n ∂μ) /
    (n.factorial : ℂ)) = _
  rw [mul_comm,div_mul_cancel₀ _ hFact]
  exact setIntegral_eq_integral_of_forall_compl_eq_zero
    (fun x hx => by rw [hzero x hx,zero_mul])

end TuranConvex
