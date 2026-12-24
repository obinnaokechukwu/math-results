module
public import TuranConvex.ManuscriptScalarComplexPowerSeriesRealLineJet
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import TuranConvex.ManuscriptScalarFourierCompactDensitySeries
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open MeasureTheory FormalMultilinearSeries
open scoped ENNReal

namespace TuranConvex

public theorem manuscript_unit_probability_negative_phase_real_jets
    (ν : Measure ℝ) (hν : ν Set.univ = 1) (hS : ∀ᵐ x ∂ν, |x| ≤ 1) :
    let ψ := fun t : ℝ => ∫ s, Complex.exp ((-(s*t) : ℝ)*Complex.I) ∂ν
    ψ 0 = 1 ∧ AnalyticAt ℝ ψ 0 ∧ ∀ n, ‖iteratedDeriv n ψ 0‖ ≤ 1 := by
  intro ψ
  let _ : IsFiniteMeasure ν := ⟨by rw [hν]; exact ENNReal.one_lt_top⟩
  let ρ := fun _ : ℝ => (1 : ℂ)
  let F := fun z : ℂ => ∫ x, ρ x * Complex.exp (((-(x : ℂ))*Complex.I)*z) ∂ν
  let c := manuscript_scalar_fourier_moment_coefficient ν ρ
  let L := Complex.ofRealCLM
  have hρ : Integrable ρ ν := integrable_const _
  have hψ : ψ = F ∘ L := by
    funext t
    change (∫ x, Complex.exp ((-(x*t) : ℝ)*Complex.I) ∂ν) =
      ∫ x, ρ x * Complex.exp (((-(x : ℂ))*Complex.I)*((t : ℝ) : ℂ)) ∂ν
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    change Complex.exp ((-(x*t) : ℝ)*Complex.I) =
      1 * Complex.exp (((-(x : ℂ))*Complex.I)*((t : ℝ) : ℂ))
    rw [one_mul]
    congr 1
    simp only [Complex.ofReal_neg,Complex.ofReal_mul]
    ring
  have hSeries : HasFPowerSeriesOnBall F (ofScalars ℂ c) 0 ⊤ :=
    (manuscript_scalar_fourier_compact_density_series ν ρ hρ hS).2
  have hL0 : L 0 = 0 := map_zero L
  have hRestr : HasFPowerSeriesOnBall F ((ofScalars ℂ c).restrictScalars ℝ) (L 0) ⊤ := by
    rw [hL0]
    exact hSeries.restrictScalars
  have hAnalytic : AnalyticAt ℝ ψ 0 := by
    rw [hψ]
    exact hRestr.compContinuousLinearMap.hasFPowerSeriesAt.analyticAt
  have hMass : ν.real Set.univ = 1 := by rw [measureReal_def,hν,ENNReal.toReal_one]
  refine ⟨?_,hAnalytic,?_⟩
  · change (∫ x, Complex.exp ((-(x*0) : ℝ)*Complex.I) ∂ν) = 1
    simp only [mul_zero,neg_zero,Complex.ofReal_zero,zero_mul,Complex.exp_zero,integral_const,hMass,one_smul]
  · intro n
    have hCoeff : ‖c n‖ ≤ (∫ x, ‖ρ x‖ ∂ν)/(n.factorial : ℝ) :=
      (manuscript_scalar_fourier_moment_radius_top ν ρ hρ hS).1 n
    have hOne : ‖(1 : ℂ)‖ = 1 := by
      rw [← (Complex.ofReal_one : ((1 : ℝ) : ℂ) = 1),Complex.norm_real]
      exact Real.norm_of_nonneg (by norm_num)
    have hρNorm : (∫ x, ‖ρ x‖ ∂ν) = 1 := by
      change (∫ _x, ‖(1 : ℂ)‖ ∂ν) = 1
      rw [hOne,integral_const,hMass,one_smul]
    have hFact : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
    rw [hψ,manuscript_scalar_complex_power_series_real_line_jet F c L ⊤ hSeries n]
    have hL1 : L 1 = 1 := by
      change Complex.ofRealCLM 1 = 1
      rw [Complex.ofRealCLM_apply,Complex.ofReal_one]
    rw [hL1,one_pow,one_mul,Complex.norm_mul,Complex.norm_natCast]
    rw [hρNorm] at hCoeff
    exact (mul_le_mul_of_nonneg_left hCoeff (Nat.cast_nonneg _)).trans_eq
      (by rw [mul_comm,div_mul_cancel₀ _ hFact])

end TuranConvex
