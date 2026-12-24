module
public import TuranConvex.ManuscriptResidualSpectralPlateauFourierProduct
public import TuranConvex.ManuscriptScalarIntervalNegativePhaseNormBounds
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import TuranConvex.ManuscriptIntervalProductCauchyBound
import TuranConvex.ManuscriptBoasKacRealLinePositivePhaseContinuity
import TuranConvex.ManuscriptLpTwoFromNormSquare
import Turan.Standalone.PoissonCauchyMass
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

open MeasureTheory Set

namespace TuranConvex

public theorem manuscript_residual_spectral_plateau_literal_fourier_admissible :
    let χ := fun s : ℝ => (manuscript_residual_spectral_plateau s : ℂ)
    let K := manuscript_scalar_negative_fourier χ
    Integrable χ ∧ MemLp χ 2 volume ∧ Continuous χ ∧
    Continuous K ∧ Integrable K ∧ MemLp K 2 volume ∧
      ∀ t, ‖K t‖ ≤ 6 ∧ ‖K t‖ ≤ 8 / (1+t^2) := by
  intro χ K
  obtain ⟨hc,hS,_⟩ := manuscript_residual_spectral_plateau_properties
  have hχC : Continuous χ := Complex.continuous_ofReal.comp hc
  have hχS : Function.support χ ⊆ Icc (-4 : ℝ) 4 := by
    intro x hx
    exact hS (Function.mem_support.mpr (fun hz => (Function.mem_support.mp hx)
      (by change ((manuscript_residual_spectral_plateau x : ℝ) : ℂ) = 0; rw [hz,Complex.ofReal_zero])))
  have hχcompact : HasCompactSupport χ := by
    exact isCompact_Icc.of_isClosed_subset isClosed_closure
      (closure_minimal hχS isClosed_Icc)
  have hχ₁ : Integrable χ := hχC.integrable_of_hasCompactSupport hχcompact
  have hχ₂ : MemLp χ 2 volume := hχC.memLp_of_hasCompactSupport (μ := volume) hχcompact
  have hKc : Continuous K := by
    have h' := (manuscript_actual_real_line_positive_phase_continuous χ hχ₁).comp continuous_neg
    have heq : (fun t : ℝ => (∫ s : ℝ, χ s * Complex.exp ((s * -t : ℝ) * Complex.I))) = K := by
      funext t
      change (∫ s : ℝ, χ s * Complex.exp ((s * -t : ℝ) * Complex.I)) =
        ∫ s : ℝ, χ s * Complex.exp ((-(s*t) : ℝ) * Complex.I)
      simp only [mul_neg]
    have h'' : Continuous (fun t : ℝ => (∫ s : ℝ, χ s * Complex.exp ((s * -t : ℝ) * Complex.I))) := h'
    rw [heq] at h''
    exact h''
  have hBounds (t : ℝ) : ‖K t‖ ≤ 6 ∧ ‖K t‖ ≤ 8 / (1+t^2) := by
    let J (a b : ℝ) := ∫ x in Icc a b, Complex.exp ((-(x*t) : ℝ) * Complex.I)
    have z := manuscript_scalar_interval_negative_phase_norm_bounds (-3) 3 t (by norm_num)
    have w := manuscript_scalar_interval_negative_phase_norm_bounds (-1) 1 t (by norm_num)
    have hz' : ‖J (-3) 3‖ ≤ (3 : ℝ) - (-3) := by
      simpa only [J, Complex.ofReal_neg, Complex.ofReal_mul, neg_mul] using z.1
    have hw' : ‖J (-1) 1‖ ≤ (1 : ℝ) - (-1) := by
      simpa only [J, Complex.ofReal_neg, Complex.ofReal_mul, neg_mul] using w.1
    have hz : ‖J (-3) 3‖ ≤ 6 := hz'.trans_eq (by norm_num)
    have hw : ‖J (-1) 1‖ ≤ 2 := hw'.trans_eq (by norm_num)
    have hMul (a b : ℝ) (h : t ≠ 0 → ‖J a b‖ ≤ 2 / |t|) : |t| * ‖J a b‖ ≤ 2 := by
      by_cases ht : t = 0
      · simp [ht]
      · have hh := (le_div_iff₀ (abs_pos.mpr ht)).mp (h ht)
        rw [mul_comm]
        exact hh
    have hK : K t = (2 : ℂ)⁻¹ * (J (-3) 3 * J (-1) 1) :=
      manuscript_residual_spectral_plateau_literal_fourier_product t
    rw [hK]
    exact manuscript_interval_product_cauchy_bound t (J (-3) 3) (J (-1) 1) hz hw
      (hMul (-3) 3 z.2) (hMul (-1) 1 w.2)
  have hMajor : Integrable (fun t : ℝ => 8 / (1+t^2)) := by
    have h := TuranLiteralPoisson.cauchy_unit_mass.1.const_mul (8 * Real.pi)
    refine h.congr (ae_of_all _ fun t => ?_)
    change (8 * Real.pi) * ((1 / (1 + t^2)) / Real.pi) = 8 / (1 + t^2)
    let q := 1 / (1 + t^2)
    have Hq : Real.pi * (q / Real.pi) = q := by
      rw [mul_comm, div_mul_cancel₀ _ Real.pi_ne_zero]
    change (8 * Real.pi) * (q / Real.pi) = 8 / (1 + t^2)
    rw [mul_assoc, Hq]
    unfold q
    ring
  have hK₁ : Integrable K :=
    hMajor.mono' hKc.aestronglyMeasurable (ae_of_all _ fun t => (hBounds t).2)
  have hsq : Integrable (fun t : ℝ => ‖K t‖ ^ 2) := by
    refine (hK₁.norm.const_mul 6).mono' (hKc.aestronglyMeasurable.norm.pow 2)
      (ae_of_all _ fun t => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _),sq]
    exact mul_le_mul_of_nonneg_right (hBounds t).1 (norm_nonneg _)
  exact ⟨hχ₁,hχ₂,hχC,hKc,hK₁,manuscript_memLp_two_of_integrable_norm_sq K
    hKc.aestronglyMeasurable hsq,hBounds⟩

end TuranConvex
