module
public import TuranConvex.LiteralFourierManuscriptBallPolynomial
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import TuranConvex.LiteralFourierManuscriptBallPolynomialSpectralDomain
import Mathlib.Tactic.Positivity

open MeasureTheory Set Metric
open scoped ENNReal BigOperators
namespace TuranConvex

/-- The genuine physical ball polynomial density has L² mass bounded
by b times the square of its finite absolute coefficient sum bound.
This is the physical step of the literal τ estimate, with no Fourier
or angular approximation imported. -/
public theorem manuscript_actual_ball_polynomial_density_L2_upper
    (d r : ℕ) (q : Fin (r+1) → ℝ) (C : ℝ)
    (hSum : (∑ j : Fin (r+1), |q j|) ≤ C) :
    let E := EuclideanSpace ℝ (Fin d)
    let μ : Measure E := volume
    let B := closedBall (0:E) 1
    let b := μ.real B
    let Q := manuscriptBallPolynomialDensity d r q
    (∫ x : E, ‖Q x‖^2 ∂μ) ≤ b*C^2 := by
  intro E μ B b Q
  have hbTop : μ B < ∞ := (isCompact_closedBall (0:E) 1).measure_lt_top
  obtain ⟨_,hQ₁,_⟩ := manuscript_ballPolynomial_spectral_domain d r q
  have hBound (x : E) (hx : x ∈ B) : ‖Q x‖ ≤ C := by
    have hxnorm : ‖x‖ ≤ 1 := by
      have hx' : x ∈ closedBall (0:E) 1 := hx
      simpa only [mem_closedBall,dist_zero_right] using hx'
    change ‖B.indicator (fun x : E => Complex.ofReal (manuscriptBallPolynomial q x)) x‖ ≤ C
    rw [indicator_of_mem hx,Complex.norm_real,Real.norm_eq_abs]
    change |∑ j : Fin (r+1), q j*‖x‖^(2*j.val)| ≤ C
    calc
      _ ≤ ∑ j : Fin (r+1), |q j*‖x‖^(2*j.val)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j : Fin (r+1), |q j| := by
        apply Finset.sum_le_sum
        intro j _
        rw [abs_mul,abs_of_nonneg (pow_nonneg (norm_nonneg x) _)]
        exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (norm_nonneg x) hxnorm)
      _ ≤ C := hSum
  have hBound2 (x : E) : ‖Q x‖^2 ≤ B.indicator (fun _ : E => C^2) x := by
    by_cases hx : x ∈ B
    · rw [indicator_of_mem hx]
      exact pow_le_pow_left₀ (norm_nonneg _) (hBound x hx) 2
    · change ‖B.indicator (fun x : E => Complex.ofReal (manuscriptBallPolynomial q x)) x‖^2 ≤ _
      rw [indicator_of_notMem hx,indicator_of_notMem hx,norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0)]
  have hBInt : Integrable (B.indicator (fun _ : E => C^2)) μ :=
    (integrable_indicator_iff measurableSet_closedBall).2 (integrableOn_const hbTop.ne)
  have hQInt : Integrable (fun x : E => ‖Q x‖^2) μ :=
    hBInt.mono' (hQ₁.aestronglyMeasurable.norm.pow _) (ae_of_all μ (fun x => by
      rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg ‖Q x‖)]
      exact hBound2 x))
  have hIntBound := integral_mono_ae hQInt hBInt (ae_of_all μ hBound2)
  rw [integral_indicator measurableSet_closedBall,integral_const] at hIntBound
  change (∫ x : E, ‖Q x‖^2 ∂μ) ≤ (μ (closedBall (0:E) 1)).toReal*C^2
  simpa only [Measure.real,Measure.restrict_apply_univ,smul_eq_mul] using hIntBound

end TuranConvex
