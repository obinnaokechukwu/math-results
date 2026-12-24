module

public import TuranConvex.LiteralFourierManuscriptBallPolynomial
public import TuranConvex.CompareShapeVariationManuscriptLiteralFourierPairing
import TuranConvex.FiniteRadialCoefficientsZeroPad
import TuranConvex.ManuscriptBallPolynomialLiteralFourierRadial
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.OpenPos

open MeasureTheory Metric Set
open scoped BigOperators

namespace TuranConvex

/-- Increasing the degree by zero padding does not change the actual
complex ball density. The existing finite moment padding applies to
the physical powers without any change of radius. -/
public theorem manuscript_tay_actual_ball_density_zero_pad
    (d n r : ℕ) (hn : n ≤ r) (q : Fin (n+1) → ℝ) :
    ∃ Q : Fin (r+1) → ℝ,
      manuscriptBallPolynomialDensity d r Q = manuscriptBallPolynomialDensity d n q := by
  obtain ⟨Q,_,_,hQ⟩ := finite_radial_coefficients_zero_pad (n+1) (r+1)
    (Nat.succ_le_succ hn) q
  refine ⟨Q,?_⟩
  funext x
  have hP : manuscriptBallPolynomial Q x = manuscriptBallPolynomial q x := by
    exact hQ (fun j => ‖x‖^(2*j))
  unfold manuscriptBallPolynomialDensity
  by_cases hx : x ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) 1
  · rw [indicator_of_mem hx,indicator_of_mem hx,hP]
  · rw [indicator_of_notMem hx,indicator_of_notMem hx]

/-- Exact change from an unnormalized literal physical row on its
observer axis to the normalized manuscript profile on one fixed unit
axis. The physical coefficients are multiplied by the actual b, not
by a new or assumed normalization constant. -/
public theorem manuscript_tay_actual_normalized_ball_profile_fixed_axis
    (d r : ℕ) (q : Fin (r+1) → ℝ)
    (e θ : EuclideanSpace ℝ (Fin d)) (he : ‖e‖=1) (hθ : ‖θ‖=1)
    (t : ℝ) :
    let E := EuclideanSpace ℝ (Fin d)
    let b := (volume : Measure E).real (closedBall (0:E) 1)
    Complex.ofReal b⁻¹ * compareShapeVariation_manuscriptLiteralFourier
      (manuscriptBallPolynomialDensity d r (fun j => b*q j)) (t • e) =
    compareShapeVariation_manuscriptLiteralFourier
      (manuscriptBallPolynomialDensity d r q) (t • θ) := by
  intro E b
  have hb : 0<b := ENNReal.toReal_pos
    (measure_closedBall_pos (volume : Measure E) (0:E) zero_lt_one).ne'
    ((isCompact_closedBall (0:E) 1).measure_lt_top (μ := (volume : Measure E))).ne
  let B := closedBall (0:E) 1
  let U := manuscriptBallPolynomialDensity d r q
  let V := manuscriptBallPolynomialDensity d r (fun j => b*q j)
  have hPoly (x : E) : manuscriptBallPolynomial (fun j => b*q j) x =
      b*manuscriptBallPolynomial q x := by
    simp only [manuscriptBallPolynomial,mul_assoc,Finset.mul_sum]
  have hV (x : E) : V x=(b:ℂ)*U x := by
    change B.indicator (fun y => Complex.ofReal (manuscriptBallPolynomial (fun j => b*q j) y)) x =
      (b:ℂ)*B.indicator (fun y => Complex.ofReal (manuscriptBallPolynomial q y)) x
    by_cases hx : x ∈ B
    · rw [indicator_of_mem hx,indicator_of_mem hx,hPoly,Complex.ofReal_mul]
    · rw [indicator_of_notMem hx,indicator_of_notMem hx,mul_zero]
  have hF : compareShapeVariation_manuscriptLiteralFourier V (t • e) =
      (b:ℂ)*compareShapeVariation_manuscriptLiteralFourier U (t • e) := by
    let K := fun x : E => Complex.exp ((↑(-inner ℝ x (t • e)) : ℂ)*Complex.I)
    change (∫ x, K x*V x)=(b:ℂ)*(∫ x, K x*U x)
    calc
      _ = ∫ x, (b:ℂ)*(K x*U x) := by
        apply integral_congr_ae
        exact ae_of_all _ (fun x => by
          change K x*V x=(b:ℂ)*(K x*U x)
          rw [hV,mul_left_comm (K x) (b:ℂ)])
      _ = _ := integral_const_mul _ _
  have hRad₁ := manuscript_ball_polynomial_literal_Fourier_radial d r q e he (t • e)
  have hRad₂ := manuscript_ball_polynomial_literal_Fourier_radial d r q e he (t • θ)
  rw [norm_smul,he,mul_one] at hRad₁
  rw [norm_smul,hθ,mul_one] at hRad₂
  change ((b⁻¹:ℝ):ℂ)*compareShapeVariation_manuscriptLiteralFourier V (t • e) =
    compareShapeVariation_manuscriptLiteralFourier U (t • θ)
  rw [hF,← mul_assoc,← Complex.ofReal_mul,inv_mul_cancel₀ hb.ne',Complex.ofReal_one,one_mul]
  exact hRad₁.trans hRad₂.symm

end TuranConvex
