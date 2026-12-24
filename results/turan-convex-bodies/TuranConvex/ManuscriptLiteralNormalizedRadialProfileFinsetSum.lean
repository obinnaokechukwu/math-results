module

public import TuranConvex.LiteralFourierManuscriptBallPolynomial
public import TuranConvex.CompareShapeVariationManuscriptLiteralFourierPairing
import TuranConvex.LiteralFourierLinearity
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.Tactic.Ring

open MeasureTheory Set Metric
open scoped BigOperators

namespace TuranConvex

/-- The actual normalized radial Fourier operator is real-linear on a
finite sum of ball-polynomial coefficient rows, at the same dimension,
ball volume and physical evaluation point. -/
public theorem manuscript_literal_normalized_radial_profile_finset_sum
    (d r k : ℕ) (v : EuclideanSpace ℝ (Fin d))
    (c : Fin k → ℝ) (q : Fin k → Fin (r+1) → ℝ) :
    let E := EuclideanSpace ℝ (Fin d)
    let μ : Measure E := volume
    let b := μ.real (closedBall (0:E) 1)
    let F := fun (a : Fin (r+1) → ℝ) =>
      Complex.ofReal b⁻¹ * compareShapeVariation_manuscriptLiteralFourier
        (manuscriptBallPolynomialDensity d r a) v
    F (fun l => ∑ j : Fin k, c j*q j l) =
      ∑ j : Fin k, (c j : ℂ)*F (q j) := by
  classical
  intro E μ b F
  let B := closedBall (0:E) 1
  have hAdd (a p : Fin (r+1) → ℝ) (z : ℝ) :
      F (fun l => a l+z*p l) = F a+(z:ℂ)*F p := by
    have hPoly (x : E) :
        manuscriptBallPolynomial (fun l => a l+z*p l) x =
          manuscriptBallPolynomial a x+z*manuscriptBallPolynomial p x := by
      change (∑ l : Fin (r+1), (a l+z*p l)*‖x‖^(2*l.val)) =
        (∑ l : Fin (r+1), a l*‖x‖^(2*l.val))+
          z*(∑ l : Fin (r+1), p l*‖x‖^(2*l.val))
      simp_rw [add_mul,mul_assoc]
      rw [Finset.sum_add_distrib,Finset.mul_sum]
    have hDensity : manuscriptBallPolynomialDensity d r (fun l => a l+z*p l) =
        fun x : E => manuscriptBallPolynomialDensity d r a x+
          (z:ℂ)*manuscriptBallPolynomialDensity d r p x := by
      funext x
      change B.indicator (fun y : E => Complex.ofReal
          (manuscriptBallPolynomial (fun l => a l+z*p l) y)) x =
        B.indicator (fun y : E => Complex.ofReal (manuscriptBallPolynomial a y)) x+
          (z:ℂ)*B.indicator (fun y : E => Complex.ofReal (manuscriptBallPolynomial p y)) x
      by_cases hx : x∈B
      · simp only [indicator_of_mem hx,hPoly,Complex.ofReal_add,Complex.ofReal_mul]
      · simp only [indicator_of_notMem hx,mul_zero,add_zero]
    have ha : Integrable (manuscriptBallPolynomialDensity d r a) :=
      memLp_one_iff_integrable.mp (manuscriptBallPolynomialDensity_memLp d r a 1)
    have hp : Integrable (manuscriptBallPolynomialDensity d r p) :=
      memLp_one_iff_integrable.mp (manuscriptBallPolynomialDensity_memLp d r p 1)
    dsimp only [F]
    rw [hDensity,literalFourier_add_const_mul _ _ ha hp (z:ℂ) v]
    ring
  have hZero : F (fun _ => 0) = 0 := by
    have hDensity : manuscriptBallPolynomialDensity d r (fun _ => 0) = fun _ : E => 0 := by
      funext x
      by_cases hx : x∈B
      · change B.indicator (fun y : E => Complex.ofReal
          (manuscriptBallPolynomial (fun _ : Fin (r+1) => 0) y)) x = 0
        simp [indicator_of_mem hx,manuscriptBallPolynomial]
      · change B.indicator (fun y : E => Complex.ofReal
          (manuscriptBallPolynomial (fun _ : Fin (r+1) => 0) y)) x = 0
        exact indicator_of_notMem hx _
    dsimp only [F]
    rw [hDensity]
    simp [compareShapeVariation_manuscriptLiteralFourier]
  have hSum (U : Finset (Fin k)) :
      F (fun l => ∑ j ∈ U, c j*q j l) = ∑ j ∈ U, (c j : ℂ)*F (q j) := by
    induction U using Finset.induction_on with
    | empty =>
      simpa only [Finset.sum_empty] using hZero
    | @insert j U hj ih =>
      have hCoeff : (fun l : Fin (r+1) => ∑ i ∈ insert j U, c i*q i l) =
          (fun l : Fin (r+1) => (∑ i ∈ U, c i*q i l)+c j*q j l) := by
        funext l
        rw [Finset.sum_insert hj,add_comm]
      calc
        F (fun l => ∑ i ∈ insert j U, c i*q i l) =
            F (fun l => (∑ i ∈ U, c i*q i l)+c j*q j l) := congrArg F hCoeff
        _ = F (fun l => ∑ i ∈ U, c i*q i l)+(c j : ℂ)*F (q j) :=
          hAdd _ _ _
        _ = ∑ i ∈ insert j U, (c i : ℂ)*F (q i) := by
          rw [ih,Finset.sum_insert hj,add_comm]
  exact hSum Finset.univ

end TuranConvex
