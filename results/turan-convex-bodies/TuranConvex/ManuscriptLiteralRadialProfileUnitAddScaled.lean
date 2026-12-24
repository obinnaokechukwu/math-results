module
public import TuranConvex.LiteralFourierManuscriptBallPolynomial
public import TuranConvex.CompareShapeVariationManuscriptLiteralFourierPairing
import TuranConvex.LiteralFourierLinearity
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.Tactic.Ring

open MeasureTheory Metric Set

namespace TuranConvex

/-- Exact affine relation for the literal normalized Fourier profile used
in §6: δ₀+s q gives Φ+s P_q, with the same unit-ball normalization. -/
public theorem manuscript_literal_radial_profile_unit_add_scaled
    (d r : ℕ) (q : Fin (r+1) → ℝ) (s : ℝ) (v : EuclideanSpace ℝ (Fin d)) :
    let E := EuclideanSpace ℝ (Fin d)
    let μ : Measure E := volume
    let B := closedBall (0 : E) 1
    let b := μ.real B
    let Q₀ := B.indicator (fun _ : E => (1 : ℂ))
    let Q := manuscriptBallPolynomialDensity d r q
    let a := fun j : Fin (r+1) => (if j = 0 then 1 else 0) + s*q j
    ∀ t : ℝ,
      Complex.ofReal b⁻¹ * compareShapeVariation_manuscriptLiteralFourier
          (manuscriptBallPolynomialDensity d r a) (t • v) =
        Complex.ofReal b⁻¹ * compareShapeVariation_manuscriptLiteralFourier Q₀ (t • v) +
        (s : ℂ) * (Complex.ofReal b⁻¹ * compareShapeVariation_manuscriptLiteralFourier Q (t • v)) := by
  intro E μ B b Q₀ Q a t
  classical
  have hδ (x : E) : (∑ j : Fin (r+1),
      (if j = 0 then (1 : ℝ) else 0)*‖x‖^(2*j.val)) = 1 := by
    rw [Finset.sum_eq_single (0 : Fin (r+1))]
    · simp only [Fin.val_zero,Nat.mul_zero,pow_zero,mul_one]
      exact ite_eq_left True.intro
    · intro j _ hj
      rw [ite_eq_right hj,zero_mul]
    · intro h
      exact False.elim (h (Finset.mem_univ _))
  have hPoly (x : E) :
      manuscriptBallPolynomial a x = 1+s*manuscriptBallPolynomial q x := by
    change (∑ j : Fin (r+1), ((if j = 0 then (1 : ℝ) else 0)+s*q j)*‖x‖^(2*j.val)) =
      1+s*(∑ j : Fin (r+1), q j*‖x‖^(2*j.val))
    simp_rw [add_mul,mul_assoc]
    rw [Finset.sum_add_distrib,hδ,Finset.mul_sum]
  have hAff : manuscriptBallPolynomialDensity d r a = fun x : E => Q₀ x + (s : ℂ)*Q x := by
    funext x
    change B.indicator (fun y : E => Complex.ofReal (manuscriptBallPolynomial a y)) x =
      B.indicator (fun _ : E => (1 : ℂ)) x +
        (s : ℂ)*B.indicator (fun y : E => Complex.ofReal (manuscriptBallPolynomial q y)) x
    by_cases hx : x ∈ B
    · simp only [indicator_of_mem hx,hPoly,Complex.ofReal_add,Complex.ofReal_one,Complex.ofReal_mul]
    · simp only [indicator_of_notMem hx,mul_zero,add_zero]
  have hBtop : μ B ≠ ⊤ := (isCompact_closedBall (0 : E) 1).measure_lt_top.ne
  have hQ₀ : Integrable Q₀ :=
    memLp_one_iff_integrable.1
      (memLp_indicator_const 1 measurableSet_closedBall.nullMeasurableSet _ (.inr hBtop))
  have hQ : Integrable Q :=
    memLp_one_iff_integrable.1 (manuscriptBallPolynomialDensity_memLp d r q 1)
  rw [hAff,literalFourier_add_const_mul Q₀ Q hQ₀ hQ (s : ℂ) (t • v)]
  ring

end TuranConvex
