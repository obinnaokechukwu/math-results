module
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import TuranConvex.ManuscriptUnitBallNormMoment
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open MeasureTheory Set Metric
open scoped BigOperators
namespace TuranConvex

/-- Exact physical normalized radial moment of any finite coefficient
list, converting the literal Lebesgue ball orthogonality into precisely
the scalar mean-zero premise of the true directional row. -/
public theorem manuscript_actual_radial_finite_coeff_moment
    (d r i : ℕ) (c : Fin (r+1)→ℝ) :
    let E := EuclideanSpace ℝ (Fin (d+1))
    let μ : Measure E := volume
    let B := closedBall (0:E) 1
    let b := μ.real B
    let lam : ℝ := (d+1:ℝ)/2
    let R := fun x:E => ∑ k:Fin (r+1),c k*‖x‖^(2*k.val)
    (∫ x in B,R x*‖x‖^(2*i) ∂μ)/b =
      ∑ k:Fin (r+1),c k*(lam/(lam+((k.val+i:ℕ):ℝ))) := by
  intro E μ B b lam R
  have hb : 0<b := ENNReal.toReal_pos
    (measure_closedBall_pos μ (0:E) zero_lt_one).ne' (isCompact_closedBall (0:E) 1).measure_lt_top.ne
  have hMom (j:ℕ) : (∫ x in B, ‖x‖^(2*j) ∂μ)/b = lam/(lam+(j:ℝ)) := by
    rw [manuscript_unit_ball_norm_pow_integral d (2*j)]
    dsimp only [lam]
    push_cast
    have hD : 0 < (d:ℝ)+1+(2:ℝ)*(j:ℝ) := by positivity
    have hD' : 0 < ((d:ℝ)+1)/2+(j:ℝ) := by positivity
    field_simp [hb.ne',hD.ne',hD'.ne']; ring
  have hPow (j:ℕ) : IntegrableOn (fun x:E => ‖x‖^j) B μ :=
    (continuous_norm.pow _).continuousOn.integrableOn_compact (isCompact_closedBall (0:E) 1)
  have hEq (x:E) : R x*‖x‖^(2*i) =
      ∑ k:Fin (r+1),c k*‖x‖^(2*(k.val+i)) := by
    dsimp only [R]
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro k _
    rw [Nat.mul_add,pow_add,mul_assoc]
  calc
    _ = (∫ x in B,∑ k:Fin (r+1),c k*‖x‖^(2*(k.val+i)) ∂μ)/b := by
      rw [setIntegral_congr_fun measurableSet_closedBall (fun x _ => hEq x)]
    _ = (∑ k:Fin (r+1),c k*(∫ x in B,‖x‖^(2*(k.val+i)) ∂μ))/b := by
      rw [integral_finsetSum]
      · simp only [integral_const_mul]
      · intro k _
        exact (hPow _).const_mul _
    _ = _ := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro k _
      rw [mul_div_assoc,hMom]

end TuranConvex
