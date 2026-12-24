module
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import TuranConvex.ManuscriptUnitBallNormMoment
import TuranConvex.RadialJacobiMomentCoefficients
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Algebra.BigOperators.Field

open MeasureTheory Set Metric
open scoped BigOperators
namespace TuranConvex

/-- The genuine normalized physical ball admits real radial orthogonal
polynomials of every degree, normalized at radius one, with exact norm
lam/(lam+2n) and the original Lebesgue measure. -/
public theorem manuscript_actual_radial_jacobi_ball_polynomial
    (d n : ℕ) :
    let E := EuclideanSpace ℝ (Fin (d+1))
    let μ : Measure E := volume
    let B := closedBall (0:E) 1
    let b := μ.real B
    let lam : ℝ := (d+1:ℝ)/2
    ∃ c : Fin (n+1) → ℝ,
      (∑ k,c k)=1 ∧ c (Fin.last n)≠0 ∧
      let R := fun x:E => ∑ k:Fin (n+1),c k*‖x‖^(2*k.val)
      (∀ i:ℕ,i<n → (∫ x in B,R x*‖x‖^(2*i) ∂μ)/b=0) ∧
      (∫ x in B,(R x)^2 ∂μ)/b=lam/(lam+2*(n:ℝ)) := by
  intro E μ B b lam
  have hlam : 0<lam := by
    dsimp only [lam]
    exact div_pos (add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) zero_lt_one) zero_lt_two
  obtain ⟨c,hSum,hLead,hOrth,hGram⟩ := radial_jacobi_moment_coefficients lam hlam n
  let R (x:E) := ∑ k:Fin (n+1),c k*‖x‖^(2*k.val)
  let M (i:ℕ) := lam/(lam+(i:ℝ))
  have hb : 0<b := ENNReal.toReal_pos
    (measure_closedBall_pos μ (0:E) zero_lt_one).ne' (isCompact_closedBall (0:E) 1).measure_lt_top.ne
  have hMom (i:ℕ) : (∫ x in B, ‖x‖^(2*i) ∂μ)/b = M i := by
    rw [manuscript_unit_ball_norm_pow_integral d (2*i)]
    dsimp only [M,lam]
    push_cast
    have hD : 0 < (d:ℝ)+1+(2:ℝ)*(i:ℝ) := by positivity
    have hD' : 0 < ((d:ℝ)+1)/2+(i:ℝ) := add_pos_of_pos_of_nonneg hlam (Nat.cast_nonneg _)
    field_simp [hb.ne',hD.ne',hD'.ne']; ring
  have hPow (i:ℕ) : IntegrableOn (fun x:E => ‖x‖^i) B μ :=
    (continuous_norm.pow _).continuousOn.integrableOn_compact (isCompact_closedBall (0:E) 1)
  have hRC : Continuous R := continuous_finsetSum _ fun k _=>continuous_const.mul (continuous_norm.pow _)
  have hIntegrable (i:ℕ) : IntegrableOn (fun x:E=>R x*‖x‖^(2*i)) B μ :=
    (hRC.mul (continuous_norm.pow _)).continuousOn.integrableOn_compact (isCompact_closedBall (0:E) 1)
  have hMomR (i:ℕ) : (∫ x in B,R x*‖x‖^(2*i) ∂μ)/b =
      ∑ k:Fin (n+1),c k*M (k.val+i) := by
    have hEq (x:E) : R x*‖x‖^(2*i) =
        ∑ k:Fin (n+1),c k*‖x‖^(2*(k.val+i)) := by
      dsimp only [R]
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro k _
      rw [Nat.mul_add,pow_add,mul_assoc]
    calc
      _ = (∫ x in B,∑ k:Fin (n+1),c k*‖x‖^(2*(k.val+i)) ∂μ)/b := by
        rw [setIntegral_congr_fun measurableSet_closedBall (fun x _ => hEq x)]
      _ = (∑ k:Fin (n+1),c k*(∫ x in B,‖x‖^(2*(k.val+i)) ∂μ))/b := by
        rw [integral_finsetSum]
        · simp only [integral_const_mul]
        · intro k _
          exact (hPow _).const_mul _
      _ = _ := by
        rw [Finset.sum_div]
        apply Finset.sum_congr rfl
        intro k _
        rw [mul_div_assoc,hMom]
  have hNorm : (∫ x in B,(R x)^2 ∂μ)/b =
      ∑ j:Fin (n+1),c j*(∑ k:Fin (n+1),c k*M (k.val+j.val)) := by
    have hEq (x:E) : (R x)^2 = ∑ j:Fin (n+1),c j*(R x*‖x‖^(2*j.val)) := by
      calc
        (R x)^2 = (∑ j:Fin (n+1),c j*‖x‖^(2*j.val))*R x := by rw [pow_two]
        _ = _ := by
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro j _
          ring
    calc
      _ = (∫ x in B,∑ j:Fin (n+1),c j*(R x*‖x‖^(2*j.val)) ∂μ)/b := by
        rw [setIntegral_congr_fun measurableSet_closedBall (fun x _=>hEq x)]
      _ = (∑ j:Fin (n+1),c j*(∫ x in B,R x*‖x‖^(2*j.val) ∂μ))/b := by
        rw [integral_finsetSum]
        · simp only [integral_const_mul]
        · intro j _
          exact (hIntegrable _).const_mul _
      _ = _ := by
        rw [Finset.sum_div]
        apply Finset.sum_congr rfl
        intro j _
        rw [mul_div_assoc,hMomR]
  refine ⟨c,hSum,hLead,?_⟩
  change (∀ i:ℕ,i<n → (∫ x in B,R x*‖x‖^(2*i) ∂μ)/b=0) ∧
    (∫ x in B,(R x)^2 ∂μ)/b=lam/(lam+2*(n:ℝ))
  exact ⟨fun i hi=> (hMomR i).trans (hOrth i hi),hNorm.trans hGram⟩

end TuranConvex
