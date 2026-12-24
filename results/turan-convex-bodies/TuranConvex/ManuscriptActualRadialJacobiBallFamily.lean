module
public import TuranConvex.ManuscriptActualRadialJacobiBallPolynomial
public import TuranConvex.FiniteRadialCoefficientsZeroPad
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Choose

open MeasureTheory Set Metric
open scoped BigOperators
namespace TuranConvex

/-- A single common-degree coefficient matrix of genuine orthogonal radial
polynomials on the physical unit ball. Each row has boundary value one;
its normalized physical norm is exact, and distinct rows are orthogonal. -/
public theorem manuscript_actual_radial_jacobi_ball_family
    (d r : ℕ) :
    let E := EuclideanSpace ℝ (Fin (d+1))
    let μ : Measure E := volume
    let B := closedBall (0:E) 1
    let b := μ.real B
    let lam : ℝ := (d+1:ℝ)/2
    ∃ C : Fin (r+1) → Fin (r+1) → ℝ,
      let R := fun (j:Fin (r+1)) (x:E) => ∑ k:Fin (r+1), C j k*‖x‖^(2*k.val)
      (∀ j, ∑ k,C j k = 1) ∧
      (∀ j k : Fin (r+1),j<k → C j k=0) ∧
      (∀ j:Fin (r+1), ∀ i:ℕ,i<j.val → (∫ x in B,R j x*‖x‖^(2*i) ∂μ)/b=0) ∧
      (∀ j:Fin (r+1), (∫ x in B,(R j x)^2 ∂μ)/b=lam/(lam+2*(j.val:ℝ))) ∧
      (∀ i j:Fin (r+1),i≠j → (∫ x in B,R i x*R j x ∂μ)/b=0) := by
  classical
  intro E μ B b lam
  choose c hcSum _hcLead hcMom hcNorm using
    fun j:Fin (r+1) => manuscript_actual_radial_jacobi_ball_polynomial d j.val
  choose C hZero _hCopy hWeighted using fun j:Fin (r+1) =>
    finite_radial_coefficients_zero_pad (j.val+1) (r+1) (Nat.succ_le_succ (Nat.le_of_lt_succ j.isLt)) (c j)
  let R (j:Fin (r+1)) (x:E) := ∑ k:Fin (r+1),C j k*‖x‖^(2*k.val)
  let R₀ (j:Fin (r+1)) (x:E) := ∑ k:Fin (j.val+1),c j k*‖x‖^(2*k.val)
  have hR (j:Fin (r+1)) (x:E) : R j x=R₀ j x :=
    hWeighted j (fun k => ‖x‖^(2*k))
  have hSum (j:Fin (r+1)) : (∑ k,C j k)=1 := by
    have hh := hWeighted j (fun _ => (1:ℝ))
    simpa only [mul_one,hcSum j] using hh
  have hMom (j:Fin (r+1)) (i:ℕ) (hi:i<j.val) :
      (∫ x in B,R j x*‖x‖^(2*i) ∂μ)/b=0 := by
    simp_rw [hR]
    exact hcMom j i hi
  have hNorm (j:Fin (r+1)) : (∫ x in B,(R j x)^2 ∂μ)/b=lam/(lam+2*(j.val:ℝ)) := by
    simp_rw [hR]
    exact hcNorm j
  have hCont (j:Fin (r+1)) : Continuous (R j) :=
    continuous_finsetSum _ (fun k _ => continuous_const.mul (continuous_norm.pow _))
  have hInt (j:Fin (r+1)) (k:ℕ) :
      IntegrableOn (fun x:E=>R j x*‖x‖^(2*k)) B μ :=
    ((hCont j).mul (continuous_norm.pow _)).continuousOn.integrableOn_compact (isCompact_closedBall (0:E) 1)
  have hPairLt (i j:Fin (r+1)) (hij:i<j) : (∫ x in B,R j x*R i x ∂μ)/b=0 := by
    have hEq (x:E) : R j x*R i x = ∑ k:Fin (r+1),C i k*(R j x*‖x‖^(2*k.val)) := by
      calc
        _ = R j x*(∑ k:Fin (r+1),C i k*‖x‖^(2*k.val)) := rfl
        _ = _ := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro k _
          ring
    calc
      _ = (∫ x in B,∑ k:Fin (r+1),C i k*(R j x*‖x‖^(2*k.val)) ∂μ)/b := by
        rw [setIntegral_congr_fun measurableSet_closedBall (fun x _=>hEq x)]
      _ = (∑ k:Fin (r+1),C i k*(∫ x in B,R j x*‖x‖^(2*k.val) ∂μ))/b := by
        rw [integral_finsetSum]
        · simp only [integral_const_mul]
        · intro k _
          exact (hInt j _).const_mul _
      _ = 0 := by
        rw [Finset.sum_div]
        apply Finset.sum_eq_zero
        intro k _
        by_cases hk : k.val<j.val
        · rw [mul_div_assoc,hMom j k.val hk,mul_zero]
        · have hki : i.val+1≤k.val := (Nat.succ_le_of_lt hij).trans (Nat.not_lt.mp hk)
          rw [hZero i k hki,zero_mul,zero_div]
  refine ⟨C,hSum,fun j k hjk=>hZero j k (Nat.succ_le_of_lt hjk),hMom,hNorm,?_⟩
  intro i j hij
  rcases lt_or_gt_of_ne hij with h|h
  · change (∫ x in B,R i x*R j x ∂μ)/b=0
    rw [show (∫ x in B,R i x*R j x ∂μ)=(∫ x in B,R j x*R i x ∂μ) from
      setIntegral_congr_fun measurableSet_closedBall (fun x _=>mul_comm (R i x) (R j x))]
    exact hPairLt i j h
  · exact hPairLt j i h

end TuranConvex
