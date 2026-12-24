module
public import TuranConvex.ManuscriptActualOneRadialPolynomialProfileParseval
public import TuranConvex.FiniteOrthogonalIntegralSquare
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Ring

open MeasureTheory Set Metric
open scoped BigOperators
namespace TuranConvex

/-- Exact literal Fourier radial profile Gram norm for a finite mixture of
physical orthogonal radial polynomials. The hypothesis is the physical
ball Gram family, not a spectral norm postulate. -/
public theorem manuscript_actual_radial_profile_gram_norm
    (d r : ℕ) (C : Fin (r+1)→Fin (r+1)→ℝ) (a n : Fin (r+1)→ℝ)
    (v : EuclideanSpace ℝ (Fin (d+1))) (hv : ‖v‖=1) :
    let E := EuclideanSpace ℝ (Fin (d+1))
    let μ : Measure E := volume
    let B := closedBall (0:E) 1
    let b := μ.real B
    let R := fun (j:Fin (r+1)) (x:E) => ∑ k:Fin (r+1),C j k*‖x‖^(2*k.val)
    let q := fun k:Fin (r+1) => ∑ j:Fin (r+1),a j*C j k
    let Q := manuscriptBallPolynomialDensity (d+1) r q
    let P := fun t:ℝ => Complex.ofReal b⁻¹ *
      compareShapeVariation_manuscriptLiteralFourier Q (t • v)
    (∀ j, (∫ x in B,(R j x)^2 ∂μ)/b=n j) →
    (∀ i j,i≠j → (∫ x in B,R i x*R j x ∂μ)/b=0) →
    (b*((2*Real.pi)^(d+1))⁻¹)*(∫ ξ:E,‖P ‖ξ‖‖^2 ∂μ)=
      ∑ j:Fin (r+1),(a j)^2*n j := by
  intro E μ B b R q Q P hDiag hOrth
  have hb : 0<b := ENNReal.toReal_pos
    (measure_closedBall_pos μ (0:E) zero_lt_one).ne' (isCompact_closedBall (0:E) 1).measure_lt_top.ne
  have hCont (j:Fin (r+1)) : Continuous (R j) :=
    continuous_finsetSum _ (fun k _=>continuous_const.mul (continuous_norm.pow _))
  have hInt (i j:Fin (r+1)) : Integrable (fun x=>R i x*R j x) (μ.restrict B) :=
    ((hCont i).mul (hCont j)).continuousOn.integrableOn_compact (isCompact_closedBall (0:E) 1)
  have hDiag' (j:Fin (r+1)) : (∫ x in B,R j x*R j x ∂μ)=b*n j := by
    simpa only [pow_two] using (((div_eq_iff hb.ne').mp (hDiag j)).trans (mul_comm _ _))
  have hOrth' (i j:Fin (r+1)) (h:i≠j) : (∫ x in B,R i x*R j x ∂μ)=0 := by
    have hh := (div_eq_iff hb.ne').mp (hOrth i j h)
    rw [zero_mul] at hh
    exact hh
  have hGram := finite_orthogonal_integral_square (μ.restrict B) R a
    (fun j=>b*n j) hInt hDiag' hOrth'
  have hPhys (x:E) : manuscriptBallPolynomial q x = ∑ j:Fin (r+1),a j*R j x := by
    change (∑ k:Fin (r+1),(∑ j:Fin (r+1),a j*C j k)*‖x‖^(2*k.val))=_
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    dsimp only [R]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    ring
  have hDensity : (∫ x:E,‖Q x‖^2 ∂μ)=∫ x in B,(∑ j:Fin (r+1),a j*R j x)^2 ∂μ := by
    rw [← integral_indicator measurableSet_closedBall]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall (fun x=>by
      change ‖B.indicator (fun y:E=>Complex.ofReal (manuscriptBallPolynomial q y)) x‖^2=
        B.indicator (fun y:E=>(∑ j:Fin (r+1),a j*R j y)^2) x
      by_cases hx:x∈B
      · rw [indicator_of_mem hx,indicator_of_mem hx,Complex.norm_real,Real.norm_eq_abs,sq_abs,hPhys]
      · rw [indicator_of_notMem hx,indicator_of_notMem hx,norm_zero,zero_pow (by decide : (2:ℕ)≠0)])
  have hParse := manuscript_actual_one_radial_polynomial_profile_parseval (d+1) r q v hv hb
  change (∫ x:E,‖Q x‖^2 ∂μ)=b*((b*((2*Real.pi)^(d+1))⁻¹)*∫ ξ:E,‖P ‖ξ‖‖^2 ∂μ) at hParse
  rw [hDensity,hGram] at hParse
  have hSum : (∑ j:Fin (r+1), (a j)^2*(b*n j))=b*(∑ j:Fin (r+1),(a j)^2*n j) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [hSum] at hParse
  exact (mul_left_cancel₀ hb.ne' hParse).symm

end TuranConvex
