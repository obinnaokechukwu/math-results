module
public import TuranConvex.CompareShapeVariationActualBallLiftRadialEvenMomentPair
import TuranConvex.CompareShapeVariationManuscriptEuclideanAngularEvenMomentPositive
import Mathlib.MeasureTheory.Function.LocallyIntegrable

public section
open MeasureTheory Set Metric Filter
open scoped ENNReal

namespace TuranConvex

theorem compareShapeVariation_actualBallPolyPhysicalPairing_eq_finiteDirectionalMoments
    (d : ℕ) (hd : 0 < d) (r : ℕ) (q : Fin (r+1) → ℝ)
    (U : EuclideanSpace ℝ (Fin d) → ℂ)
    (hU : Integrable U) (hS : tsupport U ⊆ closedBall 0 1)
    (hRot : ∀ L : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d),
      (U ∘ L) =ᵐ[volume] U)
    (v : sphere (0:EuclideanSpace ℝ (Fin d)) 1) :
    let E := EuclideanSpace ℝ (Fin d)
    let μ : Measure E := volume
    let σ := ((μ.toSphere univ)⁻¹ • μ.toSphere)
    let c := fun j : ℕ => ∫ θ : sphere (0:E) 1, (inner ℝ (v:E) (θ:E))^(2*j) ∂σ
    (∫ x : E, (∑ j : Fin (r+1), q j * ‖x‖^(2*j.val))*(U x).re ∂μ) =
      ∑ j : Fin (r+1), (q j/c j.val)*
        (∫ x : E, (inner ℝ x (v:E))^(2*j.val)*(U x).re ∂μ) := by
  let E := EuclideanSpace ℝ (Fin d)
  let μ : Measure E := volume
  let σ := ((μ.toSphere univ)⁻¹ • μ.toSphere)
  let c := fun j : ℕ => ∫ θ : sphere (0:E) 1, (inner ℝ (v:E) (θ:E))^(2*j) ∂σ
  let B := closedBall (0:E) 1
  let F := fun (j : ℕ) (x : E) => ‖x‖^(2*j)*(U x).re
  let D := fun j : ℕ => ∫ x : E, (inner ℝ x (v:E))^(2*j)*(U x).re ∂μ
  change (∫ x : E, (∑ j : Fin (r+1), q j * ‖x‖^(2*j.val))*(U x).re ∂μ) =
    ∑ j : Fin (r+1), (q j/c j.val)*D j.val
  have hI (j : ℕ) : Integrable (F j) μ := by
    have hC : Continuous (fun x : E => ‖x‖^(2*j)) := continuous_norm.pow _
    have hOn : IntegrableOn (F j) B μ :=
      IntegrableOn.continuousOn_mul hC.continuousOn hU.re.integrableOn (isCompact_closedBall _ _)
    have hEq : B.indicator (F j) = F j := by
      funext x
      by_cases hx : x ∈ B
      · rw [indicator_of_mem hx]
      · have hu : U x=0 := by
          by_contra hn
          exact hx (hS (subset_tsupport _ (Function.mem_support.mpr hn)))
        rw [indicator_of_notMem hx]
        change 0 = ‖x‖^(2*j)*(U x).re
        rw [hu,Complex.zero_re,mul_zero]
    rw [← hEq]
    exact hOn.integrable_indicator measurableSet_closedBall
  have hc (j : ℕ) : 0 < c j := by
    have hp := compareShapeVariation_manuscriptEuclideanAngularEvenMoment_pos d hd j v
    change 0 < ∫ θ : sphere (0:E) 1, (inner ℝ (θ:E) (v:E))^(2*j) ∂σ at hp
    have hflip : c j = ∫ θ : sphere (0:E) 1, (inner ℝ (θ:E) (v:E))^(2*j) ∂σ := by
      apply integral_congr_ae
      filter_upwards with θ
      change (inner ℝ (v:E) (θ:E))^(2*j) = (inner ℝ (θ:E) (v:E))^(2*j)
      rw [real_inner_comm]
    rw [hflip]
    exact hp
  have hRad (j : ℕ) : (∫ x, F j x ∂μ) = D j / c j := by
    have hp : D j = c j*(∫ x, F j x ∂μ) :=
      compareShapeVariation_actualBallLift_radialEvenMoment_pair d hd U hU hS hRot v j
    exact (eq_div_iff (hc j).ne').mpr ((mul_comm _ _).trans hp.symm)
  calc
    _ = ∫ x, ∑ j : Fin (r+1), q j * F j.val x ∂μ := by
      apply integral_congr_ae
      filter_upwards with x
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl (fun j _ => mul_assoc _ _ _)
    _ = ∑ j : Fin (r+1), ∫ x, q j * F j.val x ∂μ :=
      integral_finsetSum _ (fun j _ => (hI j.val).const_mul (q j))
    _ = _ := by
      apply Finset.sum_congr rfl
      intro j _
      rw [integral_const_mul,hRad]
      rw [← mul_div_assoc, mul_div_right_comm]

end TuranConvex
