module
public import TuranConvex.ManuscriptActualRadialCentreFamily
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.Bochner.Basic

open MeasureTheory Set Metric
open scoped ENNReal BigOperators
namespace TuranConvex

/-- Literal full angular Fourier norm of a fixed common radial centre
family, with actual continuous angular coefficients. The same physical
Gram matrix gives the exact integrated angular norm, not a surrogate. -/
public theorem manuscript_actual_centre_angular_mixture_norm
    (d r : ℕ) (C : Fin (r+1)→Fin (r+1)→ℝ)
    (a : sphere (0:EuclideanSpace ℝ (Fin (d+1))) 1→Fin (r+1)→ℝ)
    (ha : ∀ j,Continuous (fun θ=>a θ j)) :
    let E := EuclideanSpace ℝ (Fin (d+1))
    let S := sphere (0:E) 1
    let μ : Measure E := volume
    let B := closedBall (0:E) 1
    let b := μ.real B
    let ν := μ.toSphere
    let σ := (ν univ)⁻¹ • ν
    let lam : ℝ := (d+1:ℝ)/2
    let n := fun j:Fin (r+1) => lam/(lam+2*(j.val:ℝ))
    let R := fun (j:Fin (r+1)) (x:E) => ∑ k:Fin (r+1),C j k*‖x‖^(2*k.val)
    let q := fun (θ:S) (k:Fin (r+1)) => ∑ j:Fin (r+1),a θ j*C j k
    let e : S := ⟨EuclideanSpace.basisFun (Fin (d+1)) ℝ 0,by
      rw [mem_sphere,dist_zero_right]
      exact (EuclideanSpace.basisFun (Fin (d+1)) ℝ).norm_eq_one 0⟩
    let P := fun (θ:S) (t:ℝ) => Complex.ofReal b⁻¹ *
      compareShapeVariation_manuscriptLiteralFourier
        (manuscriptBallPolynomialDensity (d+1) r (q θ)) (t • (e:E))
    let κ := b*((2*Real.pi)^(d+1))⁻¹
    (∀ j, (∫ x in B,(R j x)^2 ∂μ)/b=n j) →
    (∀ i j,i≠j → (∫ x in B,R i x*R j x ∂μ)/b=0) →
    (∀ k,Continuous (fun θ=>q θ k)) ∧
      (∫ θ:S, κ*(∫ ξ:E,‖P θ ‖ξ‖‖^2 ∂μ) ∂σ)=
        ∑ j:Fin (r+1),n j*(∫ θ:S,(a θ j)^2 ∂σ) := by
  intro E S μ B b ν σ lam n R q e P κ hNorm hOrth
  have hν0 : ν univ≠0 := by
    rw [ne_eq,Measure.measure_univ_eq_zero]
    exact μ.toSphere_ne_zero
  let _ : IsProbabilityMeasure σ := ⟨by
    change ((ν univ)⁻¹ • ν) univ=1
    rw [smul_apply,smul_eq_mul,mul_comm,ENNReal.mul_inv_cancel hν0 (measure_ne_top ν univ)]⟩
  let _ : CompactSpace S := isCompact_iff_compactSpace.mp (isCompact_sphere (0:E) 1)
  have hQ (k:Fin (r+1)) : Continuous (fun θ=>q θ k) :=
    continuous_finsetSum _ (fun j _=>(ha j).mul continuous_const)
  have hRow (θ:S) : κ*(∫ ξ:E,‖P θ ‖ξ‖‖^2 ∂μ)=
      ∑ j:Fin (r+1),(a θ j)^2*n j :=
    manuscript_actual_radial_profile_gram_norm d r C (a θ) n e.val
      (mem_sphere_zero_iff_norm.mp e.property) hNorm hOrth
  refine ⟨hQ,?_⟩
  calc
    _ = ∫ θ:S,∑ j:Fin (r+1),(a θ j)^2*n j ∂σ :=
      integral_congr_ae (Filter.Eventually.of_forall hRow)
    _ = _ := by
      rw [integral_finsetSum]
      · apply Finset.sum_congr rfl
        intro j _
        rw [integral_mul_const,mul_comm]
      · intro j _
        exact (((ha j).pow _).mul continuous_const).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)

end TuranConvex
