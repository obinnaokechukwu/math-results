module
public import TuranConvex.CompareShapeVariationManuscriptEuclideanSphereProbabilityAndBinding
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Algebra.BigOperators.Ring.Finset

public section
open MeasureTheory Set Metric Filter
open scoped ENNReal

namespace TuranConvex

theorem compareShapeVariation_actualLift_finiteDirectionalAverageSwap
    (d : ℕ) (hd : 0 < d) (n : ℕ)
    (U : EuclideanSpace ℝ (Fin d) → ℂ) (hU : Integrable U) :
    let E := EuclideanSpace ℝ (Fin d)
    let μ : Measure E := volume
    let B := closedBall (0:E) 1
    let σ := ((μ.toSphere univ)⁻¹ • μ.toSphere)
    (∫ θ : sphere (0:E) 1, (∫ x in B, (inner ℝ x (θ:E))^n*(U x).re ∂μ) ∂σ) =
      ∫ x in B, (∫ θ : sphere (0:E) 1, (inner ℝ x (θ:E))^n ∂σ)*(U x).re ∂μ := by
  let E := EuclideanSpace ℝ (Fin d)
  let T := sphere (0:E) 1
  let μ : Measure E := volume
  let B := closedBall (0:E) 1
  let ν := μ.restrict B
  let σ := ((μ.toSphere univ)⁻¹ • μ.toSphere)
  let I := Fin n → Fin d
  let F := fun (i : I) (x : E) => ∏ k, x (i k)
  let G := fun (i : I) (θ : T) => F i (θ:E)
  let C := fun i : I => ∫ x, F i x*(U x).re ∂ν
  let D := fun i : I => ∫ θ, G i θ ∂σ
  change (∫ θ : T, (∫ x, (inner ℝ x (θ:E))^n*(U x).re ∂ν) ∂σ) =
    ∫ x, (∫ θ : T, (inner ℝ x (θ:E))^n ∂σ)*(U x).re ∂ν
  have : IsProbabilityMeasure σ :=
    (compareShapeVariation_manuscriptEuclideanSphereProbabilityAndBinding d hd).1
  have : CompactSpace T := isCompact_iff_compactSpace.mp (isCompact_sphere (0:E) 1)
  have hExpand (x : E) (θ : T) :
      (inner ℝ x (θ:E))^n = ∑ i : I, F i x * G i θ := by
    rw [PiLp.inner_apply]
    simp only [Real.inner_apply]
    rw [Fintype.sum_pow]
    exact Finset.sum_congr rfl (fun i _ => Finset.prod_mul_distrib)
  have hFc (i : I) : Continuous (F i) := by
    dsimp only [F]
    apply continuous_finsetProd
    intro k _
    exact (EuclideanSpace.proj (i k) : E →L[ℝ] ℝ).continuous
  have hFi (i : I) : Integrable (fun x => F i x*(U x).re) ν :=
    IntegrableOn.continuousOn_mul (hFc i).continuousOn hU.re.integrableOn (isCompact_closedBall _ _)
  have hGi (i : I) : Integrable (G i) σ := by
    have hGc : Continuous (G i) := (hFc i).comp continuous_subtypeVal
    exact hGc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hL (θ : T) : (∫ x, (inner ℝ x (θ:E))^n*(U x).re ∂ν) =
      ∑ i : I, G i θ * C i := by
    calc
      _ = ∫ x, ∑ i : I, G i θ*(F i x*(U x).re) ∂ν := by
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        change (inner ℝ x (θ:E))^n*(U x).re = ∑ i : I, G i θ*(F i x*(U x).re)
        rw [hExpand x θ,Finset.sum_mul]
        exact Finset.sum_congr rfl (fun i _ => by rw [mul_comm (F i x) (G i θ),mul_assoc])
      _ = ∑ i : I, ∫ x, G i θ*(F i x*(U x).re) ∂ν :=
        integral_finsetSum _ (fun i _ => (hFi i).const_mul _)
      _ = _ := Finset.sum_congr rfl (fun i _ => integral_const_mul _ _)
  have hR (x : E) : (∫ θ : T, (inner ℝ x (θ:E))^n ∂σ) = ∑ i : I, F i x * D i := by
    simp only [hExpand]
    rw [integral_finsetSum _ (fun i _ => (hGi i).const_mul (F i x))]
    exact Finset.sum_congr rfl (fun i _ => integral_const_mul _ _)
  calc
    _ = ∫ θ : T, ∑ i : I, C i*G i θ ∂σ := by
      refine integral_congr_ae (Eventually.of_forall fun θ => (hL θ).trans ?_)
      exact Finset.sum_congr rfl (fun i _ => mul_comm _ _)
    _ = ∑ i : I, C i * D i := by
      rw [integral_finsetSum _ (fun i _ => (hGi i).const_mul (C i))]
      exact Finset.sum_congr rfl (fun i _ => integral_const_mul _ _)
    _ = ∑ i : I, D i * C i := Finset.sum_congr rfl (fun i _ => mul_comm _ _)
    _ = ∫ x, ∑ i : I, D i*(F i x*(U x).re) ∂ν := by
      rw [integral_finsetSum _ (fun i _ => (hFi i).const_mul (D i))]
      exact Finset.sum_congr rfl (fun i _ => (integral_const_mul _ _).symm)
    _ = _ := by
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      change (∑ i : I, D i*(F i x*(U x).re)) = (∫ θ : T, (inner ℝ x (θ:E))^n ∂σ)*(U x).re
      rw [hR x,Finset.sum_mul]
      exact Finset.sum_congr rfl (fun i _ => by rw [mul_comm (F i x) (D i),mul_assoc])

end TuranConvex
