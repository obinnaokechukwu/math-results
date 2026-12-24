module
public import TuranConvex.CompareShapeVariationManuscriptEuclideanAngularEvenMomentRadialize
public import TuranConvex.CompareShapeVariationManuscriptEuclideanSphereProbabilityAndBinding
import TuranConvex.CompareShapeVariationActualRotatingLiftDirectionalMoments
import TuranConvex.CompareShapeVariationActualLiftFiniteDirectionalAverageSwap

public section
open MeasureTheory Set Metric Filter
open scoped ENNReal

namespace TuranConvex

/-- Finite angular averaging gives the exact radial norm moment of the
actual ball lift, using its genuine almost-everywhere rotation law. -/
theorem compareShapeVariation_actualBallLift_radialEvenMoment_pair
    (d : ℕ) (hd : 0 < d) (U : EuclideanSpace ℝ (Fin d) → ℂ)
    (hU : Integrable U) (hS : tsupport U ⊆ closedBall 0 1)
    (hRot : ∀ L : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d),
      (U ∘ L) =ᵐ[volume] U)
    (v : sphere (0:EuclideanSpace ℝ (Fin d)) 1) (j : ℕ) :
    let E := EuclideanSpace ℝ (Fin d)
    let μ : Measure E := volume
    let σ := ((μ.toSphere univ)⁻¹ • μ.toSphere)
    let c := ∫ θ : sphere (0:E) 1, (inner ℝ (v:E) (θ:E))^(2*j) ∂σ
    (∫ x : E, (inner ℝ x (v:E))^(2*j)*(U x).re ∂μ) =
      c*(∫ x : E, ‖x‖^(2*j)*(U x).re ∂μ) := by
  let E := EuclideanSpace ℝ (Fin d)
  let T := sphere (0:E) 1
  let μ : Measure E := volume
  let B := closedBall (0:E) 1
  let σ := ((μ.toSphere univ)⁻¹ • μ.toSphere)
  let c := ∫ θ : T, (inner ℝ (v:E) (θ:E))^(2*j) ∂σ
  let F := fun (θ : T) (x : E) => (inner ℝ x (θ:E))^(2*j)
  let G := fun (x : E) => ‖x‖^(2*j)
  change (∫ x, F v x*(U x).re ∂μ) = c*(∫ x, G x*(U x).re ∂μ)
  have : IsProbabilityMeasure σ :=
    (compareShapeVariation_manuscriptEuclideanSphereProbabilityAndBinding d hd).1
  have hB : MeasurableSet B := measurableSet_closedBall
  have hZero (x : E) (hx : x ∉ B) : U x = 0 := by
    by_contra h
    exact hx (hS (subset_tsupport _ (Function.mem_support.mpr h)))
  have hCut (f : E → ℝ) : (∫ x in B, f x*(U x).re ∂μ) =
      ∫ x, f x*(U x).re ∂μ := by
    rw [← integral_indicator hB]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    by_cases hx : x ∈ B
    · rw [indicator_of_mem hx]
    · rw [indicator_of_notMem hx]
      change 0 = f x*(U x).re
      rw [hZero x hx, Complex.zero_re,mul_zero]
  have hDir (θ : T) : (∫ x in B, F θ x*(U x).re ∂μ) =
      ∫ x, F v x*(U x).re ∂μ := by
    rw [hCut]
    exact compareShapeVariation_actualRotatingLift_directionalEvenMoment_constant d U hU hRot θ v j
  have hOuter : (∫ θ : T, (∫ x in B, F θ x*(U x).re ∂μ) ∂σ) =
      ∫ x, F v x*(U x).re ∂μ :=
    integral_eq_const (Eventually.of_forall hDir)
  have hSwap : (∫ θ : T, (∫ x in B, F θ x*(U x).re ∂μ) ∂σ) =
      ∫ x in B, (∫ θ : T, F θ x ∂σ)*(U x).re ∂μ :=
    compareShapeVariation_actualLift_finiteDirectionalAverageSwap d hd (2*j) U hU
  have hAngular (x : E) : (∫ θ : T, F θ x ∂σ) = c*G x :=
    compareShapeVariation_manuscriptEuclideanAngularEvenMoment_radialize d hd j v x
  calc
    _ = ∫ θ : T, (∫ x in B, F θ x*(U x).re ∂μ) ∂σ := hOuter.symm
    _ = ∫ x in B, (∫ θ : T, F θ x ∂σ)*(U x).re ∂μ := hSwap
    _ = ∫ x in B, c*(G x*(U x).re) ∂μ := by
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      change (∫ θ : T, F θ x ∂σ)*(U x).re = c*(G x*(U x).re)
      rw [hAngular x,mul_assoc]
    _ = _ := by rw [integral_const_mul,hCut]

end TuranConvex
