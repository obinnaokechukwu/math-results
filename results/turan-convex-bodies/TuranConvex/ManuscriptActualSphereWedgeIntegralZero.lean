module
public import TuranConvex.CompareShapeVariationRationalPlaneUniformIntrinsicDerivative
public import TuranConvex.CompareShapeVariationManuscriptZonalKernelAmbientOrbitDerivative
import TuranConvex.CompareShapeVariationIntrinsicTangentPortal
import TuranConvex.CompareShapeVariationRationalPlaneZeroWedge
import TuranConvex.CompareShapeVariationManuscriptEuclideanSphereProbabilityAndBinding

open MeasureTheory Set Metric
open scoped ENNReal
namespace TuranConvex

/-- Actual Haar integral of an intrinsic rotation derivative vanishes.
Use the already verified normalized zonal derivative with n=0 (the Haar
mean), so no separate manifold integration-by-parts theorem is assumed. -/
public theorem manuscript_actual_sphere_wedge_integral_zero
    (d : ℕ) (hd : 0 < d) (i j : Fin d) (hij : i ≠ j)
    (x₀ : sphere (0:EuclideanSpace ℝ (Fin d)) 1)
    (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (G : C(sphere (0:EuclideanSpace ℝ (Fin d)) 1,EuclideanSpace ℝ (Fin d)))
    (hFc : Continuous (fun y : sphere (0:EuclideanSpace ℝ (Fin d)) 1 =>
        F (y:EuclideanSpace ℝ (Fin d))))
    (hG : ∀ x : sphere (0:EuclideanSpace ℝ (Fin d)) 1,
      inner ℝ (G x) x.val = 0)
    (hF : ∀ y : sphere (0:EuclideanSpace ℝ (Fin d)) 1, HasFDerivAt
      (fun z : LinearMap.ker ((innerSL ℝ y.val).toLinearMap) =>
        F ((z : EuclideanSpace ℝ (Fin d)) + Real.sqrt (1-‖(z : EuclideanSpace ℝ (Fin d))‖^2) • y.val))
      ((innerSL ℝ (G y)).comp (LinearMap.ker ((innerSL ℝ y.val).toLinearMap)).subtypeL) 0) :
    let E := EuclideanSpace ℝ (Fin d)
    let S := sphere (0:E) 1
    let μ : Measure E := volume
    let σ := (μ.toSphere univ)⁻¹ • μ.toSphere
    (∫ x : S, (x:E) j*G x i-(x:E) i*G x j ∂σ)=0 := by
  intro E S μ σ
  let f : C(S,ℝ) := ⟨fun y => F (y:E),hFc⟩
  have hUnit (y : S) : ‖(y:E)‖=1 := mem_sphere_zero_iff_norm.mp y.property
  choose J hJ using (fun y:S=>compareShapeVariation_unitTangentPortal (y:E) (hUnit y))
  obtain ⟨Q,U,W,hQ,hU,hW,hD⟩ :=
    compareShapeVariation_rationalPlaneUniformIntrinsicDerivative d i j hij F
      (fun y => G y) J hFc G.continuous hG hJ hF
  have hZero := compareShapeVariation_rationalPlaneAction_zero d i j (Q 0) (hQ 0)
  have hW0 : ∀ y:S, W 0 y = (y:E) j*G y i-(y:E) i*G y j := by
    intro y
    rw [hW]
    have hy : compareShapeVariation_measureFreeSphereAction (Q 0) y = y :=
      Subtype.ext (hZero (y:E))
    rw [hy]
    exact compareShapeVariation_rationalPlaneVelocity_zeroInner d i j hij (y:E) (G y)
  have : IsProbabilityMeasure σ :=
    (compareShapeVariation_manuscriptEuclideanSphereProbabilityAndBinding d hd).1
  have hOrbit := compareShapeVariation_manuscriptZonalKernel_ambientOrbitDerivative
    d hd Q F f (W 0) (fun y=>rfl) U hU hD 0 x₀
  have hMean (v:C(S,ℝ)) (x:S) :
      (∫ y:S, ((1+inner ℝ (x:E) (y:E))/2)^0*v y ∂σ) /
      (∫ y:S, ((1+inner ℝ (x:E) (y:E))/2)^0 ∂σ) =
        ∫ y:S,v y ∂σ := by
    simp only [pow_zero,one_mul]
    have hOne : (∫ _y:S,(1:ℝ) ∂σ)=1 := by
      rw [integral_const,measureReal_def,measure_univ,ENNReal.toReal_one,one_smul]
    rw [hOne,div_one]
  have hOrbit' : HasDerivAt (fun t:ℝ=>
      (∫ y:S,((1+inner ℝ ((compareShapeVariation_sphereIsometry (Q t) x₀):E) (y:E))/2)^0*f y ∂σ)/
      (∫ y:S,((1+inner ℝ ((compareShapeVariation_sphereIsometry (Q t) x₀):E) (y:E))/2)^0 ∂σ))
      ((∫ y:S,((1+inner ℝ (x₀:E) (y:E))/2)^0*W 0 y ∂σ)/
      (∫ y:S,((1+inner ℝ (x₀:E) (y:E))/2)^0 ∂σ)) 0 := hOrbit
  have hFun : (fun t:ℝ=>
      (∫ y:S,((1+inner ℝ ((compareShapeVariation_sphereIsometry (Q t) x₀):E) (y:E))/2)^0*f y ∂σ)/
      (∫ y:S,((1+inner ℝ ((compareShapeVariation_sphereIsometry (Q t) x₀):E) (y:E))/2)^0 ∂σ)) =
      fun _ : ℝ=> ∫ y:S,f y ∂σ :=
    funext (fun t=>hMean f (compareShapeVariation_sphereIsometry (Q t) x₀))
  have hDMean : HasDerivAt (fun _ : ℝ => ∫ y:S, f y ∂σ)
      (∫ y:S,W 0 y ∂σ) 0 := by
    rw [hFun,hMean] at hOrbit'
    exact hOrbit'
  have hConst : HasDerivAt (fun _ : ℝ => ∫ y:S,f y ∂σ) 0 0 :=
    hasDerivAt_const _ _
  calc
    _ = ∫ y:S,W 0 y ∂σ :=
      integral_congr_ae (ae_of_all _ fun y=>(hW0 y).symm)
    _ = _ := hDMean.unique hConst

end TuranConvex
