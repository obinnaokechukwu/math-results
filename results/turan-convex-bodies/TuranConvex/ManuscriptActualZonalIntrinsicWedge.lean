module
public import TuranConvex.CompareShapeVariationManuscriptZonalPolynomialGradientUniform
public import TuranConvex.CompareShapeVariationManuscriptZonalKernelAmbientOrbitDerivative
public import TuranConvex.CompareShapeVariationRationalPlaneUniformIntrinsicDerivative
import TuranConvex.CompareShapeVariationIntrinsicTangentPortal
import TuranConvex.CompareShapeVariationRationalPlaneOrbitDerivativeOfCoordinates
import TuranConvex.CompareShapeVariationRationalPlaneZeroWedge

public section
open MeasureTheory Metric Set
open scoped ENNReal
namespace TuranConvex

/-- Transfer the genuine intrinsic sphere derivative through the actual
normalized zonal operator, then identify the same orbit derivative by
the ambient polynomial evaluator. -/
theorem compareShapeVariation_actualZonalPolynomial_intrinsicWedge
    (d : ℕ) (hd : 0 < d)
    (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (G : C(sphere (0 : EuclideanSpace ℝ (Fin d)) 1, EuclideanSpace ℝ (Fin d)))
    (hFc : Continuous (fun y : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 => F (y : EuclideanSpace ℝ (Fin d))))
    (hG : ∀ x : sphere (0 : EuclideanSpace ℝ (Fin d)) 1, inner ℝ (G x) x.val = 0)
    (hF : ∀ y : sphere (0 : EuclideanSpace ℝ (Fin d)) 1, HasFDerivAt
      (fun z : LinearMap.ker ((innerSL ℝ y.val).toLinearMap) =>
        F ((z : EuclideanSpace ℝ (Fin d)) + Real.sqrt (1-‖(z : EuclideanSpace ℝ (Fin d))‖^2) • y.val))
      ((innerSL ℝ (G y)).comp (LinearMap.ker ((innerSL ℝ y.val).toLinearMap)).subtypeL) 0)
    (n : ℕ) (P : MvPolynomial (Fin d) ℝ) :
    let E := EuclideanSpace ℝ (Fin d)
    let S := sphere (0:E) 1
    let μ : Measure E := volume
    let σ := ((μ.toSphere univ)⁻¹ • μ.toSphere)
    let K (x y : S) := ((1+inner ℝ (x:E) (y:E))/2)^n
    let A (v : C(S,ℝ)) (z : S) := (∫ y, K z y*v y ∂σ)/(∫ y, K z y ∂σ)
    let f : C(S,ℝ) := ⟨fun y => F (y:E), hFc⟩
    let g (x : S) := compareShapeVariation_polynomialTangentGradient d P (x:E)
    (∀ x : S, MvPolynomial.eval (x:E).ofLp P = A f x) →
    ∀ i j : Fin d, i ≠ j → ∀ x : S,
      (x:E) j*g x i - (x:E) i*g x j =
        A (compareShapeVariation_sphereWedgeObservable d i j G) x := by
  let E := EuclideanSpace ℝ (Fin d)
  let S := sphere (0:E) 1
  let μ : Measure E := volume
  let σ := ((μ.toSphere univ)⁻¹ • μ.toSphere)
  let K (x y : S) := ((1+inner ℝ (x:E) (y:E))/2)^n
  let A (v : C(S,ℝ)) (z : S) := (∫ y, K z y*v y ∂σ)/(∫ y, K z y ∂σ)
  let f : C(S,ℝ) := ⟨fun y => F (y:E), hFc⟩
  let g (x : S) := compareShapeVariation_polynomialTangentGradient d P (x:E)
  dsimp only
  intro hEval i j hij x
  have hUnit (y : S) : ‖(y:E)‖ = 1 := mem_sphere_zero_iff_norm.mp y.property
  choose J hJ using (fun y : S => compareShapeVariation_unitTangentPortal (y:E) (hUnit y))
  obtain ⟨Q,U,W,hQ,hU,hW,hD⟩ :=
    compareShapeVariation_rationalPlaneUniformIntrinsicDerivative d i j hij F
      (fun y => G y) J hFc G.continuous hG hJ hF
  have hZero := compareShapeVariation_rationalPlaneAction_zero d i j (Q 0) (hQ 0)
  have hW0 : W 0 = compareShapeVariation_sphereWedgeObservable d i j G := by
    ext y
    rw [hW]
    have hy : compareShapeVariation_measureFreeSphereAction (Q 0) y = y :=
      Subtype.ext (hZero (y:E))
    rw [hy]
    exact compareShapeVariation_rationalPlaneVelocity_zeroInner d i j hij (y:E) (G y)
  have hOrbit := compareShapeVariation_manuscriptZonalKernel_ambientOrbitDerivative
    d hd Q F f (W 0) (fun y => rfl) U hU hD n x
  rw [hW0] at hOrbit
  have hEvalOrbit (t : ℝ) :
      A f (compareShapeVariation_sphereIsometry (Q t) x) =
        MvPolynomial.eval (Q t (x:E)).ofLp P :=
    (hEval (compareShapeVariation_sphereIsometry (Q t) x)).symm
  have hC := compareShapeVariation_rationalPlaneOrbitDerivative_ofCoordinates d i j Q hQ 0 (x:E)
  have h := compareShapeVariation_polynomialOrbit_derivativeWedge d i j hij P
    (fun t => Q t (x:E)) (x:E) (hZero (x:E))
    (fun t => A f (compareShapeVariation_sphereIsometry (Q t) x))
    (A (compareShapeVariation_sphereWedgeObservable d i j G) x) hEvalOrbit hOrbit hC
  exact h.symm

end TuranConvex
