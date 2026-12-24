module
public import TuranConvex.CompareShapeVariationPolynomialOrbitDerivativeWedge
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.LinearMap
import ManuscriptActualPolynomialAmbientQuadraticRemainder
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations

open scoped ContDiff

namespace TuranConvex

/-- All-order ambient smoothness of the literal polynomial Gauss map,
proved using coordinate derivatives and bilinear inner application.
This standalone smoothness result imports no star-chart inverse,
Jacobian, or concrete polynomial derivative proof. -/
public theorem manuscript_actual_polynomial_normal_smooth
    (d : ℕ) (P : MvPolynomial (Fin d) ℝ) (s : ℝ) (n : ℕ∞ω) :
    let E := EuclideanSpace ℝ (Fin d)
    let p := fun x : E => MvPolynomial.eval x.ofLp P
    let X := fun x : E => (1+s*p x) • x+s • compareShapeVariation_polynomialTangentGradient d P x
    ContDiff ℝ n X := by
  intro E p X
  let g := fun y : E => WithLp.toLp 2 (fun i => fderiv ℝ p y (EuclideanSpace.single i 1))
  let G := compareShapeVariation_polynomialTangentGradient d P
  have hD : ContDiff ℝ n (fderiv ℝ p) :=
    (manuscript_actual_polynomial_ambient_smooth d P (n+1)).fderiv_right le_rfl
  have hPi : ContDiff ℝ n (fun (x : E) (i : Fin d) =>
      fderiv ℝ p x (EuclideanSpace.single i 1)) :=
    contDiff_pi.mpr fun i => hD.clm_apply contDiff_const
  let L : (Fin d → ℝ) →L[ℝ] E :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)).symm.toContinuousLinearMap
  have hg : ContDiff ℝ n g := L.contDiff.comp hPi
  let J : E →L[ℝ] E →L[ℝ] ℝ := innerSL ℝ
  have hJ : ContDiff ℝ n (fun x : E => J (g x)) := J.contDiff.comp hg
  have hpJ : ContDiff ℝ n (fun x : E => inner ℝ (g x) x) := hJ.clm_apply contDiff_id
  have hG : ContDiff ℝ n G := hg.sub (hpJ.smul contDiff_id)
  have hp : ContDiff ℝ n p := manuscript_actual_polynomial_ambient_smooth d P n
  have hh : ContDiff ℝ n (fun x : E => 1+s*p x) :=
    contDiff_const.add (contDiff_const.mul hp)
  exact (hh.smul contDiff_id).add (hG.const_smul s)

end TuranConvex
