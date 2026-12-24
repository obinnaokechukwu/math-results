module
public import TuranConvex.CompareShapeVariationPolynomialOrbitDerivativeWedge
public import Mathlib.Analysis.Calculus.FDeriv.Basic
import TuranConvex.ManuscriptActualPolynomialNormalDerivative
import Mathlib.Analysis.Calculus.FDeriv.Mul

namespace TuranConvex

/-- The literal polynomial normal map has its actual ambient
Fréchet derivative at every point. This first-order assertion needs
only the checked smooth gradient at order one, not an all-orders chart. -/
public theorem manuscript_actual_polynomial_normal_hasFDerivAt
    (d : ℕ) (P : MvPolynomial (Fin d) ℝ) (s : ℝ) :
    let E := EuclideanSpace ℝ (Fin d)
    let p := fun x : E => MvPolynomial.eval x.ofLp P
    let G := compareShapeVariation_polynomialTangentGradient d P
    let X := fun x : E => (1+s*p x) • x+s • G x
    ∀ x : E, HasFDerivAt X (fderiv ℝ X x) x := by
  intro E p G X x
  let g := fun y : E => WithLp.toLp 2 (fun i => fderiv ℝ p y (EuclideanSpace.single i 1))
  have hg : DifferentiableAt ℝ g x :=
    ((manuscript_actual_polynomial_normal_derivative d P 1).1.differentiable one_ne_zero) x
  have hp : DifferentiableAt ℝ p x :=
    ((compareShapeVariation_euclideanPolynomial_contDiff d P).differentiable one_ne_zero) x
  have hi : DifferentiableAt ℝ (id : E → E) x := differentiableAt_id
  have hG : DifferentiableAt ℝ G x := hg.sub ((hg.inner ℝ hi).smul hi)
  have hh : DifferentiableAt ℝ (fun y : E => 1+s*p y) x := (hp.const_mul s).const_add 1
  have hX : DifferentiableAt ℝ X x := (hh.smul hi).add (hG.const_smul s)
  exact hX.hasFDerivAt

end TuranConvex
