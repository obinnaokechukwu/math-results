module
public import TuranConvex.ActualPolynomialWedgeLinearity
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Tactic.Abel

namespace TuranConvex

/-- Actual tangent gradient is additive on ambient polynomials,
including the radial projection. This is the finite decomposition
linearity used for the original geometric bilinear Q. -/
public theorem actual_polynomial_tangent_gradient_add
    (d : ℕ) (P Q : MvPolynomial (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    compareShapeVariation_polynomialTangentGradient d (P+Q) x=
      compareShapeVariation_polynomialTangentGradient d P x+
      compareShapeVariation_polynomialTangentGradient d Q x := by
  let E := EuclideanSpace ℝ (Fin d)
  let f := fun (p:MvPolynomial (Fin d) ℝ) (y:E)=>MvPolynomial.eval y.ofLp p
  let L := fun p=>fderiv ℝ (f p) x
  let g := fun p:E × MvPolynomial (Fin d) ℝ=>WithLp.toLp 2
    (fun k:Fin d=>L p.2 (EuclideanSpace.single k 1))
  have hDiff (p:MvPolynomial (Fin d) ℝ) : DifferentiableAt ℝ (f p) x :=
    ((compareShapeVariation_euclideanPolynomial_contDiff d p).differentiable (by decide)) x
  have hAdd : L (P+Q)=L P+L Q := by
    have he : f (P+Q)=fun y=>f P y+f Q y := funext (fun y=>map_add (MvPolynomial.eval y.ofLp) P Q)
    dsimp only [L]
    rw [he]
    exact fderiv_add (hDiff P) (hDiff Q)
  have hG : g (x,P+Q)=g (x,P)+g (x,Q) := by
    apply PiLp.ext
    intro k
    change L (P+Q) (EuclideanSpace.single k 1)=
      L P (EuclideanSpace.single k 1)+L Q (EuclideanSpace.single k 1)
    rw [hAdd]
    rfl
  change g (x,P+Q)-inner ℝ (g (x,P+Q)) x•x=
    (g (x,P)-inner ℝ (g (x,P)) x•x)+(g (x,Q)-inner ℝ (g (x,Q)) x•x)
  rw [hG,inner_add_left,add_smul]
  abel

end TuranConvex
