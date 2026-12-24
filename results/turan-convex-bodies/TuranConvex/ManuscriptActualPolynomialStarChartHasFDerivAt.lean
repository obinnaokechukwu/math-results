module
public import TuranConvex.CompareShapeVariationPolynomialOrbitDerivativeWedge
public import TuranConvex.ManuscriptStarHomogeneousChartABI
import TuranConvex.ManuscriptActualPolynomialNormalHasFDerivAt

namespace TuranConvex

/-- Actual derivative of the literal homogeneous polynomial star map.
The derivative operator has a separately checked pointwise evaluation;
opaque packaging avoids importing the implementation of the radial
normalization differential. -/
public theorem manuscript_actual_polynomial_star_chart_hasFDerivAt
    (d : ℕ) (P : MvPolynomial (Fin d) ℝ) (s : ℝ) :
    let E := EuclideanSpace ℝ (Fin d)
    let p := fun x : E => MvPolynomial.eval x.ofLp P
    let X := fun x : E => (1+s*p x) • x+s • compareShapeVariation_polynomialTangentGradient d P x
    ∀ x : E, x ≠ 0 →
      HasFDerivAt (fun y : E => ‖y‖ • X (‖y‖⁻¹ • y))
        (manuscriptStarHomogeneousDifferential X x (fderiv ℝ X (‖x‖⁻¹ • x))) x := by
  intro E p X x hx
  let u := ‖x‖⁻¹ • x
  have hX : HasFDerivAt X (fderiv ℝ X u) u :=
    manuscript_actual_polynomial_normal_hasFDerivAt d P s u
  exact manuscript_star_homogeneous_map_hasFDerivAt X x hx (fderiv ℝ X u) hX

end TuranConvex
