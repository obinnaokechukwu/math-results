module
public import TuranConvex.CompareShapeVariationPolynomialOrbitDerivativeWedge
public import Mathlib.Analysis.Calculus.FDeriv.Defs
import TuranConvex.ManuscriptActualPolynomialNormalDerivative
import Mathlib.Analysis.InnerProductSpace.Basic

namespace TuranConvex

/-- The same polynomial normal map that generates the star chart has
its exact support height, and its derivative preserves the true tangent
kernel at every unit normal. No positivity or invertibility is assumed. -/
public theorem manuscript_actual_polynomial_normal_tangent_rows
    (d : ℕ) (P : MvPolynomial (Fin d) ℝ) (s : ℝ) :
    let E := EuclideanSpace ℝ (Fin d)
    let p := fun x : E => MvPolynomial.eval x.ofLp P
    let G := compareShapeVariation_polynomialTangentGradient d P
    let X := fun x : E => (1+s*p x) • x+s • G x
    ∀ θ : E, ‖θ‖ = 1 →
      inner ℝ θ (X θ) = 1+s*p θ ∧
      (∀ v : E, inner ℝ θ v = 0 → inner ℝ θ (fderiv ℝ X θ v) = 0) := by
  intro E p G X θ hθ
  let g := fun x : E => WithLp.toLp 2 (fun i => fderiv ℝ p x (EuclideanSpace.single i 1))
  have hself : inner ℝ θ θ = 1 := by rw [real_inner_self_eq_norm_sq,hθ,one_pow]
  have hProj (v : E) : inner ℝ θ (v-(inner ℝ v θ) • θ) = 0 := by
    rw [inner_sub_right,real_inner_smul_right,hself,mul_one,real_inner_comm v θ,sub_self]
  constructor
  · have hG : inner ℝ θ (G θ) = 0 := hProj (g θ)
    change inner ℝ θ ((1+s*p θ) • θ+s • G θ) = _
    simp only [inner_add_right,real_inner_smul_right,hself,hG,mul_one,mul_zero,add_zero]
  · intro v hv
    let w := fderiv ℝ g θ v
    have hAct : fderiv ℝ X θ v = (1+s*(p θ-inner ℝ (g θ) θ)) • v +
        s • (w-(inner ℝ w θ) • θ) :=
      (manuscript_actual_polynomial_normal_derivative d P 1).2 s θ v
    rw [hAct,inner_add_right,real_inner_smul_right,real_inner_smul_right,hv,hProj,
      mul_zero,mul_zero,add_zero]

end TuranConvex
