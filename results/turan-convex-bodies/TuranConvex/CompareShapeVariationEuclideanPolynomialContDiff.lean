module
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.ContDiff.Operations

public section
namespace TuranConvex

/-- The actual multivariate polynomial in the literal Euclidean coordinates
has a continuously differentiable ambient extension. -/
theorem compareShapeVariation_euclideanPolynomial_contDiff
    (d : ℕ) (P : MvPolynomial (Fin d) ℝ) :
    ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin d) => MvPolynomial.eval x.ofLp P) := by
  let E := EuclideanSpace ℝ (Fin d)
  have hcoord (i : Fin d) : ContDiff ℝ 1 (fun x : E => x i) := by
    have h : ContDiff ℝ 1 (EuclideanSpace.proj i : E →L[ℝ] ℝ) :=
      (EuclideanSpace.proj i : E →L[ℝ] ℝ).contDiff
    rw [EuclideanSpace.coe_proj] at h
    exact h
  induction P using MvPolynomial.induction_on with
  | C r =>
    simpa only [MvPolynomial.eval_C] using
      (contDiff_const : ContDiff ℝ 1 (fun _ : E => r))
  | add P R hP hR =>
    have heq : (fun x : E => MvPolynomial.eval x.ofLp (P + R)) =
        ((fun x : E => MvPolynomial.eval x.ofLp P) +
          (fun x : E => MvPolynomial.eval x.ofLp R)) := by
      funext x
      simp only [map_add, Pi.add_apply]
    rw [heq]
    exact hP.add hR
  | mul_X P i hP =>
    have heq : (fun x : E => MvPolynomial.eval x.ofLp (P * MvPolynomial.X i)) =
        ((fun x : E => MvPolynomial.eval x.ofLp P) * (fun x : E => x i)) := by
      funext x
      simp only [map_mul, MvPolynomial.eval_X, Pi.mul_apply]
    rw [heq]
    exact hP.mul (hcoord i)

end TuranConvex
