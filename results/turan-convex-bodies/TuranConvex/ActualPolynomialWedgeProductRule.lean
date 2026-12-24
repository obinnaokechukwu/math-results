module
public import TuranConvex.ActualPolynomialWedgeLinearity
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Tactic.Ring

namespace TuranConvex

/-- Leibniz rule of the genuine polynomial tangent rotation wedge.
The radial projection cancels, so the actual ambient product derivative
gives the intrinsic rule. -/
public theorem actual_polynomial_wedge_product_rule
    (d : ℕ) (i j : Fin d) (P Q : MvPolynomial (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    actual_polynomial_wedge d i j (P*Q) x =
      MvPolynomial.eval x.ofLp P*actual_polynomial_wedge d i j Q x+
      MvPolynomial.eval x.ofLp Q*actual_polynomial_wedge d i j P x := by
  let E := EuclideanSpace ℝ (Fin d)
  let f := fun (p:MvPolynomial (Fin d) ℝ) (y:E)=>MvPolynomial.eval y.ofLp p
  let L := fun p=>fderiv ℝ (f p) x
  have hDiff (p:MvPolynomial (Fin d) ℝ) : DifferentiableAt ℝ (f p) x :=
    ((compareShapeVariation_euclideanPolynomial_contDiff d p).differentiable (by decide)) x
  have hW (p:MvPolynomial (Fin d) ℝ) : actual_polynomial_wedge d i j p x =
      x j*(L p) (EuclideanSpace.single i 1)-x i*(L p) (EuclideanSpace.single j 1) := by
    let g₀ : E := WithLp.toLp 2 (fun k=>L p (EuclideanSpace.single k 1))
    have hg : compareShapeVariation_polynomialTangentGradient d p x=g₀-inner ℝ g₀ x•x := rfl
    unfold actual_polynomial_wedge
    rw [hg]
    change x j*((L p) (EuclideanSpace.single i 1)-inner ℝ g₀ x*x i) -
      x i*((L p) (EuclideanSpace.single j 1)-inner ℝ g₀ x*x j)=_
    ring
  have hMul : L (P*Q)=f P x•L Q+f Q x•L P := by
    have he : f (P*Q)=fun y=>f P y*f Q y := funext (fun y=>map_mul (MvPolynomial.eval y.ofLp) P Q)
    dsimp only [L]
    rw [he]
    exact fderiv_mul (hDiff P) (hDiff Q)
  rw [hW (P*Q),hW P,hW Q,hMul]
  change x j*(f P x*(L Q) (EuclideanSpace.single i 1)+f Q x*(L P) (EuclideanSpace.single i 1))-
    x i*(f P x*(L Q) (EuclideanSpace.single j 1)+f Q x*(L P) (EuclideanSpace.single j 1))=
      f P x*(x j*(L Q) (EuclideanSpace.single i 1)-x i*(L Q) (EuclideanSpace.single j 1))+
      f Q x*(x j*(L P) (EuclideanSpace.single i 1)-x i*(L P) (EuclideanSpace.single j 1))
  ring

end TuranConvex
