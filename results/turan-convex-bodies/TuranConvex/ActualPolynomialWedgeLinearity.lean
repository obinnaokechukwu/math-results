module
public import TuranConvex.CompareShapeVariationPolynomialOrbitDerivativeWedge
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Tactic.Ring

namespace TuranConvex

@[expose] public noncomputable def actual_polynomial_wedge
    (d : ℕ) (i j : Fin d) (P : MvPolynomial (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  let G := compareShapeVariation_polynomialTangentGradient d P x
  x j*G i-x i*G j

/-- The projected radial component cancels exactly from the rotational
wedge; the resulting ambient directional coordinates are genuinely
linear in the polynomial. -/
public theorem actual_polynomial_wedge_linearity
    (d : ℕ) (i j : Fin d) (P Q : MvPolynomial (Fin d) ℝ)
    (a : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    actual_polynomial_wedge d i j (P+Q) x =
      actual_polynomial_wedge d i j P x+actual_polynomial_wedge d i j Q x ∧
    actual_polynomial_wedge d i j (P-Q) x =
      actual_polynomial_wedge d i j P x-actual_polynomial_wedge d i j Q x ∧
    actual_polynomial_wedge d i j (MvPolynomial.C a*P) x =
      a*actual_polynomial_wedge d i j P x := by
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
  have hAdd : L (P+Q)=L P+L Q := by
    have he : f (P+Q)=fun y=>f P y+f Q y := funext (fun y=>map_add (MvPolynomial.eval y.ofLp) P Q)
    dsimp only [L]
    rw [he]
    exact fderiv_add (hDiff P) (hDiff Q)
  have hSub : L (P-Q)=L P-L Q := by
    have he : f (P-Q)=fun y=>f P y-f Q y := funext (fun y=>map_sub (MvPolynomial.eval y.ofLp) P Q)
    dsimp only [L]
    rw [he]
    exact fderiv_sub (hDiff P) (hDiff Q)
  have hMul : L (MvPolynomial.C a*P)=a•L P := by
    have he : f (MvPolynomial.C a*P)=fun y=>a*f P y := by
      funext y
      dsimp only [f]
      rw [map_mul,MvPolynomial.eval_C]
    dsimp only [L]
    rw [he,fderiv_const_mul (hDiff P) a]
  refine ⟨?_,?_,?_⟩
  · rw [hW (P+Q),hW P,hW Q,hAdd]
    change x j*((L P) (EuclideanSpace.single i 1)+(L Q) (EuclideanSpace.single i 1))-
      x i*((L P) (EuclideanSpace.single j 1)+(L Q) (EuclideanSpace.single j 1))=_
    ring
  · rw [hW (P-Q),hW P,hW Q,hSub]
    change x j*((L P) (EuclideanSpace.single i 1)-(L Q) (EuclideanSpace.single i 1))-
      x i*((L P) (EuclideanSpace.single j 1)-(L Q) (EuclideanSpace.single j 1))=_
    ring
  · rw [hW (MvPolynomial.C a*P),hW P,hMul]
    change x j*(a*(L P) (EuclideanSpace.single i 1))-
      x i*(a*(L P) (EuclideanSpace.single j 1))=_
    ring

end TuranConvex
