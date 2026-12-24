module
public import TuranConvex.CompareShapeVariationEuclideanPolynomialContDiff
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import TuranConvex.CompareShapeVariationRationalPlaneZeroWedge

public section
open scoped BigOperators

namespace TuranConvex

/-- The actual ambient polynomial gradient, projected into the sphere tangent
plane at the evaluation point. -/
@[expose] noncomputable def compareShapeVariation_polynomialTangentGradient
    (d : ℕ) (P : MvPolynomial (Fin d) ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  let E := EuclideanSpace ℝ (Fin d)
  let L := fderiv ℝ (fun y : E => MvPolynomial.eval y.ofLp P) x
  let g : E := WithLp.toLp 2 (fun i => L (EuclideanSpace.single i 1))
  g - inner ℝ g x • x

/-- Compare the genuine derivative of the same scalar orbit with its
polynomial restriction's independently computed derivative. -/
theorem compareShapeVariation_polynomialOrbit_derivativeWedge
    (d : ℕ) (i j : Fin d) (hij : i ≠ j) (P : MvPolynomial (Fin d) ℝ)
    (c : ℝ → EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin d))
    (hx : c 0 = x) (A : ℝ → ℝ) (a : ℝ)
    (hA : ∀ t, A t = MvPolynomial.eval (c t).ofLp P)
    (hDeriv : HasDerivAt A a 0)
    (hc : let t : ℝ := 0
          let D := 4 + t ^ 2
          let u := (((-(2 * t)) * D - (4 - t ^ 2) * (2 * t)) / D ^ 2)
          let v := ((4 * D - (t * 4) * (2 * t)) / D ^ 2)
          let V (k : Fin d) :=
            if k = i then u * x i + v * x j else
              if k = j then u * x j - v * x i else 0
          HasDerivAt c (WithLp.toLp 2 V) 0) :
    let g := compareShapeVariation_polynomialTangentGradient d P x
    a = x j * g i - x i * g j := by
  let E := EuclideanSpace ℝ (Fin d)
  let p : E → ℝ := fun y => MvPolynomial.eval y.ofLp P
  let t : ℝ := 0
  let D := 4 + t ^ 2
  let u := (((-(2 * t)) * D - (4 - t ^ 2) * (2 * t)) / D ^ 2)
  let v := ((4 * D - (t * 4) * (2 * t)) / D ^ 2)
  let V : E := WithLp.toLp 2 (fun k =>
    if k = i then u * x i + v * x j else if k = j then u * x j - v * x i else 0)
  let L := fderiv ℝ p x
  let g₀ : E := WithLp.toLp 2 (fun k => L (EuclideanSpace.single k 1))
  let g := compareShapeVariation_polynomialTangentGradient d P x
  have hc' : HasDerivAt c V 0 := hc
  have hp : ContDiff ℝ 1 p := compareShapeVariation_euclideanPolynomial_contDiff d P
  have hpD : HasFDerivAt p (fderiv ℝ p x) (c 0) := by
    rw [hx]
    exact ((hp.differentiable (by decide)) x).hasFDerivAt
  have hComp : HasDerivAt (fun s => p (c s)) ((fderiv ℝ p x) V) 0 :=
    HasFDerivAt.comp_hasDerivAt 0 hpD hc'
  have heq : A = (fun s => p (c s)) := funext hA
  rw [← heq] at hComp
  have h0 : inner ℝ x V = 0 := by
    rw [compareShapeVariation_rationalPlaneVelocity_zeroInner d i j hij x x, mul_comm (x j) (x i), sub_self]
  have hG : inner ℝ g V = (fderiv ℝ p x) V := by
    change inner ℝ (g₀ - inner ℝ g₀ x • x) V = _
    rw [inner_sub_left, real_inner_smul_left, h0, mul_zero, sub_zero]
    calc
      inner ℝ g₀ V = ∑ k : Fin d, L (EuclideanSpace.single k 1) * V k := by
        rw [PiLp.inner_apply]
        simp only [Real.inner_apply, g₀]
      _ = L (∑ k : Fin d, V k • EuclideanSpace.single k 1) := by
        rw [map_sum]
        apply Finset.sum_congr rfl
        intro k _
        rw [map_smul, smul_eq_mul, mul_comm]
      _ = L V := by
        have hBasis : (∑ k : Fin d, V k • EuclideanSpace.single k 1) = V := by
          simpa only [EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_repr] using
            (EuclideanSpace.basisFun (Fin d) ℝ).sum_repr V
        rw [hBasis]
  calc
    a = (fderiv ℝ p x) V := hDeriv.unique hComp
    _ = inner ℝ g V := hG.symm
    _ = _ := compareShapeVariation_rationalPlaneVelocity_zeroInner d i j hij x g

end TuranConvex
