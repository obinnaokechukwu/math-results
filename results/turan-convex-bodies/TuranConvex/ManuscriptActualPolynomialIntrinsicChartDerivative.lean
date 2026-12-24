module
public import TuranConvex.CompareShapeVariationPolynomialTangentGradientProperties
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Restrict
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Tactic.NormNum

namespace TuranConvex

/-- The genuine intrinsic chart derivative of an actual ambient polynomial
restriction is precisely the projected gradient used in the proof.
This binds a real polynomial reference to the original C¹ data contract. -/
public theorem manuscript_actual_polynomial_intrinsic_chart_derivative
    (d : ℕ) (P : MvPolynomial (Fin d) ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    let E := EuclideanSpace ℝ (Fin d)
    let K := LinearMap.ker ((innerSL ℝ x).toLinearMap)
    HasFDerivAt
      (fun v : K => MvPolynomial.eval ((v:E)+Real.sqrt (1-‖(v:E)‖^2) • x).ofLp P)
      ((innerSL ℝ (compareShapeVariation_polynomialTangentGradient d P x)).comp K.subtypeL) 0 := by
  intro E K
  let p : E → ℝ := fun y => MvPolynomial.eval y.ofLp P
  let L := fderiv ℝ p x
  let g₀ : E := WithLp.toLp 2 (fun k => L (EuclideanSpace.single k 1))
  let g := compareShapeVariation_polynomialTangentGradient d P x
  let chart : K → E := fun v => (v:E)+Real.sqrt (1-‖(v:E)‖^2) • x
  have hSub : HasFDerivAt (fun v:K => (v:E)) K.subtypeL 0 := K.subtypeL.hasFDerivAt
  have hSq : HasFDerivAt (fun v:K => ‖(v:E)‖^2) (0 : K →L[ℝ] ℝ) 0 := by
    simpa using hSub.norm_sq
  have hOne : HasFDerivAt (fun v:K => 1-‖(v:E)‖^2) (0 : K →L[ℝ] ℝ) 0 := by
    simpa only [neg_zero] using hSq.const_sub (1:ℝ)
  have hRoot : HasFDerivAt (fun v:K => Real.sqrt (1-‖(v:E)‖^2))
      (0 : K →L[ℝ] ℝ) 0 := by
    have h := hOne.sqrt (by simp : (1:ℝ)-‖((0:K):E)‖^2 ≠ 0)
    simpa using h
  have hScale : HasFDerivAt (fun v:K => Real.sqrt (1-‖(v:E)‖^2) • x)
      (0 : K →L[ℝ] E) 0 := by
    simpa using hRoot.smul_const x
  have hChart : HasFDerivAt chart K.subtypeL 0 := by
    change HasFDerivAt ((fun v:K => (v:E)) + fun v:K => Real.sqrt (1-‖(v:E)‖^2) • x) K.subtypeL 0
    simpa only [add_zero] using hSub.add hScale
  have hChart0 : chart 0 = x := by simp [chart]
  have hp : DifferentiableAt ℝ p x :=
    (compareShapeVariation_euclideanPolynomial_contDiff d P).differentiable (by decide) x
  have hD : HasFDerivAt p L (chart 0) := by rw [hChart0]; exact hp.hasFDerivAt
  have hComp := hD.comp (0:K) hChart
  have hLin : L.comp K.subtypeL = (innerSL ℝ g).comp K.subtypeL := by
    ext v
    change L (v:E) = inner ℝ g (v:E)
    have hTang : inner ℝ x (v:E) = 0 := v.property
    symm
    change inner ℝ (g₀-inner ℝ g₀ x • x) (v:E) = L (v:E)
    rw [inner_sub_left,real_inner_smul_left,hTang,mul_zero,sub_zero]
    calc
      inner ℝ g₀ (v:E) = ∑ k : Fin d, L (EuclideanSpace.single k 1) * (v:E) k := by
        rw [PiLp.inner_apply]
        simp only [Real.inner_apply,g₀]
      _ = L (∑ k : Fin d, (v:E) k • EuclideanSpace.single k 1) := by
        rw [map_sum]
        apply Finset.sum_congr rfl
        intro k _
        rw [map_smul,smul_eq_mul,mul_comm]
      _ = L (v:E) := by
        have hBasis : (∑ k : Fin d, (v:E) k • EuclideanSpace.single k 1) = (v:E) := by
          simpa only [EuclideanSpace.basisFun_apply,EuclideanSpace.basisFun_repr] using
            (EuclideanSpace.basisFun (Fin d) ℝ).sum_repr (v:E)
        rw [hBasis]
  rw [hLin] at hComp
  exact hComp

end TuranConvex
