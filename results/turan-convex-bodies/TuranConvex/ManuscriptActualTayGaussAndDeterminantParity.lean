module

public import TuranConvex.ManuscriptActualTayTangentGradientOdd
public import TuranConvex.ManuscriptActualPolynomialNormalSmooth
import Mathlib.LinearAlgebra.Determinant
import Mathlib.Analysis.Calculus.ContDiff.Operations

open scoped BigOperators ContDiff
open Set Metric

namespace TuranConvex

/-- For the literal polynomial normal deformation the Gauss
map is odd, and its augmented tangent determinant is even.
The augmentation contains the radial projector, which itself
is invariant under changing the sign of the normal. -/
public theorem manuscript_actual_tay_gauss_and_determinant_parity
    (d m : ℕ) (P : Fin m → MvPolynomial (Fin (d+1)) ℝ)
    (he : ∀ j (z : Fin (d+1) → ℝ), MvPolynomial.eval (fun i => -z i) (P j) =
      MvPolynomial.eval z (P j)) :
    let E := EuclideanSpace ℝ (Fin (d+1))
    let p := fun j (x : E) => MvPolynomial.eval x.ofLp (P j)
    let G := fun j => compareShapeVariation_polynomialTangentGradient (d+1) (P j)
    let Y := fun j (x : E) => p j x • x+G j x
    let X := fun (s : ℝ) (x : E) => x+∑ j : Fin m, s^(j.val+1) • Y j x
    let R := fun (w : E) => (innerSL ℝ w).toLinearMap.smulRight w
    let M := fun (s : ℝ) (w : E) =>
      ((fderiv ℝ (X s) w).toLinearMap.comp
        ((LinearMap.id : E →ₗ[ℝ] E)-R w))+R w
    ∀ s w, X s (-w)= -X s w ∧ M s (-w)=M s w := by
  intro E p G Y X R M s w
  have hy (j : Fin m) (x : E) : Y j (-x)= -Y j x := by
    have hp : p j (-x)=p j x := by
      have hZ : (-x).ofLp=(fun i => -x.ofLp i) :=
        (WithLp.ofLp_neg 2 x).trans (by rfl)
      change MvPolynomial.eval (-x).ofLp (P j)=MvPolynomial.eval x.ofLp (P j)
      rw [hZ]
      exact he j x.ofLp
    have hg : G j (-x)= -G j x :=
      manuscript_actual_tay_tangent_gradient_odd (d+1) (P j) (he j) x
    change p j (-x) • (-x)+G j (-x)= -(p j x • x+G j x)
    rw [hp,hg,smul_neg,neg_add]
  have hX (x : E) : X s (-x)= -X s x := by
    simp only [X,hy,smul_neg,Finset.sum_neg_distrib,neg_add]
  let X₁ := fun j (x : E) => (1+p j x) • x+G j x
  have hSubtract (j : Fin m) : X₁ j-(id : E → E)=Y j := by
    funext x
    change (1+p j x) • x+G j x-x=p j x • x+G j x
    rw [add_smul,one_smul,add_assoc,add_comm x,add_sub_cancel_right]
  have hY (j : Fin m) : ContDiff ℝ 1 (Y j) := by
    have h₁ : ContDiff ℝ 1 (X₁ j) := by
      simpa only [X₁,p,G,one_mul,one_smul] using
        manuscript_actual_polynomial_normal_smooth (d+1) (P j) 1 1
    rw [← hSubtract]
    exact ContDiff.sub h₁ contDiff_id
  have hS : ContDiff ℝ 1 (X s) := by
    change ContDiff ℝ 1 (fun x : E => x+∑ j : Fin m,s^(j.val+1) • Y j x)
    apply contDiff_id.add
    apply ContDiff.sum
    intro j _
    have H : ContDiff ℝ 1 ((fun _ : E => s^(j.val+1)) • Y j) :=
      contDiff_const.smul (hY j)
    have hEq : (fun x : E => s^(j.val+1) • Y j x)=
        (fun _ : E => s^(j.val+1)) • Y j := by
      funext x
      exact (Pi.smul_apply _ _ _).symm
    rw [hEq]
    exact H
  have hD := manuscript_tay_odd_fderiv_even (X s) (hS.differentiable one_ne_zero) hX w
  have hR : R (-w)=R w := by
    apply LinearMap.ext
    intro u
    change inner ℝ (-w) u • (-w)=inner ℝ w u • w
    rw [inner_neg_left,neg_smul,smul_neg,neg_neg]
  refine ⟨hX w,?_⟩
  change ((fderiv ℝ (X s) (-w)).toLinearMap.comp
    ((LinearMap.id : E →ₗ[ℝ] E)-R (-w)))+R (-w)=_
  rw [hR,hD]

end TuranConvex
