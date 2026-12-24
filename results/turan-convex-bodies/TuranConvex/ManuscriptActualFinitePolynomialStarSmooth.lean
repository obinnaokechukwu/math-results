module

public import TuranConvex.CompareShapeVariationPolynomialOrbitDerivativeWedge
public import Mathlib.Analysis.Calculus.ContDiff.Defs
import TuranConvex.ManuscriptActualFinitePolynomialNormalJointSmooth
import TuranConvex.ManuscriptRadialNormAndNormalizationSmooth
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.Basic

open scoped BigOperators ContDiff
namespace TuranConvex

/-- True all-order off-origin smoothness of the actual finite polynomial
star chart. The norm/normalization proof and the finite normal field
proof are used through their small respective interfaces. -/
public theorem manuscript_actual_finite_polynomial_star_smooth
    (d m : ℕ) (P : Fin m → MvPolynomial (Fin d) ℝ) (s : ℝ) (n : ℕ∞ω) :
    let E := EuclideanSpace ℝ (Fin d)
    let p := fun j (x : E) => MvPolynomial.eval x.ofLp (P j)
    let G := fun j => compareShapeVariation_polynomialTangentGradient d (P j)
    let X := fun x : E => x+∑ j : Fin m, s^(j.val+1) • (p j x • x+G j x)
    let T := fun x : E => ‖x‖ • X (‖x‖⁻¹ • x)
    ∀ x : E, x ≠ 0 → ContDiffAt ℝ n T x := by
  intro E p G X T x hx
  let Xj := fun v : ℝ × E => v.2+∑ j : Fin m, v.1^(j.val+1) • (p j v.2 • v.2+G j v.2)
  let L : E →L[ℝ] ℝ × E := (0:E →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ E)
  have hIn : ContDiff ℝ n (fun y : E => (s,y)) := by
    have hEq : (fun y : E => ((s:ℝ),(0:E))+L y)=(fun y => (s,y)) := by
      funext y
      change (s+0,(0:E)+y)=(s,y)
      rw [add_zero,zero_add]
    rw [← hEq]
    exact contDiff_const.add L.contDiff
  have hXj : ContDiff ℝ n Xj := manuscript_actual_finite_polynomial_normal_joint_smooth d m P n
  have hX : ContDiff ℝ n X := hXj.comp hIn
  obtain ⟨hR,hU⟩ := manuscript_radial_norm_and_normalization_smooth n x hx
  have hC : ContDiffAt ℝ n (fun y : E => X (‖y‖⁻¹ • y)) x := hX.contDiffAt.comp x hU
  exact hR.smul hC

end TuranConvex
