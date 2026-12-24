module

public import TuranConvex.CompareShapeVariationPolynomialOrbitDerivativeWedge
public import Mathlib.Analysis.Calculus.ContDiff.Defs
import TuranConvex.ManuscriptActualPolynomialNormalSmooth
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.Basic

open scoped BigOperators ContDiff
namespace TuranConvex

/-- The actual finite support normal field is jointly smooth in the
deformation and ambient normal coordinates. The summands are the
genuine fixed polynomial Gauss fields, not generic smooth data. -/
public theorem manuscript_actual_finite_polynomial_normal_joint_smooth
    (d m : ℕ) (P : Fin m → MvPolynomial (Fin d) ℝ) (n : ℕ∞ω) :
    let E := EuclideanSpace ℝ (Fin d)
    let p := fun j (x : E) => MvPolynomial.eval x.ofLp (P j)
    let G := fun j => compareShapeVariation_polynomialTangentGradient d (P j)
    let Y := fun j (x : E) => p j x • x+G j x
    let X := fun v : ℝ × E => v.2+∑ j : Fin m, v.1^(j.val+1) • Y j v.2
    ContDiff ℝ n X := by
  classical
  intro E p G Y X
  let X₁ := fun j (x : E) => (1+p j x) • x+G j x
  have hY (j : Fin m) : ContDiff ℝ n (Y j) := by
    have eq : X₁ j-(id : E → E)=Y j := by
      funext x
      change (1+p j x) • x+G j x-x=p j x • x+G j x
      rw [add_smul,one_smul,add_assoc,add_comm x,add_sub_cancel_right]
    have h₁ : ContDiff ℝ n (X₁ j) := by
      simpa only [X₁,p,G,one_mul,one_smul] using
        manuscript_actual_polynomial_normal_smooth d (P j) 1 n
    rw [← eq]
    exact h₁.sub contDiff_id
  have hSum (u : Finset (Fin m)) :
      ContDiff ℝ n (fun v : ℝ × E => ∑ j ∈ u, v.1^(j.val+1) • Y j v.2) := by
    induction u using Finset.induction_on with
    | empty => simpa only [Finset.sum_empty] using
        (contDiff_const : ContDiff ℝ n (fun _ : ℝ × E => (0:E)))
    | @insert j u hj ih =>
      have hJ : ContDiff ℝ n (fun v : ℝ × E => v.1^(j.val+1) • Y j v.2) :=
        ((contDiff_fst : ContDiff ℝ n (fun v : ℝ × E => v.1)).pow (j.val+1)).smul
          ((hY j).comp (contDiff_snd : ContDiff ℝ n (fun v : ℝ × E => v.2)))
      have hInsert :
          (fun v : ℝ × E => ∑ i ∈ insert j u, v.1^(i.val+1) • Y i v.2) =
          (fun v : ℝ × E => v.1^(j.val+1) • Y j v.2) +
            (fun v : ℝ × E => ∑ i ∈ u, v.1^(i.val+1) • Y i v.2) := by
        funext v
        change (∑ i ∈ insert j u, v.1^(i.val+1) • Y i v.2) =
          v.1^(j.val+1) • Y j v.2 + ∑ i ∈ u, v.1^(i.val+1) • Y i v.2
        exact Finset.sum_insert hj
      rw [hInsert]
      exact hJ.add ih
  exact contDiff_snd.add (hSum Finset.univ)

end TuranConvex
