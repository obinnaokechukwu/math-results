module

public import TuranConvex.CompareShapeVariationPolynomialOrbitDerivativeWedge
public import Mathlib.Analysis.InnerProductSpace.PiL2
import TuranConvex.ManuscriptActualPolynomialStarChartHasFDerivAt
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul

open scoped BigOperators

namespace TuranConvex

/-- Derivative of the one literal full finite-body chart, not a sequence
of affine charts with varying admissibility radii. Its coefficient
operators are the actual derivatives of the homogeneous polynomial
fields, so the signed determinant is a genuine polynomial in s. -/
public theorem manuscript_actual_finite_polynomial_star_fderiv
    (d m : ℕ) (P : Fin m → MvPolynomial (Fin d) ℝ) (s : ℝ) :
    let E := EuclideanSpace ℝ (Fin d)
    let p := fun j (x : E) => MvPolynomial.eval x.ofLp (P j)
    let G := fun j => compareShapeVariation_polynomialTangentGradient d (P j)
    let Z := fun j (y : E) =>
      let u := ‖y‖⁻¹ • y
      ‖y‖ • (p j u • u+G j u)
    let X := fun x : E => x+∑ j : Fin m, s^(j.val+1) • (p j x • x+G j x)
    let T := fun y : E => ‖y‖ • X (‖y‖⁻¹ • y)
    ∀ x : E, x ≠ 0 →
      HasFDerivAt T (ContinuousLinearMap.id ℝ E+
        ∑ j : Fin m, s^(j.val+1) • fderiv ℝ (Z j) x) x := by
  classical
  intro E p G Z X T x hx
  have hNorm (y : E) : ‖y‖ • (‖y‖⁻¹ • y) = y := by
    by_cases hy : y=0
    · simp only [hy,smul_zero]
    · exact smul_inv_smul₀ (norm_ne_zero_iff.mpr hy) y
  have hZ (j : Fin m) : HasFDerivAt (Z j) (fderiv ℝ (Z j) x) x := by
    let X₁ := fun y : E => (1+p j y) • y+G j y
    let T₁ := fun y : E => ‖y‖ • X₁ (‖y‖⁻¹ • y)
    have ht : T₁ = fun y : E => y+Z j y := by
      funext y
      let u := ‖y‖⁻¹ • y
      change ‖y‖ • ((1+p j u) • u+G j u) = y+‖y‖ • (p j u • u+G j u)
      simp only [add_smul,one_smul,add_assoc,smul_add]
      rw [show ‖y‖ • u = y from hNorm y]
    have hA : DifferentiableAt ℝ T₁ x := by
      simpa only [T₁,X₁,one_mul,one_smul] using
        (manuscript_actual_polynomial_star_chart_hasFDerivAt d (P j) 1 x hx).differentiableAt
    have hl : T₁-(id : E → E) = Z j := by
      funext y
      change T₁ y-y = Z j y
      rw [ht]
      change y+Z j y-y = Z j y
      rw [add_comm y,add_sub_cancel_right]
    have hd : DifferentiableAt ℝ (T₁-(id : E → E)) x := hA.sub differentiableAt_id
    rw [hl] at hd
    exact hd.hasFDerivAt
  have hSum (u : Finset (Fin m)) : HasFDerivAt
      (fun y : E => ∑ j ∈ u, s^(j.val+1) • Z j y)
      (∑ j ∈ u, s^(j.val+1) • fderiv ℝ (Z j) x) x := by
    induction u using Finset.induction_on with
    | empty => simpa only [Finset.sum_empty] using (hasFDerivAt_const (x := x) (0:E))
    | @insert j u hj hu =>
      let F : E → E := s^(j.val+1) • Z j
      let G' : E → E := fun y => ∑ k ∈ u, s^(k.val+1) • Z k y
      let DF : E →L[ℝ] E := s^(j.val+1) • fderiv ℝ (Z j) x
      let DG : E →L[ℝ] E := ∑ k ∈ u, s^(k.val+1) • fderiv ℝ (Z k) x
      have hF : HasFDerivAt F DF x := (hZ j).const_smul (s^(j.val+1))
      have hG : HasFDerivAt G' DG x := hu
      have hFun : (fun y : E => ∑ k ∈ insert j u, s^(k.val+1) • Z k y) =
          F+G' := by
        funext y
        change (∑ k ∈ insert j u, s^(k.val+1) • Z k y) =
          s^(j.val+1) • Z j y + ∑ k ∈ u, s^(k.val+1) • Z k y
        exact Finset.sum_insert hj
      have hOp : (∑ k ∈ insert j u, s^(k.val+1) • fderiv ℝ (Z k) x) =
          DF+DG := Finset.sum_insert hj
      rw [hFun,hOp]
      exact HasFDerivAt.add hF hG
  have hT : T = fun y : E => y+∑ j : Fin m, s^(j.val+1) • Z j y := by
    funext y
    let u := ‖y‖⁻¹ • y
    change ‖y‖ • (u+∑ j : Fin m, s^(j.val+1) • (p j u • u+G j u)) =
      y+∑ j : Fin m, s^(j.val+1) • (‖y‖ • (p j u • u+G j u))
    rw [smul_add,show ‖y‖ • u=y from hNorm y,Finset.smul_sum]
    apply congrArg (fun q => y+q)
    exact Finset.sum_congr rfl (fun j _ => smul_comm ‖y‖ (s^(j.val+1)) _)
  rw [hT]
  exact (hasFDerivAt_id x).add (hSum Finset.univ)

end TuranConvex
