module

public import TuranConvex.CompareShapeVariationPolynomialOrbitDerivativeWedge
public import TuranConvex.ManuscriptStarHomogeneousChartABI
public import Mathlib.Topology.Algebra.Module.Determinant
public import Mathlib.Analysis.InnerProductSpace.LinearMap
import TuranConvex.ManuscriptActualPolynomialSupportFamily
import TuranConvex.ManuscriptActualFinitePolynomialNormalCoercivity
import TuranConvex.ManuscriptRadialTangentStarDet

open Set Metric
open scoped BigOperators
namespace TuranConvex

/-- Exact actual boundary determinant at true unit normal. The
tangential matrix is extended by the identity in the normal direction
before taking the ambient determinant, so it is the original det M
rather than a rational coefficient with a spurious angular divisor. -/
public theorem manuscript_actual_finite_polynomial_boundary_tangent_determinant
    (d m : ℕ) (P : Fin m → MvPolynomial (Fin (d+1)) ℝ)
    (he : ∀ j (z : Fin (d+1) → ℝ), MvPolynomial.eval (fun i => -z i) (P j) = MvPolynomial.eval z (P j)) :
    let E := EuclideanSpace ℝ (Fin (d+1))
    let S := sphere (0:E) 1
    let p := fun j (x : E) => MvPolynomial.eval x.ofLp (P j)
    let G := fun j => compareShapeVariation_polynomialTangentGradient (d+1) (P j)
    let h := fun (s : ℝ) (x : E) => 1+∑ j : Fin m, s^(j.val+1)*p j x
    let X := fun (s : ℝ) (x : E) => x+∑ j : Fin m, s^(j.val+1) • (p j x • x+G j x)
    ∃ δ>0, ∀ s : ℝ, |s|<δ → ∀ w : S,
      let n := (innerSL ℝ w.val).toLinearMap
      let tangentProj := (LinearMap.id : E →ₗ[ℝ] E)-n.smulRight w.val
      let L := fderiv ℝ (X s) w.val
      let A := manuscriptStarHomogeneousDifferential (X s) w.val
        (fderiv ℝ (X s) (‖w.val‖⁻¹ • w.val))
      let M := (L.toLinearMap.comp tangentProj)+n.smulRight w.val
      (0<h s w.val) ∧ A.det=h s w.val*M.det ∧ A.det/h s w.val=M.det := by
  intro E S p G h X
  obtain ⟨δB,hδB,hBody⟩ := manuscript_actual_polynomial_support_family (d+1) m P he
  obtain ⟨δD,hδD,hDiff⟩ := manuscript_actual_finite_polynomial_normal_coercivity d m P
  refine ⟨min δB δD,lt_min hδB hδD,?_⟩
  intro s hs w n tangentProj L A M
  obtain ⟨_,_,_,_,hHalf,_,hAtt,_,_⟩ := hBody s (hs.trans_le (min_le_left _ _))
  have hw : ‖w.val‖=1 := mem_sphere_zero_iff_norm.mp w.property
  have hHalfPoint : (1/2:ℝ) • w.val ∈ closedBall (0:E) (1/2) := by
    rw [mem_closedBall_zero_iff,norm_smul,Real.norm_eq_abs,
      abs_of_pos (show (0:ℝ)<1/2 from div_pos zero_lt_one zero_lt_two),hw,mul_one]
  have hLo := hHalf hHalfPoint w
  rw [real_inner_smul_left,real_inner_self_eq_norm_sq,hw,one_pow,mul_one] at hLo
  have hPos : 0<h s w.val := (div_pos zero_lt_one zero_lt_two).trans_le hLo
  have hn : n w.val=1 := by
    change inner ℝ w.val w.val=1
    rw [real_inner_self_eq_norm_sq,hw,one_pow]
  have hAtt' : n (X s w.val)=h s w.val :=
    (real_inner_comm _ _).trans (hAtt w).2.1
  obtain ⟨hDX,hRow,_⟩ := hDiff s (hs.trans_le (min_le_right _ _)) w.val hw
  have hTan (v : E) (hv : n v=0) : n (L.toLinearMap v)=0 := by
    change n ((fderiv ℝ (X s) w.val) v)=0
    have hEval := congrArg (fun D : E →L[ℝ] E => n (D v)) hDX.fderiv
    exact hEval.trans (hRow v hv)
  have hw₀ : ‖w.val‖⁻¹ • w.val=w.val := by rw [hw,inv_one,one_smul]
  have hA : A.toLinearMap=L.toLinearMap.comp tangentProj+n.smulRight (X s w.val) := by
    apply LinearMap.ext
    intro v
    change A v=L (v-n v • w.val)+n v • X s w.val
    rw [show A v=fderiv ℝ (X s) (‖w.val‖⁻¹ • w.val)
      (v-inner ℝ (‖w.val‖⁻¹ • w.val) v • (‖w.val‖⁻¹ • w.val)) +
      inner ℝ (‖w.val‖⁻¹ • w.val) v • X s (‖w.val‖⁻¹ • w.val) from
        manuscript_star_homogeneous_differential_apply (X s) w.val _ v,hw₀]
    rfl
  have hDet : A.det=h s w.val*M.det := by
    change A.toLinearMap.det=h s w.val*M.det
    rw [hA,manuscript_radial_tangent_star_det n w.val (X s w.val) hn L.toLinearMap hTan,hAtt']
  exact ⟨hPos,hDet,(div_eq_iff hPos.ne').mpr (by rw [hDet,mul_comm])⟩

end TuranConvex
