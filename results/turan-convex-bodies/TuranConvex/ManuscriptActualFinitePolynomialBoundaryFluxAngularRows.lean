module

public import TuranConvex.ManuscriptStarHomogeneousChartABI
public import TuranConvex.CompareShapeVariationPolynomialOrbitDerivativeWedge
public import Mathlib.Topology.Algebra.Module.Determinant
import TuranConvex.ManuscriptActualPolynomialSupportFamily
import TuranConvex.ManuscriptActualFinitePolynomialStarDeterminantPositive
import TuranConvex.ManuscriptActualFinitePolynomialNormalJointSmooth
import Mathlib.Tactic.NormNum

open Set Metric
open scoped BigOperators
namespace TuranConvex

/-- Actual angular determinant, normalized phase, and weighted boundary
amplitude of the original full polynomial family are continuous on its
common signed interval. -/
public theorem manuscript_actual_finite_polynomial_boundary_flux_angular_rows
    (d m : ℕ) (P : Fin m → MvPolynomial (Fin (d+1)) ℝ)
    (he : ∀ j (z : Fin (d+1) → ℝ), MvPolynomial.eval (fun i => -z i) (P j) = MvPolynomial.eval z (P j)) :
    let E := EuclideanSpace ℝ (Fin (d+1))
    let S := sphere (0:E) 1
    let p := fun j (x : E) => MvPolynomial.eval x.ofLp (P j)
    let G := fun j => compareShapeVariation_polynomialTangentGradient (d+1) (P j)
    let Y := fun j (x : E) => p j x • x+G j x
    let h := fun (s : ℝ) (x : E) => 1+∑ j : Fin m, s^(j.val+1)*p j x
    let X := fun (s : ℝ) (x : E) => x+∑ j : Fin m, s^(j.val+1) • Y j x
    let A := fun (s : ℝ) (x : E) =>
      manuscriptStarHomogeneousDifferential (X s) x (fderiv ℝ (X s) (‖x‖⁻¹ • x))
    ∃ δ>0, ∀ s : ℝ, |s|<δ → ∀ (θ:S) (t : ℝ),
      let κ := fun w : S => (-t/h s θ.val)*inner ℝ θ.val (X s w.val)
      let M := fun w : S => (A s w.val).det
      let B := fun w : S => M w*((h s w.val)⁻¹*inner ℝ w.val θ.val)
      Continuous M ∧ Continuous B ∧ Continuous κ := by
  intro E S p G Y h X A
  obtain ⟨δ₂,hδ₂,hBody⟩ := manuscript_actual_polynomial_support_family (d+1) m P he
  obtain ⟨δ₃,hδ₃,hDet⟩ := manuscript_actual_finite_polynomial_star_determinant_positive d m P he
  let δ := min δ₂ δ₃
  refine ⟨δ,lt_min hδ₂ hδ₃,?_⟩
  intro s hs θ t κ M B
  have hs₂ := hs.trans_le (min_le_left δ₂ δ₃)
  have hs₃ := hs.trans_le (min_le_right δ₂ δ₃)
  obtain ⟨_,_,_,_,hHalf,_,_,_,_⟩ := hBody s hs₂
  have hh (w : S) : 0<h s w.val := by
    have hw : ‖w.val‖=1 := mem_sphere_zero_iff_norm.mp w.property
    have hIn := hHalf (show (1/2:ℝ) • w.val∈closedBall (0:E) (1/2:ℝ) by
      rw [mem_closedBall_zero_iff,norm_smul,Real.norm_eq_abs,
        abs_of_pos (by norm_num : (0:ℝ)<1/2),hw,mul_one])
    have hl := hIn w
    rw [real_inner_smul_left,real_inner_self_eq_norm_sq,hw,one_pow,mul_one] at hl
    exact (show (0:ℝ)<1/2 by norm_num).trans_le hl
  have hX : Continuous (X s) :=
    (manuscript_actual_finite_polynomial_normal_joint_smooth (d+1) m P 0).continuous.comp
      (continuous_const.prodMk continuous_id)
  have hMc : Continuous M := ContinuousLinearMap.continuous_det.comp (hDet s hs₃).1
  have hHc : Continuous (fun w : S => h s w.val) :=
    continuous_const.add (continuous_finsetSum _ (fun j _ => continuous_const.mul
      ((compareShapeVariation_euclideanPolynomial_contDiff (d+1) (P j)).continuous.comp continuous_subtypeVal)))
  have hBc : Continuous B := hMc.mul ((hHc.inv₀ (fun w => (hh w).ne')).mul
      (continuous_subtypeVal.inner continuous_const))
  have hκ : Continuous κ := continuous_const.mul
    (continuous_const.inner (hX.comp continuous_subtypeVal))
  exact ⟨hMc,hBc,hκ⟩

end TuranConvex
