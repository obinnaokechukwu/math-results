module

public import TuranConvex.CompareShapeVariationPolynomialOrbitDerivativeWedge
public import TuranConvex.ManuscriptStarHomogeneousChartABI
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Topology.Algebra.Module.Determinant
import TuranConvex.ManuscriptActualFinitePolynomialNormalJointSmooth
import TuranConvex.ManuscriptActualFinitePolynomialStarDeterminantPositive
import TuranConvex.ManuscriptActualInnerSmoothRadialBoundaryLayerFromFTC
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Tactic.NormNum

open Set Metric
open scoped BigOperators Topology
namespace TuranConvex

/-- All physical flux amplitudes are continuous on the same literal
sphere and radial coordinate, for the actual signed determinant. -/
public theorem manuscript_actual_finite_polynomial_cutoff_flux_continuous_rows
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
    ∃ δ>0, ∀ s : ℝ, |s|<δ →
      (∀ w : E, ‖w‖=1 → (1/2:ℝ)≤h s w) →
      ∀ (θ:S) (t ε : ℝ), 0<ε → ε<1 →
      let ζ := Complex.I*Complex.ofReal (-t/h s θ.val)
      let C := fun r : ℝ => Real.smoothTransition ((1-r)/ε)
      let D := fun r : ℝ => ε⁻¹*deriv Real.smoothTransition ((1-r)/ε)
      let B := fun w : S => (h s w.val)⁻¹*inner ℝ w.val θ.val
      let e := fun v : S × ℝ => Complex.exp
        (ζ*Complex.ofReal (v.2*inner ℝ θ.val (X s v.1.val)))
      let M := fun v : S × ℝ => v.2^d*(A s v.1.val).det
      let g := fun v : S × ℝ => e v*(ζ*Complex.ofReal (C v.2)-Complex.ofReal (D v.2*B v.1))
      Continuous C ∧ Continuous D ∧ Continuous B ∧
      Continuous e ∧ Continuous g ∧ Continuous M := by
  intro E S p G Y h X A
  obtain ⟨δA,hδA,hDet⟩ := manuscript_actual_finite_polynomial_star_determinant_positive d m P he
  refine ⟨δA,hδA,?_⟩
  intro s hsA hH θ t ε hε hε₁ ζ C D B e M g
  obtain ⟨hAc,_⟩ := hDet s hsA
  have hXc : Continuous (X s) := by
    have hJoint := (manuscript_actual_finite_polynomial_normal_joint_smooth (d+1) m P 0).continuous
    exact hJoint.comp (continuous_const.prodMk continuous_id)
  have hhc : Continuous (fun w : S => h s w.val) :=
    continuous_const.add (continuous_finsetSum _ (fun j _ => continuous_const.mul
      ((compareShapeVariation_euclideanPolynomial_contDiff (d+1) (P j)).continuous.comp continuous_subtypeVal)))
  have hBc : Continuous B :=
    (hhc.inv₀ (fun w => (lt_of_lt_of_le (by norm_num) (hH w.val (mem_sphere_zero_iff_norm.mp w.property))).ne')).mul
      (continuous_subtypeVal.inner continuous_const)
  have hEc : Continuous e :=
    Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
      (continuous_snd.mul (continuous_const.inner (hXc.comp (continuous_subtypeVal.comp continuous_fst))))))
  obtain ⟨_,hDc,_,_,_,_,_⟩ := manuscript_actual_inner_smooth_radial_boundary_layer_from_FTC ε hε hε₁.le
  have hCc : Continuous C :=
    (Real.smoothTransition.contDiff (n := 0)).continuous.comp
      ((continuous_const.sub continuous_id).div_const ε)
  have hg : Continuous g :=
    hEc.mul ((continuous_const.mul (Complex.continuous_ofReal.comp (hCc.comp continuous_snd))).sub
      (Complex.continuous_ofReal.comp ((hDc.comp continuous_snd).mul (hBc.comp continuous_fst))))
  have hMc : Continuous M :=
    (continuous_snd.pow d).mul ((ContinuousLinearMap.continuous_det.comp hAc).comp continuous_fst)
  exact ⟨hCc,hDc,hBc,hEc,hg,hMc⟩

end TuranConvex
