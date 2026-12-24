module

public import TuranConvex.CompareShapeVariationPolynomialOrbitDerivativeWedge
public import TuranConvex.ManuscriptStarHomogeneousChartABI
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TuranConvex.ManuscriptActualPolynomialSupportFamily
import TuranConvex.ManuscriptActualFinitePolynomialNormalJointSmooth
import TuranConvex.ManuscriptActualFinitePolynomialStarDeterminantPositive
import TuranConvex.ManuscriptContinuousUnitRadialProductIntegrable
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open Set Metric MeasureTheory
open scoped BigOperators
namespace TuranConvex

/-- Actual body measurability, positive height, signed-polar phase pullback
and integrable radial product from the original polynomial geometry. -/
public theorem manuscript_actual_finite_polynomial_fourier_bulk_inputs
    (d m : ℕ) (P : Fin m → MvPolynomial (Fin (d+1)) ℝ)
    (he : ∀ j (z : Fin (d+1) → ℝ), MvPolynomial.eval (fun i => -z i) (P j) = MvPolynomial.eval z (P j)) :
    let E := EuclideanSpace ℝ (Fin (d+1))
    let S := sphere (0:E) 1
    let μ : Measure E := volume
    let p := fun j (x : E) => MvPolynomial.eval x.ofLp (P j)
    let G := fun j => compareShapeVariation_polynomialTangentGradient (d+1) (P j)
    let Y := fun j (x : E) => p j x • x+G j x
    let h := fun (s : ℝ) (x : E) => 1+∑ j : Fin m, s^(j.val+1)*p j x
    let X := fun (s : ℝ) (x : E) => x+∑ j : Fin m, s^(j.val+1) • Y j x
    let K := fun s : ℝ => {x : E | ∀ θ : S, inner ℝ x θ.val≤h s θ.val}
    let A := fun (s : ℝ) (x : E) =>
      manuscriptStarHomogeneousDifferential (X s) x (fderiv ℝ (X s) (‖x‖⁻¹ • x))
    ∃ δ>0, ∀ s : ℝ, |s|<δ → ∀ (θ:S) (t : ℝ),
      let ξ := (t/h s θ.val) • θ.val
      let κ := fun w : S => (-t/h s θ.val)*inner ℝ θ.val (X s w.val)
      let e := fun v : S × ℝ => Complex.exp (Complex.I*Complex.ofReal (κ v.1*v.2))
      let f := fun v : S × ℝ => Complex.ofReal (v.2^d)*e v
      let M := fun w : S => (A s w.val).det
      let ρ := μ.toSphere.prod ((volume : Measure ℝ).restrict (Ioc (0:ℝ) 1))
      let fPhys := fun x : E => Complex.exp (Complex.ofReal (-inner ℝ x ξ)*Complex.I)
      MeasurableSet (K s) ∧ 0<h s θ.val ∧ Continuous e ∧
      (∀ w : S, ∀ r : ℝ, 0<r → fPhys (r • X s w.val)=e (w,r)) ∧
      Integrable (fun v : S × ℝ => M v.1 • f v) ρ := by
  intro E S μ p G Y h X K A
  obtain ⟨δB,hδB,hBody⟩ := manuscript_actual_polynomial_support_family (d+1) m P he
  obtain ⟨δA,hδA,hDet⟩ := manuscript_actual_finite_polynomial_star_determinant_positive d m P he
  let δ := min δB δA
  refine ⟨δ,lt_min hδB hδA,?_⟩
  intro s hs θ t ξ κ e f M ρ fPhys
  have hsB := hs.trans_le (min_le_left δB δA)
  have hsA := hs.trans_le (min_le_right δB δA)
  obtain ⟨hK,_,_,_,hHalf,_,_,_,_⟩ := hBody s hsB
  obtain ⟨hAc,_⟩ := hDet s hsA
  have hHeight : 0<h s θ.val := by
    have hθ : ‖θ.val‖=1 := mem_sphere_zero_iff_norm.mp θ.property
    have hIn := hHalf (show (1/2:ℝ) • θ.val∈closedBall (0:E) (1/2:ℝ) by
      rw [mem_closedBall_zero_iff,norm_smul,Real.norm_eq_abs,
        abs_of_pos (by norm_num : (0:ℝ)<1/2),hθ,mul_one])
    have hZ := hIn θ
    rw [real_inner_smul_left,real_inner_self_eq_norm_sq,hθ,one_pow,mul_one] at hZ
    exact (show (0:ℝ)<1/2 by norm_num).trans_le hZ
  have hPhys (w : S) (r : ℝ) (_hr : 0<r) : fPhys (r • X s w.val)=e (w,r) := by
    change Complex.exp (Complex.ofReal (-inner ℝ (r • X s w.val) ((t/h s θ.val) • θ.val))*Complex.I)=_
    rw [real_inner_smul_left,real_inner_smul_right,real_inner_comm θ.val (X s w.val)]
    have hEq : -(r*((t/h s θ.val)*inner ℝ θ.val (X s w.val)))=κ w*r := by dsimp [κ]; ring
    rw [hEq,mul_comm _ Complex.I]
  have hXc : Continuous (X s) :=
    (manuscript_actual_finite_polynomial_normal_joint_smooth (d+1) m P 0).continuous.comp
      (continuous_const.prodMk continuous_id)
  have hκ : Continuous κ :=
    continuous_const.mul (continuous_const.inner (hXc.comp continuous_subtypeVal))
  have hec : Continuous e :=
    Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
      ((hκ.comp continuous_fst).mul continuous_snd)))
  have hF : Continuous f := (Complex.continuous_ofReal.comp (continuous_snd.pow d)).mul hec
  have hI : Integrable (fun v : S × ℝ => M v.1 • f v) ρ :=
    manuscript_continuous_unit_radial_product_integrable μ.toSphere _
      (((ContinuousLinearMap.continuous_det.comp hAc).comp continuous_fst).smul hF)
  exact ⟨hK.isClosed.measurableSet,hHeight,hec,hPhys,hI⟩

end TuranConvex
