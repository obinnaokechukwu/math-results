module

public import TuranConvex.CompareShapeVariationPolynomialOrbitDerivativeWedge
public import Mathlib.Analysis.Convex.Gauge
public import Mathlib.Analysis.InnerProductSpace.PiL2
import TuranConvex.ManuscriptActualPolynomialSupportFamily
import TuranConvex.ManuscriptActualFinitePolynomialStarMap
import TuranConvex.ManuscriptActualFinitePolynomialStarSmooth
import TuranConvex.ManuscriptActualFinitePolynomialNormalCoercivity
import TuranConvex.ManuscriptActualStarDerivativeBijectiveFromTangent
import TuranConvex.ManuscriptDerivativeThroughActualLocalInverse
import TuranConvex.ManuscriptRadialNormDifferential
import Mathlib.Tactic.NormNum

open Set Metric
open scoped BigOperators ContDiff
namespace TuranConvex

/-- For the actual full finite polynomial body, the true gauge
derivative on its actual star image is the original support reciprocal
times the true radial normal. No determinant sign or prescribed
inverse has to be assumed in this gauge step. -/
public theorem manuscript_actual_finite_polynomial_gauge_derivative
    (d m : ℕ) (P : Fin m → MvPolynomial (Fin (d+1)) ℝ)
    (he : ∀ j (z : Fin (d+1) → ℝ), MvPolynomial.eval (fun i => -z i) (P j) = MvPolynomial.eval z (P j)) :
    let E := EuclideanSpace ℝ (Fin (d+1))
    let S := sphere (0:E) 1
    let p := fun j (x : E) => MvPolynomial.eval x.ofLp (P j)
    let G := fun j => compareShapeVariation_polynomialTangentGradient (d+1) (P j)
    let Y := fun j (x : E) => p j x • x+G j x
    let h := fun (s : ℝ) (x : E) => 1+∑ j : Fin m, s^(j.val+1)*p j x
    let X := fun (s : ℝ) (x : E) => x+∑ j : Fin m, s^(j.val+1) • Y j x
    let K := fun s : ℝ => {x : E | ∀ θ : S, inner ℝ x θ.val ≤ h s θ.val}
    let T := fun (s : ℝ) (x : E) => ‖x‖ • X s (‖x‖⁻¹ • x)
    ∃ δ>0, ∀ s : ℝ, |s|<δ → ∀ x : E, x ≠ 0 →
      let u := ‖x‖⁻¹ • x
      (0<h s u) ∧ HasFDerivAt (gauge (K s)) ((h s u)⁻¹ • innerSL ℝ u) (T s x) := by
  intro E S p G Y h X K T
  obtain ⟨δB,hδB,hBody⟩ := manuscript_actual_polynomial_support_family (d+1) m P he
  obtain ⟨δT,hδT,hStar⟩ := manuscript_actual_finite_polynomial_star_map d m P he
  obtain ⟨δD,hδD,hDiff⟩ := manuscript_actual_finite_polynomial_normal_coercivity d m P
  refine ⟨min δB (min δT δD),lt_min hδB (lt_min hδT hδD),?_⟩
  intro s hs x hx u
  have hsB : |s|<δB := hs.trans_le (min_le_left _ _)
  have hsT : |s|<δT := (hs.trans_le (min_le_right _ _)).trans_le (min_le_left _ _)
  have hsD : |s|<δD := (hs.trans_le (min_le_right _ _)).trans_le (min_le_right _ _)
  obtain ⟨_,_,_,_,hLow,_,hAtt,_,_⟩ := hBody s hsB
  obtain ⟨_,_,_,hGauge,_⟩ := hStar s hsT
  have hxN : 0<‖x‖ := norm_pos_iff.mpr hx
  have hu : ‖u‖=1 := by
    change ‖‖x‖⁻¹ • x‖=1
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hxN),inv_mul_cancel₀ hxN.ne']
  let w : S := ⟨u,mem_sphere_zero_iff_norm.mpr hu⟩
  have hHalf : (1/2:ℝ) • u ∈ K s := by
    apply hLow
    rw [mem_closedBall_zero_iff,norm_smul,Real.norm_eq_abs,
      abs_of_pos (by norm_num : (0:ℝ)<1/2),hu,mul_one]
  have hLo : (1/2:ℝ)≤h s u := by
    have hb : inner ℝ ((1/2:ℝ) • u) u≤h s u := hHalf w
    simpa only [real_inner_smul_left,real_inner_self_eq_norm_sq,hu,one_pow,mul_one] using hb
  have hPos : 0<h s u := lt_of_lt_of_le (by norm_num) hLo
  have hSup : inner ℝ u (X s u)=h s u :=
    (real_inner_comm _ _).trans (hAtt w).2.1
  let L := ContinuousLinearMap.id ℝ E+∑ j : Fin m, s^(j.val+1) • fderiv ℝ (Y j) u
  let A := manuscriptStarHomogeneousDifferential (X s) x L
  let n : E →L[ℝ] ℝ := innerSL ℝ u
  have hD : HasFDerivAt (X s) L u ∧
      (∀ v, inner ℝ u v=0 → inner ℝ u (L v)=0) ∧
      ∀ v : E, (1/2:ℝ) * ‖v‖^2 ≤ inner ℝ v (L v) := hDiff s hsD u hu
  obtain ⟨hAi,hN⟩ := manuscript_actual_star_derivative_bijective_from_tangent (X s) x hx
    L (h s u) hPos hSup hD.2.1 (fun v _ => hD.2.2 v)
  have hT : HasFDerivAt (T s) A x :=
    manuscript_star_homogeneous_map_hasFDerivAt (X s) x hx L hD.1
  have hC : ContDiffAt ℝ 1 (T s) x := manuscript_actual_finite_polynomial_star_smooth
    (d+1) m P s 1 x hx
  have hNDer : HasFDerivAt (fun y : E => ‖y‖) n x := manuscript_radial_norm_differential x hx
  obtain ⟨q,hq,hQA⟩ := manuscript_derivative_through_actual_local_inverse
    (T s) (fun y : E => ‖y‖) (gauge (K s)) x A n hC hT hAi hNDer hGauge
  have hEq : q=(h s u)⁻¹ • n := by
    apply ContinuousLinearMap.ext
    intro z
    obtain ⟨v,rfl⟩ := hAi.2 z
    have hV : q (A v)=n v := congrArg (fun g : E →L[ℝ] ℝ => g v) hQA
    change q (A v)=(h s u)⁻¹*inner ℝ u (A v)
    rw [hV,hN v,← mul_assoc,inv_mul_cancel₀ hPos.ne',one_mul]
    rfl
  refine ⟨hPos,?_⟩
  rw [← hEq]
  exact hq

end TuranConvex
