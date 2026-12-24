module

public import TuranConvex.CompareShapeVariationPolynomialOrbitDerivativeWedge
public import TuranConvex.ManuscriptStarHomogeneousChartABI
public import Mathlib.Topology.Algebra.Module.Determinant
import TuranConvex.ManuscriptActualPolynomialSupportFamily
import TuranConvex.ManuscriptActualFinitePolynomialNormalCoercivity
import TuranConvex.ManuscriptActualFinitePolynomialStarFDeriv
import TuranConvex.ManuscriptActualFinitePolynomialStarSmooth
import TuranConvex.ManuscriptActualStarDerivativeBijectiveFromTangent
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.LinearAlgebra.Determinant
import Mathlib.Tactic.NormNum
import Mathlib.Analysis.Calculus.ContDiff.Comp

open Metric Set
open scoped BigOperators ContDiff
namespace TuranConvex

/-- Genuine signed Jacobian of the original full finite support
family. Along the signed interval it is the determinant of the
true derivative, which is invertible by the actual tangent gap.
Its sign is then fixed by the undeformed identity, with no assumed
orientation on the body or surface. -/
public theorem manuscript_actual_finite_polynomial_star_determinant_positive
    (d m : ℕ) (P : Fin m → MvPolynomial (Fin (d+1)) ℝ)
    (he : ∀ j (z : Fin (d+1) → ℝ), MvPolynomial.eval (fun i => -z i) (P j) = MvPolynomial.eval z (P j)) :
    let E := EuclideanSpace ℝ (Fin (d+1))
    let S := sphere (0:E) 1
    let p := fun j (x : E) => MvPolynomial.eval x.ofLp (P j)
    let G := fun j => compareShapeVariation_polynomialTangentGradient (d+1) (P j)
    let Y := fun j (x : E) => p j x • x+G j x
    let _h := fun (s : ℝ) (x : E) => 1+∑ j : Fin m, s^(j.val+1)*p j x
    let X := fun (s : ℝ) (x : E) => x+∑ j : Fin m, s^(j.val+1) • Y j x
    let Z := fun j (x : E) => ‖x‖ • Y j (‖x‖⁻¹ • x)
    let T := fun (s : ℝ) (x : E) => ‖x‖ • X s (‖x‖⁻¹ • x)
    let A := fun (s : ℝ) (x : E) =>
      manuscriptStarHomogeneousDifferential (X s) x (fderiv ℝ (X s) (‖x‖⁻¹ • x))
    ∃ δ > 0, ∀ s : ℝ, |s|<δ →
      Continuous (fun w : S => A s w.val) ∧
      ∀ x : E, x ≠ 0 →
        HasFDerivAt (T s) (A s x) x ∧
        A s x=ContinuousLinearMap.id ℝ E+∑ j : Fin m, s^(j.val+1) • fderiv ℝ (Z j) x ∧
        0<(A s x).det := by
  intro E S p G Y h X Z T A
  obtain ⟨δB,hδB,hBody⟩ := manuscript_actual_polynomial_support_family (d+1) m P he
  obtain ⟨δD,hδD,hDiff⟩ := manuscript_actual_finite_polynomial_normal_coercivity d m P
  let δ := min δB δD
  have hδ : 0<δ := lt_min hδB hδD
  let POp := fun (s : ℝ) (x : E) => ContinuousLinearMap.id ℝ E+
    ∑ j : Fin m, s^(j.val+1) • fderiv ℝ (Z j) x
  have hRows (s : ℝ) (hs : |s|<δ) (x : E) (hx : x ≠ 0) :
      HasFDerivAt (T s) (A s x) x ∧ Function.Bijective (A s x) ∧ A s x=POp s x := by
    let u := ‖x‖⁻¹ • x
    have hxN : 0<‖x‖ := norm_pos_iff.mpr hx
    have hu : ‖u‖=1 := by
      change ‖‖x‖⁻¹ • x‖=1
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hxN),inv_mul_cancel₀ hxN.ne']
    let w : S := ⟨u,mem_sphere_zero_iff_norm.mpr hu⟩
    obtain ⟨_,_,_,_,hLow,_,hAtt,_,_⟩ := hBody s (hs.trans_le (min_le_left _ _))
    have hHalf : (1/2:ℝ) • u ∈ {x : E | ∀ θ : S, inner ℝ x θ.val≤h s θ.val} := by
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
    have hD : HasFDerivAt (X s) L u ∧
      (∀ v, inner ℝ u v=0 → inner ℝ u (L v)=0) ∧
      ∀ v : E, (1/2)*‖v‖^2≤ inner ℝ v (L v) :=
        hDiff s (hs.trans_le (min_le_right _ _)) u hu
    have hL : L=fderiv ℝ (X s) u := hD.1.fderiv.symm
    have hAi : Function.Bijective (A s x) := by
      unfold A
      rw [← hL]
      exact (manuscript_actual_star_derivative_bijective_from_tangent (X s) x hx
        L (h s u) hPos hSup hD.2.1 (fun v _ => hD.2.2 v)).1
    have hA : HasFDerivAt (T s) (A s x) x :=
      manuscript_star_homogeneous_map_hasFDerivAt (X s) x hx _ (by rw [← hL]; exact hD.1)
    have hP : HasFDerivAt (T s) (POp s x) x :=
      manuscript_actual_finite_polynomial_star_fderiv (d+1) m P s x hx
    exact ⟨hA,hAi,hA.fderiv.symm.trans hP.fderiv⟩
  refine ⟨δ,hδ,fun s hs => ⟨?_,?_⟩⟩
  · have he : (fun w : S => A s w.val)=(fun w : S => fderiv ℝ (T s) w.val) := by
      funext w
      exact (hRows s hs w.val (ne_of_mem_sphere w.property one_ne_zero)).1.fderiv.symm
    rw [he]
    apply continuous_iff_continuousAt.mpr
    intro w
    have hx : w.val ≠ 0 := ne_of_mem_sphere w.property one_ne_zero
    have hC : ContDiffAt ℝ (0+1) (T s) w.val :=
      manuscript_actual_finite_polynomial_star_smooth (d+1) m P s (0+1) w.val hx
    exact hC.fderiv_right_succ.continuousAt.comp continuous_subtypeVal.continuousAt
  · intro x hx
    let D := fun r : ℝ => (POp r x).det
    have hDeq (r : ℝ) (hr : |r|<δ) : (A r x).det=D r :=
      congrArg ContinuousLinearMap.det (hRows r hr x hx).2.2
    have hTerm (j : Fin m) :
        Continuous (fun r : ℝ => r^(j.val+1) • fderiv ℝ (Z j) x) :=
      ((continuous_id : Continuous (fun r : ℝ => r)).pow (j.val+1)).smul continuous_const
    have hSumC : Continuous (fun r : ℝ =>
        ∑ j : Fin m, r^(j.val+1) • fderiv ℝ (Z j) x) :=
      continuous_finsetSum Finset.univ (fun j _ => hTerm j)
    have hOpC : Continuous (fun r : ℝ => POp r x) :=
      (continuous_const : Continuous (fun _ : ℝ => ContinuousLinearMap.id ℝ E)).add hSumC
    have hDetC : Continuous (fun q : E →L[ℝ] E => q.det) :=
      ContinuousLinearMap.continuous_det
    have hDC : Continuous D := hDetC.comp hOpC
    have hNZ (r : ℝ) (hr : |r|<δ) : D r ≠ 0 := by
      rw [← hDeq r hr]
      have hIn : Function.Injective (A r x).toLinearMap := (hRows r hr x hx).2.1.1
      intro hz
      exact (LinearMap.det_eq_zero_iff_ker_ne_bot.mp hz) (LinearMap.ker_eq_bot.mpr hIn)
    have hD₀ : D 0=1 := by
      change (ContinuousLinearMap.id ℝ E+∑ j : Fin m, (0:ℝ)^(j.val+1) • fderiv ℝ (Z j) x).det=1
      have hSumZero : (∑ j : Fin m, (0 : ℝ)^(j.val+1) • fderiv ℝ (Z j) x) =
          (0 : E →L[ℝ] E) := by
        apply Finset.sum_eq_zero
        intro j _
        calc
          _ = (0 : ℝ) • fderiv ℝ (Z j) x :=
            congrArg (fun a : ℝ => a • fderiv ℝ (Z j) x) (zero_pow (Nat.succ_ne_zero j.val))
          _ = 0 := by
            apply ContinuousLinearMap.ext
            intro y
            change (0 : ℝ) • (fderiv ℝ (Z j) x) y = (0 : E)
            exact zero_smul ℝ ((fderiv ℝ (Z j) x) y)
      have hOpZero : (ContinuousLinearMap.id ℝ E +
          ∑ j : Fin m, (0 : ℝ)^(j.val+1) • fderiv ℝ (Z j) x) =
          ContinuousLinearMap.id ℝ E := by
        rw [hSumZero,add_zero]
      exact (congrArg ContinuousLinearMap.det hOpZero).trans
        (LinearMap.det_id : (LinearMap.id : E →ₗ[ℝ] E).det = (1 : ℝ))
    have hDs : 0<D s := by
      by_contra! hn
      let f := fun a : ℝ => -D (a*s)
      have hc : Continuous f := (hDC.comp (continuous_id.mul continuous_const)).neg
      have hleft : f 0≤0 := by simp only [f,zero_mul,hD₀,neg_nonpos,zero_le_one]
      have hright : 0≤f 1 := by simpa only [f,one_mul,neg_nonneg] using hn
      have hi : (0:ℝ) ∈ Icc (f 0) (f 1) := ⟨hleft,hright⟩
      obtain ⟨a,ha,hfa⟩ := intermediate_value_Icc zero_le_one hc.continuousOn hi
      have hAbs : |a*s|<δ := by
        rw [abs_mul,abs_of_nonneg ha.1]
        exact ((mul_le_mul_of_nonneg_right ha.2 (abs_nonneg s)).trans_eq (one_mul _)).trans_lt hs
      exact hNZ (a*s) hAbs (neg_eq_zero.mp hfa)
    have hh := hRows s hs x hx
    exact ⟨hh.1,hh.2.2,by rwa [hDeq s hs]⟩

end TuranConvex
