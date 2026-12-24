module

public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Set Filter
open scoped Topology
namespace TuranConvex

/-- Six analytic cutoff rows for the literal inner radial transition.
No measure or unit-mass assertion is used in this analytic module. -/
public theorem manuscript_actual_inner_smooth_radial_boundary_layer_analytic_rows
    (ε : ℝ) (hε : 0<ε) :
    let C := fun r : ℝ => Real.smoothTransition ((1-r)/ε)
    let D := fun r : ℝ => ε⁻¹*deriv Real.smoothTransition ((1-r)/ε)
    (∀ r : ℝ, HasDerivAt C (-D r) r) ∧
      Continuous D ∧
      (∀ r : ℝ, 0≤D r) ∧
      (∀ r : ℝ, r∉Icc (1-ε) 1 → D r=0) ∧
      (∀ r : ℝ, r≤1-ε → C r=1) ∧
      (∀ r : ℝ, 1≤r → C r=0) := by
  intro C D
  have hAffine (r : ℝ) :
      HasDerivAt (fun u : ℝ => (1-u)/ε) ((-(1:ℝ))/ε) r := by
    exact ((hasDerivAt_id r).const_sub 1).div_const ε
  have hDiff (r : ℝ) :
      HasDerivAt Real.smoothTransition (deriv Real.smoothTransition r) r :=
    ((Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero r).hasDerivAt
  have hCD (r : ℝ) : HasDerivAt C (-D r) r := by
    have h := (hDiff ((1-r)/ε)).comp r (hAffine r)
    have hEq : deriv Real.smoothTransition ((1-r)/ε) * (-(1:ℝ)/ε) =
        -(ε⁻¹*deriv Real.smoothTransition ((1-r)/ε)) := by ring
    rw [hEq] at h
    exact h
  have hDC₀ : Continuous (deriv Real.smoothTransition) :=
    (Real.smoothTransition.contDiff (n := 1)).continuous_deriv_one
  have hDC : Continuous D :=
    continuous_const.mul (hDC₀.comp ((continuous_const.sub continuous_id).div_const ε))
  have hPos (r : ℝ) : 0≤D r := by
    change 0≤ε⁻¹*deriv Real.smoothTransition ((1-r)/ε)
    exact mul_nonneg (inv_nonneg.mpr hε.le) Real.smoothTransition.monotone.deriv_nonneg
  have hLeft (r : ℝ) (hr : r≤1-ε) : C r=1 := by
    change Real.smoothTransition ((1-r)/ε)=1
    exact Real.smoothTransition.one_of_one_le ((le_div_iff₀ hε).2 (by linarith only [hr]))
  have hRight (r : ℝ) (hr : 1≤r) : C r=0 := by
    change Real.smoothTransition ((1-r)/ε)=0
    exact Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hr) hε.le)
  have hDerLeft (z : ℝ) (hz : 1<z) : deriv Real.smoothTransition z=0 := by
    have hEq : Real.smoothTransition =ᶠ[𝓝 z] (fun _ : ℝ => (1:ℝ)) :=
      (lt_mem_nhds hz).mono (fun u hu => Real.smoothTransition.one_of_one_le hu.le)
    exact ((hasDerivAt_const z (1:ℝ)).congr_of_eventuallyEq hEq).deriv
  have hDerRight (z : ℝ) (hz : z<0) : deriv Real.smoothTransition z=0 := by
    have hEq : Real.smoothTransition =ᶠ[𝓝 z] (fun _ : ℝ => (0:ℝ)) :=
      (gt_mem_nhds hz).mono (fun u hu => Real.smoothTransition.zero_of_nonpos hu.le)
    exact ((hasDerivAt_const z (0:ℝ)).congr_of_eventuallyEq hEq).deriv
  have hZero (r : ℝ) (hr : r∉Icc (1-ε) 1) : D r=0 := by
    by_cases hL : r<1-ε
    · have hz : 1<(1-r)/ε := (lt_div_iff₀ hε).2 (by linarith only [hL])
      change ε⁻¹*deriv Real.smoothTransition ((1-r)/ε)=0
      rw [hDerLeft _ hz,mul_zero]
    · have hR : 1<r := lt_of_not_ge (fun h => hr ⟨le_of_not_gt hL,h⟩)
      have hz : (1-r)/ε<0 := div_neg_of_neg_of_pos (sub_neg.mpr hR) hε
      change ε⁻¹*deriv Real.smoothTransition ((1-r)/ε)=0
      rw [hDerRight _ hz,mul_zero]
  exact ⟨hCD,hDC,hPos,hZero,hLeft,hRight⟩

end TuranConvex
