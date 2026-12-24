module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

open Set MeasureTheory
open scoped ENNReal

namespace TuranConvex

/-- Genuine positive spherical latitude-to-transverse-radius measure
change. It retains the exact radius density r^m/sqrt(1-r²) of the
Euclidean cap graph, including the one-dimensional tangent case. -/
public theorem manuscript_actual_positive_latitude_radius_measure (m : ℕ) :
    let J := Ioo (0:ℝ) 1
    let k := fun y : ℝ => Real.sqrt (1-y^2)
    let β := (volume.restrict J).withDensity (fun y => ENNReal.ofReal ((k y)^m/k y))
    let γ := (volume.restrict J).withDensity (fun r => ENNReal.ofReal (r^m/k r))
    MeasurePreserving k β γ := by
  intro J k β γ
  let w₁ := fun y : ℝ => ENNReal.ofReal ((k y)^m/k y)
  let w₂ := fun r : ℝ => ENNReal.ofReal (r^m/k r)
  have hBase (r : ℝ) (hr : r ∈ J) : 0 < 1-r^2 := by
    have hh : 0 < (1-r)*(1+r) := mul_pos (sub_pos.mpr hr.2) (add_pos zero_lt_one hr.1)
    nlinarith only [hh]
  have hkPos (r : ℝ) (hr : r ∈ J) : 0 < k r := Real.sqrt_pos.mpr (hBase r hr)
  have hk₂ (r : ℝ) (hr : r ∈ J) : (k r)^2 = 1-r^2 := Real.sq_sqrt (hBase r hr).le
  have hkJ : MapsTo k J J := by
    intro r hr
    refine ⟨hkPos r hr,?_⟩
    apply (sq_lt_sq₀ (hkPos r hr).le zero_le_one).mp
    rw [hk₂ r hr,one_pow]
    exact sub_lt_self _ (pow_pos hr.1 _)
  have hkk (r : ℝ) (hr : r ∈ J) : k (k r) = r := by
    change Real.sqrt (1-(k r)^2) = _
    rw [hk₂ r hr,sub_sub_cancel,Real.sqrt_sq_eq_abs,abs_of_pos hr.1]
  have hInj : InjOn k J := fun r hr r' hr' h =>
    (hkk r hr).symm.trans ((congrArg k h).trans (hkk r' hr'))
  have hImage : k '' J = J :=
    Subset.antisymm hkJ.image_subset (fun r hr => ⟨k r,hkJ hr,hkk r hr⟩)
  have hk : Measurable k :=
    Real.continuous_sqrt.measurable.comp (measurable_const.sub (measurable_id.pow_const 2))
  have hd (r : ℝ) (hr : r ∈ J) : HasDerivWithinAt k (-r/k r) J r := by
    have hBaseD : HasDerivAt (fun x : ℝ => 1-x^2) (-2*r) r := by
      have hRHS := (hasDerivAt_const r (1:ℝ)).sub (hasDerivAt_pow 2 r)
      have hV : (0:ℝ) - (2:ℕ) * r^(2-1) = -2*r := by norm_num [neg_mul]
      rw [hV] at hRHS
      exact hRHS
    have hD := (hBaseD.sqrt (hBase r hr).ne').hasDerivWithinAt (s := J)
    have hR : (-2*r)/(2*k r) = -r/k r := by
      field_simp [(hkPos r hr).ne']
    change HasDerivWithinAt k ((-2*r)/(2*k r)) J r at hD
    rwa [hR] at hD
  refine ⟨hk,?_⟩
  ext s hs
  rw [Measure.map_apply hk hs]
  change ((volume.restrict J).withDensity w₁) (k ⁻¹' s) =
    ((volume.restrict J).withDensity w₂) s
  rw [withDensity_apply w₁ (hk hs),withDensity_apply w₂ hs]
  calc
    _ = ∫⁻ y in J, (k ⁻¹' s).indicator w₁ y :=
      (lintegral_indicator (hk hs) _).symm
    _ = ∫⁻ r in J, ENNReal.ofReal (|-r/k r|) * (k ⁻¹' s).indicator w₁ (k r) := by
      have h := lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo hd hInj
        ((k ⁻¹' s).indicator w₁)
      rwa [hImage] at h
    _ = ∫⁻ r in J, s.indicator w₂ r := by
      apply setLIntegral_congr_fun measurableSet_Ioo
      intro r hr
      change ENNReal.ofReal (|-r/k r|) * (k ⁻¹' s).indicator w₁ (k r) = s.indicator w₂ r
      by_cases h : r ∈ s
      · have h' : k r ∈ k ⁻¹' s := by simpa only [mem_preimage,hkk r hr] using h
        rw [indicator_of_mem h',indicator_of_mem h]
        change ENNReal.ofReal (|-r/k r|)*ENNReal.ofReal ((k (k r))^m/k (k r)) =
          ENNReal.ofReal (r^m/k r)
        rw [hkk r hr,abs_div,abs_neg,abs_of_pos hr.1,abs_of_pos (hkPos r hr),
          ← ENNReal.ofReal_mul (div_nonneg hr.1.le (hkPos r hr).le)]
        apply congrArg ENNReal.ofReal
        field_simp [hr.1.ne',(hkPos r hr).ne']
      · have h' : k r ∉ k ⁻¹' s := by simpa only [mem_preimage,hkk r hr] using h
        rw [indicator_of_notMem h',indicator_of_notMem h,mul_zero]
    _ = _ := lintegral_indicator hs _

end TuranConvex
