module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TuranConvex.CompareShapeVariationPhysicalTangentChart

public section

namespace TuranConvex

theorem compareShapeVariation_physicalChartSegmentGeometry
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (θ z : E) (r : ℝ) (hθ : ‖θ‖ = 1) (hzθ : inner ℝ θ z = 0)
    (hz : ‖z‖ ≤ (1:ℝ)/2) (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1) :
    let c := Real.sqrt (1 - r^2*‖z‖^2)
    let x := r • z + c • θ
    (1:ℝ)/2 ≤ c ∧ ‖x‖ = 1 ∧ ‖x-θ‖ ≤ 2*‖z‖ := by
  let v : E := r • z
  let c : ℝ := Real.sqrt (1-‖v‖^2)
  have hv : ‖v‖ = r*‖z‖ := by
    change ‖r • z‖ = _
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hr₀]
  have hvz : ‖v‖ ≤ ‖z‖ := by
    rw [hv]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hr₁ (norm_nonneg z)
  have hvhalf : ‖v‖ ≤ (1:ℝ)/2 := hvz.trans hz
  have hvSq : ‖v‖^2 ≤ ((1:ℝ)/2)^2 := (sq_le_sq₀ (norm_nonneg v) (by linarith)).mpr hvhalf
  have hvlt : ‖v‖^2 < 1 := by nlinarith only [hvSq]
  have horth : inner ℝ θ v = 0 := by
    change inner ℝ θ (r • z) = 0
    rw [real_inner_smul_right, hzθ, mul_zero]
  obtain ⟨hc₀, hunit, _⟩ :=
    compareShapeVariation_tangentChart_trialNormal θ v hθ horth hvlt
  have hcSq : c^2 = 1-‖v‖^2 := Real.sq_sqrt (sub_nonneg.mpr hvlt.le)
  have hcHalf : (1:ℝ)/2 ≤ c := by
    apply (sq_le_sq₀ (by linarith : (0:ℝ) ≤ 1/2) hc₀.le).mp
    nlinarith only [hcSq, hvSq]
  have hc₁ : c ≤ 1 := by
    apply (sq_le_sq₀ hc₀.le zero_le_one).mp
    nlinarith only [hcSq, sq_nonneg ‖v‖]
  have hdrop : 1-c ≤ ‖v‖ := by
    have hf : (1-c)*(1+c) = ‖v‖^2 := by nlinarith only [hcSq]
    have hle : 1-c ≤ ‖v‖^2 := by
      nlinarith only [hf, mul_nonneg (sub_nonneg.mpr hc₁) hc₀.le]
    have hv₁ : ‖v‖ ≤ 1 := by linarith only [hvhalf]
    nlinarith only [hle, mul_nonneg (norm_nonneg v) (sub_nonneg.mpr hv₁)]
  have hchord : ‖v+c • θ-θ‖ ≤ 2*‖z‖ := by
    have hpose : v+c • θ-θ = v+(c-1) • θ := by
      rw [sub_smul, one_smul, add_sub_assoc]
    rw [hpose]
    calc
      _ ≤ ‖v‖ + ‖(c-1) • θ‖ := norm_add_le _ _
      _ = ‖v‖ + (1-c) := by
        rw [norm_smul (c - 1) θ, hθ, mul_one, Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr hc₁)]
        ring
      _ ≤ 2*‖z‖ := by linarith only [hvz, hdrop]
  have hscalar : ‖v‖^2 = r^2*‖z‖^2 := by rw [hv, mul_pow]
  change (1:ℝ)/2 ≤ Real.sqrt (1-r^2*‖z‖^2) ∧
    ‖v + Real.sqrt (1-r^2*‖z‖^2) • θ‖ = 1 ∧
    ‖v + Real.sqrt (1-r^2*‖z‖^2) • θ - θ‖ ≤ 2*‖z‖
  rw [← hscalar]
  exact ⟨hcHalf, hunit, hchord⟩

end TuranConvex
