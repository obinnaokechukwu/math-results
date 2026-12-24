module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import TuranConvex.CompareShapeVariationChartRayDerivative

public section

namespace TuranConvex

theorem compareShapeVariation_physicalChartLineRemainder
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (θ z g : E) (f : E → ℝ) (D : E → E →L[ℝ] ℝ) (C : ℝ)
    (hz : ‖z‖^2 < 1)
    (hf : ∀ r ∈ Set.Icc (0 : ℝ) 1,
      let x := r • z + Real.sqrt (1-r^2*‖z‖^2) • θ
      HasFDerivAt f (D x) x)
    (hderiv : ∀ r ∈ Set.Ico (0 : ℝ) 1,
      let x := r • z + Real.sqrt (1-r^2*‖z‖^2) • θ
      let w := z + ((-(2*r*‖z‖^2))/(2*Real.sqrt (1-r^2*‖z‖^2))) • θ
      ‖D x w - inner ℝ g z‖ ≤ C) :
    |f (z + Real.sqrt (1-‖z‖^2) • θ) - f θ - inner ℝ g z| ≤ C := by
  let ψ : ℝ → E := fun r => r • z + Real.sqrt (1-r^2*‖z‖^2) • θ
  let w : ℝ → E := fun r => z + ((-(2*r*‖z‖^2))/(2*Real.sqrt (1-r^2*‖z‖^2))) • θ
  let J : ℝ → ℝ := fun r => f (ψ r) - r * inner ℝ g z
  have hJ : ∀ r ∈ Set.Icc (0 : ℝ) 1,
      HasDerivWithinAt J (D (ψ r) (w r) - inner ℝ g z) (Set.Icc (0 : ℝ) 1) r := by
    intro r hr
    have hF : HasFDerivAt f (D (ψ r)) (ψ r) := hf r hr
    have hr0 : 0 ≤ r := hr.1
    have hr1 : r ≤ 1 := hr.2
    have hrSq : r^2 ≤ 1 := by
      simpa only [one_pow] using (sq_le_sq₀ hr0 zero_le_one).2 hr1
    have hm : r^2 * ‖z‖^2 ≤ ‖z‖^2 := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hrSq (sq_nonneg ‖z‖)
    have hW : HasDerivAt ψ (w r) r :=
      compareShapeVariation_positiveChartRay_hasDerivAt θ z r
        (sub_pos.mpr (hm.trans_lt hz))
    have hL : HasDerivAt (fun s : ℝ => s * inner ℝ g z) (inner ℝ g z) r := by
      simpa only [id, one_mul] using (hasDerivAt_id r).mul_const (inner ℝ g z)
    exact (HasDerivAt.sub (hF.comp_hasDerivAt r hW) hL).hasDerivWithinAt
  have hb : ∀ r ∈ Set.Ico (0 : ℝ) 1, ‖D (ψ r) (w r) - inner ℝ g z‖ ≤ C := hderiv
  have h := norm_image_sub_le_of_norm_deriv_le_segment_01' hJ hb
  have hψ0 : ψ 0 = θ := by simp [ψ]
  have hψ1 : ψ 1 = z + Real.sqrt (1-‖z‖^2) • θ := by simp [ψ]
  change ‖(f (ψ 1) - 1 * inner ℝ g z) - (f (ψ 0) - 0 * inner ℝ g z)‖ ≤ C at h
  rw [hψ0, hψ1, one_mul, zero_mul, sub_zero, Real.norm_eq_abs, sub_right_comm] at h
  exact h

end TuranConvex
