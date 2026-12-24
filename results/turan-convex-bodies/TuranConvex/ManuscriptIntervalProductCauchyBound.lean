module
public import Mathlib.Analysis.Complex.Norm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace TuranConvex

public theorem manuscript_interval_product_cauchy_bound
    (t : ℝ) (z w : ℂ) (hz : ‖z‖ ≤ 6) (hw : ‖w‖ ≤ 2)
    (hzt : |t| * ‖z‖ ≤ 2) (hwt : |t| * ‖w‖ ≤ 2) :
    let G := (2 : ℂ)⁻¹ * (z*w)
    ‖G‖ ≤ 6 ∧ ‖G‖ ≤ 8 / (1+t^2) := by
  intro G
  have hG : ‖G‖ = (2 : ℝ)⁻¹ * (‖z‖ * ‖w‖) := by
    change ‖(2 : ℂ)⁻¹ * (z*w)‖ = _
    have hcoef : ‖(2 : ℂ)⁻¹‖ = (2 : ℝ)⁻¹ := by
      rw [← (show ((2 : ℝ) : ℂ) = (2 : ℂ) from by norm_num), ← Complex.ofReal_inv,
        Complex.norm_real, Real.norm_of_nonneg (by norm_num : 0 ≤ (2 : ℝ)⁻¹)]
    rw [Complex.norm_mul,hcoef,Complex.norm_mul]
  have h0 : ‖G‖ ≤ 6 := by
    rw [hG]
    have H : ‖z‖ * ‖w‖ ≤ (6 : ℝ) * 2 := mul_le_mul hz hw (norm_nonneg _) (by norm_num)
    linarith
  have H : (|t| * ‖z‖) * (|t| * ‖w‖) ≤ (2 : ℝ) * 2 :=
    mul_le_mul hzt hwt (mul_nonneg (abs_nonneg _) (norm_nonneg _)) (by norm_num)
  have hP : |t|^2 * (‖z‖ * ‖w‖) ≤ (2 : ℝ) * 2 := by
    calc
      |t|^2 * (‖z‖ * ‖w‖) = (|t| * ‖z‖) * (|t| * ‖w‖) := by ring
      _ ≤ (2 : ℝ) * 2 := H
  have hT : t^2 * ‖G‖ ≤ 2 := by
    have hh : (2 : ℝ)⁻¹ * (|t|^2 * (‖z‖ * ‖w‖)) ≤ (2 : ℝ)⁻¹ * (2 * 2) :=
      mul_le_mul_of_nonneg_left hP (by norm_num)
    rw [sq_abs] at hh
    rw [hG]
    calc
      t^2 * ((2 : ℝ)⁻¹ * (‖z‖ * ‖w‖)) =
          (2 : ℝ)⁻¹ * (t^2 * (‖z‖ * ‖w‖)) := by ring
      _ ≤ 2 := by norm_num at hh ⊢; exact hh
  refine ⟨h0, (le_div_iff₀ (by nlinarith [sq_nonneg t] : 0 < 1+t^2)).mpr ?_⟩
  calc
    ‖G‖ * (1+t^2) = ‖G‖ + t^2 * ‖G‖ := by ring
    _ ≤ 8 := by linarith

end TuranConvex
