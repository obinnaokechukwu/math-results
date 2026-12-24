module
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

open Filter
open scoped Topology

namespace TuranConvex

public theorem manuscript_complex_local_descent_scalar
    (r : ℝ) (hr₀ : 0 < r) (hr₁ : r ≤ 1) (w : ℂ) (hw : ‖w-1‖ < 1/2) :
    ‖1 - (r : ℂ) * w‖ < 1 := by
  have hEq : 1 - (r : ℂ) * w = (↑(1-r) : ℂ) + (r : ℂ) * (1-w) := by
    push_cast
    ring
  have hAbs : ‖(↑(1-r) : ℂ)‖ = 1-r := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hr₁)]
  have hR : ‖(r : ℂ)‖ = r := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr₀]
  have hh := mul_lt_mul_of_pos_left hw hr₀
  calc
    _ ≤ ‖(↑(1-r) : ℂ)‖ + ‖(r : ℂ) * (1-w)‖ := by rw [hEq]; exact norm_add_le _ _
    _ = 1-r + r * ‖w-1‖ := by rw [hAbs, norm_mul, hR, norm_sub_rev]
    _ < 1 := by nlinarith only [hr₀, hh]

public theorem manuscript_complex_first_nonzero_local_factor_strict_descent
    (A : ℂ) (hA : A ≠ 0) (m : ℕ) (hm : 0 < m)
    (S : ℂ → ℂ) (hS : ContinuousAt S 0) (hS₀ : S 0 ≠ 0) :
    ∃ w : ℂ, ‖A + w^m * S w‖ < ‖A‖ := by
  let v : ℂ := (-A / S 0) ^ ((m : ℂ)⁻¹)
  have hv : v^m = -A / S 0 := Complex.cpow_nat_inv_pow _ hm.ne'
  let R (t : ℝ) := S ((t : ℂ)*v) / S 0
  have hR₀ : R 0 = 1 := by
    unfold R
    rw [Complex.ofReal_zero, zero_mul, div_self hS₀]
  have hMap : Continuous (fun t : ℝ => (t : ℂ)*v) :=
    Complex.continuous_ofReal.mul continuous_const
  have hR : ContinuousAt R 0 := by
    have H := hMap.continuousAt (x := (0 : ℝ))
    have hZ : (fun t : ℝ => (t : ℂ)*v) 0 = (0 : ℂ) := by simp only [Complex.ofReal_zero, zero_mul]
    exact (hS.comp_of_eq H hZ).div_const _
  have hNear : ∀ᶠ t : ℝ in 𝓝 0, ‖R t - 1‖ < 1/2 := by
    have H : Tendsto R (𝓝 (0 : ℝ)) (𝓝 (1 : ℂ)) := hR₀ ▸ hR
    have hHalf : 0 < (1/2 : ℝ) := by norm_num
    exact (H.eventually (Metric.ball_mem_nhds (1 : ℂ) hHalf)).mono
      (fun _ hx => by simpa only [Metric.mem_ball, dist_eq_norm] using hx)
  obtain ⟨ε,hε,he⟩ := Metric.eventually_nhds_iff.mp hNear
  let t : ℝ := min (ε/2) (1/2)
  have ht : 0 < t := lt_min (by linarith only [hε]) (by norm_num)
  have ht₁ : t ≤ 1 := (min_le_right _ _).trans (by norm_num)
  have htε : t < ε := (min_le_left _ _).trans_lt (by linarith only [hε])
  have hDist : dist t (0 : ℝ) < ε := by
    rw [Real.dist_eq, sub_zero, abs_of_pos ht]
    exact htε
  have hh := manuscript_complex_local_descent_scalar (t^m) (pow_pos ht _) (pow_le_one₀ ht.le ht₁)
    (R t) (he hDist)
  refine ⟨(t : ℂ)*v,?_⟩
  have hAlg : A + ((t : ℂ)*v)^m * S ((t : ℂ)*v) =
      A * (1 - (↑(t^m) : ℂ) * R t) := by
    rw [mul_pow,hv,Complex.ofReal_pow]
    unfold R
    field_simp [hS₀]
    ring
  rw [hAlg,norm_mul]
  exact mul_lt_of_lt_one_right (norm_pos_iff.mpr hA) hh

end TuranConvex
