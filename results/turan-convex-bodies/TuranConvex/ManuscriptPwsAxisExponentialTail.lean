module
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

open Filter
open scoped Topology

namespace TuranConvex

public theorem manuscript_pws_constant_from_exponential_bounds_zero
    (z : ℂ) (C M : ℝ) {δ : ℝ} (hδ : 0 < δ)
    (h : ∀ t : ℝ, 0 ≤ t → ‖z‖ ≤ (C * (1+t) * Real.exp (-δ*t)) * M) :
    z = 0 := by
  have H₀ : Tendsto (fun t : ℝ => Real.exp (-δ*t)) atTop (𝓝 0) := by
    simpa only [Real.rpow_zero, one_mul] using
      tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 0 δ hδ
  have H₁ : Tendsto (fun t : ℝ => t * Real.exp (-δ*t)) atTop (𝓝 0) := by
    simpa only [Real.rpow_one] using tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 δ hδ
  have H : Tendsto (fun t : ℝ => (C * (1+t) * Real.exp (-δ*t)) * M) atTop (𝓝 0) := by
    simpa only [add_mul, mul_add, one_mul, mul_assoc, zero_add, mul_zero, zero_mul] using
      ((H₀.add H₁).const_mul C).mul_const M
  have Hz : Tendsto (fun _ : ℝ => z) atTop (𝓝 0) :=
    squeeze_zero_norm' ((eventually_ge_atTop (0 : ℝ)).mono fun t ht => h t ht) H
  exact tendsto_nhds_unique tendsto_const_nhds Hz

end TuranConvex
