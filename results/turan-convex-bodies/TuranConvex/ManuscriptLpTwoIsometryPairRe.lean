module
public import TuranConvex.ManuscriptLpTwoResidualQuadratic
public import Mathlib.Tactic.Linarith

open MeasureTheory
open scoped ComplexConjugate

namespace TuranConvex

public theorem manuscript_Lp2_isometry_pair_re
    {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (T : Lp ℂ 2 μ →ₗᵢ[ℂ] Lp ℂ 2 μ) (r u : Lp ℂ 2 μ) :
    (∫ x, T r x * conj (T u x) ∂μ).re =
      (∫ x, r x * conj (u x) ∂μ).re := by
  have h₁ := manuscript_complex_Lp2_norm_sq_sub_real_smul r u 1
  have h₂ := manuscript_complex_Lp2_norm_sq_sub_real_smul (T r) (T u) 1
  have hmap := T.norm_map (r - ((1 : ℝ) : ℂ) • u)
  rw [map_sub, map_smul] at hmap
  rw [hmap, T.norm_map r, T.norm_map u] at h₂
  linarith

end TuranConvex
