module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open Set
namespace TuranConvex

/-- Exact interior bound for the original central latitude radial square root. -/
public theorem manuscript_central_latitude_interior_radius_lower (y : ℝ) (H : y∈Icc (-7/8:ℝ) (7/8)) :
    (1/4:ℝ)≤Real.sqrt (1-y^2) := by
  have hEnds := mem_Icc.mp H
  have ha : |y|≤7/8 := abs_le.mpr ⟨by linarith only [hEnds.1], hEnds.2⟩
  have hC := pow_le_pow_left₀ (abs_nonneg y) ha 2
  rw [sq_abs] at hC
  have hSQ : (Real.sqrt (1-y^2))^2=1-y^2 := Real.sq_sqrt (by linarith only [hC])
  have hLo : (1/4:ℝ)≤Real.sqrt (1-y^2) := by
    by_contra! hh
    have hS := (sq_lt_sq₀ (Real.sqrt_nonneg _) (by norm_num : (0:ℝ)≤1/4)).2 hh
    nlinarith only [hC,hSQ,hS]
  exact hLo

end TuranConvex
