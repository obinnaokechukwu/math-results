module
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace TuranLiteralPoisson

public theorem cauchy_coordinate_scaling (a y : ℝ) (ha : 0 < a) :
    2 * a / (a^2 + y^2) =
      ((2 * Real.pi) * a⁻¹) * ((1 / (1 + (a⁻¹ * y)^2)) / Real.pi) := by
  have hp : Real.pi ≠ 0 := Real.pi_pos.ne'
  have hn : a^2 + y^2 ≠ 0 := by positivity
  have hn' : 1 + (a⁻¹ * y)^2 ≠ 0 := by positivity
  field_simp [ha.ne', hp, hn, hn']
end TuranLiteralPoisson
