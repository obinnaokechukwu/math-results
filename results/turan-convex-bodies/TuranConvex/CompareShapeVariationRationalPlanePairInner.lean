module
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

public section

namespace TuranConvex

/-- The literal two-coordinate dot product is invariant under the rational rotation. -/
theorem compareShapeVariation_rationalPlanePairInner (t x y X Y : ℝ) :
    let a := (4 - t ^ 2) / (4 + t ^ 2)
    let b := (t * 4) / (4 + t ^ 2)
    (a*x+b*y)*(a*X+b*Y)+(a*y-b*x)*(a*Y-b*X) = x*X+y*Y := by
  let a : ℝ := (4 - t ^ 2) / (4 + t ^ 2)
  let b : ℝ := (t * 4) / (4 + t ^ 2)
  have hD : (4 : ℝ) + t ^ 2 ≠ 0 :=
    (add_pos_of_pos_of_nonneg (by norm_num : (0 : ℝ) < 4) (sq_nonneg t)).ne'
  have hab : a ^ 2 + b ^ 2 = 1 := by
    dsimp only [a, b]
    field_simp [hD]
    ring
  change (a*x+b*y)*(a*X+b*Y)+(a*y-b*x)*(a*Y-b*X) = x*X+y*Y
  calc
    _ = (a ^ 2 + b ^ 2)*(x*X+y*Y) := by ring
    _ = _ := by rw [hab, one_mul]

end TuranConvex
