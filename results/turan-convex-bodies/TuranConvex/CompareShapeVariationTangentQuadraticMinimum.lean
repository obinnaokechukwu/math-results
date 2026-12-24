module

public import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

public section

namespace TuranConvex

/-- The actual minimizing value is trapped by the tangent quadratic:
one comparison at its localized coordinate and one at the signed
trial coordinate `-g` suffice. This does not assert the chart errors. -/
theorem compareShapeVariation_tangentQuadratic_minimumComparison
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (g z : E) (base radialValue trialValue ε : ℝ)
    (hOrdered : radialValue ≤ trialValue)
    (hAtMin : |radialValue - (base + inner ℝ g z + ‖z‖^2 / 2)| ≤ ε)
    (hAtTrial : |trialValue - (base + inner ℝ g (-g) + ‖-g‖^2 / 2)| ≤ ε) :
    |radialValue - (base - ‖g‖^2 / 2)| ≤ ε := by
  let Q := fun v : E => base + inner ℝ g v + ‖v‖^2 / 2
  let qmin : ℝ := base - ‖g‖^2 / 2
  have hSquare (v : E) : Q v = qmin + ‖g + v‖^2 / 2 := by
    dsimp only [Q, qmin]
    rw [norm_add_sq_real]
    ring
  have hLower : qmin ≤ Q z := by
    rw [hSquare]
    exact le_add_of_nonneg_right (div_nonneg (sq_nonneg _) (by norm_num))
  have hTest : Q (-g) = qmin := by
    rw [hSquare, add_neg_cancel, norm_zero]
    norm_num
  have hz : |radialValue - Q z| ≤ ε := hAtMin
  have ht : |trialValue - Q (-g)| ≤ ε := hAtTrial
  have hzLow := (abs_le.mp hz).1
  have htHigh := (abs_le.mp ht).2
  rw [hTest] at htHigh
  change |radialValue - qmin| ≤ ε
  apply abs_le.mpr
  constructor
  · linarith only [hzLow, hLower]
  · linarith only [htHigh, hOrdered]

end TuranConvex
