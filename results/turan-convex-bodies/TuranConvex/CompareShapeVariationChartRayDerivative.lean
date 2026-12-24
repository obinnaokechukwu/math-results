module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add

public section

namespace TuranConvex

theorem compareShapeVariation_positiveChartRay_hasDerivAt
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (θ z : E) (r : ℝ) (h : 0 < 1-r^2*‖z‖^2) :
    HasDerivAt (fun v : ℝ => v • z + Real.sqrt (1-v^2*‖z‖^2) • θ)
      (z + ((-(2*r*‖z‖^2))/(2*Real.sqrt (1-r^2*‖z‖^2))) • θ) r := by
  have hrad : HasDerivAt (fun v : ℝ => 1-v^2*‖z‖^2)
      (-(2*r*‖z‖^2)) r := by
    have hp := (hasDerivAt_id r).pow 2
    change HasDerivAt (fun v : ℝ => v^2) ((2 : ℝ) * r^1 * 1) r at hp
    have hp' : HasDerivAt (fun v : ℝ => v^2) (2*r) r := by
      simpa only [pow_one, mul_one] using hp
    have hm : HasDerivAt (fun v : ℝ => v^2 * ‖z‖^2) (2*r*‖z‖^2) r :=
      hp'.mul_const (‖z‖^2)
    exact HasDerivAt.const_sub (1 : ℝ) hm
  have hleft : HasDerivAt (fun v : ℝ => v • z) z r := by
    simpa only [id, one_smul] using (hasDerivAt_id r).smul_const z
  exact HasDerivAt.add hleft ((hrad.sqrt h.ne').smul_const θ)

end TuranConvex
