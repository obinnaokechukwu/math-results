module
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.NormNum

public section

namespace TuranConvex

/-- Exact normalized rational rotation coefficients at every real time. -/
theorem compareShapeVariation_rationalPlaneCoefficients (t : ℝ) :
    let D (s : ℝ) := 4 + s ^ 2
    let A (s : ℝ) := (4 - s ^ 2) / D s
    let B (s : ℝ) := (s * 4) / D s
    (0 < D t) ∧
    HasDerivAt A (((-(2 * t)) * D t - (4 - t ^ 2) * (2 * t)) / (D t) ^ 2) t ∧
    HasDerivAt B ((4 * D t - (t * 4) * (2 * t)) / (D t) ^ 2) t ∧
    A 0 = 1 ∧ B 0 = 0 ∧ HasDerivAt A 0 0 ∧ HasDerivAt B 1 0 := by
  dsimp only
  have hD (s : ℝ) : 0 < (4 : ℝ) + s ^ 2 :=
    add_pos_of_pos_of_nonneg (by norm_num) (sq_nonneg s)
  have hSq (s : ℝ) : HasDerivAt (fun u : ℝ => u ^ 2) (2 * s) s := by
    convert (hasDerivAt_id' s).fun_pow 2 using 1
    norm_num
  have hDen (s : ℝ) : HasDerivAt (fun u : ℝ => 4 + u ^ 2) (2 * s) s := by
    simpa only [zero_add] using HasDerivAt.fun_add (hasDerivAt_const s (4 : ℝ)) (hSq s)
  have hNumA (s : ℝ) : HasDerivAt (fun u : ℝ => 4 - u ^ 2) (-(2 * s)) s := by
    simpa only [zero_sub] using HasDerivAt.fun_sub (hasDerivAt_const s (4 : ℝ)) (hSq s)
  have hNumB (s : ℝ) : HasDerivAt (fun u : ℝ => u * 4) 4 s := by
    exact hasDerivAt_mul_const (x := s) (4 : ℝ)
  have hA (s : ℝ) := (hNumA s).div (hDen s) (hD s).ne'
  have hB (s : ℝ) := (hNumB s).div (hDen s) (hD s).ne'
  exact ⟨hD t, hA t, hB t, by norm_num, by norm_num, by
      have hz := hA 0
      norm_num at hz
      exact hz,
    by
      have hz := hB 0
      norm_num at hz
      exact hz⟩

end TuranConvex
