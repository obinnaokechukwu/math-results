module
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.Convex.Basic
import Mathlib.Tactic.Linarith

open Set

namespace TuranConvex

public theorem manuscript_boaskac_nested_minimizers_midpoint_distance_sq
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hPar : ∀ x y : E, ‖x+y‖^2 + ‖x-y‖^2 = 2 * (‖x‖^2 + ‖y‖^2))
    {A : Set E} (hA : Convex ℝ A) {x y : E} (hx : x ∈ A) (hy : y ∈ A)
    (hMin : ∀ z ∈ A, ‖x‖ ≤ ‖z‖) :
    ‖x-y‖^2 ≤ 2 * (‖y‖^2 - ‖x‖^2) := by
  let a : ℝ := 1/2
  have ha : 0 ≤ a := by norm_num [a]
  have hAdd : a+a = 1 := by norm_num [a]
  have hMid : a • (x+y) ∈ A := by
    rw [smul_add]
    exact hA hx hy ha ha hAdd
  have hB := hMin _ hMid
  rw [norm_smul, Real.norm_of_nonneg ha] at hB
  have hB' : 2 * ‖x‖ ≤ ‖x+y‖ := by
    dsimp only [a] at hB
    linarith only [hB]
  have hSq : (2 * ‖x‖)^2 ≤ ‖x+y‖^2 :=
    pow_le_pow_left₀ (mul_nonneg zero_le_two (norm_nonneg _)) hB' 2
  nlinarith only [hSq, hPar x y]

end TuranConvex
