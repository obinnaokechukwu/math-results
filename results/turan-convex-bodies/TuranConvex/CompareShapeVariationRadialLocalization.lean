module

public import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

public section

open scoped RealInnerProductSpace

namespace TuranConvex

/-- First localization of an actual admissible normal competitor in
the radial quotient from the C¹ variation proof. It need not be a
minimizer: beating the same-direction competitor already suffices. -/
theorem compareShapeVariation_radialQuotient_localization
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (θ ω : E) (hθ : ‖θ‖ = 1) (hω : ‖ω‖ = 1)
    (heightθ heightω L s : ℝ) (hL : 0 ≤ L) (hHalf : (1/2 : ℝ) ≤ heightθ)
    (hCos : 0 < inner ℝ θ ω) (hComp : heightω / inner ℝ θ ω ≤ heightθ)
    (hLip : heightθ - heightω ≤ L * |s| * ‖θ - ω‖) :
    ‖θ - ω‖ ≤ 4 * L * |s| := by
  let δ := ‖θ - ω‖
  let c := inner ℝ θ ω
  change 0 < c at hCos
  change heightω / c ≤ heightθ at hComp
  change heightθ - heightω ≤ L * |s| * δ at hLip
  change δ ≤ 4 * L * |s|
  have hδ : 0 ≤ δ := norm_nonneg _
  have hSq : δ ^ 2 = 2 * (1 - c) := by
    change ‖θ - ω‖ ^ 2 = 2 * (1 - inner ℝ θ ω)
    rw [norm_sub_sq_real, hθ, hω]
    ring
  have hnc : 0 ≤ 1 - c := by
    have hS := sq_nonneg δ
    rw [hSq] at hS
    linarith only [hS]
  have hRatio : heightω ≤ heightθ * c := (div_le_iff₀ hCos).mp hComp
  have hGap : heightθ * (1 - c) ≤ heightθ - heightω := by
    rw [mul_sub, mul_one]
    exact sub_le_sub_left hRatio heightθ
  have hb : δ^2 / 4 ≤ L * |s| * δ := calc
    δ^2 / 4 = (1/2 : ℝ) * (1-c) := by rw [hSq]; ring
    _ ≤ heightθ * (1-c) := mul_le_mul_of_nonneg_right hHalf hnc
    _ ≤ heightθ - heightω := hGap
    _ ≤ _ := hLip
  by_cases hz : δ = 0
  · rw [hz]
    exact mul_nonneg (mul_nonneg (by norm_num) hL) (abs_nonneg s)
  · apply le_of_mul_le_mul_right _ (lt_of_le_of_ne hδ (Ne.symm hz))
    have hb' := (div_le_iff₀ (by norm_num : (0 : ℝ) < 4)).mp hb
    calc
      δ * δ = δ^2 := (pow_two δ).symm
      _ ≤ (L * |s| * δ) * 4 := hb'
      _ = (4 * L * |s|) * δ := by ring

end TuranConvex
