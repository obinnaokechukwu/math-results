module
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace TuranConvex

/-- Exact o(s²) transfer from the weighted squared profile energy to
the unweighted angular squared energy, using the O(|s|) relative
density estimate. This is the scalar final step of TeX line 998. -/
public theorem manuscript_actual_relative_weight_asymptotic_transfer
    (W U : ℝ → ℝ) (Q C : ℝ) (hC : 0 ≤ C)
    (hW : ∀ ε > 0, ∃ δ > 0, ∀ s : ℝ, s ≠ 0 → |s| < δ →
      |W s-s^2*Q| ≤ ε*s^2)
    (hTransfer : ∃ δ₀ > 0, ∀ s : ℝ, s ≠ 0 → |s| < δ₀ →
      U s ≤ 2*W s ∧ |W s-U s| ≤ C* |s| * U s) :
    ∀ ε > 0, ∃ δ > 0, ∀ s : ℝ, s ≠ 0 → |s| < δ →
      |U s-s^2*Q| ≤ ε*s^2 := by
  intro ε hε
  let η := min 1 (ε/2)
  have hη : 0 < η := lt_min zero_lt_one (half_pos hε)
  have hη1 : η ≤ 1 := min_le_left _ _
  have hη2 : η ≤ ε/2 := min_le_right _ _
  obtain ⟨δW,hδW,hWet⟩ := hW η hη
  obtain ⟨δ₀,hδ₀,hTrans⟩ := hTransfer
  let A := 2*C*(|Q|+1)
  have hA : 0 ≤ A := by dsimp [A]; positivity
  let δB := (ε/2)/(A+1)
  have hA1 : 0 < A+1 := add_pos_of_nonneg_of_pos hA zero_lt_one
  have hδB : 0 < δB := div_pos (half_pos hε) hA1
  refine ⟨min δW (min δ₀ δB),lt_min hδW (lt_min hδ₀ hδB),?_⟩
  intro s hs hsmall
  have hsW : |s| < δW := hsmall.trans_le (min_le_left _ _)
  have hsRest : |s| < min δ₀ δB := hsmall.trans_le (min_le_right _ _)
  have hs₀ : |s| < δ₀ := hsRest.trans_le (min_le_left _ _)
  have hsB : |s| < δB := hsRest.trans_le (min_le_right _ _)
  have hWs := hWet s hs hsW
  obtain ⟨hU,hDiff⟩ := hTrans s hs hs₀
  have hWup : W s ≤ (|Q|+1)*s^2 := by
    calc
      _ ≤ s^2*Q+η*s^2 := by linarith only [(abs_le.mp hWs).2]
      _ ≤ s^2*|Q|+1*s^2 := add_le_add
        (mul_le_mul_of_nonneg_left (le_abs_self Q) (sq_nonneg _))
        (mul_le_mul_of_nonneg_right hη1 (sq_nonneg _))
      _ = _ := by ring
  have hUup : U s ≤ 2*((|Q|+1)*s^2) :=
    hU.trans (mul_le_mul_of_nonneg_left hWup zero_le_two)
  have hB : |s| * (A+1) ≤ ε/2 := ((lt_div_iff₀ hA1).mp hsB).le
  have hD : |U s-W s| ≤ (ε/2)*s^2 := by
    rw [abs_sub_comm]
    calc
      _ ≤ C* |s| * U s := hDiff
      _ ≤ C* |s| * (2*((|Q|+1)*s^2)) := mul_le_mul_of_nonneg_left hUup
        (mul_nonneg hC (abs_nonneg _))
      _ = (|s| * A)*s^2 := by dsimp [A]; ring
      _ ≤ (|s| * (A+1))*s^2 := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (show A ≤ A+1 from le_add_of_nonneg_right zero_le_one)
          (abs_nonneg _)) (sq_nonneg _)
      _ ≤ _ := mul_le_mul_of_nonneg_right hB (sq_nonneg _)
  have heq : U s-s^2*Q = (U s-W s)+(W s-s^2*Q) := by ring
  rw [heq]
  calc
    _ ≤ |U s-W s|+|W s-s^2*Q| := abs_add_le _ _
    _ ≤ (ε/2)*s^2+η*s^2 := add_le_add hD hWs
    _ ≤ (ε/2)*s^2+(ε/2)*s^2 := add_le_add le_rfl
      (mul_le_mul_of_nonneg_right hη2 (sq_nonneg _))
    _ = _ := by ring

end TuranConvex
