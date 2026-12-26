module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

public section
namespace TwoTapes.TrailingInput

/-- Base two, with the actual real logarithm. The definition is exposed
for shared statement checking. -/
@[expose] noncomputable def originalPaperRealBaseTwoLog (t : ℝ) : ℝ :=
  Real.log t / Real.log 2

/-- The exact manuscript rate, not an unshifted asymptotic proxy. -/
@[expose] noncomputable def originalPaperRealRoundRate (u : ℝ) : ℝ :=
  u * originalPaperRealBaseTwoLog (u+2) /
    originalPaperRealBaseTwoLog (originalPaperRealBaseTwoLog (u+4))

/-- Consumers can use this equality without unfolding private log machinery. -/
theorem original_paper_real_round_rate_unfold (u : ℝ) :
    originalPaperRealRoundRate u =
      u * originalPaperRealBaseTwoLog (u+2) /
        originalPaperRealBaseTwoLog (originalPaperRealBaseTwoLog (u+4)) := (rfl)

private theorem real_log_two_pos : 0<Real.log 2 :=
  Real.log_pos one_lt_two

theorem original_paper_base_two_log_pow (n : Nat) :
    originalPaperRealBaseTwoLog ((2 : ℝ)^n) = (n : ℝ) := by
  unfold originalPaperRealBaseTwoLog
  rw [Real.log_pow, mul_div_cancel_right₀ _ real_log_two_pos.ne']

theorem original_paper_base_two_log_mono {x y : ℝ} (px : 0<x) (xy : x≤y) :
    originalPaperRealBaseTwoLog x ≤ originalPaperRealBaseTwoLog y :=
  div_le_div_of_nonneg_right (Real.log_le_log px xy) real_log_two_pos.le

theorem original_paper_base_two_log_strict {x y : ℝ} (px : 0<x) (xy : x<y) :
    originalPaperRealBaseTwoLog x < originalPaperRealBaseTwoLog y :=
  (div_lt_div_iff_of_pos_right real_log_two_pos).2 (Real.log_lt_log px xy)

theorem original_paper_base_two_log_nonneg {x : ℝ} (hx : 1≤x) :
    0≤originalPaperRealBaseTwoLog x :=
  div_nonneg (Real.log_nonneg hx) real_log_two_pos.le

end TwoTapes.TrailingInput
