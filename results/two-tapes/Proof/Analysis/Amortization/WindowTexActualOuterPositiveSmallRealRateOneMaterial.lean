module
public import OriginalPaperBaseTwoLogScalars
import all OriginalPaperBaseTwoLogScalars
import Mathlib.Tactic.Linarith

@[expose] public section
namespace TwoTapes.TrailingInput

/-- On the three positive initial horizons the literal shifted
base-two manuscript rate is at least one. This absorbs the actual
uniform early paid cap without changing the rate convention. -/
theorem texActualOuterPositiveSmallRealRateOneMaterial
    (T : ℝ) (lower : 1≤T) (upper : T≤3) :
    1≤originalPaperRealRoundRate T :=by
  let L:=originalPaperRealBaseTwoLog
  have oneLog : L 1=0 :=by simpa using original_paper_base_two_log_pow 0
  have twoLog : L 2=1 :=by simpa using original_paper_base_two_log_pow 1
  have denInput : 1<L (T+4) :=by
    rw [←twoLog]
    exact original_paper_base_two_log_strict zero_lt_two (by linarith)
  have denPos : 0<L (L (T+4)) :=by
    rw [←oneLog]
    exact original_paper_base_two_log_strict zero_lt_one denInput
  have innerBound : L (T+4)≤3 :=calc
    _≤L ((2:ℝ)^3):=original_paper_base_two_log_mono (by linarith) (by nlinarith)
    _=3:=by simpa using original_paper_base_two_log_pow 3
  have denBound : L (L (T+4))≤L (T+2):=
    (original_paper_base_two_log_mono (lt_trans zero_lt_one denInput) innerBound).trans
      (original_paper_base_two_log_mono (by linarith : (0:ℝ)<3) (by linarith))
  have nnon : 0≤L (T+2):=original_paper_base_two_log_nonneg (by linarith)
  have numer : L (T+2)≤T*L (T+2) :=by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right lower nnon
  rw [original_paper_real_round_rate_unfold]
  change 1≤T*L (T+2)/L (L (T+4))
  exact (le_div_iff₀ denPos).mpr (by simpa only [one_mul] using denBound.trans numer)

end TwoTapes.TrailingInput
