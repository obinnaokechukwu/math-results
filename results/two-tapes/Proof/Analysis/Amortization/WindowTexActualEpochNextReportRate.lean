module
public import OriginalPaperBaseTwoLogScalars
import all OriginalPaperBaseTwoLogScalars
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

@[expose] public section
namespace TwoTapes.TrailingInput

/-- A completed command prefix may use the following pre-report.
The literal manuscript shifted base-two rate at T+1 costs at most
a fixed factor four of the original rate at T, for T≥1. This is
not an unshifted asymptotic surrogate. -/
theorem texEpochNextReportRate (T : ℝ) (hT : 1≤T) :
    originalPaperRealRoundRate (T+1) ≤ 4*originalPaperRealRoundRate T := by
  let L := originalPaperRealBaseTwoLog
  have tpos : 0<T := lt_of_lt_of_le zero_lt_one hT
  have plus3 : 0<T+3 := by linarith
  have oneLog : L 1=0 := by simpa using original_paper_base_two_log_pow 0
  have twoLog : L 2=1 := by simpa using original_paper_base_two_log_pow 1
  have ln0 : 0≤L (T+2) := original_paper_base_two_log_nonneg (by linarith)
  have ln1 : 0≤L (T+3) := original_paper_base_two_log_nonneg (by linarith)
  have powArg : T+3≤(T+2)^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hT) (sub_nonneg.mpr hT)]
  have logSquare : L ((T+2)^2)=2*L (T+2) := by
    unfold L originalPaperRealBaseTwoLog
    rw [Real.log_pow]
    change 2*Real.log (T+2)/Real.log 2=2*(Real.log (T+2)/Real.log 2)
    exact mul_div_assoc _ _ _
  have num : L (T+3)≤2*L (T+2) := (original_paper_base_two_log_mono plus3 powArg).trans (le_of_eq logSquare)
  have denIn : 1<L (T+4) := by
    rw [←twoLog]
    exact original_paper_base_two_log_strict zero_lt_two (by linarith)
  have denInPos : 0<L (T+4) := lt_trans zero_lt_one denIn
  have den0 : 0<L (L (T+4)) := by
    rw [←oneLog]
    exact original_paper_base_two_log_strict zero_lt_one denIn
  have denLe : L (L (T+4)) ≤ L (L (T+5)) :=
    original_paper_base_two_log_mono denInPos
      (original_paper_base_two_log_mono (by linarith : 0<T+4) (by linarith))
  have numerator : (T+1)*L (T+3)≤(2*T)*(2*L (T+2)) :=
    mul_le_mul (by linarith) num ln1 (mul_nonneg (by linarith) tpos.le)
  rw [original_paper_real_round_rate_unfold,original_paper_real_round_rate_unfold]
  change (T+1)*L (T+1+2)/L (L (T+1+4))≤4*(T*L (T+2)/L (L (T+4)))
  rw [show T+1+2=T+3 by ring,show T+1+4=T+5 by ring]
  calc
    (T+1)*L (T+3)/L (L (T+5)) ≤ (T+1)*L (T+3)/L (L (T+4)) :=
      div_le_div_of_nonneg_left (mul_nonneg (by linarith) ln1) den0 denLe
    _ ≤ (2*T)*(2*L (T+2))/L (L (T+4)) :=
      div_le_div_of_nonneg_right numerator den0.le
    _ = 4*(T*L (T+2)/L (L (T+4))) := by ring

end TwoTapes.TrailingInput
