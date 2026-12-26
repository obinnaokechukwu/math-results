module

public import OriginalPaperRealLogRoundRate
public import Mathlib.Basic.ENNReal.Real

public section
namespace TwoTapes.TrailingInput
open scoped ENNReal

/-- Same extended expectation, including the case of infinite work.
No taking toReal of the expectation and no change to the selected
word, real work variable, or the standard fair law. -/
theorem original_paper_real_log_lower_of_rational_expected
    (T A : Nat) (time : 4≤T) (positiveA : 0<A) (E : ℝ≥0∞)
    (checked : ENNReal.ofReal
      ((mkRat (T*(T.log2+1) : Nat) (2*(A*T.log2.log2)) : Rat) : ℝ) ≤ E) :
    ENNReal.ofReal (originalPaperRealRoundRate (((T+1 : Nat) : ℝ))/(8*(A : ℝ))) ≤ E :=
  (ENNReal.ofReal_le_ofReal
    (original_paper_real_round_rate_le_floored_ratio T A time positiveA)).trans checked

end TwoTapes.TrailingInput
