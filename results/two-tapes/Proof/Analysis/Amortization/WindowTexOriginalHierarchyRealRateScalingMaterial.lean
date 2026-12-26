module
public import OriginalPaperBaseTwoLogScalars
import all OriginalPaperBaseTwoLogScalars
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
namespace TwoTapes.TrailingInput

/-- Exact shifted manuscript F(ct)/F(t) bounded for each fixed c≥1,
uniformly for t≥1. The denominator is positive and monotonically
larger at ct; the numerator's base-two logarithm increases by at most
L(c), which is absorbed using L(t+2)≥1. -/
theorem texHierarchyFixedMultiplicativeRealRateMaterial (c t : ℝ)
    (cOne : 1≤c) (tOne : 1≤t):
    originalPaperRealRoundRate (c*t)≤(c*(1+originalPaperRealBaseTwoLog c))*originalPaperRealRoundRate t :=by
  let L:=originalPaperRealBaseTwoLog
  have cpos : 0<c:=by linarith
  have tpos : 0<t:=by linarith
  have prodGe : t≤c*t:=by nlinarith [mul_nonneg (sub_nonneg.mpr cOne) tpos.le]
  have oneLog : L 1=0:=by simpa using original_paper_base_two_log_pow 0
  have twoLog : L 2=1:=by simpa using original_paper_base_two_log_pow 1
  have lc : 0≤L c:=original_paper_base_two_log_nonneg cOne
  have logT : 1≤L (t+2):=by
    rw [←twoLog]
    exact original_paper_base_two_log_mono zero_lt_two (by linarith)
  have logSum : L (c*(t+2))=L c+L (t+2):=by
    unfold L originalPaperRealBaseTwoLog
    rw [Real.log_mul cpos.ne' (show t+2≠0 by linarith)]
    ring
  have logBound : L (c*t+2)≤(1+L c)*L (t+2):=calc
    _≤L (c*(t+2)):=original_paper_base_two_log_mono (by nlinarith) (by nlinarith)
    _=L c+L (t+2):=logSum
    _≤_:=by nlinarith [mul_nonneg lc (sub_nonneg.mpr logT)]
  have denIn : 1<L (t+4):=by
    rw [←twoLog]
    exact original_paper_base_two_log_strict zero_lt_two (by linarith)
  have den0 : 0<L (L (t+4)):=by
    rw [←oneLog]
    exact original_paper_base_two_log_strict zero_lt_one denIn
  have denLe : L (L (t+4))≤L (L (c*t+4)):=
    original_paper_base_two_log_mono (by linarith) (original_paper_base_two_log_mono (by linarith) (by linarith))
  have numerator : c*t*L (c*t+2)≤(c*(1+L c))*(t*L (t+2)):=calc
    _≤c*t*((1+L c)*L (t+2)):=mul_le_mul_of_nonneg_left logBound (mul_nonneg cpos.le tpos.le)
    _=_:=by ring
  have coefficientNonneg : 0≤c*(1+L c):=mul_nonneg cpos.le (by linarith)
  have productNonneg : 0≤(c*(1+L c))*(t*L (t+2)):=mul_nonneg coefficientNonneg (mul_nonneg tpos.le (by linarith))
  rw [original_paper_real_round_rate_unfold,original_paper_real_round_rate_unfold]
  change c*t*L (c*t+2)/L (L (c*t+4))≤(c*(1+L c))*(t*L (t+2)/L (L (t+4)))
  calc
    _≤(c*(1+L c))*(t*L (t+2))/L (L (c*t+4)):=
      div_le_div_of_nonneg_right numerator (den0.le.trans denLe)
    _≤(c*(1+L c))*(t*L (t+2))/L (L (t+4)):=
      div_le_div_of_nonneg_left productNonneg den0 denLe
    _=_:=by ring

end TwoTapes.TrailingInput
