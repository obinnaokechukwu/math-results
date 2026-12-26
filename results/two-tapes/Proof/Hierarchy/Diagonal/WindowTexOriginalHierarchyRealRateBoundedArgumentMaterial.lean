module
public import WindowTexOriginalHierarchyRealRateScalingMaterial
import all OriginalPaperBaseTwoLogScalars
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
namespace TwoTapes.TrailingInput

/-- The shifted manuscript rate is nondecreasing up to one fixed
multiplicative constant on all real x≥1. This explicit comparison
is enough to pass from an actual bounded first halt T to the given
ordinary time bound, without assuming exact monotonicity of F or
charging any unexecuted padding. -/
theorem texHierarchyRealRateBoundedArgumentMaterial (x y : ℝ) (xOne : 1≤x) (xy : x≤y):
    originalPaperRealRoundRate x≤(1+1/(Real.log 2)^2)*originalPaperRealRoundRate y:=by
  let L:=originalPaperRealBaseTwoLog
  let c:=y/x
  let d:=Real.log 2
  let C:=1+1/d^2
  have xp : 0<x:=by linarith
  have yp : 0<y:=by linarith
  have dp : 0<d:=Real.log_pos (by norm_num)
  have d2 : 0<d^2:=by nlinarith
  have cOne : 1≤c:=(le_div_iff₀ xp).mpr (by simpa only [mul_one,one_mul] using xy)
  have cp : 0<c:=by linarith
  have cx : c*x=y:=div_mul_cancel₀ y xp.ne'
  have lc : 0≤L c:=original_paper_base_two_log_nonneg cOne
  have lcb : L c≤(c-1)/d:=by
    change Real.log c/d≤(c-1)/d
    exact div_le_div_of_nonneg_right (Real.log_le_sub_one_of_pos cp) dp.le
  have Ltwo : L 2=1:=by simpa using original_paper_base_two_log_pow 1
  have Lfour : L 4=2:=by
    have h:=original_paper_base_two_log_pow 2
    norm_num at h
    exact h
  have xLog : 2≤L (x+4):=by
    rw [←Lfour]
    exact original_paper_base_two_log_mono (by norm_num) (by linarith)
  have xLogPos : 0<L (x+4):=by linarith
  have denX : 1≤L (L (x+4)):=by
    rw [←Ltwo]
    exact original_paper_base_two_log_mono (by norm_num) xLog
  have denXp : 0<L (L (x+4)):=by linarith
  have denYp : 0<L (L (y+4)):=denXp.trans_le
    (original_paper_base_two_log_mono xLogPos
      (original_paper_base_two_log_mono (by linarith) (by linarith)))
  have mulLog : L (c*(x+4))=L c+L (x+4):=by
    unfold L originalPaperRealBaseTwoLog
    rw [Real.log_mul cp.ne' (show x+4≠0 by linarith)]
    ring
  have inner : L (y+4)≤(1+L c)*L (x+4):=calc
    _≤L (c*(x+4)):=original_paper_base_two_log_mono (by linarith) (by nlinarith)
    _=L c+L (x+4):=mulLog
    _≤_:=by nlinarith [mul_nonneg lc (show 0≤L (x+4)-1 by linarith)]
  have yLogPos : 0<L (y+4):=xLogPos.trans_le
    (original_paper_base_two_log_mono (by linarith) (by linarith))
  have outerLog : L ((1+L c)*L (x+4))=L (1+L c)+L (L (x+4)):=by
    change originalPaperRealBaseTwoLog ((1+L c)*L (x+4))=
      originalPaperRealBaseTwoLog (1+L c)+originalPaperRealBaseTwoLog (L (x+4))
    unfold originalPaperRealBaseTwoLog
    rw [Real.log_mul (show 1+L c≠0 by linarith) xLogPos.ne']
    ring
  have outerBound : L (1+L c)≤(c-1)/d^2:=calc
    _≤L c/d:=by
      change Real.log (1+L c)/d≤L c/d
      apply div_le_div_of_nonneg_right _ dp.le
      have h:=Real.log_le_sub_one_of_pos (show 0<1+L c by linarith)
      linarith
    _≤((c-1)/d)/d:=div_le_div_of_nonneg_right lcb dp.le
    _=_:=by rw [div_div,pow_two]
  have invNonneg : 0≤1/d^2:=div_nonneg (by norm_num) d2.le
  have cDen : L (L (x+4))≤c*L (L (x+4)):=by
    nlinarith [mul_nonneg (sub_nonneg.mpr cOne) denXp.le]
  have lower : c-1≤c*L (L (x+4)):=by
    nlinarith [mul_nonneg cp.le (sub_nonneg.mpr denX)]
  have denBound : L (L (y+4))≤C*c*L (L (x+4)):=calc
    _≤L ((1+L c)*L (x+4)):=original_paper_base_two_log_mono yLogPos inner
    _=L (1+L c)+L (L (x+4)):=outerLog
    _≤(c-1)/d^2+L (L (x+4)):=add_le_add outerBound (le_refl (L (L (x+4))))
    _=(c-1)*(1/d^2)+L (L (x+4)):=by ring
    _≤(c*L (L (x+4)))*(1/d^2)+c*L (L (x+4)):=
      add_le_add (mul_le_mul_of_nonneg_right lower invNonneg) cDen
    _=_:=by unfold C;ring
  have Cnonneg : 0≤C:=by unfold C;linarith
  have numX : 0≤x*L (x+2):=mul_nonneg xp.le (original_paper_base_two_log_nonneg (by linarith))
  have numBound : c*(x*L (x+2))≤y*L (y+2):=calc
    _=y*L (x+2):=by rw [←cx];ring
    _≤_:=mul_le_mul_of_nonneg_left (original_paper_base_two_log_mono (by linarith) (by linarith)) yp.le
  have cross : (x*L (x+2))*L (L (y+4))≤(C*(y*L (y+2)))*L (L (x+4)):=calc
    _≤(x*L (x+2))*(C*c*L (L (x+4))):=mul_le_mul_of_nonneg_left denBound numX
    _=(c*(x*L (x+2)))*(C*L (L (x+4))):=by ring
    _≤(y*L (y+2))*(C*L (L (x+4))):=mul_le_mul_of_nonneg_right numBound (mul_nonneg Cnonneg denXp.le)
    _=_:=by ring
  rw [original_paper_real_round_rate_unfold,original_paper_real_round_rate_unfold]
  change x*L (x+2)/L (L (x+4))≤C*(y*L (y+2)/L (L (y+4)))
  calc
    _≤(C*(y*L (y+2)))/L (L (y+4)):=(div_le_div_iff₀ denXp denYp).mpr cross
    _=_:=by ring

end TwoTapes.TrailingInput
