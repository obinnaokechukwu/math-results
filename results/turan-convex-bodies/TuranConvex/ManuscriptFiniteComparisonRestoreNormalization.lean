module
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

namespace TuranConvex

public theorem manuscript_finite_comparison_restore_normalization
    (b vol I ℰ oneNorm scaledGap dK : ℝ)
    (hb : 0 < b) (hv : 0 < vol) (hI : vol ≤ I) (_hℰ : 0 ≤ ℰ)
    (hOne : oneNorm = b/vol)
    (hValue : b/vol-b/I ≤ ℰ)
    (hGap : scaledGap ≤ 4*(Real.sqrt oneNorm * Real.sqrt ℰ + ℰ))
    (hTri : dK ≤ (I/b)*scaledGap + I/vol - 1) :
    dK ≤ (I/b) * (4 * (Real.sqrt (b/vol) * Real.sqrt ℰ) + 5*ℰ) := by
  have hIp : 0 < I := lt_of_lt_of_le hv hI
  have hRatio : 0 ≤ I/b := div_nonneg hIp.le hb.le
  have hIdentity : (I/b)*(b/vol-b/I) = I/vol-1 := by
    field_simp [hb.ne',hv.ne',hIp.ne']
  have hExtra : I/vol-1 ≤ (I/b)*ℰ := by
    rw [← hIdentity]
    exact mul_le_mul_of_nonneg_left hValue hRatio
  have hMain := mul_le_mul_of_nonneg_left hGap hRatio
  rw [hOne] at hMain
  nlinarith only [hTri,hMain,hExtra]

public theorem manuscript_finite_comparison_dimensional_constant
    (b vol I ℰ M : ℝ) (hb : 0 < b) (hv : 0 < vol) (_hI : vol ≤ I) (hℰ : 0 ≤ ℰ)
    (hlo : b/M ≤ vol) (hhi : I ≤ M^2*b) (hM : 1 ≤ M) :
    (I/b)*(4*(Real.sqrt (b/vol)*Real.sqrt ℰ)+5*ℰ) ≤
      (M^2*(4*Real.sqrt M+5))*(Real.sqrt ℰ+ℰ) := by
  have hMp : 0 < M := zero_lt_one.trans_le hM
  have hRatio : I/b ≤ M^2 := (div_le_iff₀ hb).2 hhi
  have hRoot : Real.sqrt (b/vol) ≤ Real.sqrt M := by
    apply Real.sqrt_le_sqrt
    apply (div_le_iff₀ hv).2
    simpa only [mul_comm] using (div_le_iff₀ hMp).1 hlo
  have hE : 0 ≤ Real.sqrt ℰ := Real.sqrt_nonneg _
  have hT : 0 ≤ 4*(Real.sqrt (b/vol)*Real.sqrt ℰ)+5*ℰ :=
    add_nonneg (mul_nonneg (by norm_num) (mul_nonneg (Real.sqrt_nonneg _) hE)) (mul_nonneg (by norm_num) hℰ)
  have H0 := mul_le_mul_of_nonneg_right hRatio hT
  have H1 := mul_le_mul_of_nonneg_right hRoot hE
  have H2 := mul_le_mul_of_nonneg_left H1 (show 0 ≤ 4*M^2 by positivity)
  have H3 := mul_nonneg (show 0 ≤ 5*M^2 by positivity) hE
  have H4 := mul_nonneg (show 0 ≤ 4*M^2*Real.sqrt M by positivity) hℰ
  nlinarith only [H0,H2,H3,H4]

end TuranConvex
