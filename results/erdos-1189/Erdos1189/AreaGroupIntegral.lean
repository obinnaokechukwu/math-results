module
public import Erdos1189.AreaModel
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

@[expose] public section
namespace Erdos1189
open MeasureTheory intervalIntegral Set

/-- The row class is fixed before t is chosen. Averaging the true
pointwise upper bound over 0<t<1 yields the exact area contribution. -/
theorem area_group_integral (s m D A B:ℝ) (hm:0<m)
    (h:∀ t:ℝ,0<t→t≤1→D≤areaHeight (s+t*m)+A+B*Real.log (2/t)) :
    m*D≤(∫ u in s..s+m,areaHeight u)+m*(A+B*(1+Real.log 2)) := by
  let F:ℝ→ℝ:=fun t=>areaHeight (s+m*t)
  let G:ℝ→ℝ:=fun t=>Real.log 2-Real.log t
  have hFmono:Monotone F:=by
    intro x y hxy
    exact areaHeight_mono (add_le_add_right (mul_le_mul_of_nonneg_left hxy hm.le) s)
  have hF:IntervalIntegrable F volume 0 1 := hFmono.intervalIntegrable
  have hG:IntervalIntegrable G volume 0 1 :=
    intervalIntegrable_const.sub intervalIntegrable_log'
  have hR:IntervalIntegrable (fun t=>F t+A+B*G t) volume 0 1 :=
    (hF.add intervalIntegrable_const).add (hG.const_mul B)
  have hInt : (∫ t in (0:ℝ)..1,D)≤∫ t in (0:ℝ)..1,F t+A+B*G t := by
    apply intervalIntegral.integral_mono_on_of_le_Ioo (by norm_num) intervalIntegrable_const hR
    intro t ht
    have ht0:0<t:=ht.1
    have ht1:t≤1:=ht.2.le
    have hh:=h t ht0 ht1
    rw [Real.log_div (by norm_num) ht0.ne'] at hh
    simpa only [F,G,mul_comm t m] using hh
  have hLog : (∫ t in (0:ℝ)..1,G t)=1+Real.log 2 := by
    unfold G
    rw [intervalIntegral.integral_sub intervalIntegrable_const intervalIntegrable_log',
      intervalIntegral.integral_const,integral_log]
    simp [add_comm]
  have hFI : m*(∫ t in (0:ℝ)..1,F t)=∫ u in s..s+m,areaHeight u := by
    simpa only [F,mul_comm m (∫ t in (0:ℝ)..1,F t),smul_eq_mul,mul_zero,add_zero,mul_one] using
      (intervalIntegral.smul_integral_comp_add_mul (a:=0) (b:=1) areaHeight m s)
  rw [intervalIntegral.integral_const,intervalIntegral.integral_add (hF.add intervalIntegrable_const) (hG.const_mul B),
    intervalIntegral.integral_add hF intervalIntegrable_const,
    intervalIntegral.integral_const,intervalIntegral.integral_const_mul,hLog] at hInt
  simp only [sub_zero,one_smul] at hInt
  have hh:=mul_le_mul_of_nonneg_left hInt hm.le
  calc
    _ ≤ m*((∫ t in (0:ℝ)..1,F t)+A+B*(1+Real.log 2)) := hh
    _ = _ := by rw [←hFI];ring

/-- Remaining rows after all digit groups are processed: the true height
at s is bounded by its integral over the remaining interval. -/
theorem area_remainder_integral (s k D A:ℝ) (hsk:s≤k)
    (h:D≤areaHeight s+A) :
    (k-s)*D≤(∫ u in s..k,areaHeight u)+(k-s)*A := by
  have hi := intervalIntegral.integral_mono_on hsk
    (intervalIntegrable_const : IntervalIntegrable (fun _:ℝ=>areaHeight s) volume s k)
    (areaHeight_mono.intervalIntegrable : IntervalIntegrable areaHeight volume s k)
    (fun t ht=>areaHeight_mono ht.1)
  rw [intervalIntegral.integral_const,smul_eq_mul] at hi
  have hb:=mul_le_mul_of_nonneg_left h (sub_nonneg.mpr hsk)
  linarith

end Erdos1189
