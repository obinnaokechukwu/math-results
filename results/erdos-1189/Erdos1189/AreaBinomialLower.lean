module
public import Mathlib.Data.Nat.Choose.Bounds
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace Erdos1189

/-- The uniform lower bound needed for segment subset choices. It is
enough to lose a factor 2 in each multiplier: the near-full subsets are
handled separately, without an invalid division by a small H−m. -/
theorem log_choose_area_lower (H m:ℕ) (hm:0<m) (hH:m≤H) :
    (m:ℝ)*(Real.log (H:ℝ)-Real.log (2*(m:ℝ)))≤Real.log (H.choose m:ℝ) := by
  have hmR:0<(m:ℝ):=by exact_mod_cast hm
  have hHR:0<(H:ℝ):=by exact_mod_cast hm.trans_le hH
  have hC:0<(H.choose m:ℝ):=by exact_mod_cast Nat.choose_pos hH
  by_cases hh:2*m≤H
  · have hsub:0<(H+1-m:ℕ):=by omega
    have hS : (H:ℝ)/2≤((H+1-m:ℕ):ℝ) := by
      rw [Nat.cast_sub (show m≤H+1 by omega),Nat.cast_add,Nat.cast_one]
      have hh': (2:ℝ)*m≤H:=by exact_mod_cast hh
      linarith
    have hF:((m.factorial:ℕ):ℝ)≤(m:ℝ)^m:=by exact_mod_cast Nat.factorial_le_pow m
    have hF0:0<(m.factorial:ℝ):=by exact_mod_cast Nat.factorial_pos m
    have hPow:
        ((H:ℝ)/(2*(m:ℝ)))^m≤(H.choose m:ℝ) := calc
      _ = ((H:ℝ)/2)^m/(m:ℝ)^m := by rw [←div_pow];ring_nf
      _ ≤ (((H+1-m:ℕ):ℝ)^m)/(m:ℝ)^m :=
        div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) hS _) (by positivity)
      _ ≤ (((H+1-m:ℕ):ℝ)^m)/(m.factorial:ℝ) :=
        div_le_div_of_nonneg_left (by positivity) hF0 hF
      _ ≤ _ := by exact_mod_cast (Nat.pow_le_choose (α:=ℝ) m H)
    have hLog:=Real.log_le_log (pow_pos (div_pos hHR (by positivity)) _) hPow
    rw [Real.log_pow,Real.log_div hHR.ne' (by positivity)] at hLog
    exact hLog
  · have hh':(H:ℝ)<2*(m:ℝ):=by exact_mod_cast lt_of_not_ge hh
    have hlog:=Real.log_le_log hHR hh'.le
    have hL:0≤Real.log (H.choose m:ℝ):=Real.log_natCast_nonneg _
    exact (mul_nonpos_of_nonneg_of_nonpos hmR.le (sub_nonpos.mpr hlog)).trans hL

end Erdos1189
