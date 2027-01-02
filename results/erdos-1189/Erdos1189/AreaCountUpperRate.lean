module
public import Erdos1189.AreaCountUpper
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section
namespace Erdos1189
open MeasureTheory intervalIntegral

theorem area_clog_bound {k:ℕ} (hk:2≤k) :
    (Nat.clog 2 (2*k):ℝ)≤3*Real.log (k:ℝ)/Real.log 2 := by
  have h2:0<Real.log 2:=Real.log_pos (by norm_num)
  have hkR:(2:ℝ)≤k:=by exact_mod_cast hk
  have hl:Real.log 2≤Real.log (k:ℝ):=Real.log_le_log (by norm_num) hkR
  have hL:0<Nat.clog 2 (2*k):=Nat.clog_pos (by decide) (by omega)
  have hp:=Nat.pow_pred_clog_lt_self 2 (x:=2*k) (by omega)
  have hpR:((2:ℝ)^((Nat.clog 2 (2*k)).pred))<2*(k:ℝ):=by exact_mod_cast hp
  have hlog:=Real.log_lt_log (by positivity : 0<(2:ℝ)^((Nat.clog 2 (2*k)).pred)) hpR
  rw [Real.log_pow,Real.log_mul (by norm_num) (by positivity),Nat.pred_eq_sub_one,
    Nat.cast_sub (show 1≤Nat.clog 2 (2*k) by omega),Nat.cast_one] at hlog
  apply (le_div_iff₀ h2).mpr
  nlinarith

theorem area_count_upper_rate :
    ∃ C:ℝ,0≤C∧∀ k:ℕ,2≤k→
      Real.log (enumeratedI k:ℝ)-primeArea (k:ℝ)≤C*(k:ℝ)*Real.log (k:ℝ) := by
  let A:=Real.log (2*Real.exp 1)+1+Real.log 2
  have hA:0≤A:=by
    have he:1<Real.exp 1:=by rw [←Real.exp_zero];exact Real.exp_lt_exp.mpr (by norm_num)
    have hh:0≤Real.log (2*Real.exp 1):=Real.log_nonneg (by linarith)
    have h2:=Real.log_nonneg (by norm_num:(1:ℝ)≤2)
    unfold A
    linarith
  have h2:0<Real.log 2:=Real.log_pos (by norm_num)
  let C:=13+1/Real.log 2+3*A/Real.log 2
  have hC0 : 0≤C:=by unfold C;positivity
  refine ⟨C,hC0,?_⟩
  intro k hk
  have hkR:(2:ℝ)≤k:=by exact_mod_cast hk
  have hk0:0<(k:ℝ):=by linarith
  have hlog:0<Real.log (k:ℝ):=Real.log_pos (by linarith)
  have hlog2:Real.log 2≤Real.log (k:ℝ):=Real.log_le_log (by norm_num) hkR
  have hLog1:Real.log ((k:ℝ)+1)≤2*Real.log (k:ℝ):=by
    have hh:=Real.log_le_log (show 0<(k:ℝ)+1 by linarith) (show (k:ℝ)+1≤2*k by linarith)
    rw [Real.log_mul (by norm_num) hk0.ne'] at hh
    linarith
  have h1:1≤Real.log (k:ℝ)/Real.log 2:=(le_div_iff₀ h2).mpr (by simpa using hlog2)
  have hL:=area_clog_bound hk
  have hErr:areaRunError k (Nat.clog 2 (2*k))≤
      (5+1/Real.log 2+3*A/Real.log 2)*Real.log (k:ℝ) := by
    unfold areaRunError
    change 1+Real.log (k:ℝ)+2*Real.log ((k:ℝ)+1)+(Nat.clog 2 (2*k):ℝ)*A≤_
    have hLA:=mul_le_mul_of_nonneg_right hL hA
    have he:(5+1/Real.log 2+3*A/Real.log 2)*Real.log (k:ℝ)=
      5*Real.log (k:ℝ)+Real.log (k:ℝ)/Real.log 2+
      (3*Real.log (k:ℝ)/Real.log 2)*A:=by ring
    rw [he]
    linarith
  have hOver : 2*((k:ℝ)+1)*Real.log ((k:ℝ)+1)≤8*(k:ℝ)*Real.log (k:ℝ) := by
    calc
      _ ≤ 2*((k:ℝ)+1)*(2*Real.log (k:ℝ)) := mul_le_mul_of_nonneg_left hLog1 (by positivity)
      _ ≤ (4*(k:ℝ))*(2*Real.log (k:ℝ)) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = _ := by ring
  have hUB := area_count_upper k (by omega)
  have hErr2:=mul_le_mul_of_nonneg_left hErr hk0.le
  have hB: (k:ℝ)*areaRunError k (Nat.clog 2 (2*k))+
      2*((k:ℝ)+1)*Real.log ((k:ℝ)+1)≤C*k*Real.log k:=by
    unfold C
    have he:(13+1/Real.log 2+3*A/Real.log 2)*(k:ℝ)*Real.log (k:ℝ)=
        (k:ℝ)*((5+1/Real.log 2+3*A/Real.log 2)*Real.log (k:ℝ))+8*(k:ℝ)*Real.log (k:ℝ):=by ring
    rw [he]
    linarith
  by_cases hz:enumeratedI k=0
  · rw [hz,Nat.cast_zero,Real.log_zero]
    have hArea:0≤primeArea (k:ℝ):=
      intervalIntegral.integral_nonneg hk0.le (fun t _=>areaHeight_nonneg t)
    rw [zero_sub]
    exact (neg_nonpos.mpr hArea).trans (mul_nonneg (mul_nonneg hC0 hk0.le) hlog.le)
  · have hlogUB:=Real.log_le_log (show 0<(enumeratedI k:ℝ) by exact_mod_cast Nat.pos_of_ne_zero hz) hUB
    rw [Real.log_exp] at hlogUB
    linarith

end Erdos1189
