module
public import Erdos1189.CutoffPrimeCost
public import Erdos1189.WeightedPrimeAsymptotic
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public section
namespace Erdos1189
open Filter Asymptotics
open scoped Topology

noncomputable def cutoffCostReal (x : ℝ) : ℝ := primePowerCost (cutoffPeriod ⌊x⌋₊)

theorem weightedPrimeSum_natCast (x : ℝ) :
    weightedPrimeSum x=(((∑ p∈Nat.primesLE ⌊x⌋₊,(p-1:ℕ)):ℕ):ℝ) := by
  unfold weightedPrimeSum
  rw [Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro p hp
  rw [Nat.cast_sub (Nat.prime_of_mem_primesLE hp).one_le,Nat.cast_one]

theorem cutoffCostReal_error (x : ℝ) (hx:2≤x) :
    0≤cutoffCostReal x-weightedPrimeSum x ∧
    cutoffCostReal x-weightedPrimeSum x≤x*(Real.log x/Real.log 2) := by
  have hb:=cutoffPeriod_cost_bounds ⌊x⌋₊
  rw [weightedPrimeSum_natCast]
  have hl : (0:ℝ)<Real.log 2:=Real.log_pos (by norm_num)
  have hn : 0<⌊x⌋₊:=Nat.floor_pos.mpr (by linarith)
  have hfloor: (⌊x⌋₊:ℝ)≤x:=Nat.floor_le (by linarith)
  have hp : (2:ℝ)^Nat.log 2 ⌊x⌋₊≤x := by
    have hh:=Nat.pow_le_of_le_log (Nat.ne_of_gt hn) (le_refl (Nat.log 2 ⌊x⌋₊))
    exact (show (2:ℝ)^Nat.log 2 ⌊x⌋₊≤(⌊x⌋₊:ℝ) by exact_mod_cast hh).trans hfloor
  have hLog := Real.log_le_log (by positivity : 0<(2:ℝ)^Nat.log 2 ⌊x⌋₊) hp
  rw [Real.log_pow] at hLog
  have hlb : (Nat.log 2 ⌊x⌋₊:ℝ)≤Real.log x/Real.log 2 := (le_div_iff₀ hl).mpr hLog
  have hCost1 : (((∑ p∈Nat.primesLE ⌊x⌋₊,(p-1:ℕ)):ℕ):ℝ)≤cutoffCostReal x := by
    unfold cutoffCostReal
    exact_mod_cast hb.1
  have hCost2 : cutoffCostReal x≤(((∑ p∈Nat.primesLE ⌊x⌋₊,(p-1:ℕ)):ℕ):ℝ)+
      (⌊x⌋₊:ℝ)*(Nat.log 2 ⌊x⌋₊:ℝ) := by
    unfold cutoffCostReal
    exact_mod_cast hb.2
  refine ⟨sub_nonneg.mpr hCost1,?_⟩
  have hMul:=mul_le_mul hfloor hlb (Nat.cast_nonneg _) (by linarith : 0≤x)
  linarith

theorem log_sq_div_atTop : Tendsto (fun x:ℝ=>(Real.log x)^2/x) atTop (𝓝 0) := by
  have h:=((isLittleO_log_rpow_atTop (r:=(1/2:ℝ)) (by norm_num)).tendsto_div_nhds_zero).pow 2
  rw [zero_pow (by decide : (2:ℕ)≠0)] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
  rw [←Real.sqrt_eq_rpow,div_pow,Real.sq_sqrt hx.le]

theorem cutoffCostReal_ratio : Tendsto (fun x=>cutoffCostReal x/weightedPrimeScale x) atTop (𝓝 1) := by
  have hBound : Tendsto (fun x:ℝ=>(2/Real.log 2)*((Real.log x)^2/x)) atTop (𝓝 0) := by
    simpa only [mul_zero] using log_sq_div_atTop.const_mul (2/Real.log 2)
  have hErr : Tendsto (fun x=>(cutoffCostReal x-weightedPrimeSum x)/weightedPrimeScale x) atTop (𝓝 0) := by
    apply squeeze_zero' ?_ ?_ hBound
    · filter_upwards [eventually_ge_atTop (2:ℝ)] with x hx
      have hpos : 0<weightedPrimeScale x:=
        div_pos (pow_pos (by linarith : 0<x) _) (mul_pos (by norm_num) (Real.log_pos (by linarith)))
      exact div_nonneg (cutoffCostReal_error x hx).1 hpos.le
    · filter_upwards [eventually_ge_atTop (2:ℝ)] with x hx
      have hx0:0<x:=by linarith
      have hl:0<Real.log x:=Real.log_pos (by linarith)
      have hpos : 0<weightedPrimeScale x:=
        div_pos (pow_pos (by linarith : 0<x) _) (mul_pos (by norm_num) (Real.log_pos (by linarith)))
      have h := div_le_div_of_nonneg_right (cutoffCostReal_error x hx).2 hpos.le
      refine h.trans_eq ?_
      unfold weightedPrimeScale
      field_simp [hx0.ne',hl.ne',(Real.log_pos (by norm_num : (1:ℝ)<2)).ne']
  have h := hErr.add weightedPrimeSum_ratio
  rw [zero_add] at h
  apply h.congr'
  filter_upwards [] with x
  rw [sub_div,sub_add_cancel]

theorem cutoffCostReal_asymptotic : cutoffCostReal ~[atTop] weightedPrimeScale := by
  apply (isEquivalent_iff_tendsto_one ?_).mpr cutoffCostReal_ratio
  filter_upwards [eventually_ge_atTop (2:ℝ)] with x hx
  exact (div_pos (pow_pos (by linarith : 0<x) _) (mul_pos (by norm_num) (Real.log_pos (by linarith)))).ne'

end Erdos1189
