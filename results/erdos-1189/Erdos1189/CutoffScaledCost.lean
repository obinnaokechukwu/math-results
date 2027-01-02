module
public import Erdos1189.CutoffCostAsymptotic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
namespace Erdos1189
open Filter Asymptotics
open scoped Topology

noncomputable def reciprocalScale (k : ℝ) : ℝ := Real.sqrt (k*Real.log k)

theorem reciprocalScale_atTop : Tendsto reciprocalScale atTop atTop := by
  apply tendsto_atTop.mpr
  intro a
  filter_upwards [eventually_ge_atTop (max (Real.exp 1) ((max a 0)^2))] with k hk
  have he : Real.exp 1≤k:=(le_max_left _ _).trans hk
  have hk0:0<k:=(Real.exp_pos _).trans_le he
  have hl:1≤Real.log k:=by rw [←Real.log_exp 1];exact Real.log_le_log (Real.exp_pos _) he
  have hk2:(max a 0)^2≤k:=(le_max_right _ _).trans hk
  have hK:k≤k*Real.log k:=by simpa only [mul_one] using mul_le_mul_of_nonneg_left hl hk0.le
  unfold reciprocalScale
  exact (le_max_left _ _).trans ((Real.le_sqrt (le_max_right _ _) (by positivity)).mpr (hk2.trans hK))

theorem log_log_div_log_tendsto : Tendsto (fun x:ℝ=>Real.log (Real.log x)/Real.log x) atTop (𝓝 0) :=
  Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp Real.tendsto_log_atTop

theorem reciprocalScale_log_ratio (a : ℝ) (ha:0<a) :
    Tendsto (fun k=>2*Real.log (a*reciprocalScale k)/Real.log k) atTop (𝓝 1) := by
  have hC : Tendsto (fun k:ℝ=>(2*Real.log a)/Real.log k) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
  have h := (tendsto_const_nhds (x:=(1:ℝ)).add log_log_div_log_tendsto).add hC
  rw [add_zero,add_zero] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (2:ℝ)] with k hk
  have hk0:0<k:=by linarith
  have hl:0<Real.log k:=Real.log_pos (by linarith)
  have hm:0<k*Real.log k:=mul_pos hk0 hl
  unfold reciprocalScale
  rw [Real.log_mul ha.ne' (Real.sqrt_pos.mpr hm).ne',Real.log_sqrt hm.le,Real.log_mul hk0.ne' hl.ne']
  field_simp [hl.ne']
  ring

theorem reciprocalScale_weighted_ratio (a : ℝ) (ha:0<a) :
    Tendsto (fun k=>weightedPrimeScale (a*reciprocalScale k)/k) atTop (𝓝 (a^2)) := by
  have h := (tendsto_const_nhds (x:=a^2)).div (reciprocalScale_log_ratio a ha) (by norm_num: (1:ℝ)≠0)
  rw [div_one] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (2:ℝ), (reciprocalScale_atTop.const_mul_atTop ha).eventually_gt_atTop (1:ℝ)] with k hk hscale
  have hk0:0<k:=by linarith
  have hl:0<Real.log k:=Real.log_pos (by linarith)
  have hls:0<Real.log (a*reciprocalScale k):=Real.log_pos hscale
  have hsq : (reciprocalScale k)^2=k*Real.log k := Real.sq_sqrt (mul_nonneg hk0.le hl.le)
  change a^2/(2*Real.log (a*reciprocalScale k)/Real.log k)=weightedPrimeScale (a*reciprocalScale k)/k
  unfold weightedPrimeScale
  rw [mul_pow,hsq]
  field_simp [hk0.ne',hl.ne',hls.ne']

/-- The actual lcm through a fixed fraction of √(k log k) costs `(a²+o(1))k`. -/
theorem cutoffCost_scaled_ratio (a : ℝ) (ha:0<a) :
    Tendsto (fun k:ℕ=>(primePowerCost (cutoffPeriod ⌊a*reciprocalScale (k:ℝ)⌋₊):ℝ)/(k:ℝ))
      atTop (𝓝 (a^2)) := by
  have hA : Tendsto (fun k:ℝ=>a*reciprocalScale k) atTop atTop := reciprocalScale_atTop.const_mul_atTop ha
  have h := (cutoffCostReal_ratio.comp hA).mul (reciprocalScale_weighted_ratio a ha)
  rw [one_mul] at h
  have hReal : Tendsto (fun k:ℝ=>cutoffCostReal (a*reciprocalScale k)/k) atTop (𝓝 (a^2)) := by
    apply h.congr'
    filter_upwards [hA.eventually_gt_atTop (2:ℝ)] with k hk
    have hne : weightedPrimeScale (a*reciprocalScale k)≠0 := by
      unfold weightedPrimeScale
      exact div_ne_zero (pow_ne_zero _ (by linarith)) (mul_ne_zero (by norm_num) (Real.log_pos (by linarith)).ne')
    change cutoffCostReal (a*reciprocalScale k)/weightedPrimeScale (a*reciprocalScale k)*
        (weightedPrimeScale (a*reciprocalScale k)/k)=cutoffCostReal (a*reciprocalScale k)/k
    rw [div_mul_div_cancel₀ hne]
  exact hReal.comp tendsto_natCast_atTop_atTop

end Erdos1189
