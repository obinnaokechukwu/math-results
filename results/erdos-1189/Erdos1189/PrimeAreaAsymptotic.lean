module
public import Erdos1189.AreaHeightAsymptotic
public import Erdos1189.IntegralGrowth
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public section
namespace Erdos1189
open Filter MeasureTheory intervalIntegral Asymptotics
open scoped Topology

noncomputable def primeAreaScale (s:ℝ) : ℝ :=
    (4*Real.sqrt areaTau/3)*(s*Real.sqrt s)/Real.sqrt (Real.log s)

noncomputable def primeAreaDerivative (s:ℝ) : ℝ :=
    2*Real.sqrt areaTau*areaHeightScale s*(1-1/(3*Real.log s))

theorem primeAreaScale_derivative (s:ℝ) (hs:2≤s) :
    HasDerivAt primeAreaScale (primeAreaDerivative s) s := by
  have hs0:0<s:=by linarith
  have hl:0<Real.log s:=Real.log_pos (by linarith)
  let u:=Real.sqrt s
  let v:=Real.sqrt (Real.log s)
  have hu:0<u:=Real.sqrt_pos.2 hs0
  have hv:0<v:=Real.sqrt_pos.2 hl
  have hU:u^2=s:=Real.sq_sqrt hs0.le
  have hV:v^2=Real.log s:=Real.sq_sqrt hl.le
  have h1:= (hasDerivAt_id s).mul (Real.hasDerivAt_sqrt hs0.ne')
  have h2:= (Real.hasDerivAt_sqrt hl.ne').comp s (Real.hasDerivAt_log hs0.ne')
  have h:= (h1.const_mul (4*Real.sqrt areaTau/3)).div h2 hv.ne'
  convert h using 1
  · rfl
  unfold primeAreaDerivative areaHeightScale
  rw [Real.sqrt_div hs0.le]
  change 2*Real.sqrt areaTau*(u/v)*(1-1/(3*Real.log s))=
      ((4*Real.sqrt areaTau/3)*(1*u+s*(1/(2*u)))*v-
        (4*Real.sqrt areaTau/3)*(s*u)*(1/(2*v)*s⁻¹))/v^2
  rw [←hV,←hU]
  field_simp [hu.ne',hv.ne']
  ring

theorem primeAreaDerivative_ratio :
    Tendsto (fun s:ℝ=>areaHeight s/primeAreaDerivative s) atTop (𝓝 1) := by
  have hA:0<Real.sqrt areaTau:=Real.sqrt_pos.2 areaTau_pos
  have hI : Tendsto (fun s:ℝ=>1/(3*Real.log s)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.const_mul_atTop (by norm_num))
  have hC:= (tendsto_const_nhds (x:=(1:ℝ))).sub hI
  simp only [sub_zero] at hC
  have hD:=hC.const_mul (2*Real.sqrt areaTau)
  simp only [mul_one] at hD
  have hh:=areaHeight_limit.div hD (by positivity)
  rw [div_self (by positivity :2*Real.sqrt areaTau≠0)] at hh
  apply hh.congr'
  filter_upwards [eventually_gt_atTop (1:ℝ)] with s hs
  have hS:=areaHeightScale_pos hs
  unfold primeAreaDerivative
  -- No positivity assumption on the last factor is needed for this identity.
  change areaHeight s/areaHeightScale s/(2*Real.sqrt areaTau*(1-1/(3*Real.log s)))=_
  rw [div_div]
  congr 1
  ring

theorem primeAreaDerivative_pos : ∀ᶠ s:ℝ in atTop,0<primeAreaDerivative s := by
  filter_upwards [eventually_gt_atTop (Real.exp 1)] with s hs
  have hexp:1<Real.exp 1:=by rw [←Real.exp_zero];exact Real.exp_lt_exp.mpr (by norm_num)
  have hs1:1<s:=hexp.trans hs
  have hs0:0<s:=by linarith
  have hlog:1<Real.log s:=by
    rw [←Real.log_exp 1]
    exact Real.strictMonoOn_log (Real.exp_pos _) hs0 hs
  unfold primeAreaDerivative
  apply mul_pos (mul_pos (mul_pos (by norm_num) (Real.sqrt_pos.2 areaTau_pos))
    (areaHeightScale_pos hs1))
  apply sub_pos.mpr
  apply (div_lt_iff₀ (by linarith :0<3*Real.log s)).mpr
  linarith

theorem primeAreaScale_atTop : Tendsto primeAreaScale atTop atTop := by
  have hA:0<Real.sqrt areaTau:=Real.sqrt_pos.2 areaTau_pos
  let c:=4*Real.sqrt areaTau/3
  have hc:0<c:=by unfold c;positivity
  apply tendsto_atTop.mpr
  intro b
  filter_upwards [eventually_ge_atTop (max 2 (b/c))] with s hs
  have hs2:2≤s:=(le_max_left _ _).trans hs
  have hs0:0<s:=by linarith
  have hl:0<Real.log s:=Real.log_pos (by linarith)
  have hsqrt:Real.sqrt (Real.log s)≤Real.sqrt s:=
    Real.sqrt_le_sqrt ((Real.log_le_sub_one_of_pos hs0).trans (by linarith))
  have hRatio:1≤Real.sqrt s/Real.sqrt (Real.log s):=
    (le_div_iff₀ (Real.sqrt_pos.2 hl)).mpr (by simpa using hsqrt)
  have hcs:b≤c*s:=by
    have hh := (div_le_iff₀ hc).mp ((le_max_right _ _).trans hs)
    simpa only [mul_comm] using hh
  calc
    _ ≤ c*s := hcs
    _ ≤ c*s*(Real.sqrt s/Real.sqrt (Real.log s)) := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hRatio (by positivity :0≤c*s)
    _ = _ := by unfold primeAreaScale c;ring

theorem primeAreaDerivative_intervalIntegrable (a b:ℝ) (ha:2≤a) (hab:a≤b) :
    IntervalIntegrable primeAreaDerivative volume a b := by
  apply ContinuousOn.intervalIntegrable_of_Icc hab
  intro s hs
  have hs1:1<s:=by linarith [hs.1]
  have hs0:0<s:=by linarith
  have hl:0<Real.log s:=Real.log_pos hs1
  have hlog:=Real.continuousAt_log hs0.ne'
  have hS:(ContinuousAt (fun s:ℝ=>Real.sqrt (s/Real.log s)) s):=
    (Real.continuous_sqrt.continuousAt).comp (continuousAt_id.div hlog hl.ne')
  have hD : ContinuousAt (fun s:ℝ=>1-1/(3*Real.log s)) s :=
    continuousAt_const.sub (continuousAt_const.div (hlog.const_mul 3) (mul_ne_zero (by norm_num) hl.ne'))
  exact (((hS.const_mul (2*Real.sqrt areaTau)).mul hD)).continuousWithinAt

theorem primeArea_integral_ratio :
    Tendsto (fun s:ℝ=>primeArea s/primeAreaScale s) atTop (𝓝 1) := by
  have hI:=integral_growth_ratio areaHeight primeAreaScale primeAreaDerivative
    (fun a b=>areaHeight_mono.intervalIntegrable) primeAreaDerivative_intervalIntegrable
    primeAreaScale_derivative primeAreaDerivative_pos primeAreaScale_atTop primeAreaDerivative_ratio
  have hC:Tendsto (fun s:ℝ=>(∫ t in 0..2,areaHeight t)/primeAreaScale s) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop primeAreaScale_atTop
  have hh:=hC.add hI
  simp only [zero_add] at hh
  apply hh.congr'
  filter_upwards [eventually_ge_atTop (2:ℝ)] with s hs
  unfold primeArea
  rw [←add_div,intervalIntegral.integral_add_adjacent_intervals
    (areaHeight_mono.intervalIntegrable : IntervalIntegrable areaHeight volume 0 2)
    (areaHeight_mono.intervalIntegrable : IntervalIntegrable areaHeight volume 2 s)]

/-- The exact analytic area asymptotic, with the manuscript's τ and
leading coefficient. -/
theorem primeArea_asymptotic :
    primeArea ~[atTop] (fun s:ℝ=>(4*Real.sqrt areaTau/3)*s^(3/2:ℝ)/Real.sqrt (Real.log s)) := by
  have h : ∀ᶠ s:ℝ in atTop,primeAreaScale s=(4*Real.sqrt areaTau/3)*s^(3/2:ℝ)/Real.sqrt (Real.log s) := by
    filter_upwards [eventually_gt_atTop (1:ℝ)] with s hs
    have hs0:0<s:=by linarith
    unfold primeAreaScale
    rw [show (3/2:ℝ)=1+1/2 by norm_num,Real.rpow_add hs0,Real.rpow_one,←Real.sqrt_eq_rpow]
  apply (isEquivalent_iff_tendsto_one ?_).mpr
  · apply primeArea_integral_ratio.congr'
    filter_upwards [h] with s hS
    change primeArea s/primeAreaScale s=primeArea s/((4*Real.sqrt areaTau/3)*s^(3/2:ℝ)/Real.sqrt (Real.log s))
    rw [hS]
  · filter_upwards [eventually_gt_atTop (1:ℝ)] with s hs
    have hs0:0<s:=by linarith
    have hl:0<Real.log s:=Real.log_pos hs
    exact ne_of_gt (div_pos (mul_pos (div_pos (mul_pos (by norm_num) (Real.sqrt_pos.2 areaTau_pos)) (by norm_num)) (Real.rpow_pos_of_pos hs0 _)) (Real.sqrt_pos.2 hl))

end Erdos1189
