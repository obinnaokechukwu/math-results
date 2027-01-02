module
public import Erdos1189.AreaThresholdAsymptotic
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public section
namespace Erdos1189
open Filter
open scoped Topology

/-- The actual threshold at multiplier lam for a budget s. -/
noncomputable def areaInverseScale (lam s:ℝ) : ℝ :=
  lam*Real.sqrt (s*Real.log s/areaTau)
noncomputable def areaHeightScale (s:ℝ) : ℝ := Real.sqrt (s/Real.log s)

theorem areaInverseScale_atTop {lam:ℝ} (hlam:0<lam) :
    Tendsto (areaInverseScale lam) atTop atTop := by
  have hP : Tendsto (fun s:ℝ=>s*Real.log s) atTop atTop :=
    tendsto_id.atTop_mul_atTop₀ Real.tendsto_log_atTop
  exact ((Real.tendsto_sqrt_atTop.comp (hP.atTop_div_const areaTau_pos)).const_mul_atTop hlam)

theorem areaInverseScale_log_ratio {lam:ℝ} (hlam:0<lam) :
    Tendsto (fun s:ℝ=>Real.log (areaInverseScale lam s)/Real.log s) atTop (𝓝 (1/2)) := by
  have hloglog : Tendsto (fun s:ℝ=>Real.log (Real.log s)/Real.log s) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp Real.tendsto_log_atTop
  have h1 : Tendsto (fun s:ℝ=>Real.log lam/Real.log s) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
  have h2 : Tendsto (fun s:ℝ=>Real.log areaTau/Real.log s) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
  have hh := h1.add (((hloglog.const_add 1).sub h2).div_const 2)
  norm_num at hh
  apply hh.congr'
  filter_upwards [eventually_gt_atTop (1:ℝ)] with s hs
  have hs0:0<s:=by linarith
  have hl:0<Real.log s:=Real.log_pos hs
  have hprod:0<s*Real.log s:=mul_pos hs0 hl
  have hquot:0<s*Real.log s/areaTau:=div_pos hprod areaTau_pos
  unfold areaInverseScale
  rw [Real.log_mul hlam.ne' (Real.sqrt_pos.2 hquot).ne',
    Real.log_sqrt hquot.le,Real.log_div hprod.ne' areaTau_pos.ne',
    Real.log_mul hs0.ne' hl.ne']
  field_simp [hl.ne']

theorem areaInverseScale_log_reciprocal {lam:ℝ} (hlam:0<lam) :
    Tendsto (fun s:ℝ=>Real.log s/Real.log (areaInverseScale lam s)) atTop (𝓝 2) := by
  have hh:=(areaInverseScale_log_ratio hlam).inv₀ (by norm_num:(1/2:ℝ)≠0)
  simpa only [inv_div,show (1/2:ℝ)⁻¹=2 by norm_num] using hh

theorem areaInverseScale_square {lam s:ℝ} (hs:1<s) :
    (areaInverseScale lam s)^2=lam^2*(s*Real.log s/areaTau) := by
  unfold areaInverseScale
  rw [mul_pow,Real.sq_sqrt (div_nonneg (mul_nonneg (by linarith) (Real.log_pos hs).le) areaTau_pos.le)]

theorem areaThresholdCost_inverse_limit {lam:ℝ} (hlam:0<lam) :
    Tendsto (fun s:ℝ=>areaThresholdCost (areaInverseScale lam s)/s) atTop (𝓝 (lam^2)) := by
  have hB:=areaThresholdCost_limit.comp (areaInverseScale_atTop hlam)
  have hL:=(areaInverseScale_log_reciprocal hlam).const_mul (lam^2/(2*areaTau))
  have hh:=hB.mul hL
  have he:areaTau*(lam^2/(2*areaTau)*2)=lam^2:=by field_simp [areaTau_pos.ne']
  rw [he] at hh
  apply hh.congr'
  filter_upwards [eventually_gt_atTop (1:ℝ),(areaInverseScale_atTop hlam).eventually_gt_atTop 1] with s hs hX
  have hs0:0<s:=by linarith
  have hx0:0<areaInverseScale lam s:=by linarith
  have hxlog:0<Real.log (areaInverseScale lam s):=Real.log_pos hX
  change (areaThresholdCost (areaInverseScale lam s)*
      (2*Real.log (areaInverseScale lam s)/(areaInverseScale lam s)^2))*
      (lam^2/(2*areaTau)*(Real.log s/Real.log (areaInverseScale lam s)))=_
  rw [areaInverseScale_square hs]
  field_simp [hlam.ne',areaTau_pos.ne',hs0.ne',(Real.log_pos hs).ne',hxlog.ne']

theorem areaInverseScale_height_ratio {lam s:ℝ} (hs:1<s) :
    areaInverseScale lam s/areaHeightScale s = lam*Real.log s/Real.sqrt areaTau := by
  have hs0:0<s:=by linarith
  have hl:0<Real.log s:=Real.log_pos hs
  have hR:0<Real.sqrt (Real.log s):=Real.sqrt_pos.2 hl
  have hS:0<Real.sqrt s:=Real.sqrt_pos.2 hs0
  have hA:0<Real.sqrt areaTau:=Real.sqrt_pos.2 areaTau_pos
  unfold areaInverseScale areaHeightScale
  rw [Real.sqrt_div (by positivity),Real.sqrt_mul hs0.le,Real.sqrt_div hs0.le]
  field_simp [hR.ne',hS.ne',hA.ne']
  rw [Real.sq_sqrt hl.le]

theorem areaThresholdValue_inverse_limit {lam:ℝ} (hlam:0<lam) :
    Tendsto (fun s:ℝ=>areaThresholdValue (areaInverseScale lam s)/areaHeightScale s)
      atTop (𝓝 (2*lam*Real.sqrt areaTau)) := by
  have hV:=areaThresholdValue_limit.comp (areaInverseScale_atTop hlam)
  have hL:=(areaInverseScale_log_reciprocal hlam).const_mul (lam/Real.sqrt areaTau)
  have hh:=hV.mul hL
  have hA:0<Real.sqrt areaTau:=Real.sqrt_pos.2 areaTau_pos
  have he:areaTau*(lam/Real.sqrt areaTau*2)=2*lam*Real.sqrt areaTau:=by
    field_simp [hA.ne']
    nlinarith [Real.sq_sqrt areaTau_pos.le]
  rw [he] at hh
  apply hh.congr'
  filter_upwards [eventually_gt_atTop (1:ℝ),(areaInverseScale_atTop hlam).eventually_gt_atTop 1] with s hs hX
  have hx0:0<areaInverseScale lam s:=by linarith
  have hxlog:0<Real.log (areaInverseScale lam s):=Real.log_pos hX
  have hS:0<areaHeightScale s:=Real.sqrt_pos.2 (div_pos (by linarith) (Real.log_pos hs))
  have hRatio:=areaInverseScale_height_ratio (lam:=lam) hs
  have hEq:(lam/Real.sqrt areaTau)*(Real.log s/Real.log (areaInverseScale lam s))=
      areaInverseScale lam s/areaHeightScale s/Real.log (areaInverseScale lam s) := by
    rw [hRatio]
    ring
  change (areaThresholdValue (areaInverseScale lam s)*
    (Real.log (areaInverseScale lam s)/areaInverseScale lam s))*
    (lam/Real.sqrt areaTau*(Real.log s/Real.log (areaInverseScale lam s)))=_
  rw [hEq]
  field_simp [hxlog.ne',hx0.ne',hS.ne']

end Erdos1189
