module
public import Erdos1189.AreaInverseScale
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section
namespace Erdos1189
open Filter
open scoped Topology

theorem areaHeightScale_pos {s:ℝ} (hs:1<s) : 0<areaHeightScale s :=
  Real.sqrt_pos.2 (div_pos (by linarith) (Real.log_pos hs))

/-- Squeeze the literal variational height between its exact greedy
threshold values, with arbitrarily close positive multipliers lam. -/
theorem areaHeight_limit :
    Tendsto (fun s:ℝ=>areaHeight s/areaHeightScale s) atTop
      (𝓝 (2*Real.sqrt areaTau)) := by
  have hA:0<Real.sqrt areaTau:=Real.sqrt_pos.2 areaTau_pos
  let L:=2*Real.sqrt areaTau
  have hL:0<L:=by unfold L;positivity
  apply tendsto_order.mpr
  constructor
  · intro a ha
    change a<L at ha
    let lam:ℝ:= (1+max 0 (a/L))/2
    have hlam0:0<lam:=by unfold lam;have h:=le_max_left (0:ℝ) (a/L);linarith
    have hlam1:lam<1:=by
      have ha':a/L<1:=(div_lt_iff₀ hL).mpr (by simpa using ha)
      have hmax:max 0 (a/L)<1:=max_lt (by norm_num) ha'
      unfold lam;linarith
    have hlama:a<lam*L:=by
      have hmax:a/L≤max 0 (a/L):=le_max_right _ _
      have hmax1:max 0 (a/L)<1:=by
        have ha':a/L<1:=(div_lt_iff₀ hL).mpr (by simpa using ha)
        exact max_lt (by norm_num) ha'
      have hh:a/L<lam:=by unfold lam;linarith
      exact (div_lt_iff₀ hL).mp hh
    have hB:=areaThresholdCost_inverse_limit hlam0
    have hV:=areaThresholdValue_inverse_limit hlam0
    have hB' : ∀ᶠ s:ℝ in atTop,areaThresholdCost (areaInverseScale lam s)/s<1 :=
      (tendsto_order.mp hB).2 1 (by nlinarith)
    have hV' : ∀ᶠ s:ℝ in atTop,a<areaThresholdValue (areaInverseScale lam s)/areaHeightScale s :=
      (tendsto_order.mp hV).1 a (by unfold L at hlama;nlinarith)
    filter_upwards [hB',hV',eventually_gt_atTop (1:ℝ),(areaInverseScale_atTop hlam0).eventually_gt_atTop 1] with s hb hv hs hT
    have hs0:0<s:=by linarith
    have hb':areaThresholdCost (areaInverseScale lam s)≤s:=by
      have hh:areaThresholdCost (areaInverseScale lam s)<1*s:=(div_lt_iff₀ hs0).mp hb
      simpa only [one_mul] using hh.le
    have hheight:=areaHeight_mono hb'
    rw [areaHeight_threshold (show 0<areaInverseScale lam s by linarith)] at hheight
    exact hv.trans_le (div_le_div_of_nonneg_right hheight (areaHeightScale_pos hs).le)
  · intro b hb
    change L<b at hb
    let lam:ℝ:=(1+b/L)/2
    have hb':1<b/L:=(lt_div_iff₀ hL).mpr (by simpa using hb)
    have hlam1:1<lam:=by unfold lam;linarith
    have hlam0:0<lam:=by linarith
    have hlamb:lam*L<b:=by
      have hh:lam<b/L:=by unfold lam;linarith
      exact (lt_div_iff₀ hL).mp hh
    have hB:=areaThresholdCost_inverse_limit hlam0
    have hV:=areaThresholdValue_inverse_limit hlam0
    have hB' : ∀ᶠ s:ℝ in atTop,1<areaThresholdCost (areaInverseScale lam s)/s :=
      (tendsto_order.mp hB).1 1 (by nlinarith)
    have hV' : ∀ᶠ s:ℝ in atTop,areaThresholdValue (areaInverseScale lam s)/areaHeightScale s<b :=
      (tendsto_order.mp hV).2 b (by unfold L at hlamb;nlinarith)
    filter_upwards [hB',hV',eventually_gt_atTop (1:ℝ),(areaInverseScale_atTop hlam0).eventually_gt_atTop 1] with s hc hv hs hT
    have hs0:0<s:=by linarith
    have hc':s≤areaThresholdCost (areaInverseScale lam s):=by
      have hh:1*s<areaThresholdCost (areaInverseScale lam s):=(lt_div_iff₀ hs0).mp hc
      simpa only [one_mul] using hh.le
    have hheight:=areaHeight_mono hc'
    rw [areaHeight_threshold (show 0<areaInverseScale lam s by linarith)] at hheight
    exact (div_le_div_of_nonneg_right hheight (areaHeightScale_pos hs).le).trans_lt hv

end Erdos1189
