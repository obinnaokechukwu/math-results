module
public import Erdos1189.AreaGreedyOrder
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public section
namespace Erdos1189
open Finset

theorem areaSlope_nonneg (q:AreaSegment) : 0≤areaSlope q :=
  div_nonneg (areaSegmentGain_pos q).le (by linarith [areaSegmentCost_ge q])

theorem areaSlope_le_iff (q:AreaSegment) (a:ℝ) :
    areaSlope q≤a↔areaSegmentGain q≤a*areaSegmentCost q :=
  div_le_iff₀ (by linarith [areaSegmentCost_ge q])

theorem le_areaSlope_iff (q:AreaSegment) (a:ℝ) :
    a≤areaSlope q↔a*areaSegmentCost q≤areaSegmentGain q :=
  le_div_iff₀ (by linarith [areaSegmentCost_ge q])

/-- A full finite slope prefix followed by one fractional segment is
the maximizing allocation at every intervening nonnegative budget. -/
theorem area_greedy_prefix_value (U:Finset AreaSegment) (q:AreaSegment) (s:ℝ)
    (hU:∀ r:AreaSegment,r∈U↔areaKey r<areaKey q)
    (hs:0≤s)
    (hlo:(∑ r∈U,areaSegmentCost r)≤s)
    (hhi:s≤(∑ r∈U,areaSegmentCost r)+areaSegmentCost q) :
    areaHeight s=(∑ r∈U,areaSegmentGain r)+
      (s-∑ r∈U,areaSegmentCost r)*areaSlope q := by
  classical
  let C:=∑ r∈U,areaSegmentCost r
  let H:=∑ r∈U,areaSegmentGain r
  let P:=areaSlope q
  have hq0:0<areaSegmentCost q:=by linarith [areaSegmentCost_ge q]
  have hP:0≤P:=areaSlope_nonneg q
  have hq: q∉U:=by intro h;exact lt_irrefl _ ((hU q).mp h)
  let t:ℝ:=(s-C)/areaSegmentCost q
  have ht0:0≤t:=div_nonneg (sub_nonneg.mpr hlo) hq0.le
  have ht1:t≤1:=by
    apply (div_le_iff₀ hq0).mpr
    change s≤C+areaSegmentCost q at hhi
    linarith
  have hQ:areaSegmentGain q=P*areaSegmentCost q:=by
    unfold P areaSlope
    field_simp
  have hUpper : areaHeight s≤H+(s-C)*P := by
    apply csSup_le (areaHeights_nonempty s)
    rintro v ⟨V,x,hx,hbudget,rfl⟩
    rw [max_eq_left hs] at hbudget
    let W:=V∪U
    let z:AreaSegment→ℝ:=fun r=>areaSegmentGain r-P*areaSegmentCost r
    let X:AreaSegment→ℝ:=fun r=>if r∈V then x r else 0
    have hW (f:AreaSegment→ℝ) : (∑ r∈W,f r*X r)=∑ r∈V,f r*x r := by
      have he:W.filter (fun r=>r∈V)=V:=by ext r;simp [W]
      simp only [X,mul_ite,mul_zero,←sum_filter,he]
    have hW' : (∑ r∈W,if r∈U then z r else 0)=∑ r∈U,z r:=by
      have he:W.filter (fun r=>r∈U)=U:=by ext r;simp [W]
      rw [←sum_filter,he]
    have hPoint (r:AreaSegment) (hr:r∈W) :
        z r*X r≤(if r∈U then z r else 0) := by
      have hX0:0≤X r:=by unfold X;split_ifs with h;exact (hx r h).1;rfl
      have hX1:X r≤1:=by unfold X;split_ifs with h;exact (hx r h).2;norm_num
      by_cases h:r∈U
      · rw [ite_eq_left h]
        have hz:0≤z r:=sub_nonneg.mpr ((le_areaSlope_iff r P).mp
          (areaKey_le_slope ((hU r).mp h).le))
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hX1 hz
      · rw [ite_eq_right h]
        have he:areaKey q≤areaKey r:=le_of_not_gt (fun hh=>h ((hU r).mpr hh))
        have hz:z r≤0:=sub_nonpos.mpr ((areaSlope_le_iff r P).mp (areaKey_le_slope he))
        exact mul_nonpos_of_nonpos_of_nonneg hz hX0
    have hS:=sum_le_sum hPoint
    rw [hW,hW'] at hS
    have hId : (∑ r∈V,z r*x r) =
      (∑ r∈V,areaSegmentGain r*x r)-P*(∑ r∈V,areaSegmentCost r*x r) := by
      unfold z
      rw [Finset.mul_sum,←sum_sub_distrib]
      apply sum_congr rfl
      intro r hr
      ring
    have hId' : (∑ r∈U,z r)=H-P*C := by
      unfold z H C
      rw [Finset.mul_sum,←sum_sub_distrib]
    rw [hId,hId'] at hS
    have hb:=mul_le_mul_of_nonneg_left hbudget hP
    linarith
  have hLower : H+(s-C)*P≤areaHeight s := by
    apply le_csSup (areaHeights_bddAbove s)
    let V:=insert q U
    let x:AreaSegment→ℝ:=fun r=>if r=q then t else 1
    have hSum (g:AreaSegment→ℝ) :
        (∑ r∈V,g r*x r)=g q*t+∑ r∈U,g r := by
      unfold V
      rw [sum_insert hq]
      simp only [x,ite_true]
      congr 1
      apply sum_congr rfl
      intro r hr
      have hn:r≠q:=fun he=>hq (he ▸ hr)
      simp [hn]
    refine ⟨V,x,?_,?_,?_⟩
    · intro r hr
      unfold x
      split_ifs
      · exact ⟨ht0,ht1⟩
      · norm_num
    · rw [hSum,max_eq_left hs]
      change areaSegmentCost q*t+C≤s
      unfold t
      field_simp
      linarith
    · rw [hSum]
      change H+(s-C)*P=areaSegmentGain q*t+H
      rw [hQ]
      unfold t
      field_simp
      ring
  exact le_antisymm hUpper hLower

end Erdos1189
