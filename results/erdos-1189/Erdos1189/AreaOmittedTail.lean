module
public import Erdos1189.AreaGreedyValue
public import Erdos1189.AreaHeightAsymptotic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
namespace Erdos1189
open Filter Finset
open scoped Topology

/-- The first omitted segment fits a fixed inverse-PNT threshold. This
uses true prefix coverage and avoids a separate bound on a host-supplied
list of primes. -/
theorem next_segment_cost_bound {s T:ℝ} (hT:0<T)
    (U:Finset AreaSegment) (q:AreaSegment)
    (hU:∀ r,r∈U↔areaKey r<areaKey q)
    (hlo:(∑ r∈U,areaSegmentCost r)≤s)
    (hB:s<areaThresholdCost T) : areaSegmentCost q≤T := by
  have hq:q∈slopeRoster T:=by
    by_contra hn
    have hN : T*areaSegmentGain q<areaSegmentCost q :=
      lt_of_not_ge (fun hh=>hn ((mem_slopeRoster T q).mpr hh))
    have hq0:0<areaSegmentCost q:=by linarith [areaSegmentCost_ge q]
    have hSlope:areaSlope q<1/T:=by
      unfold areaSlope
      apply (div_lt_iff₀ hq0).mpr
      rw [one_div,mul_comm T⁻¹,←div_eq_mul_inv]
      exact (lt_div_iff₀ hT).mpr (by simpa only [mul_comm] using hN)
    have hsub:slopeRoster T⊆U:=by
      intro r hr
      have hR := (mem_slopeRoster T r).mp hr
      have hr0:0<areaSegmentCost r:=by linarith [areaSegmentCost_ge r]
      have hR':1/T≤areaSlope r:=by
        unfold areaSlope
        apply (le_div_iff₀ hr0).mpr
        rw [one_div,mul_comm T⁻¹,←div_eq_mul_inv]
        exact (div_le_iff₀ hT).mpr (by simpa only [mul_comm] using hR)
      apply (hU r).mpr
      unfold areaKey
      apply Prod.Lex.toLex_lt_toLex.mpr
      exact Or.inl (by linarith [hSlope.trans_le hR'])
    have he : areaThresholdCost T≤∑ r∈U,areaSegmentCost r :=
      sum_le_sum_of_subset_of_nonneg hsub (fun r _ _=>by linarith [areaSegmentCost_ge r])
    exact (not_lt_of_ge (he.trans hlo)) hB
  exact ((mem_slopeRoster T q).mp hq).trans
    (by simpa only [mul_one] using mul_le_mul_of_nonneg_left (areaSegmentGain_le_one q) hT.le)

theorem next_segment_eventual_bound :
    ∀ᶠ k:ℝ in atTop,∀ s≤k,∀ (U:Finset AreaSegment) (q:AreaSegment),
      (∀ r,r∈U↔areaKey r<areaKey q) →
      (∑ r∈U,areaSegmentCost r)≤s→
      areaSegmentCost q≤areaInverseScale 2 k := by
  have hB:= (tendsto_order.mp (areaThresholdCost_inverse_limit (lam:=2) (by norm_num))).1 1
    (by norm_num)
  filter_upwards [hB,eventually_gt_atTop (1:ℝ),
    (areaInverseScale_atTop (lam:=2) (by norm_num)).eventually_gt_atTop 0] with k hb hk hT
  intro s hsk U q hU hlo
  have hkB:k<areaThresholdCost (areaInverseScale 2 k):=by
    have hh:1*k<areaThresholdCost (areaInverseScale 2 k):=
      (lt_div_iff₀ (show 0<k by linarith)).mp hb
    simpa only [one_mul] using hh
  exact next_segment_cost_bound hT U q hU hlo (hsk.trans_lt hkB)

/-- Sharp scalar cancellation for the omitted length times the
monotone height scale. -/
theorem areaInverse_height_product {k:ℝ} (hk:1<k) :
    areaInverseScale 2 k*areaHeightScale k=2*k/Real.sqrt areaTau := by
  have h0:0<k:=by linarith
  have hl:0<Real.log k:=Real.log_pos hk
  have hA:0<Real.sqrt areaTau:=Real.sqrt_pos.2 areaTau_pos
  have hL:0<Real.sqrt (Real.log k):=Real.sqrt_pos.2 hl
  unfold areaInverseScale areaHeightScale
  rw [Real.sqrt_div (by positivity),Real.sqrt_mul h0.le,Real.sqrt_div h0.le]
  field_simp [hA.ne',hL.ne']
  nlinarith [Real.sq_sqrt h0.le]

end Erdos1189
