module
public import Erdos1189.AreaThresholdAsymptotic
public import Mathlib.Order.Prod.Lex.Basic
public import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section
namespace Erdos1189
open Finset Filter
open scoped Topology

noncomputable def areaSlope (q:AreaSegment) : ℝ := areaSegmentGain q/areaSegmentCost q
noncomputable def areaKey (q:AreaSegment) : Lex (ℝ × Lex (ℕ×ℕ)) :=
  toLex (-areaSlope q,toLex q.val)

theorem areaKey_injective : Function.Injective areaKey := by
  intro a b h
  apply Subtype.ext
  exact congrArg (fun x:Lex (ℝ×Lex (ℕ×ℕ))=>ofLex (ofLex x).2) h

theorem areaKey_le_slope {a b:AreaSegment} (h:areaKey a≤areaKey b) :
    areaSlope b≤areaSlope a := by
  have hh:=Prod.Lex.toLex_le_toLex.mp h
  rcases hh with hh|⟨hh,_⟩ <;> linarith

/-- Every finite budget lies just before one genuine next segment,
and all segments preceding it in slope order are present. -/
theorem area_greedy_prefix (s:ℝ) (hs:0≤s) :
    ∃ U:Finset AreaSegment,∃ q:AreaSegment,
      (∀ r:AreaSegment,r∈U↔areaKey r<areaKey q) ∧
      (∑ r∈U,areaSegmentCost r)≤s∧
      s<(∑ r∈U,areaSegmentCost r)+areaSegmentCost q := by
  classical
  -- The actual threshold length diverges, from its exact positive limit.
  have hnorm:= (tendsto_order.mp areaThresholdCost_limit).1 (areaTau/2)
    (by linarith [areaTau_pos])
  have hLog : Tendsto (fun T:ℝ=>Real.log T/T) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
  have hInv:Tendsto (fun T:ℝ=>1/T) atTop (𝓝 0):=tendsto_const_nhds.div_atTop tendsto_id
  have hS:=((hLog.mul hInv).const_mul (2*s))
  simp only [mul_zero] at hS
  have hSmall:∀ᶠ T:ℝ in atTop, s*(2*Real.log T/T^2)<areaTau/2 := by
    have he := (tendsto_order.mp hS).2 (areaTau/2) (div_pos areaTau_pos (by norm_num))
    filter_upwards [he] with T ht
    have h:2*s*(Real.log T/T*(1/T))=s*(2*Real.log T/T^2):=by ring
    rw [←h]
    exact ht
  obtain ⟨T,hT,hN,hsmall⟩:= (eventually_gt_atTop (1:ℝ) |>.and (hnorm.and hSmall)).exists
  have hT0:0<T:=by linarith
  have hfac:0<2*Real.log T/T^2:=div_pos (mul_pos (by norm_num) (Real.log_pos hT)) (pow_pos hT0 _)
  have hBig:s<areaThresholdCost T:=by
    by_contra! hbad
    have hh:=mul_le_mul_of_nonneg_right hbad hfac.le
    linarith
  let V:=slopeRoster T
  have hV:V.Nonempty:=by
    by_contra hn
    have he:=not_nonempty_iff_eq_empty.mp hn
    change s<∑ r∈V,areaSegmentCost r at hBig
    rw [he,sum_empty] at hBig
    linarith
  let K (q:AreaSegment):=V.filter (fun r=>areaKey r≤areaKey q)
  let W:=V.filter (fun q=>s<∑ r∈K q,areaSegmentCost r)
  obtain ⟨z,hz,hzmax⟩:=exists_max_image V areaKey hV
  have hzK:K z=V:=by
    ext r
    exact ⟨fun h=>(mem_filter.mp h).1,fun h=>mem_filter.mpr ⟨h,hzmax r h⟩⟩
  have hW:W.Nonempty:=⟨z,mem_filter.mpr ⟨hz,by rw [hzK];exact hBig⟩⟩
  obtain ⟨q,hq,hqmin⟩:=exists_min_image W areaKey hW
  let U:=V.filter (fun r=>areaKey r<areaKey q)
  have hqV:q∈V:=(mem_filter.mp hq).1
  have hqB:s<∑ r∈K q,areaSegmentCost r:=(mem_filter.mp hq).2
  have hU:∀ r:AreaSegment,r∈U↔areaKey r<areaKey q:=by
    intro r
    constructor
    · exact fun hr=>(mem_filter.mp hr).2
    · intro hr
      have hqSlope:= (mem_slopeRoster T q).mp hqV
      have hCostq:0<areaSegmentCost q:=by linarith [areaSegmentCost_ge q]
      have hCostr:0<areaSegmentCost r:=by linarith [areaSegmentCost_ge r]
      have hS:=areaKey_le_slope hr.le
      have hh1:1/T≤areaSlope q:=by
        unfold areaSlope
        apply (le_div_iff₀ hCostq).mpr
        rw [one_div,mul_comm T⁻¹,←div_eq_mul_inv]
        apply (div_le_iff₀ hT0).mpr
        simpa only [mul_comm] using hqSlope
      exact mem_filter.mpr ⟨(mem_slopeRoster T r).mpr (by
        have hh:=hh1.trans hS
        unfold areaSlope at hh
        have hR:= (le_div_iff₀ hCostr).mp hh
        rw [one_div, mul_comm T⁻¹,←div_eq_mul_inv] at hR
        exact ((div_le_iff₀ hT0).mp hR).trans_eq (mul_comm _ _)),hr⟩
  have hUb:(∑ r∈U,areaSegmentCost r)≤s:=by
    by_contra! hUbad
    have hUne:U.Nonempty:=by
      by_contra hn
      rw [not_nonempty_iff_eq_empty.mp hn,sum_empty] at hUbad
      linarith
    obtain ⟨a,ha,hamax⟩:=exists_max_image U areaKey hUne
    have hK:K a=U:=by
      ext r
      constructor
      · intro hr
        exact mem_filter.mpr ⟨(mem_filter.mp hr).1,
          ((mem_filter.mp hr).2).trans_lt ((mem_filter.mp ha).2)⟩
      · intro hr
        exact mem_filter.mpr ⟨(mem_filter.mp hr).1,hamax r hr⟩
    have haW:a∈W:=mem_filter.mpr ⟨(mem_filter.mp ha).1,by rw [hK];exact hUbad⟩
    exact (not_lt_of_ge (hqmin a haW)) (mem_filter.mp ha).2
  have hK:K q=insert q U:=by
    ext r
    simp only [K,U,mem_filter,mem_insert]
    constructor
    · rintro ⟨hr,hle⟩
      rcases lt_or_eq_of_le hle with hlt|he
      · exact Or.inr ⟨hr,hlt⟩
      · exact Or.inl (areaKey_injective he)
    · rintro (rfl|⟨hr,hlt⟩)
      · exact ⟨hqV,le_rfl⟩
      · exact ⟨hr,hlt.le⟩
  rw [hK,sum_insert (show q∉U from fun h=>lt_irrefl _ ((mem_filter.mp h).2))] at hqB
  exact ⟨U,q,hU,hUb,by simpa only [add_comm] using hqB⟩

end Erdos1189
