module
public import Erdos1189.AreaPrefixOrder
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace Erdos1189
open Finset MeasureTheory intervalIntegral
noncomputable section
local instance : DecidableEq AreaSegment := Classical.decEq _

noncomputable def areaPrefixSlice (U:Finset AreaSegment) (n:ℕ) : Finset AreaSegment :=
  (univ.filter (fun i:Fin U.card=>i.val<n)).image (fun i=>(areaPrefixOrder U i).val)

theorem areaPrefixSlice_mem (U:Finset AreaSegment) (n:ℕ) (r:AreaSegment) :
    r∈areaPrefixSlice U n↔∃ i:Fin U.card,i.val<n∧(areaPrefixOrder U i).val=r := by
  simp only [areaPrefixSlice,mem_image,mem_filter,mem_univ,true_and]

theorem areaPrefixSlice_succ (U:Finset AreaSegment) (i:Fin U.card) :
    areaPrefixSlice U (i.val+1)=insert (areaPrefixOrder U i).val (areaPrefixSlice U i.val) := by
  ext r
  rw [areaPrefixSlice_mem,mem_insert,areaPrefixSlice_mem]
  constructor
  · rintro ⟨j,hj,rfl⟩
    by_cases he:j.val=i.val
    · exact Or.inl (congrArg (fun j=>(areaPrefixOrder U j).val) (Fin.ext he))
    · exact Or.inr ⟨j,by omega,rfl⟩
  · rintro (rfl|⟨j,hj,rfl⟩)
    · exact ⟨i,by omega,rfl⟩
    · exact ⟨j,by omega,rfl⟩

theorem areaPrefixSlice_not_mem (U:Finset AreaSegment) (i:Fin U.card) :
    (areaPrefixOrder U i).val∉areaPrefixSlice U i.val := by
  intro h
  obtain ⟨j,hj,he⟩:=(areaPrefixSlice_mem U i.val _).mp h
  have hh:= (areaPrefixOrder U).injective (Subtype.ext he)
  omega

theorem areaPrefixSlice_order (U:Finset AreaSegment) (q:AreaSegment)
    (hU:∀ r,r∈U↔areaKey r<areaKey q) (i:Fin U.card) :
    ∀ r,r∈areaPrefixSlice U i.val↔areaKey r<areaKey (areaPrefixOrder U i).val := by
  intro r
  constructor
  · intro hr
    obtain ⟨j,hj,rfl⟩:=(areaPrefixSlice_mem U i.val _).mp hr
    exact areaPrefixOrder_strict U hj
  · intro hr
    have hi:areaKey (areaPrefixOrder U i).val<areaKey q:=
      (hU _).mp (areaPrefixOrder U i).property
    obtain ⟨j,hj⟩:=areaPrefixOrder_complete U ((hU r).mpr (hr.trans hi))
    have hh:j < i :=(areaPrefixOrder_strict U).lt_iff_lt.mp (hj.symm▸hr)
    exact (areaPrefixSlice_mem U i.val r).mpr ⟨j,hh,hj⟩

noncomputable def areaPrefixCost (U:Finset AreaSegment) (n:ℕ) : ℝ :=
  ∑ r∈areaPrefixSlice U n,areaSegmentCost r
noncomputable def areaPrefixGain (U:Finset AreaSegment) (n:ℕ) : ℝ :=
  ∑ r∈areaPrefixSlice U n,areaSegmentGain r

theorem areaPrefixCost_succ (U:Finset AreaSegment) (i:Fin U.card) :
    areaPrefixCost U (i.val+1)=areaPrefixCost U i.val+areaSegmentCost (areaPrefixOrder U i).val := by
  unfold areaPrefixCost
  rw [areaPrefixSlice_succ,sum_insert (areaPrefixSlice_not_mem U i),add_comm]

theorem areaPrefixGain_succ (U:Finset AreaSegment) (i:Fin U.card) :
    areaPrefixGain U (i.val+1)=areaPrefixGain U i.val+areaSegmentGain (areaPrefixOrder U i).val := by
  unfold areaPrefixGain
  rw [areaPrefixSlice_succ,sum_insert (areaPrefixSlice_not_mem U i),add_comm]

theorem areaPrefixCost_nonneg (U:Finset AreaSegment) (n:ℕ) : 0≤areaPrefixCost U n :=
  sum_nonneg (fun r _=>by linarith [areaSegmentCost_ge r])

theorem areaPrefixCost_height (U:Finset AreaSegment) (q:AreaSegment)
    (hU:∀ r,r∈U↔areaKey r<areaKey q) (i:Fin U.card) :
    areaHeight (areaPrefixCost U i.val)=areaPrefixGain U i.val := by
  have hh:=area_greedy_prefix_value (areaPrefixSlice U i.val) (areaPrefixOrder U i).val
    (areaPrefixCost U i.val) (areaPrefixSlice_order U q hU i) (areaPrefixCost_nonneg U _)
    (by rfl) (by
      change areaPrefixCost U i.val≤areaPrefixCost U i.val+areaSegmentCost (areaPrefixOrder U i).val
      linarith [areaSegmentCost_ge (areaPrefixOrder U i).val])
  change areaHeight (areaPrefixCost U i.val)=areaPrefixGain U i.val+
      (areaPrefixCost U i.val-areaPrefixCost U i.val)*_ at hh
  simpa only [sub_self,zero_mul,add_zero] using hh

theorem areaPrefixCost_end_height (U:Finset AreaSegment) (q:AreaSegment)
    (hU:∀ r,r∈U↔areaKey r<areaKey q) (i:Fin U.card) :
    areaHeight (areaPrefixCost U (i.val+1))=areaPrefixGain U (i.val+1) := by
  rw [areaPrefixCost_succ,areaPrefixGain_succ]
  have hS:0≤areaPrefixCost U i.val+areaSegmentCost (areaPrefixOrder U i).val:=by
    linarith [areaPrefixCost_nonneg U i.val,areaSegmentCost_ge (areaPrefixOrder U i).val]
  have hh:=area_greedy_prefix_value (areaPrefixSlice U i.val) (areaPrefixOrder U i).val
    (areaPrefixCost U i.val+areaSegmentCost (areaPrefixOrder U i).val)
    (areaPrefixSlice_order U q hU i) hS
    (by
      change areaPrefixCost U i.val≤areaPrefixCost U i.val+areaSegmentCost (areaPrefixOrder U i).val
      linarith [areaSegmentCost_ge (areaPrefixOrder U i).val]) (by rfl)
  change areaHeight (areaPrefixCost U i.val+areaSegmentCost (areaPrefixOrder U i).val)=
    areaPrefixGain U i.val+(areaPrefixCost U i.val+areaSegmentCost (areaPrefixOrder U i).val-areaPrefixCost U i.val)*
      areaSlope (areaPrefixOrder U i).val at hh
  rw [add_sub_cancel_left] at hh
  rw [areaSlope] at hh
  have hpos:0<areaSegmentCost (areaPrefixOrder U i).val:=by linarith [areaSegmentCost_ge (areaPrefixOrder U i).val]
  have he:areaSegmentCost (areaPrefixOrder U i).val*
      (areaSegmentGain (areaPrefixOrder U i).val/areaSegmentCost (areaPrefixOrder U i).val)=
      areaSegmentGain (areaPrefixOrder U i).val:=by field_simp
  rw [he] at hh
  exact hh

/-- Actual left rectangles lose at most total segment cost, since
each real logarithmic segment gain is at most one. -/
theorem areaPrefixRectangles_bound (U:Finset AreaSegment) (q:AreaSegment)
    (hU:∀ r,r∈U↔areaKey r<areaKey q) (n:ℕ) (hn:n≤U.card) :
    primeArea (areaPrefixCost U n) ≤
      (∑ i∈univ.filter (fun i:Fin U.card=>i.val<n),
        areaSegmentCost (areaPrefixOrder U i).val*areaPrefixGain U i.val)+areaPrefixCost U n := by
  induction n with
  | zero=>
    have he:areaPrefixSlice U 0=∅:=by
      ext r
      simp [areaPrefixSlice_mem]
    simp [areaPrefixCost,he,primeArea]
  | succ n ih=>
    let i:Fin U.card:=⟨n,by omega⟩
    have hNext:=ih (by omega)
    let s:=areaPrefixCost U i.val
    let c:=areaSegmentCost (areaPrefixOrder U i).val
    have hc0:0<c:=by unfold c;linarith [areaSegmentCost_ge (areaPrefixOrder U i).val]
    have hInt : (∫ t in s..s+c,areaHeight t)≤c*(areaPrefixGain U i.val+1) := by
      have hM := intervalIntegral.integral_mono_on (show s≤s+c by linarith)
        (areaHeight_mono.intervalIntegrable : IntervalIntegrable areaHeight volume s (s+c))
        (intervalIntegrable_const : IntervalIntegrable (fun _:ℝ=>areaPrefixGain U i.val+1) volume s (s+c))
        (fun t ht=>by
          have hh:=areaHeight_mono ht.2
          have he:=areaPrefixCost_end_height U q hU i
          rw [areaPrefixCost_succ,areaPrefixGain_succ] at he
          change areaHeight (s+c)=_ at he
          rw [he] at hh
          linarith [areaSegmentGain_le_one (areaPrefixOrder U i).val])
      rw [intervalIntegral.integral_const,smul_eq_mul,add_sub_cancel_left] at hM
      exact hM
    have hSplit:=intervalIntegral.integral_add_adjacent_intervals
      (areaHeight_mono.intervalIntegrable : IntervalIntegrable areaHeight volume 0 s)
      (areaHeight_mono.intervalIntegrable : IntervalIntegrable areaHeight volume s (s+c))
    have hfilter:univ.filter (fun j:Fin U.card=>j.val<n+1)=
      insert i (univ.filter (fun j:Fin U.card=>j.val<n)):=by
      ext j
      simp only [mem_filter,mem_univ,true_and,mem_insert]
      constructor
      · intro hj
        by_cases he:j.val=n
        · exact Or.inl (Fin.ext he)
        · exact Or.inr (by omega)
      · rintro (rfl|hj)
        · exact Nat.lt_succ_self _
        · omega
    rw [hfilter,sum_insert (show i∉univ.filter (fun j:Fin U.card=>j.val<n) by simp [i])]
    change primeArea (areaPrefixCost U (i.val+1))≤_
    rw [areaPrefixCost_succ]
    change primeArea (s+c)≤_
    unfold primeArea at *
    change (∫ t in 0..s,areaHeight t)≤_+s at hNext
    linarith

end
end Erdos1189
