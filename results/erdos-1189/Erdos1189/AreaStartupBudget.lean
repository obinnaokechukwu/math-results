module
public import Erdos1189.AreaStartupLower
public import Erdos1189.AreaOmittedTail
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace Erdos1189
open Finset Filter MeasureTheory intervalIntegral
open scoped Topology

noncomputable def areaStartupSize (k:ℕ) : ℕ := ⌈Real.sqrt (k:ℝ)⌉₊

theorem areaStartupSize_bounds {k:ℕ} (hk:64≤k) :
    0<areaStartupSize k ∧ k≤(areaStartupSize k+1)^2 ∧ 3*areaStartupSize k+2≤k ∧
      (areaStartupSize k:ℝ)≤Real.sqrt (k:ℝ)+1 := by
  let b:=areaStartupSize k
  let z:=Real.sqrt (k:ℝ)
  have hkR:(64:ℝ)≤k:=by exact_mod_cast hk
  have hz8:8≤z:=by
    unfold z
    apply Real.le_sqrt_of_sq_le
    norm_num
    exact hk
  have hbLo:z≤(b:ℝ):=Nat.le_ceil _
  have hbHi:(b:ℝ)≤z+1:=(Nat.ceil_lt_add_one (show 0≤z by linarith)).le
  have hzSq:z^2=k:=Real.sq_sqrt (by positivity)
  have hb0:0<b:=by
    by_contra! h
    have hh:(b:ℝ)≤0:=by exact_mod_cast h
    linarith
  have hB : (k:ℝ)≤((b:ℝ)+1)^2:=by
    have hh:=pow_le_pow_left₀ (show 0≤z by linarith) (show z≤(b:ℝ)+1 by linarith) 2
    rwa [hzSq] at hh
  have hMul : 0≤(z-8)*z := mul_nonneg (by linarith) (by linarith)
  have hCost : (3:ℝ)*b+2≤k:=by nlinarith [hMul]
  exact ⟨hb0,by exact_mod_cast hB,by exact_mod_cast hCost,hbHi⟩

theorem areaPrefixCost_nat (U:Finset AreaSegment) : ∃ n:ℕ,
    areaPrefixCost U U.card=(n:ℝ) ∧
      n=∑ i:Fin U.card,(areaPrefixPrimes U i-1) :=
  ⟨_,areaPrefixCost_full U,rfl⟩

/-- Missing initial/padding/terminal and first omitted segment lengths
cost only O(k) area. The constant is fixed by the exact height
asymptotic and the true inverse threshold. -/
theorem area_omitted_error :
    ∃ C:ℝ,0≤C∧∀ᶠ k:ℕ in atTop,∀ (U:Finset AreaSegment) (q:AreaSegment),
      (∀ a,a∈U↔areaKey a<areaKey q)→
      areaPrefixCost U U.card≤(k:ℝ)-(3*areaStartupSize k+2:ℕ)→
      (k:ℝ)-(3*areaStartupSize k+2:ℕ)<areaPrefixCost U U.card+areaSegmentCost q→
      primeArea (k:ℝ)-primeArea (areaPrefixCost U U.card)≤C*k := by
  let D:=2*Real.sqrt areaTau+1
  have hD:0<D:=by unfold D;positivity
  let C:=D*(8+2/Real.sqrt areaTau)
  have hA:0<Real.sqrt areaTau:=Real.sqrt_pos.2 areaTau_pos
  refine ⟨C,by unfold C;positivity,?_⟩
  have hHeight:∀ᶠ s:ℝ in atTop,areaHeight s/areaHeightScale s<D :=
    (tendsto_order.mp areaHeight_limit).2 D (by unfold D;linarith)
  have hNext:=next_segment_eventual_bound
  have hHNat:=tendsto_natCast_atTop_atTop.eventually hHeight
  have hNNat:=tendsto_natCast_atTop_atTop.eventually hNext
  have hLogNat:= (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1
  filter_upwards [hHNat,hNNat,hLogNat,eventually_ge_atTop (64:ℕ)] with k hH hNext hLog hk
  intro U q hU hlo hhi
  let x:ℝ:=k
  let s:=areaPrefixCost U U.card
  let b:=areaStartupSize k
  have hx0:0<x:=by
    change 0<(k:ℝ)
    exact_mod_cast (show 0<k by omega)
  have hx1:1<x:=by
    change 1<(k:ℝ)
    exact_mod_cast (show 1<k by omega)
  have hS:0<areaHeightScale x:=areaHeightScale_pos hx1
  have hHB:areaHeight x≤D*areaHeightScale x:=
    ((div_lt_iff₀ hS).mp hH).le
  have hs:s≤x:=by
    change s≤x-(3*b+2:ℕ) at hlo
    linarith [Nat.cast_nonneg (α:=ℝ) (3*b+2)]
  have hq' : areaSegmentCost q≤areaInverseScale 2 x := by
    apply hNext s hs U q hU
    unfold s areaPrefixCost
    rw [areaPrefixSlice_full]
  have hB := (areaStartupSize_bounds hk).2.2.2
  have hGap:x-s≤3*Real.sqrt x+5+areaInverseScale 2 x:=by
    push_cast at hhi
    change (x:ℝ)-(3*(b:ℝ)+2)<s+areaSegmentCost q at hhi
    change (b:ℝ)≤Real.sqrt x+1 at hB
    linarith
  change 1≤Real.log x at hLog
  have hlog0:0<Real.log x:=by linarith
  have hScale:areaHeightScale x≤Real.sqrt x:=by
    unfold areaHeightScale
    apply Real.sqrt_le_sqrt
    apply (div_le_iff₀ hlog0).mpr
    nlinarith [mul_nonneg hx0.le (sub_nonneg.mpr hLog)]
  have hScale2:Real.sqrt x≤x:=by
    have hsq:=Real.sq_sqrt hx0.le
    have hroot:0≤Real.sqrt x:=Real.sqrt_nonneg _
    nlinarith
  have hProd:Real.sqrt x*areaHeightScale x≤x:=by
    have hh:=mul_le_mul_of_nonneg_left hScale (Real.sqrt_nonneg x)
    simpa only [←sq,Real.sq_sqrt hx0.le] using hh
  have hGapProd:(x-s)*areaHeightScale x≤(8+2/Real.sqrt areaTau)*x:=by
    have hh:=mul_le_mul_of_nonneg_right hGap hS.le
    have hp:=areaInverse_height_product hx1
    have hh2:=hScale.trans hScale2
    calc
      _ ≤ (3*Real.sqrt x+5+areaInverseScale 2 x)*areaHeightScale x := hh
      _ = 3*(Real.sqrt x*areaHeightScale x)+5*areaHeightScale x+
          areaInverseScale 2 x*areaHeightScale x := by ring
      _ ≤ 3*x+5*x+2*x/Real.sqrt areaTau :=
        add_le_add (add_le_add (mul_le_mul_of_nonneg_left hProd (by norm_num))
          (mul_le_mul_of_nonneg_left hh2 (by norm_num))) hp.le
      _ = _ := by ring
  have hInt:(∫ t in s..x,areaHeight t)≤(x-s)*areaHeight x:=by
    have hh:=intervalIntegral.integral_mono_on hs
      (areaHeight_mono.intervalIntegrable : IntervalIntegrable areaHeight volume s x)
      (intervalIntegrable_const : IntervalIntegrable (fun _:ℝ=>areaHeight x) volume s x)
      (fun t ht=>areaHeight_mono ht.2)
    rw [intervalIntegral.integral_const,smul_eq_mul] at hh
    exact hh
  have hSplit:=intervalIntegral.integral_add_adjacent_intervals
    (areaHeight_mono.intervalIntegrable : IntervalIntegrable areaHeight volume 0 s)
    (areaHeight_mono.intervalIntegrable : IntervalIntegrable areaHeight volume s x)
  have hB1:=mul_le_mul_of_nonneg_left hHB (sub_nonneg.mpr hs)
  have hB2:=mul_le_mul_of_nonneg_left hGapProd hD.le
  unfold primeArea C
  change (∫ t in 0..x,areaHeight t)-(∫ t in 0..s,areaHeight t)≤D*(8+2/Real.sqrt areaTau)*x
  have he:(x-s)*(D*areaHeightScale x)=D*((x-s)*areaHeightScale x):=by ring
  rw [he] at hB1
  have he2:D*((8+2/Real.sqrt areaTau)*x)=D*(8+2/Real.sqrt areaTau)*x:=by ring
  rw [he2] at hB2
  linarith

end Erdos1189
