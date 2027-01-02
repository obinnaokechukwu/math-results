module
public import Erdos1189.GapFreeAdjustment
public import Erdos1189.PrimeInterval
public import Erdos1189.WeightedPrimeAsymptotic
public import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public section
namespace Erdos1189
open scoped BigOperators Topology
open Filter

noncomputable def optionalBand (u:ℝ) : Finset ℕ := primeListInterval (u/2) u

noncomputable def optionalBandCost (u:ℝ) : ℕ := ∑ p∈optionalBand u,(p-1)

theorem optionalBandCost_real {u:ℝ} (hu:0≤u) :
    (optionalBandCost u:ℝ)=weightedPrimeSum u-weightedPrimeSum (u/2) := by
  have hsub:Nat.primesLE ⌊u/2⌋₊⊆Nat.primesLE ⌊u⌋₊:=by
    intro p hp
    exact Nat.mem_primesLE.mpr ⟨(Nat.mem_primesLE.mp hp).1.trans
      (Nat.floor_le_floor (by linarith)),(Nat.mem_primesLE.mp hp).2⟩
  have hs:=Finset.sum_sdiff (f:=fun p:ℕ=>(p:ℝ)-1) hsub
  unfold optionalBandCost weightedPrimeSum
  rw [Nat.cast_sum]
  have h (p:ℕ) (hp:p∈optionalBand u) : ((p-1:ℕ):ℝ)=(p:ℝ)-1:=
    by simpa only [Nat.cast_one] using
      (Nat.cast_sub ((primeListInterval_mem (by linarith : 0≤u/2) hu).mp hp).1.one_lt.le : ((p-1:ℕ):ℝ)=(p:ℝ)-(1:ℕ))
  rw [Finset.sum_congr rfl h]
  unfold optionalBand primeListInterval
  linarith

/-- Every actual dyadic reserved band contains a total selectable
cost of order u²/log u. This uses the actual stock-PNT weighted
prime theorem, not a separately assumed prime supplier. -/
theorem optionalBandCost_eventually :
    ∀ᶠ u:ℝ in atTop,u^2/(8*Real.log u)≤(optionalBandCost u:ℝ) := by
  have hscale: Tendsto (fun u:ℝ=>u/2) atTop atTop :=
    tendsto_id.atTop_div_const (by norm_num)
  have hlo:=weightedPrimeSum_ratio.eventually_const_lt (by norm_num : (3/4:ℝ)<1)
  have hhi:∀ᶠ u:ℝ in atTop,weightedPrimeSum (u/2)/weightedPrimeScale (u/2)<5/4:=
    (weightedPrimeSum_ratio.comp hscale).eventually_lt_const (by norm_num)
  have hlog:∀ᶠ u:ℝ in atTop,4*Real.log 2≤Real.log u:=
    Real.tendsto_log_atTop.eventually_ge_atTop _
  filter_upwards [eventually_ge_atTop (4:ℝ),hlo,hhi,hlog] with u hu hlo hhi hlog
  have hu0:0<u:=by linarith
  have hu2:0<u/2:=by positivity
  have hl:0<Real.log u:=Real.log_pos (by linarith)
  have hl2:0<Real.log (u/2):=Real.log_pos (by linarith)
  have hlog2:Real.log (u/2)=Real.log u-Real.log 2:=
    Real.log_div hu0.ne' (by norm_num)
  have hrel:(3/4:ℝ)*Real.log u≤Real.log (u/2):=by rw [hlog2];linarith
  have hs:0<weightedPrimeScale u:=by unfold weightedPrimeScale;positivity
  have hs2:0<weightedPrimeScale (u/2):=by unfold weightedPrimeScale;positivity
  have hlow:= (lt_div_iff₀ hs).mp hlo
  have hhigh:weightedPrimeSum (u/2)<(5/4:ℝ)*weightedPrimeScale (u/2):=
    (div_lt_iff₀ hs2).mp hhi
  have hbound : weightedPrimeScale (u/2)≤u^2/(6*Real.log u):=by
    unfold weightedPrimeScale
    apply (div_le_div_iff₀ (mul_pos (by norm_num) hl2) (mul_pos (by norm_num) hl)).mpr
    have h:=mul_le_mul_of_nonneg_right hrel (sq_nonneg u)
    nlinarith only [h]
  have he:weightedPrimeScale u=4*(u^2/(8*Real.log u)):=by
    unfold weightedPrimeScale
    ring
  have hquarter:u^2/(6*Real.log u)=(4/3:ℝ)*(u^2/(8*Real.log u)):=by ring
  rw [optionalBandCost_real hu0.le]
  rw [he] at hlow
  nlinarith only [hlow,hhigh,hbound,hquarter,
    show 0≤u^2/(8*Real.log u) by positivity]

/-- Literal prime labels in a band have costs bounded by its endpoint. -/
theorem optionalBand_each_cost {u:ℝ} (hu:0≤u) (p:ℕ)
    (hp:p∈optionalBand u) : (p-1:ℕ)≤⌊u⌋₊ :=
  (Nat.sub_le _ _).trans (Nat.le_floor
    ((primeListInterval_mem (by linarith : 0≤u/2) hu).mp hp).2.2)

theorem optionalBand_sorted_cost (u:ℝ) :
    (((optionalBand u).sort).map (fun p=>p-1)).sum=optionalBandCost u := by
  classical
  unfold optionalBandCost
  rw [←List.sum_toFinset _ ((optionalBand u).sort_nodup _)]
  congr
  ext p
  simp

/-- A band following an already sufficient cost interval preserves
gap-free reachability. The cost labels are the actual reserved primes. -/
theorem optionalBand_gapFree {u:ℝ} (hu:0≤u) (U:ℕ)
    (hU:⌊u⌋₊≤U+1) :
    gapFreeFrom (fun p:ℕ=>p-1) U (optionalBand u).sort := by
  apply gapFreeFrom_of_bounded
  intro p hp
  exact (optionalBand_each_cost hu p ((Finset.mem_sort _).mp hp)).trans hU

end Erdos1189
