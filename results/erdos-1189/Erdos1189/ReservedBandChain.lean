module
public import Erdos1189.ReservedBandScales
public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace Erdos1189
open Filter

/-- The fixed exponent conditions in the manuscript. A strict
increase and doubling inequality holds at every transition; the
terminal power lies strictly between 1/4 and 1/2. -/
def ValidReservedChain : ℝ→List ℝ→Prop
  | a,[]=>1/4<a ∧ a<1/2
  | a,d::ds=>a<d ∧ d<2*a ∧ ValidReservedChain d ds

private theorem reserved_chain_of_bound (N:ℕ) (a:ℝ)
    (ha:0<a) (ha2:a≤3/8) (hN:1/4<(3/2:ℝ)^N*a) :
    ∃ L:List ℝ,ValidReservedChain a L := by
  induction N generalizing a with
  | zero=>
    refine ⟨[],?_⟩
    constructor
    · simpa using hN
    · linarith
  | succ N ih=>
    by_cases he:(1/4:ℝ)<a
    · exact ⟨[],he,by linarith⟩
    · let b:=3/2*a
      have hb:0<b:=by dsimp [b];positivity
      have hb2:b≤3/8:=by dsimp [b];linarith
      have hh:1/4<(3/2:ℝ)^N*b:=by
        rw [pow_succ] at hN
        simpa only [b,mul_assoc] using hN
      obtain ⟨L,hL⟩:=ih b hb hb2 hh
      exact ⟨b::L,by dsimp [b];linarith,by dsimp [b];linarith,hL⟩

theorem reserved_chain_exists (δ:ℝ) (hδ:0<δ) (hδ':δ<1/4) :
    ∃ L:List ℝ,ValidReservedChain δ L := by
  have ht:=tendsto_pow_atTop_atTop_of_one_lt (show (1:ℝ)<3/2 by norm_num)
  obtain ⟨N,hN⟩:= (ht.eventually_gt_atTop (1/(4*δ))).exists
  have hN':1/4<(3/2:ℝ)^N*δ:=by
    have h:= (div_lt_iff₀ (by positivity : 0<4*δ)).mp hN
    linarith
  exact reserved_chain_of_bound N δ hδ (by linarith) hN'

/-- Actual original reserved prime labels, in increasing-band order,
with the final sqrt(x/log x) band appended. -/
noncomputable def reservedPrimeLabels (x:ℝ) : List ℝ→List ℕ
  | []=>(optionalBand (finalBandEndpoint x)).sort
  | d::ds=>(optionalBand (x^d)).sort++reservedPrimeLabels x ds

theorem reservedPrimeLabels_last_cost (x:ℝ) (L:List ℝ) :
    optionalBandCost (finalBandEndpoint x)≤
      ((reservedPrimeLabels x L).map (fun p=>p-1)).sum := by
  induction L with
  | nil=>exact (optionalBand_sorted_cost _).ge
  | cons d ds ih=>
    simp only [reservedPrimeLabels,List.map_append,List.sum_append]
    exact ih.trans (Nat.le_add_left _ _)

/-- Each actual reserved band fits the interval realized by all
earlier choices. The last band fits because 2a>1/2. -/
theorem reservedPrimeLabels_gapFree_eventually (a:ℝ) (L:List ℝ)
    (ha:0<a) (hL:ValidReservedChain a L) :
    ∀ᶠ x:ℝ in atTop,∀ U:ℕ,optionalBandCost (x^a)≤U →
      gapFreeFrom (fun p:ℕ=>p-1) U (reservedPrimeLabels x L) := by
  induction L generalizing a with
  | nil=>
    obtain ⟨ha1,ha2⟩:=hL
    have hstep:=next_band_endpoint_eventually a (1/2) ha (by linarith)
    filter_upwards [hstep,final_band_endpoint_eventually] with x hstep hfinal U hU
    have hU':(optionalBandCost (x^a):ℝ)≤U:=by exact_mod_cast hU
    have hfit:⌊finalBandEndpoint x⌋₊≤U:=Nat.floor_le_of_le
      (hfinal.1.trans (hstep.trans hU'))
    change gapFreeFrom (fun p:ℕ=>p-1) U (optionalBand (finalBandEndpoint x)).sort
    have hnon:0≤finalBandEndpoint x:=Real.sqrt_nonneg _
    exact optionalBand_gapFree (u:=finalBandEndpoint x) hnon U (by omega)
  | cons d ds ih=>
    obtain ⟨had,hd2,hds⟩:=hL
    have hd:0<d:=ha.trans had
    have hstep:=next_band_endpoint_eventually a d ha hd2
    have ht:=ih d hd hds
    filter_upwards [eventually_gt_atTop (1:ℝ),hstep,ht] with x hx hstep ht U hU
    have hx0:0<x:=by linarith
    have hU':(optionalBandCost (x^a):ℝ)≤U:=by exact_mod_cast hU
    have hfit:⌊x^d⌋₊≤U:=Nat.floor_le_of_le (hstep.trans hU')
    have hfirst:=optionalBand_gapFree (Real.rpow_nonneg hx0.le d) U (by omega)
    have htail:gapFreeFrom (fun p:ℕ=>p-1)
      (U+(((optionalBand (x^d)).sort).map (fun p=>p-1)).sum)
      (reservedPrimeLabels x ds):=by
      rw [optionalBand_sorted_cost]
      exact ht _ (Nat.le_add_left _ _)
    exact gapFreeFrom_append _ _ _ _ hfirst htail

/-- Lemma 8.2: for a fixed permitted list of reserved exponents,
every integer cost through a positive multiple of x/log² x is
attained by a binary prefix length and the literal selected odd
and reserved prime labels. -/
theorem optional_cost_adjustment_eventually (δ:ℝ) (L:List ℝ)
    (hδ:0<δ) (hL:ValidReservedChain δ L) :
    ∃ J:ℕ,∀ᶠ x:ℝ in atTop,∀ k:ℕ,
      (k:ℝ)≤x/(8*(Real.log x)^2) →
      ∃ b≤J,∃ M:List ℕ,
        M.Sublist ((oddPrimeExtras ⌊x^δ⌋₊).sort++reservedPrimeLabels x L) ∧
        b+(M.map (fun p=>p-1)).sum=k := by
  obtain ⟨J,hJ⟩:=odd_extras_gapFree
  refine ⟨J,?_⟩
  have htail:=reservedPrimeLabels_gapFree_eventually δ L hδ hL
  have hbase:=initial_odd_band_eventually δ hδ
  filter_upwards [htail,hbase,final_band_endpoint_eventually] with x htail hbase hfinal k hk
  let O:=(oddPrimeExtras ⌊x^δ⌋₊).sort
  let P:=reservedPrimeLabels x L
  have hO:gapFreeFrom (fun p:ℕ=>p-1) J O:=hJ _
  have hP:gapFreeFrom (fun p:ℕ=>p-1) (J+(O.map (fun p=>p-1)).sum) P:=by
    apply htail
    change optionalBandCost (x^δ)≤J+(((oddPrimeExtras ⌊x^δ⌋₊).sort).map (fun p=>p-1)).sum
    rw [oddExtraCost_sorted]
    exact hbase.trans (Nat.le_add_left _ _)
  have hc:gapFreeFrom (fun p:ℕ=>p-1) J (O++P):=gapFreeFrom_append _ _ _ _ hO hP
  have hlast:=reservedPrimeLabels_last_cost x L
  have hkN:k≤optionalBandCost (finalBandEndpoint x):=by exact_mod_cast hk.trans hfinal.2
  apply gapFree_select _ _ _ hc k
  simp only [List.map_append,List.sum_append]
  change k≤J+((O.map (fun p=>p-1)).sum+((reservedPrimeLabels x L).map (fun p=>p-1)).sum)
  omega

end Erdos1189
