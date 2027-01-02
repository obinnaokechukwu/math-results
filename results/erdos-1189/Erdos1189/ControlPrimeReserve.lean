module
public import Erdos1189.PrimeBinLarge
public import Erdos1189.ReservedBandDistinct
public import Erdos1189.ConstructionRoster
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace Erdos1189
open Finset Filter
open scoped Topology BigOperators

/-- Distinct fixed exponent bands are disjoint for sufficiently large x. -/
theorem controlBand_disjoint_eventually (a b:ℝ) (hab:a≠b) :
    ∀ᶠ x:ℝ in atTop,Disjoint (optionalBand (x^a)) (optionalBand (x^b)) := by
  rcases lt_or_gt_of_ne hab with h|h
  · filter_upwards [power_band_separation h,eventually_gt_atTop (1:ℝ)] with x hx hx1
    apply disjoint_left.mpr
    intro p hp hq
    have ha:0≤x^a:=Real.rpow_nonneg (by linarith) _
    have hb:0≤x^b:=Real.rpow_nonneg (by linarith) _
    have hp1:=(primeListInterval_mem (by positivity :0≤x^a/2) ha).mp hp
    have hq1:=(primeListInterval_mem (by positivity :0≤x^b/2) hb).mp hq
    exact (not_lt_of_ge hp1.2.2) (hx.trans hq1.2.1)
  · filter_upwards [power_band_separation h,eventually_gt_atTop (1:ℝ)] with x hx hx1
    apply disjoint_left.mpr
    intro p hp hq
    have ha:0≤x^a:=Real.rpow_nonneg (by linarith) _
    have hb:0≤x^b:=Real.rpow_nonneg (by linarith) _
    have hp1:=(primeListInterval_mem (by positivity :0≤x^a/2) ha).mp hp
    have hq1:=(primeListInterval_mem (by positivity :0≤x^b/2) hb).mp hq
    exact (not_lt_of_ge hq1.2.2) (hx.trans hp1.2.1)

theorem controlBand_optional_disjoint_eventually (a:ℝ) (L:List ℝ) (ha:a<1/2)
    (hL:∀ d∈L,a≠d) : ∀ᶠ x:ℝ in atTop,
      Disjoint (optionalBand (x^a)) (reservedPrimeLabels x L).toFinset := by
  induction L with
  | nil=>
    filter_upwards [final_band_separation ha,eventually_gt_atTop (1:ℝ)] with x hx hx1
    simp only [reservedPrimeLabels,Finset.sort_toFinset]
    apply disjoint_left.mpr
    intro p hp hq
    have ha0:0≤x^a:=Real.rpow_nonneg (by linarith) _
    have hb0:0≤finalBandEndpoint x:=by unfold finalBandEndpoint;positivity
    have hp1:=(primeListInterval_mem (by positivity :0≤x^a/2) ha0).mp hp
    have hq1:=(primeListInterval_mem (by positivity :0≤finalBandEndpoint x/2) hb0).mp hq
    exact (not_lt_of_ge hp1.2.2) (hx.trans hq1.2.1)
  | cons d ds ih=>
    filter_upwards [controlBand_disjoint_eventually a d (hL d List.mem_cons_self),
      ih (fun z hz=>hL z (List.mem_cons_of_mem _ hz))] with x h1 h2
    simp only [reservedPrimeLabels,List.toFinset_append,Finset.sort_toFinset]
    exact disjoint_union_right.mpr ⟨h1,h2⟩

end Erdos1189
