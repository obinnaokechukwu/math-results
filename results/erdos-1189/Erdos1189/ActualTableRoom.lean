module
public import Erdos1189.PhysicalControlOverhead
public import Erdos1189.ActualPatternTrace
public import Erdos1189.RetainedTypeLength
import Lean.Elab.Tactic.Omega
import Mathlib.Tactic.Positivity

@[expose] public section
namespace Erdos1189
open Filter
open scoped BigOperators Topology

theorem actualFullCount_le_H {I:Type*} [DecidableEq I]
    {b x:ℕ} {large:Fin b↪I} {u:I→ℕ}
    (Y H:ℕ) (A:ConstructionType large u x) : actualFullCount Y H A≤H := by
  have hsub:actualPatternMultipliers Y H A⊆Finset.Icc 1 H:=by
    intro n hn
    have h:=Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1
    exact Finset.mem_Icc.mpr ⟨h.1,h.2.trans (min_le_left _ _)⟩
  have h:=Finset.card_le_card hsub
  simpa [actualFullCount] using h

/-- Uniform strict spare-symbol bound at every actual switch,
using the exact full pattern-multiplier roster and real type length. -/
theorem actual_table_full_room_eventually (K δ lam μ:ℝ) (h:ℕ)
    (hK:0≤K) (hδ:0<δ) (hlam:0<lam) (hGap:lam<μ) (hh:h=⌈1/δ⌉₊) :
    ∀ᶠ z:ℝ in atTop,∀ (P:PrimeBinParameters) (b x Y H:ℕ),
      (Fintype.card (RetainedPrimeBin P):ℝ)≤K*Real.log z→
      P.lo=z^δ→P.h=h→(x:ℝ)≤z→H≤⌊z^lam⌋₊→
      ∀ (large:Fin b↪RetainedPrimeBin P) (j:Fin b),
      constructionWstar (actualFullCount (large:=large)
        (u:=fun a=>rawPrimeBinEnd P a.val) (x:=x) Y H) j+1<⌊z^μ⌋₊ := by
  filter_upwards [eventually_gt_atTop (1:ℝ),
    construction_switch_room_eventually K lam μ h hK hlam hGap] with z hz hR
  intro P b x Y H hn hlo hd hx hH large j
  have hLen:∀ A:ConstructionType large (fun a=>rawPrimeBinEnd P a.val) x,A.val.card≤h:=by
    intro A
    rw [←hd]
    exact retained_type_length P z δ x hz hδ hlo (hd.trans hh) hx large A
  exact hR _ H hn hH _
    (constructionWstar_bound (h:=h) (actualFullCount Y H) H
      (actualFullCount_le_H Y H) hLen j)

end Erdos1189
