module
public import WindowPhysicalConservativePhaseSplice
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Exact measured physical first-hit splice: earlier parent B
words held by both component runs remain held on every paid prefix
of the one combined literal phase table. The right physical seed
is the actual reached first gate view, never an independent input. -/
theorem texActualLateDirectBExteriorPhaseSpliceMaterial {n m a b:Nat}
    (T:Table n a b) (U:Table m a b) (gate:Fin n) (entry:Fin m)
    (c:Configuration n a b) (firstPaid secondPaid:Nat) (cutoff:Int)
    (hit:(run T c firstPaid).state=gate)
    (early:∀ t<firstPaid,(run T c t).state≠gate) :
    let next:=phaseSpliceView entry (run T c firstPaid)
    (∀ t≤firstPaid,∀ z,z<cutoff → (run T c t).tapeB z=c.tapeB z) →
    (∀ t≤secondPaid,∀ z,z<cutoff → (run U next t).tapeB z=next.tapeB z) →
    ∀ t≤firstPaid+secondPaid,∀ z,z<cutoff →
      (run (phaseSpliceTable T U gate entry) (phaseSpliceOldCfg m c) t).tapeB z=c.tapeB z := by
  intro next firstHeld nextHeld t ht z hz
  obtain ⟨pre,post⟩:=runPhaseSpliceAtFirst T U gate entry c firstPaid hit early
  by_cases before:t≤firstPaid
  · rw [pre t before]
    exact firstHeld t before z hz
  · let d:=t-firstPaid-1
    have date:firstPaid+(d+1)=t := by dsimp [d]; omega
    have dCap:d+1≤secondPaid := by dsimp [d]; omega
    rw [←date,post d]
    exact (nextHeld (d+1) dCap z hz).trans (firstHeld firstPaid le_rfl z hz)

end TwoTapes.Physical.Preparation
