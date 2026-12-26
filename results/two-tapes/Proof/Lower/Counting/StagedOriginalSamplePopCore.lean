module

public import BalancedLabelSampleSplit
public import StagedGeneratedLeafPopCore

@[expose] public section

/-! Exact original sample-to-pop table on the genuine ordered labelled tree. -/

namespace TwoTapes.StagedDecoder

open TwoTapes.BalancedRateWindows

def samplePopTable {κ half d r : Nat} (unit : Nat)
    (sample : LabelTreeSample half (Fin κ → Fin r) d) : Nat → Fin κ → Nat :=
  generatedPopTable half unit d (fun i => labelTreeToRates half (fun z => (z i).val) d sample)

end TwoTapes.StagedDecoder
