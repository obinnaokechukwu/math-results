module

public import BalancedLeafRateValidity

@[expose] public section

/-! Exact original generated Pop table without the unrelated chronological command decoder. -/

namespace TwoTapes.StagedDecoder

open TwoTapes.BalancedRateWindows

def generatedPopTable {κ : Nat} (half unit d : Nat)
    (trees : Fin κ → RateLabels half d) : Nat → Fin κ → Nat :=
  fun leaf i => generatedLeafPop half unit d (trees i) leaf

end TwoTapes.StagedDecoder
