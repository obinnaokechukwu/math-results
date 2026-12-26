module

public import TrailingCanonicalFairCoinTableABI
public import TrailingOriginalAmbientIndexCore
public import TrailingSerialPureFairTailExpectation
public import FairRationalCutOuterSubadditivity

import TrailingCanonicalFairDebitRows

@[expose] public section

namespace TwoTapes.TrailingInput

open TwoTapes.StagedDecoder TwoTapes.ReplyCutResource TwoTapes.AdaptiveCube
open FairPrefixMasks FairRationalCut

/-- Consumes a paid finite witness. The same source is used at every strict rational test. -/
theorem trailing_canonical_select_expected_row_of_finite_debit
    {p : Nat} {Q Cmd Sym Reply Index : Type}
    (M : TrailingMachine p Q Cmd Sym Reply) (source : Index → CommandSchedule Cmd)
    (T K W C : Nat) (ini : TrailingState p Q Sym Cmd)
    (reset : ini.work.header.nextCoin = 0) (cpos : 0 < C)
    (paid : ∃ x : Index, let ambient := words (T * K)
      W * ambient.length ≤ C *
        sumFin (fun d : Fin ambient.length =>
          trailingCappedMeasuredCost M (source x) (canonicalFairLiteralCoinTable T ambient d)
            T K ini)) :
    ∃ x : Index, ∀ r : Rat, r < mkRat W C →
      (cutSeries (fun k => rationalMaskOuterCost
        (pureSerialTimeoutEvent M (source x) T 0 ini k))).lower r := by
  obtain ⟨x, xPaid⟩ := paid
  exact ⟨x, trailing_canonical_fair_expected_debit_row M (source x)
    T K W C ini reset cpos xPaid⟩

end TwoTapes.TrailingInput
