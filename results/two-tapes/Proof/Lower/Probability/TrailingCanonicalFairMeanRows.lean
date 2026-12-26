module

public import TrailingCanonicalFairCoinTableABI
public import TrailingOriginalAmbientIndexCore
public import TrailingSerialPureFairTailExpectation
public import FairRationalCutOuterSubadditivity

import TrailingSerialPureFairCappedProductMean

@[expose] public section

namespace TwoTapes.TrailingInput

open TwoTapes.StagedDecoder TwoTapes.ReplyCutResource TwoTapes.AdaptiveCube
open FairPrefixMasks FairRationalCut

theorem trailing_canonical_fair_capped_mean_row
    {p : Nat} {Q Cmd Sym Reply : Type}
    (M : TrailingMachine p Q Cmd Sym Reply) (source : CommandSchedule Cmd)
    (T K mean : Nat) (s : TrailingState p Q Sym Cmd) (reset : s.work.header.nextCoin = 0)
    (bound : cutSeries (fun j => rationalMaskOuterCost
      (pureSerialTimeoutEvent M source T 0 s j)) ≤ ofRat (mean : Rat) Rat.natCast_nonneg) :
    TwoTapes.ReplyCutResource.sumFin (fun d : Fin (words (T * K)).length =>
      trailingCappedMeasuredCost M source (canonicalFairLiteralCoinTable T (words (T * K)) d)
        T K s) ≤ mean * (words (T * K)).length := by
  have aligned : canonicalFairLiteralCoinTable = trailingLiteralAmbientCoinTable := rfl
  simpa only [aligned] using
    trailing_literal_ambient_measured_capped_mean_upper_of_pure_fair_tail
      M source T K mean s reset bound

end TwoTapes.TrailingInput
