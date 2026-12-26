module

public import TrailingCanonicalFairCoinTableABI
public import TrailingOriginalAmbientIndexCore
public import TrailingSerialPureFairTailExpectation
public import FairRationalCutOuterSubadditivity

import TrailingSerialPureFairAmbientLower

@[expose] public section

namespace TwoTapes.TrailingInput

open TwoTapes.StagedDecoder TwoTapes.ReplyCutResource TwoTapes.AdaptiveCube
open FairPrefixMasks FairRationalCut

theorem trailing_canonical_fair_expected_debit_row
    {p : Nat} {Q Cmd Sym Reply : Type}
    (M : TrailingMachine p Q Cmd Sym Reply) (source : CommandSchedule Cmd)
    (T K W C : Nat) (ini : TrailingState p Q Sym Cmd)
    (reset : ini.work.header.nextCoin = 0) (cpos : 0 < C)
    (paid : let population := words (T*K)
      W * population.length ≤ C *
        sumFin (fun d : Fin population.length =>
          trailingCappedMeasuredCost M source (canonicalFairLiteralCoinTable T population d)
            T K ini))
    (r : Rat) (hr : r < mkRat W C) :
    (cutSeries (fun k => rationalMaskOuterCost
      (pureSerialTimeoutEvent M source T 0 ini k))).lower r := by
  have aligned : canonicalFairLiteralCoinTable = trailingLiteralAmbientCoinTable := rfl
  simp only [aligned] at paid
  exact trailing_original_expected_lower_of_literal_ambient_debit
    M source T K W C ini reset cpos paid r hr

end TwoTapes.TrailingInput
