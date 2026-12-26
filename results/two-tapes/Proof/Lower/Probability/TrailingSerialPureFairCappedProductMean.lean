module

public import TrailingSerialPureFairOperationalMean
public import TrailingSerialOperationalRowProducers
public import TrailingLiteralAmbientCappedMean

@[expose] public section

namespace TwoTapes.TrailingInput

open FairPrefixMasks FairRationalCut TwoTapes.StagedDecoder TwoTapes.AdaptiveCube

/-- The true upper cut bounds the unmodified chronological finite
billing sum, with missing outcomes still billed exactly K. -/
theorem original_serial_score_upper_of_pure_fair_tail
    {p : Nat} {Q Cmd Sym Reply : Type}
    (M : TrailingMachine p Q Cmd Sym Reply) (source : CommandSchedule Cmd)
    (T K mean : Nat) (s : TrailingState p Q Sym Cmd)
    (bound : cutSeries (fun j => rationalMaskOuterCost
      (pureSerialTimeoutEvent M source T 0 s j)) ≤ ofRat (mean : Rat) Rat.natCast_nonneg) :
    scoreTotal (fun w => originalOutcomeCost K
      (runTrailingSerialToReply M source (readAt w) T K 0 s)) (words K) ≤
      mean * 2^K := by
  exact original_serial_score_upper_of_operational_mean M source T K mean s
    (serialClippedRuntimeMeanRat_le_of_pure_tail M source T K s
      (mean : Rat) Rat.natCast_nonneg bound)

/-- Same fixed source and same original start: the full literal
column-major ambient population pays the canonical product mean. -/
theorem trailing_literal_ambient_measured_capped_mean_upper_of_pure_fair_tail
    {p : Nat} {Q Cmd Sym Reply : Type}
    (M : TrailingMachine p Q Cmd Sym Reply) (source : CommandSchedule Cmd)
    (T K mean : Nat) (s : TrailingState p Q Sym Cmd) (reset : s.work.header.nextCoin = 0)
    (bound : cutSeries (fun j => rationalMaskOuterCost
      (pureSerialTimeoutEvent M source T 0 s j)) ≤ ofRat (mean : Rat) Rat.natCast_nonneg) :
    TwoTapes.ReplyCutResource.sumFin (fun d : Fin (words (T * K)).length =>
      trailingCappedMeasuredCost M source (trailingLiteralAmbientCoinTable T (words (T * K)) d)
        T K s) ≤ mean * (words (T * K)).length := by
  exact trailing_literal_ambient_measured_capped_mean_upper M source T K mean s reset
    (original_serial_score_upper_of_pure_fair_tail M source T K mean s bound)

end TwoTapes.TrailingInput
