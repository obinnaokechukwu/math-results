module

public import TrailingSerialPureFairTailExpectation
public import TrailingSerialOperationalFixedWord

@[expose] public section

namespace TwoTapes.TrailingInput
open FairPrefixMasks FairRationalCut TwoTapes.StagedDecoder

/-- The exact same original offset-zero capped mean in the two ABIs. -/
theorem pureSerialCappedMean_lower_iff_operational
    {p : Nat} {Q Cmd Sym Reply : Type}
    (M : TrailingMachine p Q Cmd Sym Reply) (source : CommandSchedule Cmd)
    (cut K : Nat) (s : TrailingState p Q Sym Cmd) (q : Rat) :
    (pureSerialCappedMean M source cut 0 s K K).lower q ↔
      q < serialClippedRuntimeMeanRat M source cut K s := by
  rfl

/-- A genuine tail-cut upper bound bounds each original finite capped
operational mean; this does not assert that the run terminates. -/
theorem serialClippedRuntimeMeanRat_le_of_pure_tail
    {p : Nat} {Q Cmd Sym Reply : Type}
    (M : TrailingMachine p Q Cmd Sym Reply) (source : CommandSchedule Cmd)
    (cut K : Nat) (s : TrailingState p Q Sym Cmd) (q : Rat) (nonnegative : 0 ≤ q)
    (bound : cutSeries (fun j => rationalMaskOuterCost
        (pureSerialTimeoutEvent M source cut 0 s j)) ≤ ofRat q nonnegative) :
    serialClippedRuntimeMeanRat M source cut K s ≤ q := by
  have gate := pureSerialTailExpectation_eq_iSup M source cut 0 s
  have full : iSup (fun k => pureSerialCappedMean M source cut 0 s k k) ≤ ofRat q nonnegative := by
    have via := bound
    rw [gate] at via
    simpa only [Nat.zero_add] using via
  apply Rat.not_lt.mp
  intro bad
  have member := (pureSerialCappedMean_lower_iff_operational M source cut K s q).mpr bad
  have reached := le_iSup (fun k => pureSerialCappedMean M source cut 0 s k k) K q member
  exact Rat.lt_irrefl (full q reached)

end TwoTapes.TrailingInput
