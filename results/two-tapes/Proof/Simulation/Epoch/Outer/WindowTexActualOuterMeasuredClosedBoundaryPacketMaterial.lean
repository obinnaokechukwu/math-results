module
public import WindowTexActualOuterMeasuredPrefixMaterial
public import WindowTexActualOuterClosedEpochChartsMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.TrailingInput TwoTapes.StagedDecoder TwoTapes.Schedule

/-- A compact attained boundary of a completed physical prefix.
The physical configuration and every counter are the actual
arguments of the measured prefix, and its exact closed physical
chart is carried without existentially repeating a unit receipt. -/
structure TexActualOuterMeasuredClosedBoundaryPacketMaterial {q u v a b k g : Nat}
    (P : OriginalPaperPreWorkProgram 2 k (TexUnitSplitControl q u v k g)
      (TexTwoTapeOriginalWord a b) (Fin g))
    (source : CommandSchedule (OriginalPaperParallelAction k (Fin g))) (coins : CoinTable)
    (price arena s : Nat) (origin : Fin 2→Int)
    (start : TrailingState 2 (OriginalPaperPreDriverPhase (TexUnitSplitControl q u v k g))
      (TexTwoTapeOriginalWord a b) (OriginalPaperParallelAction k (Fin g)))
    (initial : TexActualVirtualRecordMaterial k g)
    (readA : Fin a→Fin k→Fin g×Bool) (low high token first last : Fin b→Bool)
    (growEntry : Fin q) (D0 : Int) where
  finish : Configuration q a b
  virt : Fin v
  ordinal : Nat
  coin : Nat
  cursor : Nat
  latch : Option (LatchedInput (OriginalPaperParallelAction k (Fin g)))
  paid : Nat
  rows : List (TrailingReport 2 (OriginalPaperParallelAction k (Fin g)) (Fin k→Fin g))
  logical : TexActualVirtualRecordMaterial k g
  reports : List (Fin k→Fin g)
  trees : List ClockTree
  measured : TexActualOuterMeasuredPrefixMaterial P source coins price arena (s+1) paid origin start
    (texActualNonrootPhysicalWrap (u:=u) finish virt ordinal coin cursor latch) rows initial logical reports trees
  closed : TexActualOuterClosedEpochChartsMaterial readA low high token first last growEntry D0 s finish logical

end TwoTapes.Physical.Preparation
