module
public import WindowTexActualRunWorkPrefixJoinMaterial
public import WindowTexActualVirtualExitRelationMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.TrailingInput TwoTapes.StagedDecoder

/-- Invert the actual same-program joined strict caller Work at the
already measured child cut.  Determinism identifies the split middle
with that very child return and its report list, and list cancellation
recovers exactly the two caller rows, not another elected trace. -/
theorem texActualStrictCallerRecoverSameChildSlicesMaterial
    {p : Nat} {Q Cmd Sym Reply : Type}
    (M : TrailingMachine p Q Cmd Sym Reply) (source : CommandSchedule Cmd) (coins : CoinTable)
    (paid : Nat) (start childEnd resumed : TrailingState p Q Sym Cmd)
    (childRows callerRows : List (TrailingReport p Cmd Reply))
    (childWork : texUnitOriginalRunWork M source coins paid start=some (childEnd,childRows))
    (strictWork : texUnitOriginalRunWork M source coins (paid+2) start=some (resumed,childRows++callerRows)) :
    texUnitOriginalRunWork M source coins 2 childEnd=some (resumed,callerRows) := by
  obtain ⟨mid,before,after,first,second,rowsEq⟩:=texActualRunWorkSplitAtMaterial M source coins paid 2 strictWork
  have same : (mid,before)=(childEnd,childRows) := Option.some.inj (first.symm.trans childWork)
  obtain ⟨stateEq,wordEq⟩:=Prod.mk.inj same
  subst mid
  subst before
  have tailEq : callerRows=after := (List.append_right_inj childRows).mp rowsEq
  rw [tailEq]
  exact second

/-- The actual two caller rows have no virtual events and preserve the
same returned B tape. Therefore the exact selected child's original
virtual exit is recovered from the already measured extended exit,
with original rows; no reverse source simulation or new trace. -/
theorem texActualStrictCallerRecoverChildVirtualExitMaterial {q a b k g : Nat}
    (source : CommandSchedule (OriginalPaperParallelAction k (Fin g)))
    (L cursor : Nat) (D0 : Int) (read : Fin b→Fin k→Fin g) (marked : Fin b→Fin k→Bool)
    (child finish resumed : Configuration q a b) (entry out : TexActualVirtualRecordMaterial k g)
    (rows quiet : List (TrailingReport 2 (OriginalPaperParallelAction k (Fin g)) (Fin k→Fin g)))
    (exit : TexActualVirtualExitMaterial source L cursor D0 read marked child resumed entry out (rows++quiet))
    (echo : resumed.tapeB=finish.tapeB) (noevents : texActualPhysicalEventTrace quiet=[]) :
    TexActualVirtualExitMaterial source L cursor D0 read marked child finish entry out rows := by
  obtain ⟨reports,virtual,events,entryChart,exitChart⟩:=exit
  rw [texActualPhysicalEventTraceAppend,noevents,List.append_nil] at events
  rw [echo] at exitChart
  exact ⟨reports,virtual,events,entryChart,exitChart⟩

end TwoTapes.Physical.Preparation
