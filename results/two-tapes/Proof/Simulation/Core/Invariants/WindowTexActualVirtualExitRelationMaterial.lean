module
public import WindowTexActualVirtualRunBlockMaterial
public import WindowTexActualVirtualUnitCoordinateChartMaterial
public import WindowTexActualOriginalRunEventClocksMaterial
public import WindowTexActualWrappedFrameReturnMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.TrailingInput TwoTapes.StagedDecoder

/-- New explicit paper-derived virtual exit relation for a physical
call. The real virtual run is on the same contiguous original source
interval; the physical Work reports must have exactly its pre-report
then consultation events, without a simultaneous or missing event.
Both entry and returned stationary records use the entry-centered
coordinates at the original B record anchor D0. A physical induction
must establish this relation from the actual bank rows and writeback;
it is not asserted for arbitrary physical runs. No historical I4
definition is equated with this new explicit relation. -/
def TexActualVirtualExitMaterial {q a b k g : Nat}
    (source : CommandSchedule (OriginalPaperParallelAction k (Fin g)))
    (L cursor : Nat) (D0 : Int) (read : Fin b→Fin k→Fin g) (marked : Fin b→Fin k→Bool)
    (child finish : Configuration q a b) (entry out : TexActualVirtualRecordMaterial k g)
    (rows : List (TrailingReport 2 (OriginalPaperParallelAction k (Fin g)) (Fin k→Fin g))) : Prop :=
  ∃ reports : List (Fin k→Fin g),
    texActualVirtualRun source L cursor entry=some (out,reports) ∧
    texActualExpectedEvents source cursor reports=some (texActualPhysicalEventTrace rows) ∧
    TexActualVirtualStationaryColumns L read marked
      (fun i=>child.tapeB (D0+Int.ofNat i.val)) entry entry ∧
    TexActualVirtualStationaryColumns L read marked
      (fun i=>finish.tapeB (D0+Int.ofNat i.val)) entry out

/-- On an actual fixed-P Work that establishes the virtual exit,
derive its exact original cursor/ordinal increments and the unique
returned mark of each tape in its original coordinates. Neither
clock equality nor an exit-mark location is a new premise. -/
theorem texActualVirtualExitClocksAndUniqueMarks {q u v a b k g : Nat}
    (P : OriginalPaperPreWorkProgram 2 k (TexUnitSplitControl q u v k g)
      (TexTwoTapeOriginalWord a b) (Fin g))
    (source : CommandSchedule (OriginalPaperParallelAction k (Fin g))) (coins : CoinTable)
    (L cursor ordinal coin paid : Nat) (D0 : Int)
    (read : Fin b→Fin k→Fin g) (marked : Fin b→Fin k→Bool)
    (child finish : Configuration q a b) (entry out : TexActualVirtualRecordMaterial k g)
    (ctrl virt : Fin v) (cur ord co : Nat)
    (latch lat : Option (LatchedInput (OriginalPaperParallelAction k (Fin g))))
    (rows : List (TrailingReport 2 (OriginalPaperParallelAction k (Fin g)) (Fin k→Fin g)))
    (actual : texUnitOriginalRunWork (originalPaperPreDriver P) source coins paid
      (texActualNonrootPhysicalWrap (u:=u) child ctrl ordinal coin cursor latch)=
      some (texActualNonrootPhysicalWrap (u:=u) finish virt ord co cur lat,rows))
    (exit : TexActualVirtualExitMaterial source L cursor D0 read marked child finish entry out rows) :
    cur=cursor+L ∧ ord=ordinal+L ∧
    ∀ j,∃ i : Fin (4*L+1),
      marked (finish.tapeB (D0+Int.ofNat i.val)) j=true ∧
      ∀ other : Fin (4*L+1),marked (finish.tapeB (D0+Int.ofNat other.val)) j=true → other=i := by
  obtain ⟨reports,virtual,events,_entryChart,exitChart⟩:=exit
  have length := (texActualVirtualRunLengthAndHeadEnvelope source L cursor entry out reports virtual).1
  have count:=texActualExpectedEventCounts source cursor reports (texActualPhysicalEventTrace rows) events
  have actualCount:=texActualOriginalRunEventClocks P source coins paid
    (texActualNonrootPhysicalWrap (u:=u) child ctrl ordinal coin cursor latch)
    (texActualNonrootPhysicalWrap (u:=u) finish virt ord co cur lat) rows actual
  have c : cur=cursor+texActualEventIntakeCount (texActualPhysicalEventTrace rows) := actualCount.1
  have o : ord=ordinal+texActualEventReplyCount (texActualPhysicalEventTrace rows) := actualCount.2
  refine ⟨by rw [c,count.1,length],by rw [o,count.2,length],?_⟩
  intro j
  obtain ⟨i,hAt⟩:=texActualVirtualRunExitCoordinate source L cursor entry out reports virtual j
  refine ⟨i,?_,?_⟩
  · rw [(exitChart i j).2]
    exact decide_eq_true hAt
  · intro other ho
    have good : decide (texActualFixedRecordCoordinate entry L other.val j=out.head j)=true :=
      (exitChart other j).2.symm.trans ho
    have hoAt : texActualFixedRecordCoordinate entry L other.val j=out.head j := of_decide_eq_true good
    have same : other.val=i.val :=
      (texActualFixedRecordCoordinate_eq_iff entry L other.val i.val j).mp (hoAt.trans hAt.symm)
    exact Fin.ext same

/-- A genuine quiet caller continuation after a returned child cannot
alter that child's virtual outcome. This is applied to the physical
two-tick join's whole-tape echo and its native quiet rows; the child
interval ends before that caller debit. It uses no new virtual trace. -/
theorem texActualVirtualExitAppendQuiet {q a b k g : Nat}
    (source : CommandSchedule (OriginalPaperParallelAction k (Fin g)))
    (L cursor : Nat) (D0 : Int) (read : Fin b→Fin k→Fin g) (marked : Fin b→Fin k→Bool)
    (child finish resumed : Configuration q a b) (entry out : TexActualVirtualRecordMaterial k g)
    (rows quiet : List (TrailingReport 2 (OriginalPaperParallelAction k (Fin g)) (Fin k→Fin g)))
    (exit : TexActualVirtualExitMaterial source L cursor D0 read marked child finish entry out rows)
    (echo : resumed.tapeB=finish.tapeB)
    (noevents : texActualPhysicalEventTrace quiet=[]) :
    TexActualVirtualExitMaterial source L cursor D0 read marked child resumed entry out (rows++quiet) := by
  obtain ⟨reports,virtual,events,entryChart,exitChart⟩:=exit
  refine ⟨reports,virtual,?_,entryChart,?_⟩
  · rw [texActualPhysicalEventTraceAppend,noevents,List.append_nil]
    exact events
  · rw [echo]
    exact exitChart

end TwoTapes.Physical.Preparation
