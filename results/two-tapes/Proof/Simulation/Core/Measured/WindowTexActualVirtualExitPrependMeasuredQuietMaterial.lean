module
public import WindowTexActualVirtualExitRelationMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.TrailingInput TwoTapes.StagedDecoder

/-- The actual parent startup and first-direct ingress Work reports
are exactly the paid quiet reports preceding the real strict child
interval. Prepending that very prefix to the chosen child's reports
does not add a virtual event or move the child's actual entry/exit
coordinates. The same accepted virtual execution therefore describes
the actual parent-prefix report list through the child and its quiet
reset; the parent's eventual stationary writeback is still a
separate physical obligation. -/
theorem texActualVirtualExitPrependMeasuredQuietMaterial {q a b k g : Nat}
    (source : CommandSchedule (OriginalPaperParallelAction k (Fin g)))
    (L cursor ordinal cut : Nat) (D0 : Int) (read : Fin b→Fin k→Fin g) (marked : Fin b→Fin k→Bool)
    (parentRun : Nat→Configuration q a b)
    (child finish : Configuration q a b) (entry out : TexActualVirtualRecordMaterial k g)
    (rows : List (TrailingReport 2 (OriginalPaperParallelAction k (Fin g)) (Fin k→Fin g)))
    (exit : TexActualVirtualExitMaterial source L cursor D0 read marked child finish entry out rows) :
    TexActualVirtualExitMaterial source L cursor D0 read marked child finish entry out
      (texTwoTapeOriginalQuietReports parentRun cursor ordinal 0 cut++rows) := by
  obtain ⟨reports,virtual,events,inlet,attained⟩:=exit
  refine ⟨reports,virtual,?_,inlet,attained⟩
  have quiet : texActualPhysicalEventTrace
      (texTwoTapeOriginalQuietReports (Cmd:=OriginalPaperParallelAction k (Fin g)) (Reply:=Fin k→Fin g)
        parentRun cursor ordinal 0 cut)=[] :=
    texActualQuietWorkNoVirtualEvents (k:=k) (g:=g) parentRun cursor ordinal 0 cut
  rw [texActualPhysicalEventTraceAppend,quiet,List.nil_append]
  exact events

end TwoTapes.Physical.Preparation
