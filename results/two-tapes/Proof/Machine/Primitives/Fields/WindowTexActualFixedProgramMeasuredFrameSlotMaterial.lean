module
public import WindowTexActualStrictReceiptNonrootLiteralProgramMaterial
public import WindowTexActualRunWorkPrefixJoinMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.TrailingInput TwoTapes.StagedDecoder TwoTapes.Schedule

/-- One actual fixed-program measured child slot: the real quiet
pre-bank Work, the strict child followed by its two genuine caller
ticks, then the real quiet post-bank Work. This derives the same
physical segment, exact event word and all-prefix addressed fence.
The strict virtual exit and the actual local bank executions are
inputs, not inferred existence of a recursive child or whole root. -/
theorem texActualFixedProgramMeasuredFrameSlotMaterial
    {q u v a b k g : Nat}
    (S : Table q a b) (zero returned : Fin q)
    (launch : Fin u) (high : Fin a→Bool)
    (unit : OriginalPaperPreWorkProgram 2 k (TexUnitMountedControl u v k g)
      (TexTwoTapeOriginalWord a b) (Fin g))
    (source : CommandSchedule (OriginalPaperParallelAction k (Fin g))) (coins : CoinTable)
    (prePaid childPaid postPaid m : Nat)
    (child afterChild : Configuration q a b)
    (ctrl virt : Fin v) (ord co cursor ord' co' cursor' : Nat)
    (lat lat' : Option (LatchedInput (OriginalPaperParallelAction k (Fin g))))
    (start finish : TrailingState 2 (OriginalPaperPreDriverPhase (TexUnitSplitControl q u v k g))
      (TexTwoTapeOriginalWord a b) (OriginalPaperParallelAction k (Fin g)))
    (preRows strictRows postRows : List (TrailingReport 2 (OriginalPaperParallelAction k (Fin g)) (Fin k→Fin g)))
    (fence : TrailingState 2 (OriginalPaperPreDriverPhase (TexUnitSplitControl q u v k g))
      (TexTwoTapeOriginalWord a b) (OriginalPaperParallelAction k (Fin g))→Prop)
    (logical out : TexActualVirtualRecordMaterial k g)
    (D0 : Int) (read : Fin b→Fin k→Fin g) (marked : Fin b→Fin k→Bool) :
    let P:=texUnitSplitOriginalProgram S zero returned launch high unit
    let childStart:=texActualNonrootPhysicalWrap (u:=u) child ctrl ord co cursor lat
    let childEnd:=texActualNonrootPhysicalWrap (u:=u) afterChild virt ord' co' cursor' lat'
    texUnitOriginalRunWork (originalPaperPreDriver P) source coins prePaid start=some (childStart,preRows) →
    texUnitOriginalRunWork (originalPaperPreDriver P) source coins (childPaid+2) childStart=some (childEnd,strictRows) →
    texUnitOriginalRunWork (originalPaperPreDriver P) source coins postPaid childEnd=some (finish,postRows) →
    texActualPhysicalEventTrace preRows=[] →
    texActualPhysicalEventTrace postRows=[] →
    (∀ t≤prePaid,∀ z rs,texUnitOriginalRunWork (originalPaperPreDriver P) source coins t start=some (z,rs)→fence z) →
    (∀ t≤childPaid+2,∀ z rs,texUnitOriginalRunWork (originalPaperPreDriver P) source coins t childStart=some (z,rs)→fence z) →
    (∀ t≤postPaid,∀ z rs,texUnitOriginalRunWork (originalPaperPreDriver P) source coins t childEnd=some (z,rs)→fence z) →
    TexActualVirtualExitMaterial source m cursor D0 read marked child afterChild logical out strictRows →
    ∃ reports,
      texUnitOriginalRunWork (originalPaperPreDriver P) source coins (prePaid+2+postPaid+childPaid) start=
        some (finish,(preRows++strictRows)++postRows) ∧
      texActualVirtualRun source m start.cursor logical=some (out,reports) ∧
      texActualExpectedEvents source start.cursor reports=some (texActualPhysicalEventTrace ((preRows++strictRows)++postRows)) ∧
      finish.cursor=start.cursor+m ∧ finish.work.header.ordinal=start.work.header.ordinal+m ∧
      (∀ t≤prePaid+2+postPaid+childPaid,∀ z rs,texUnitOriginalRunWork (originalPaperPreDriver P) source coins t start=some (z,rs)→fence z) := by
  intro P childStart childEnd preWork strictWork postWork preEmpty postEmpty preFence strictFence postFence virtualExit
  obtain ⟨headWork,headFence⟩ := texActualRunWorkJoinEveryPrefixMaterial (originalPaperPreDriver P)
    source coins prePaid (childPaid+2) start childStart childEnd preRows strictRows fence
    preWork strictWork preFence strictFence
  obtain ⟨whole,allFence⟩ := texActualRunWorkJoinEveryPrefixMaterial (originalPaperPreDriver P)
    source coins (prePaid+(childPaid+2)) postPaid start childEnd finish (preRows++strictRows) postRows fence
    headWork postWork headFence postFence
  have date : prePaid+(childPaid+2)+postPaid=prePaid+2+postPaid+childPaid := by omega
  rw [date] at whole allFence
  have beforeClock := (texActualOriginalRunEventClocks P source coins prePaid start childStart preRows preWork).1
  rw [preEmpty] at beforeClock
  have cursorEq : cursor=start.cursor := by
    change cursor=start.cursor+0 at beforeClock
    omega
  obtain ⟨reports,run,word,_inColumns,_outColumns⟩ := virtualExit
  rw [cursorEq] at run word
  have concat : texActualPhysicalEventTrace ((preRows++strictRows)++postRows)=texActualPhysicalEventTrace strictRows := by
    simp only [texActualPhysicalEventTraceAppend,preEmpty,postEmpty,List.nil_append,List.append_nil]
  have expected : texActualExpectedEvents source start.cursor reports=
      some (texActualPhysicalEventTrace ((preRows++strictRows)++postRows)) := by
    rw [concat]
    exact word
  have len := (texActualVirtualRunLengthAndHeadEnvelope source m start.cursor logical out reports run).1
  obtain ⟨inCount,outCount⟩ := texActualExpectedEventCounts source start.cursor reports
    (texActualPhysicalEventTrace ((preRows++strictRows)++postRows)) expected
  obtain ⟨actualCur,actualOrd⟩ := texActualOriginalRunEventClocks P source coins
    (prePaid+2+postPaid+childPaid) start finish ((preRows++strictRows)++postRows) whole
  rw [inCount,len] at actualCur
  rw [outCount,len] at actualOrd
  exact ⟨reports,whole,run,expected,actualCur,actualOrd,allFence⟩

end TwoTapes.Physical.Preparation
