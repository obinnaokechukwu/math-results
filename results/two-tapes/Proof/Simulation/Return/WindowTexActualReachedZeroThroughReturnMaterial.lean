module
public import WindowTexActualReachedZeroLaunchPaidMaterial
public import WindowTexActualUnitMountedSplitFiveReadsMaterial
public import WindowTexActualUnitMountedSplitReportAcceptMaterial
public import WindowTexActualUnitMountedSplitFiveWritesMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.TrailingInput

/-- Start at the actual fixed-P reached unit gate (after actual epoch
header and raw code author rows). The single interception and the literal
five reads, report, acceptance, five writes produce the actual returned
old control on the same fixed P. The caller's two return opcode rows
are not included. -/
theorem texUnitActualReachedZeroThroughReturn {q u a b v k g : Nat}
    (T : Table q a b) (zero returned : Fin q) (highA : Fin a→Bool)
    (E : TexUnitRecordState b ≃ Fin u) (symbol : Fin b→Fin k→Fin g)
    (putRecord : Fin b→(Fin k→Fin g)→(Fin k→Bool)→Fin b)
    (dummy : TexUnitExternalCommand k g)
    (old : OriginalPaperPreWorkProgram 2 k (TexUnitOriginalPortState u v k g)
      (TexTwoTapeOriginalWord a b) (Fin g))
    (virtualNext : Fin v→OriginalPaperParallelAction k (Fin g)→(Fin 5→Fin b)→Fin v)
    (returnMode : Fin v→Fin u) (c : Configuration q a b) (gate : c.state=zero)
    (high : highA (c.tapeA c.headA)=true)
    (initial : Fin 5→Fin b) (ctrl : Fin v) (cmd : OriginalPaperParallelAction k (Fin g))
    (source : TwoTapes.StagedDecoder.CommandSchedule (OriginalPaperParallelAction k (Fin g)))
    (coins : TwoTapes.StagedDecoder.CoinTable) (ordinal coin cursor : Nat)
    (latch : Option (LatchedInput (OriginalPaperParallelAction k (Fin g))))
    (credit : cursor≤ordinal+1) (fresh : source cursor=some cmd) :
    let launch := texUnitReadMode E 0 initial
    let base := texUnitOriginalPreProgramReturn E symbol putRecord old virtualNext returnMode
    let bank := texUnitMountedPreProgram E symbol putRecord dummy base
    let P := texUnitSplitOriginalProgram T zero returned launch highA bank
    let seed : Configuration u a b := ⟨launch,c.tapeA,c.tapeB,c.headA,c.headB⟩
    let command := fun (_ : Fin k→Fin g) j=>((cmd j).1,texUnitMotionFromOriginal (cmd j).2)
    let R := run (texUnitFiveRecordTable E symbol putRecord command) seed
    let words := fun i : Fin 5=>c.tapeB (c.headB+Int.ofNat i.val)
    let v' := virtualNext ctrl cmd words
    let start : TrailingState 2 (OriginalPaperPreDriverPhase (TexUnitSplitControl q u v k g))
      (TexTwoTapeOriginalWord a b) (OriginalPaperParallelAction k (Fin g)) :=
      ⟨texTwoTapeOriginalConfig c (.working (.inl (c.state,ctrl))) ordinal coin,cursor,latch⟩
    let stop : TrailingState 2 (OriginalPaperPreDriverPhase (TexUnitSplitControl q u v k g))
      (TexTwoTapeOriginalWord a b) (OriginalPaperParallelAction k (Fin g)) :=
      ⟨texTwoTapeOriginalConfig (R 10) (.working (.inl (returned,v'))) (ordinal+1) 0,
        cursor+1,some ⟨cursor,cmd⟩⟩
    let headReport : TrailingReport 2 (OriginalPaperParallelAction k (Fin g)) (Fin k→Fin g) :=
      ⟨cursor,texTwoTapeOriginalHeads c,ordinal,none,none,none⟩
    let mid : List (TrailingReport 2 (OriginalPaperParallelAction k (Fin g)) (Fin k→Fin g)) :=
      [⟨cursor,texTwoTapeOriginalHeads (R 5),ordinal,none,none,
        some (texUnitEnteredReport symbol words)⟩,
       ⟨cursor,texTwoTapeOriginalHeads (R 5),ordinal+1,none,some ⟨cursor,cmd⟩,none⟩]
    texUnitOriginalRunWork (originalPaperPreDriver P) source coins 13 start=
      some (stop,[headReport]++((texTwoTapeOriginalQuietReports R cursor ordinal 0 5++mid)++
        texTwoTapeOriginalQuietReports R (cursor+1) (ordinal+1) 5 5)) ∧
    (R 10).headA=c.headA ∧ (R 10).headB=c.headB ∧ (R 10).tapeA=c.tapeA ∧
    (R 10).tapeB=texUnitWrittenTape (texUnitSingleRoundRecord symbol putRecord command)
      (words 2) c.headB c.tapeB 5 := by
  intro launch base bank P seed command R words v' start stop headReport mid
  let State:=TrailingState 2 (OriginalPaperPreDriverPhase (TexUnitSplitControl q u v k g))
    (TexTwoTapeOriginalWord a b) (OriginalPaperParallelAction k (Fin g))
  let entered : State:=⟨texTwoTapeOriginalConfig seed (.working (.inr (.inl (launch,ctrl)))) ordinal coin,cursor,latch⟩
  let afterReads : State:=⟨texTwoTapeOriginalConfig (R 5) (.working (.inr (.inr (.reportDue (R 5).state ctrl)))) ordinal coin,cursor,latch⟩
  let accepted : State:=⟨texTwoTapeOriginalConfig (R 5) (.working (.inr (.inr (.writing (R 5).state ctrl cmd)))) (ordinal+1) 0,
    cursor+1,some ⟨cursor,cmd⟩⟩
  let reads : List (TrailingReport 2 (OriginalPaperParallelAction k (Fin g)) (Fin k→Fin g)):=texTwoTapeOriginalQuietReports R cursor ordinal 0 5
  let writes : List (TrailingReport 2 (OriginalPaperParallelAction k (Fin g)) (Fin k→Fin g)):=texTwoTapeOriginalQuietReports R (cursor+1) (ordinal+1) 5 5
  have first : texUnitOriginalRunWork (originalPaperPreDriver P) source coins 1 start=
      some (entered,[headReport]) :=
    texUnitActualReachedZeroLaunchPaid T zero returned launch highA bank c gate high ctrl source coins ordinal coin cursor latch
  have read : texUnitOriginalRunWork (originalPaperPreDriver P) source coins 5 entered=some (afterReads,reads) :=
    texActualUnitMountedSplitFiveReadsMaterial T zero returned highA E symbol putRecord dummy old virtualNext returnMode
      seed initial rfl ctrl cmd source coins ordinal coin cursor latch
  have port : texUnitOriginalRunWork (originalPaperPreDriver P) source coins 2 afterReads=some (accepted,mid) :=
    texActualUnitMountedSplitReportAcceptMaterial T zero returned highA E symbol putRecord dummy old virtualNext returnMode
      seed initial rfl ctrl cmd source coins ordinal coin cursor latch credit fresh
  have wr:=texActualUnitMountedSplitFiveWritesMaterial T zero returned highA E symbol putRecord dummy old virtualNext returnMode
      seed initial rfl ctrl cmd source coins ordinal cursor
  have write : texUnitOriginalRunWork (originalPaperPreDriver P) source coins 5 accepted=some (stop,writes) := wr.1
  have seven:=texUnitOriginalRunWorkJoin (originalPaperPreDriver P) source coins 5 2
    entered afterReads accepted reads mid read port
  have twelve:=texUnitOriginalRunWorkJoin (originalPaperPreDriver P) source coins 7 5
    entered accepted stop (reads++mid) writes seven write
  have thirteen:=texUnitOriginalRunWorkJoin (originalPaperPreDriver P) source coins 1 12
    start entered stop [headReport] ((reads++mid)++writes) first twelve
  exact ⟨thirteen,wr.2⟩

end TwoTapes.Physical.Preparation
