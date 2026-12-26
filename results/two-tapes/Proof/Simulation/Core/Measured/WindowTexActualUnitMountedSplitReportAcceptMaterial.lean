module
public import WindowTexUnitSplitOriginalControl
public import WindowTexTwoTapeOriginalTrailingWorkRow
public import WindowTexUnitOriginalPortTwoPaidTicks
public import WindowTexUnitFiveRecordReplay

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.TrailingInput TwoTapes.StagedDecoder

/-- The actual two paid operations between the fifth B-read and
first B-write. The only reported symbols are the actual five-word
retained register's entered center, not a hypothetical simulator
answer. The next paid tick consumes the true source command once,
and neither bank changes a physical cell or a head. -/
theorem texActualUnitMountedSplitReportAcceptMaterial
    {q u a b v k g : Nat}
    (T : Table q a b) (zero returned : Fin q) (highA : Fin a→Bool)
    (E : TexUnitRecordState b ≃ Fin u) (symbol : Fin b→Fin k→Fin g)
    (putRecord : Fin b→(Fin k→Fin g)→(Fin k→Bool)→Fin b)
    (dummy : TexUnitExternalCommand k g)
    (old : OriginalPaperPreWorkProgram 2 k (TexUnitOriginalPortState u v k g)
      (TexTwoTapeOriginalWord a b) (Fin g))
    (virtualNext : Fin v→OriginalPaperParallelAction k (Fin g)→(Fin 5→Fin b)→Fin v)
    (returnMode : Fin v→Fin u)
    (seed : Configuration u a b) (initial : Fin 5→Fin b)
    (entry : seed.state=texUnitReadMode E 0 initial)
    (ctrl : Fin v) (cmd : OriginalPaperParallelAction k (Fin g))
    (source : CommandSchedule (OriginalPaperParallelAction k (Fin g))) (coins : CoinTable)
    (ordinal coin cursor : Nat) (latch : Option (LatchedInput (OriginalPaperParallelAction k (Fin g))))
    (credit : cursor≤ordinal+1) (fresh : source cursor=some cmd) :
    let launch:=texUnitReadMode E 0 initial
    let base:=texUnitOriginalPreProgramReturn E symbol putRecord old virtualNext returnMode
    let bank:=texUnitMountedPreProgram E symbol putRecord dummy base
    let P:=texUnitSplitOriginalProgram T zero returned launch highA bank
    let command:=fun (_ : Fin k→Fin g) j=>((cmd j).1,texUnitMotionFromOriginal (cmd j).2)
    let table:=texUnitFiveRecordTable (a:=a) E symbol putRecord command
    let R:=run table seed
    let words:=fun i : Fin 5=>seed.tapeB (seed.headB+Int.ofNat i.val)
    let State:=TrailingState 2 (OriginalPaperPreDriverPhase (TexUnitSplitControl q u v k g))
      (TexTwoTapeOriginalWord a b) (OriginalPaperParallelAction k (Fin g))
    let start : State:=⟨texTwoTapeOriginalConfig (R 5) (.working (.inr (.inr (.reportDue (R 5).state ctrl)))) ordinal coin,cursor,latch⟩
    let stop : State:=⟨texTwoTapeOriginalConfig (R 5) (.working (.inr (.inr (.writing (R 5).state ctrl cmd)))) (ordinal+1) 0,
      cursor+1,some ⟨cursor,cmd⟩⟩
    let rows : List (TrailingReport 2 (OriginalPaperParallelAction k (Fin g)) (Fin k→Fin g)):=
      [⟨cursor,texTwoTapeOriginalHeads (R 5),ordinal,none,none,some (texUnitEnteredReport symbol words)⟩,
       ⟨cursor,texTwoTapeOriginalHeads (R 5),ordinal+1,none,some ⟨cursor,cmd⟩,none⟩]
    texUnitOriginalRunWork (originalPaperPreDriver P) source coins 2 start=some (stop,rows) := by
  intro launch base bank P command table R words State start stop rows
  let reportMode : TexUnitSplitControl q u v k g:=.inr (.inr (.reportDue (R 5).state ctrl))
  let waitMode : TexUnitSplitControl q u v k g:=.inr (.inr (.commandDue (R 5).state ctrl))
  let xs:=texTwoTapeOriginalScan (R 5)
  have replay:=texUnitFiveRecordReplay E symbol putRecord command seed initial entry
  have state : (R 5).state=texUnitWriteMode E 0 words := by
    have h:=congrArg (fun z : Configuration u a b=>z.state) (replay.2.1 0 (by decide))
    exact h
  have ready : texUnitPortReadyMemory E (R 5).state=some words := by
    rw [state]
    exact texUnitPortReadyMemoryFive E words
  have reportRow : P.workTick reportMode xs none=⟨waitMode,xs,fun _=>.stay,some (texUnitEnteredReport symbol words)⟩ := by
    unfold P reportMode texUnitSplitOriginalProgram bank texUnitMountedPreProgram base texUnitOriginalPreProgramReturn texUnitOriginalPreProgram
    dsimp only
    rw [ready]
    rfl
  have scanned : TwoTapes.StagedDecoder.scannedSymbols start.work=some xs :=
    texTwoTapeOriginalScanReady (R 5) (OriginalPaperPreDriverPhase.working reportMode) ordinal coin
  have seen : ∀ i, start.work.tape (i,start.work.header.heads i)=some (xs i) :=
    texTwoTapeOriginalScannedCells (R 5) (OriginalPaperPreDriverPhase.working reportMode) ordinal coin
  have paid:=texUnitOriginalPortTwoPaidTicks P source coins start reportMode waitMode xs
    (texUnitEnteredReport symbol words) cmd rfl scanned seen rfl reportRow credit fresh
  exact paid

end TwoTapes.Physical.Preparation
