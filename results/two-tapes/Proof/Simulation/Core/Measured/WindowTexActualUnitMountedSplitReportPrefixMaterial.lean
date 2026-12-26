module
public import WindowTexUnitSplitOriginalControl
public import WindowTexTwoTapeOriginalTrailingWorkRow
public import WindowTexUnitOriginalPortTwoPaidTicks
public import WindowTexUnitFiveRecordReplay

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.TrailingInput TwoTapes.StagedDecoder

theorem texActualUnitOriginalPortFirstPaidTickMaterial {p k : Nat} {Q Sym Γ : Type}
    (P : OriginalPaperPreWorkProgram p k Q Sym Γ)
    (source : TwoTapes.StagedDecoder.CommandSchedule (OriginalPaperParallelAction k Γ))
    (coins : TwoTapes.StagedDecoder.CoinTable)
    (s : TrailingState p (OriginalPaperPreDriverPhase Q) Sym (OriginalPaperParallelAction k Γ))
    (reportMode waitMode : Q) (xs : Fin p → Sym) (scan : Fin k → Γ)
    (mode : s.work.header.control=.working reportMode)
    (scanned : TwoTapes.StagedDecoder.scannedSymbols s.work=some xs)
    (seen : ∀ i, s.work.tape (i,s.work.header.heads i)=some (xs i))
    (noCoin : P.asks reportMode xs=false)
    (reportRow : P.workTick reportMode xs none=⟨waitMode,xs,fun _ => .stay,some scan⟩)
    :
    let D := originalPaperPreDriver P
    let pos := s.cursor
    let ordinal := s.work.header.ordinal
    let heads := s.work.header.heads
    let tape := s.work.tape
    let mid : TrailingState p (OriginalPaperPreDriverPhase Q) Sym
      (OriginalPaperParallelAction k Γ) :=
      ⟨⟨⟨.inputReady waitMode,heads,ordinal+1,0⟩,tape⟩,pos,s.latch⟩
    let reportTick : TrailingReport p (OriginalPaperParallelAction k Γ) (Fin k → Γ) :=
      ⟨pos,heads,ordinal,none,none,some scan⟩
    texUnitOriginalRunWork D source coins 1 s=some (mid,[reportTick]) := by
  intro D pos ordinal heads tape mid reportTick
  have echo : (fun c : TwoTapes.StagedDecoder.Cell p =>
      if c.2=heads c.1 then some (xs c.1) else tape c)=tape := by
    funext c
    by_cases atHead : c.2=heads c.1
    · rw [ite_eq_left atHead]
      rcases c with ⟨i,z⟩
      change z=heads i at atHead
      subst z
      exact (seen i).symm
    · rw [ite_eq_right atHead]
  have fixedHeads : (fun i => heads i+TwoTapes.StagedDecoder.Motion.stay.offset)=heads := by
    funext i
    exact Int.add_zero _
  have stepReport : trailingStep D source coins s=some (mid,reportTick) := by
    unfold trailingStep
    rw [scanned]
    simp [D,collectTrailingSample,originalPaperPreDriver,originalPaperPortCoinRequest,
      originalPaperPreWorkLift,mode,noCoin,reportRow,TwoTapes.StagedDecoder.advance,
      mid,reportTick,pos,ordinal,heads,tape,echo,fixedHeads]
  rw [texUnitOriginalRunWork,stepReport]
  rfl

/-- The actual first paid report operation of the same installed
split bank. When the subsequent command has not yet been consulted,
the physical state is inputReady at the actual command-due mode,
with the same retained tapes/heads and actual emitted center. -/
theorem texActualUnitMountedSplitReportPrefixMaterial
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
    :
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
    let stop : State:=⟨texTwoTapeOriginalConfig (R 5) (.inputReady (.inr (.inr (.commandDue (R 5).state ctrl)))) (ordinal+1) 0,
      cursor,latch⟩
    let row : TrailingReport 2 (OriginalPaperParallelAction k (Fin g)) (Fin k→Fin g):=
      ⟨cursor,texTwoTapeOriginalHeads (R 5),ordinal,none,none,some (texUnitEnteredReport symbol words)⟩
    texUnitOriginalRunWork (originalPaperPreDriver P) source coins 1 start=some (stop,[row]) := by
  intro launch base bank P command table R words State start stop row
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
  exact texActualUnitOriginalPortFirstPaidTickMaterial P source coins start reportMode waitMode xs
    (texUnitEnteredReport symbol words) rfl scanned seen rfl reportRow

end TwoTapes.Physical.Preparation
