module
public import WindowTexActualReachedZeroThroughReturnMaterial
public import WindowTexActualVirtualExitRelationMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.TrailingInput TwoTapes.StagedDecoder

/-- Exact actual virtual exit of the already native local 13 paid
execution, using its OWN original source command, retained five
entered words, actual report/consultation rows and same five
returned columns. The only data premise is the genuine entering
record chart and the actual setter lens law; logical outcome
and both virtual events are derived, not assumed. -/
theorem texActualReachedZeroVirtualExitMaterial {q u a b v k g : Nat}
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
    (credit : cursor≤ordinal+1) (fresh : source cursor=some cmd)
    (v0 : TexActualVirtualRecordMaterial k g) (marked : Fin b→Fin k→Bool)
    (lens : ∀ w sy mk j,symbol (putRecord w sy mk) j=sy j ∧ marked (putRecord w sy mk) j=mk j)
    (inlet : TexActualVirtualStationaryColumns 1 symbol marked
      (fun i=>c.tapeB (c.headB+Int.ofNat i.val)) v0 v0) :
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
    let after : Configuration q a b:=⟨returned,(R 10).tapeA,(R 10).tapeB,(R 10).headA,(R 10).headB⟩
    let rows:=[headReport]++((texTwoTapeOriginalQuietReports R cursor ordinal 0 5++mid)++
      texTwoTapeOriginalQuietReports R (cursor+1) (ordinal+1) 5 5)
    texUnitOriginalRunWork (originalPaperPreDriver P) source coins 13 start=some (stop,rows) ∧
    TexActualVirtualExitMaterial source 1 cursor c.headB symbol marked c after v0 (texActualVirtualRound v0 cmd) rows ∧
    after.headA=c.headA ∧ after.headB=c.headB ∧ after.tapeA=c.tapeA := by
  intro launch base bank P seed command R words v' start stop headReport mid after rows
  have actual:=texUnitActualReachedZeroThroughReturn T zero returned highA E symbol putRecord dummy old virtualNext returnMode
    c gate high initial ctrl cmd source coins ordinal coin cursor latch credit fresh
  have chart:=texActualVirtualUnitBankOriginalCoordinates E symbol marked putRecord lens seed initial rfl v0 inlet cmd
  have reportEq : texUnitEnteredReport symbol words=texActualVirtualPreReport v0 := chart.1
  let readQuiet : List (TrailingReport 2 (OriginalPaperParallelAction k (Fin g)) (Fin k→Fin g)):=
    texTwoTapeOriginalQuietReports R cursor ordinal 0 5
  let writeQuiet : List (TrailingReport 2 (OriginalPaperParallelAction k (Fin g)) (Fin k→Fin g)):=
    texTwoTapeOriginalQuietReports R (cursor+1) (ordinal+1) 5 5
  have readEvents : texActualPhysicalEventTrace readQuiet=[] :=
    texActualQuietWorkNoVirtualEvents R cursor ordinal 0 5
  have writeEvents : texActualPhysicalEventTrace writeQuiet=[] :=
    texActualQuietWorkNoVirtualEvents R (cursor+1) (ordinal+1) 5 5
  have events : texActualPhysicalEventTrace rows=
      [.report (texActualVirtualPreReport v0),.intake ⟨cursor,cmd⟩] := by
    change texActualPhysicalEventTrace ([headReport]++((readQuiet++mid)++writeQuiet))=_
    rw [texActualPhysicalEventTraceAppend,texActualPhysicalEventTraceAppend (readQuiet++mid) writeQuiet,
      texActualPhysicalEventTraceAppend readQuiet mid,readEvents,writeEvents]
    change ([.report (texUnitEnteredReport symbol words),.intake ⟨cursor,cmd⟩] :
      List (TexActualVirtualRoundEvent k g))=_
    rw [reportEq]
  have logical : texActualVirtualRun source 1 cursor v0=
      some (texActualVirtualRound v0 cmd,[texActualVirtualPreReport v0]) :=
    texActualVirtualRunSucc source 0 cursor v0 (texActualVirtualRound v0 cmd) cmd [] fresh rfl
  have expected : texActualExpectedEvents source cursor [texActualVirtualPreReport v0]=
      some (texActualPhysicalEventTrace rows) := by
    rw [events]
    simp only [texActualExpectedEvents,fresh,Option.map_some]
  exact ⟨actual.1,⟨[texActualVirtualPreReport v0],logical,expected,inlet,chart.2⟩,
    actual.2.1,actual.2.2.1,actual.2.2.2.1⟩

end TwoTapes.Physical.Preparation
