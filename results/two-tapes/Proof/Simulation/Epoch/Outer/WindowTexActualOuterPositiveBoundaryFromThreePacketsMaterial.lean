module
public import WindowTexActualOuterEnrichedOpenedRootPacketMaterial
public import WindowTexActualRootPositiveReturnedChartPacketMaterial
public import WindowTexActualOuterPositiveClosingPhasePacketMaterial
public import WindowTexActualOuterPositiveBoundaryPacketFromActualExitMaterial
public import WindowTexActualOuterPositiveEpochMeasuredBoundaryPriceMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.TrailingInput TwoTapes.StagedDecoder TwoTapes.Schedule TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Small-context outer assembly of the three exact measured
packets. The actual opened packet is on old.finish, its actual
returned packet is on opened.finish, and the actual close is on
returned.finish with the very same counters/output. All Work,
logical events, price and physical closed chart are attached
through the native same-exit bridge. This is not recursive
service existence; its actual packet is a required premise. -/
theorem texActualOuterPositiveBoundaryFromThreePacketsMaterial {q u v a b k g pa pb : Nat}
    (S : Table q a b)
    (P : OriginalPaperPreWorkProgram 2 k (TexUnitSplitControl q u v k g) (TexTwoTapeOriginalWord a b) (Fin g))
    (source : CommandSchedule (OriginalPaperParallelAction k (Fin g))) (coins : CoinTable)
    (arena s K SB startupConstant : Nat) (origin : Fin 2→Int) (D0 : Int)
    (start : TrailingState 2 (OriginalPaperPreDriverPhase (TexUnitSplitControl q u v k g))
      (TexTwoTapeOriginalWord a b) (OriginalPaperParallelAction k (Fin g)))
    (initial : TexActualVirtualRecordMaterial k g) (cold : ∀ j,initial.head j=0)
    (growEntry zero entry returned : Fin q) (high : Fin a→Bool) (token first last : Fin b→Bool)
    (U : UnaryCountCodec a b pa pb) (V : TexStationaryRecordView pb k g)
    (read : Fin b→Fin k→Fin g) (marked : Fin b→Fin k→Bool)
    (readA : Fin a→Fin k→Fin g×Bool) (guideA : Fin a→Fin k→Bool)
    (masterLow masterHigh bToken bFirst bLast recordLeft : Fin b→Bool)
    (readEnd : Fin b→Fin 2) (code : Fin b→Fin 4) (column : Fin b→Fin k→Fin g×Bool) :
    let price:=texOriginalActualFixedGlobalPrice k K (k+10) startupConstant
    let ownsA:=TexActualOuterEpochArenaWithinMaterial (origin 0) arena (2^(s+1))
    let ownsB:=TexActualOuterEpochArenaWithinMaterial (origin 1) arena (2^(s+1))
    let Bp:=D0-Int.ofNat (s+1)
    ∀ (old : TexActualOuterMeasuredClosedBoundaryPacketMaterial P source coins price arena s origin start initial
      readA masterLow masterHigh bToken bFirst bLast growEntry D0),
    ∀ (opened : TexActualOuterEnrichedOpenedRootPacketMaterial S P source coins arena s K SB origin D0
      old.finish old.virt old.ordinal old.coin old.cursor old.latch old.logical zero entry high token first last U V
      readA guideA masterLow masterHigh bToken bFirst bLast recordLeft readEnd code),
    ∀ (ret : TexActualRootPositiveReturnedChartPacketMaterial P source coins returned read marked
      (epochTotal (s+1)) price (s+1) K SB Bp opened.finish old.logical old.virt old.ordinal old.coin old.cursor old.latch
      ownsA ownsB readA guideA masterLow masterHigh bToken bFirst bLast recordLeft readEnd column),
    ∀ (_closed : TexActualOuterPositiveClosingPhasePacketMaterial S P source coins arena (s+1) origin D0
      ret.finish ret.virt ret.ord ret.co ret.cur ret.lat ret.output growEntry readA masterLow masterHigh bToken bFirst bLast),
    Nonempty (TexActualOuterMeasuredClosedBoundaryPacketMaterial P source coins price arena (s+1) origin start initial
      readA masterLow masterHigh bToken bFirst bLast growEntry D0) :=by
  intro price ownsA ownsB Bp old opened ret closed
  let wrapOpen (x : Configuration q a b):=texActualNonrootPhysicalWrap (u:=u) x old.virt old.ordinal old.coin old.cursor old.latch
  let wrapReturn (x : Configuration q a b):=texActualNonrootPhysicalWrap (u:=u) x ret.virt ret.ord ret.co ret.cur ret.lat
  let openRows:=texTwoTapeOriginalQuietReports (Cmd:=OriginalPaperParallelAction k (Fin g)) (Reply:=Fin k→Fin g)
    (run S old.finish) old.cursor old.ordinal 0 opened.paid
  let closeRows:=texTwoTapeOriginalQuietReports (Cmd:=OriginalPaperParallelAction k (Fin g)) (Reply:=Fin k→Fin g)
    (run S ret.finish) ret.cur ret.ord 0 closed.paid
  have openWork : texUnitOriginalRunWork (originalPaperPreDriver P) source coins opened.paid (wrapOpen old.finish)=some (wrapOpen opened.finish,openRows):=by
    rw [opened.finishEq]
    exact opened.actualWork opened.paid le_rfl
  have closeWork : texUnitOriginalRunWork (originalPaperPreDriver P) source coins closed.paid (wrapReturn ret.finish)=some (wrapReturn closed.finish,closeRows):=by
    rw [closed.finishEq]
    exact closed.actualWork closed.paid le_rfl
  have cursorDate : old.cursor=epochTotal (s+1):=old.measured.finishCursor
  have dHome : Bp+Int.ofNat (s+1)=D0:=by dsimp [Bp]; omega
  have actualExit : TexActualVirtualExitMaterial source (2^(s+1)) (epochTotal (s+1)) D0 read marked opened.finish ret.finish old.logical ret.output ret.rows:=by
    have dateEq:=congrArg (fun date : Nat=>TexActualVirtualExitMaterial source (2^(s+1)) date (Bp+Int.ofNat (s+1))
      read marked opened.finish ret.finish old.logical ret.output ret.rows) cursorDate
    have homeEq:=congrArg (fun z : Int=>TexActualVirtualExitMaterial source (2^(s+1)) (epochTotal (s+1)) z
      read marked opened.finish ret.finish old.logical ret.output ret.rows) dHome
    exact Eq.mp (dateEq.trans homeEq) ret.actualExit
  have serviceFence : ∀ t≤ret.paid,∀ here rs,
      texUnitOriginalRunWork (originalPaperPreDriver P) source coins t (wrapOpen opened.finish)=some (here,rs) →
      TexActualOuterEpochHeadFenceMaterial origin arena (s+1) here.work.header.heads:=by
    intro t ht here rs r i
    have h:=ret.visits t ht here rs r
    have choices : ∀ j : Fin 2,j=0∨j=1:=by decide
    rcases choices i with e|e
    · subst i
      exact h.1
    · subst i
      exact h.2
  have bill : opened.paid+closed.paid≤price*2^(s+1):=by
    rw [opened.paidShape,closed.paidShape]
    exact (texActualOuterPositiveEpochMeasuredBoundaryPriceMaterial k K s startupConstant opened.growPaid opened.loadPaid opened.homePaid closed.closePaid
      opened.growClock opened.loadBound opened.homeBound closed.closeBound).2
  have next:=texActualOuterPositiveBoundaryPacketFromActualExitMaterial P source coins price arena s origin start initial cold
    readA masterLow masterHigh bToken bFirst bLast growEntry D0 old opened.paid ret.paid closed.paid
    old.virt old.ordinal old.coin old.cursor old.latch closed.finish ret.virt ret.ord ret.co ret.cur ret.lat
    openRows ret.rows closeRows ret.output ret.tree read marked opened.finish ret.finish actualExit closed.mode closed.headA closed.headB closed.permanent closed.master closed.header
    openWork ret.actualWork closeWork
    (texActualQuietWorkNoVirtualEvents (run S old.finish) old.cursor old.ordinal 0 opened.paid)
    (texActualQuietWorkNoVirtualEvents (run S ret.finish) ret.cur ret.ord 0 closed.paid)
    opened.visits serviceFence closed.visits ret.beginAt ret.stopAt ret.cert bill
  exact ⟨Classical.choose next⟩

end TwoTapes.Physical.Preparation
