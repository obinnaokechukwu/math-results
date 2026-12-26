module
public import WindowTexActualSelectedLatePostThreePhaseI4FenceMaterial
public import WindowTexActualCausalStrictSlotDatumMaterial
public import WindowTexActualStrictSlotPaidProperAvoidanceMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback
open TwoTapes.TrailingInput TwoTapes.StagedDecoder TwoTapes.Schedule

/-- The actual smaller child's reached return, with the two literal
caller ticks, is the only post seed. All three measured physical
post receipts build the exact quiet post Work, header/permanent and
rectangle fence; the actual adjacent measured pre and strict child
receipts and the SAME relative child tree give one causal slot datum.
No new child or completion state is elected. -/
theorem texActualSelectedLateStrictSlotCausalPostI4Material
    {Q a b p h k g u v:Nat}
    (ha0:0<a) (hN:0<ConsumedPackedB a) (hw:0<UnitRulerB (ConsumedPackedB a))
    (ha:0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a))) (hA:0<TexActualDetectorDeepRawA a)
    (hp:0<p) (b0:0<2*b) (hc:0<TexFixedArithBase b) (hb:0<ConsumedPackedB (TexFixedArithBase b)) (hB:0<TexFixedArithRaw b)
    (hd:0<2*(p*(UnitRulerB (TexFixedArithRaw b)))) (hh:0<UnitRulerB (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (hr:0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw b)))))(hg:0<h)
    (hinner:0<UnitRulerB (UnaryShortShelfB (ConsumedPackedB (TexFixedArithBase b))))
    (E:Fin p≃(Fin k→Fin g×Bool)) (kPos:0<k)
    (S:Table Q (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize h*TexFixedArithFullB p b)) (zero returned:Fin Q)
    (launch:Fin u) (high:Fin (TexActualSuccessShiftA p a)→Bool)
    (unit:OriginalPaperPreWorkProgram 2 k (TexUnitMountedControl u v k g)
      (TexTwoTapeOriginalWord (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize h*TexFixedArithFullB p b)) (Fin g))
    (source:CommandSchedule (OriginalPaperParallelAction k (Fin g))) (coins:CoinTable)
    (read:Fin (TexEpochRecordGuideSize h*TexFixedArithFullB p b)→Fin k→Fin g)
    (marked:Fin (TexEpochRecordGuideSize h*TexFixedArithFullB p b)→Fin k→Bool)
    (epochStart price exponent parentRow slots j prePaid childPaid repaintPaid codePaid branchPaid K SB L s : Nat)
    (A1 Bp:Int)
    (child childFinish:Configuration Q (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize h*TexFixedArithFullB p b))
    (ctrl fixed:Fin v) (ord co cur ordinal coin cursor:Nat)
    (lat latch:Option (LatchedInput (OriginalPaperParallelAction k (Fin g))))
    (x origin:TrailingState 2 (OriginalPaperPreDriverPhase (TexUnitSplitControl Q u v k g))
      (TexTwoTapeOriginalWord (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize h*TexFixedArithFullB p b)) (OriginalPaperParallelAction k (Fin g)))
    (logical out:TexActualVirtualRecordMaterial k g) (tree:ClockTree)
    (preRows childRows callerRows:List (TrailingReport 2 (OriginalPaperParallelAction k (Fin g)) (Fin k→Fin g)))
    (ownsA ownsB:Int→Prop)
    (insideA : ∀ z,ownsA z → A1≤z ∧ z<A1+Int.ofNat (K*L))
    (insideB : ∀ z,ownsB z → Bp≤z ∧ z<Bp+Int.ofNat (SB*L)) :
    let seed:=run S childFinish 2
    let paid:=repaintPaid+codePaid+branchPaid
    let reset:=run S seed repaintPaid
    let branch:=run S reset codePaid
    let gr:=texEpochRecordGuidePos hg
    let F:=texActualOuterGuideSlotCounterLens gr (texFixedAllocatorLensWithAncestors b0 hc hb hp hB hd hr)
    let space:=fun c:Configuration Q (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize h*TexFixedArithFullB p b) =>
      ownsA c.headA ∧ ownsB c.headB
    let avoid:=fun c:Configuration Q (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize h*TexFixedArithFullB p b) =>
      c.state≠zero ∧ c.state≠returned
    let A:=TexActualSuccessShiftA p a
    let B:=TexEpochRecordGuideSize h*TexFixedArithFullB p b
    let P:=texUnitSplitOriginalProgram S zero returned launch high unit
    let R:=run S seed
    let W:=fun x:Configuration Q A B=>texActualNonrootPhysicalWrap (u:=u) x fixed ordinal coin cursor latch
    let Work:=texUnitOriginalRunWork (originalPaperPreDriver P) source coins
    let raw:=packedUnaryCount (ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))
      (UnitRulerB (UnaryShortShelfB (ConsumedPackedB (TexFixedArithBase b)))) ha hinner
      (fun _=>false) (fun _=>false) (fun _=>false)
    let U:=texActualOuterASelectedCountCodecMaterial (texOriginalActualOuterGuideCountCodec (texPreparedBankCountCodec hA hp hB hp hd hr raw) hg)
    let Aobs:=fun w:Fin A=>consumedPackedKeepB ha0 (texActualMovingStageNavReadMaterial hN hw ha hA hp w)
    let CodeObs:=fun w:Fin B=>(stationarySlotPayload gr w,texEpochMirrorRawControl hp hd hh hr (stationarySlotOld gr w))
    let headerObserve:=fun w:Option (TexTwoTapeOriginalWord A B)=>match w with
      | some (.inr y)=>some (U.token (U.keepB y),U.first (U.keepB y),U.last (U.keepB y))
      | _=>none
    let permanentA:=fun w:Option (TexTwoTapeOriginalWord A B)=>match w with
      | some (.inl x)=>some (texActualRootSelectedDeepAReadMaterial ha0 hN hw ha hA hp x)
      | _=>none
    let stationaryB:=texActualSelectedStationaryEndpointObserveMaterial (a:=A) hp b0 hc hb hB hd hh hr hg
    let recordLeft:=texEpochRecordLeftRead hg
    let start:=texActualNonrootPhysicalWrap (u:=u) child ctrl ord co cur lat
    let stop:=W childFinish
    let resumed:=W seed
    let finish:=W (R paid)
    let fence:=fun z:TrailingState 2 (OriginalPaperPreDriverPhase (TexUnitSplitControl Q u v k g))
      (TexTwoTapeOriginalWord A B) (OriginalPaperParallelAction k (Fin g)) =>
      ((ownsA (z.work.header.heads 0)∧ownsB (z.work.header.heads 1))∧
        A1≤z.work.header.heads 0∧z.work.header.heads 0<A1+Int.ofNat (K*L)∧
        Bp≤z.work.header.heads 1∧z.work.header.heads 1<Bp+Int.ofNat (SB*L)) ∧
      (∀ i<s,headerObserve (z.work.tape (1,Bp+Int.ofNat i))=headerObserve (origin.work.tape (1,Bp+Int.ofNat i))) ∧
      (∀ j,permanentA (z.work.tape (0,j))=permanentA (origin.work.tape (0,j)))
    let parentReturn:=TexActualWrappedFrameAtReturned returned A1 Bp
    Work prePaid x=some (start,preRows) →
    Work childPaid start=some (stop,childRows) →
    Work 2 stop=some (resumed,callerRows) →
    texActualPhysicalEventTrace preRows=[] →
    (∀ t≤prePaid,∀ z rs,Work t x=some (z,rs)→fence z) →
    (∀ t≤childPaid+2,∀ z rs,Work t start=some (z,rs)→fence z ∧ ¬parentReturn z) →
    (∀ t<prePaid,∀ z rs,Work t x=some (z,rs)→¬parentReturn z) →
    TexActualVirtualExitMaterial source (2^exponent) cur (child.headB+Int.ofNat exponent) read marked child childFinish logical out childRows →
    TexActualVirtualExitMaterial source (2^exponent) cur (child.headB+Int.ofNat exponent) read marked child seed logical out (childRows++callerRows) →
    cur=epochStart+(parentRow*slots+j)*2^exponent → cursor=cur+2^exponent → ordinal=ord+2^exponent →
    texActualTreeBegin tree=0 → texActualTreeStop tree=childPaid →
    ClockTree.TexActualExponentCertificate source epochStart price exponent (parentRow*slots+j) tree →
    (∀ t≤repaintPaid,space (run S seed t)) →
    (∀ t≤codePaid,space (run S reset t)) →
    (∀ t≤branchPaid,space (run S branch t)) →
    (∀ t<repaintPaid,avoid (run S seed t)) →
    (∀ t<codePaid,avoid (run S reset t)) →
    (∀ t<branchPaid,avoid (run S branch t)) →
    (∀ t≤repaintPaid,(∀ z,Aobs ((run S seed t).tapeA z)=Aobs (seed.tapeA z)) ∧
      (run S seed t).tapeB=seed.tapeB) →
    (∀ t≤codePaid,(∀ z,Aobs ((run S reset t).tapeA z)=Aobs (reset.tapeA z)) ∧
      ∀ z,CodeObs ((run S reset t).tapeB z)=CodeObs (reset.tapeB z)) →
    (∀ t≤branchPaid,(run S branch t).tapeA=branch.tapeA ∧
      ∀ z,F.oldWord ((run S branch t).tapeB z)=F.oldWord (branch.tapeB z)) →
    ∃ d:TexActualCausalFrameSlotDatumMaterial
      (TrailingReport 2 (OriginalPaperParallelAction k (Fin g)) (Fin k→Fin g)) (Fin k→Fin g),
      d.prePaid=prePaid ∧ d.childPaid=childPaid ∧ d.postPaid=paid ∧ d.tree=tree ∧
      Work (d.prePaid+2+d.postPaid+d.childPaid) x=some (finish,d.rows) ∧
      texActualVirtualRun source (2^exponent) x.cursor logical=some (out,d.reports) ∧
      texActualExpectedEvents source x.cursor d.reports=some (texActualPhysicalEventTrace d.rows) ∧
      (∀ t≤d.prePaid+2+d.postPaid+d.childPaid,∀ z rs,Work t x=some (z,rs)→fence z) ∧
      TexActualCausalStrictSlotChildEvidenceMaterial P source coins read marked epochStart price exponent parentRow slots j
        (x,logical) (finish,out) d ∧
      (∀ t<d.prePaid+2+d.postPaid+d.childPaid,∀ z rs,Work t x=some (z,rs)→¬parentReturn z) ∧
      (∀ i≤4*L,stationaryB (finish.work.tape (1,Bp+Int.ofNat s+Int.ofNat i))=
        stationaryB (resumed.work.tape (1,Bp+Int.ofNat s+Int.ofNat i))) ∧
      (∀ z,recordLeft ((R paid).tapeB z)=recordLeft (seed.tapeB z)) := by
  intro seed paid reset branch gr F space avoid A B P R W Work raw U Aobs CodeObs headerObserve permanentA stationaryB recordLeft
    start stop resumed finish fence parentReturn
    pre childWork caller preQuiet preFence strictFence preAvoid childExit strictExit sourceCursor childCursor childOrdinal beginAt stopAt cert
    repaintVisits codeVisits branchVisits repaintAvoid codeAvoid branchAvoid repaintFields codeFields branchFields
  let postRows:=texTwoTapeOriginalQuietReports (Cmd:=OriginalPaperParallelAction k (Fin g)) (Reply:=Fin k→Fin g) R cursor ordinal 0 paid
  have strictWork : Work (childPaid+2) start=some (resumed,childRows++callerRows) :=
    texUnitOriginalRunWorkJoin (originalPaperPreDriver P) source coins childPaid 2 start stop resumed childRows callerRows childWork caller
  have atResumed:=strictFence (childPaid+2) le_rfl resumed (childRows++callerRows) strictWork
  have entered:=atResumed.1
  obtain ⟨post,postQuiet,postFence,postAvoid,stationaryHeld,leftHeld⟩:=
    texActualSelectedLatePostThreePhaseI4FenceMaterial ha0 hN hw ha hA hp b0 hc hb hB hd hh hr hg hinner E kPos
      S zero returned launch high unit fixed source coins ordinal coin cursor repaintPaid codePaid branchPaid K SB L s A1 Bp
      latch seed origin ownsA ownsB insideA insideB repaintVisits codeVisits branchVisits repaintAvoid codeAvoid branchAvoid
      repaintFields codeFields branchFields entered.2.1 entered.2.2
  have middleFence (t:Nat)(ht:t≤childPaid+2) z rs (actual:Work t start=some (z,rs)):fence z :=
    (strictFence t ht z rs actual).1
  have middleAvoid (t:Nat)(ht:t<childPaid+2) z rs (actual:Work t start=some (z,rs)):¬parentReturn z :=
    (strictFence t ht.le z rs actual).2
  obtain ⟨d,preClock,childClock,postClock,sameTree,whole,virtual,events,allFence,evidence,_begin,_stop,_cert⟩:=
    texActualCausalStrictSlotDatumMaterial S zero returned launch high unit source coins read marked epochStart price exponent parentRow slots j
      prePaid childPaid paid child childFinish seed ctrl fixed ord co cur ordinal coin cursor lat latch x finish logical out tree
      preRows childRows callerRows postRows fence pre childWork caller post preQuiet postQuiet preFence middleFence postFence
      childExit strictExit sourceCursor childCursor childOrdinal beginAt stopAt cert
  have proper:=texActualStrictSlotPaidProperAvoidanceMaterial (originalPaperPreDriver P) source coins prePaid childPaid paid
    x start resumed finish preRows (childRows++callerRows) postRows parentReturn pre strictWork post preAvoid middleAvoid postAvoid
  rw [←preClock,←childClock,←postClock] at proper
  exact ⟨d,preClock,childClock,postClock,sameTree,whole,virtual,events,allFence,evidence,proper,stationaryHeld,leftHeld⟩

end TwoTapes.Physical.Preparation
