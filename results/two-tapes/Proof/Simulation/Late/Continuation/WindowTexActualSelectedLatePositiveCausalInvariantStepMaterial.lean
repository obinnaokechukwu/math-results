module
public import WindowTexActualSelectedLatePositiveConcreteNonfirstSlotMaterialFrameCustodyAndNextChart
public import WindowTexActualSelectedLatePositiveConcreteLastSlotMaterialAndBudget
public import WindowTexActualLateStationLiveReadbackMaterial
public import WindowTexActualLateSlotRectangleGrantsMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback
open TwoTapes.TrailingInput TwoTapes.StagedDecoder TwoTapes.Schedule

/-- A genuine actual late-slot induction step from the attained physical/logical invariant. The live index decides the nonlast/last measured bank; one strict smaller IH, one same causal datum, exact price, and next invariant. No future sequence or pre/post receipt is supplied. -/
theorem texActualSelectedLatePositiveCausalInvariantStepMaterial {q Q p a b0 hGuide g qa uUnit vUnit:Nat}
    (W:TexActualR6CoreWidthsMaterial)
    (hk:0<W.lanes)
    (hg:0<hGuide)
    (h0:0<2*b0)
    (hc:0<TexFixedArithBase b0)
    (hb:0<ConsumedPackedB (TexFixedArithBase b0))
    (hB:0<TexFixedArithRaw b0)
    (hN:0<ConsumedPackedB a)
    (hw:0<UnitRulerB (ConsumedPackedB a))
    (ha:0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))
    (hA:0<TexActualDetectorDeepRawA a)
    (hinner:0<UnitRulerB (UnaryShortShelfB (ConsumedPackedB (TexFixedArithBase b0))))
    (ha0:0<a)
    (hp:0<p)
    (hd:0<2*(p*(UnitRulerB (TexFixedArithRaw b0))))
    (hh:0<UnitRulerB (2*(p*(UnitRulerB (TexFixedArithRaw b0)))))
    (hr:0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw b0)))))
    (gr:0<(TexEpochRecordGuideSize hGuide))
    (E:Fin p≃TexOriginalLogicalRecord W.lanes g)
    (filler:Fin p)
    (F:TexSlotCounterLens (TexEpochRecordGuideSize hGuide*TexFixedArithFullB p b0) (TexEpochRecordGuideSize hGuide*(8*(2*(p*(4*(4*(4*(4*(2*b0))))))))))
    (Fexact:F=texActualOuterGuideSlotCounterLens (texEpochRecordGuidePos hg) (texFixedAllocatorLensWithAncestors h0 hc hb hp hB hd hr))
    (shortLoB shortHiB:Fin (TexEpochRecordGuideSize hGuide*(8*(2*(p*(4*(4*(4*(4*(2*b0))))))))) → Bool)
    (oldHome:Fin (UnitRulerB (TexFixedArithRaw b0)) → Bool)
    (station:Configuration Q (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize hGuide*TexFixedArithFullB p b0))
    (Bp Bc B0:Int)
    (K m s:Nat)
    (room:8≤K)
    (mp:0<m)
    (sp:0<s)
    (e:Nat)
    (ep:0<e)
    (scale:m=2^e)
    (align:B0+Int.ofNat (m-1)=Bc-2)
    (parentSpan:Bp≤Bc-2)
    (ownsA ownsB grant:Int → Prop)
    (L:Nat)
    (loB hiB guide:Fin (TexEpochRecordGuideSize hGuide*TexFixedArithFullB p b0) → Bool)
    (low homeA stop:Fin (TexActualSuccessShiftA p a) → Bool)
    (homeB:Fin (TexEpochRecordGuideSize hGuide*(8*(2*(p*(4*(4*(4*(4*(2*b0))))))))) → Bool)
    (u j:Nat)
    (up:0<u)
    (width:0<K*m)
    (ALo:Int)
    (span:Bp+Int.ofNat s≤Bc-1)
    (high:ALo+Int.ofNat (u-1)=Bc-2)
    (separate:Bp+Int.ofNat s+Int.ofNat (4*L)<ALo)
    (putFirst putLater:Fin (TexActualSuccessShiftA p a) → Bool → Bool → Fin (TexActualSuccessShiftA p a))
    (allocatedSeed:Configuration 6 (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize hGuide*TexFixedArithFullB p b0))
    (allocated:Configuration qa (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize hGuide*TexFixedArithFullB p b0))
    (guides:TexFrameSlotsActualPaintedGuides K m putFirst putLater allocatedSeed (2^u) allocated)
    (readFirst:∀ y l h,low (putFirst y l h)=l)
    (readLater:∀ y l h,low (putLater y l h)=l)
    (counterWrite:Int → Prop)
    (A1 maxA maxB:Int)
    (guideFactor:∀ w,guide w=decide (texRefinedActualFullBpRead hg h0 hc hb hp hB hd hr w=(1:Fin 2)))
    (lowFactor:∀ x y,texActualMovingStageNavReadMaterial hN hw ha hA hp x=
      texActualMovingStageNavReadMaterial hN hw ha hA hp y → low x=low y)
    (homeAFactor:∀ x y,texActualMovingStageNavReadMaterial hN hw ha hA hp x=
      texActualMovingStageNavReadMaterial hN hw ha hA hp y → homeA x=homeA y)
    (homeBFactor:∀ x y,texFixedArithBRead hc hb hp hB hd hr (stationarySlotOld (texEpochRecordGuidePos hg) x)=
      texFixedArithBRead hc hb hp hB hd hr (stationarySlotOld (texEpochRecordGuidePos hg) y) →
      stationarySlotPayload (texEpochRecordGuidePos hg) x=stationarySlotPayload (texEpochRecordGuidePos hg) y →
      homeB (F.oldWord x)=homeB (F.oldWord y))
    (slotWidth:W.slotFactor=K)
    (jpos:0<j)
    (jLive:j<2^u)
    (allocBase:allocatedSeed.headA=A1)
    (lowCanonical:∀ w,low w=rulerLowBit (unitRulerBits (texActualMovingStageNavReadMaterial hN hw ha hA hp w)))
    (homeCanonical:∀ w,homeA w=texSelectedAllocatorRawOrigin ha0 (texActualMovingStageNavReadMaterial hN hw ha hA hp w))
    (shortLoFactor:∀ w,loB w=shortLoB (F.oldWord w))
    (shortHiFactor:∀ w,hiB w=shortHiB (F.oldWord w))
    (baseBefore:Fin (texActualR6CoreExtraMaterial W) → Fin (TexActualSuccessShiftA p a) → Fin (TexEpochRecordGuideSize hGuide*TexFixedArithFullB p b0) →
      Instruction (q+texActualR6CoreExtraMaterial W) (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize hGuide*TexFixedArithFullB p b0))
    (lift:Fin (q+texActualR6CoreExtraMaterial W) → Fin Q)
    (S:Table Q (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize hGuide*TexFixedArithFullB p b0))
    (zero:Fin Q)
    (nonzero:∀ loc:Fin (texActualR6CoreRangeWidthMaterial W 1),lift (texActualR6CoreModeMaterial q W 1 loc)≠zero)
    (covered:∀ (loc:Fin (texActualR6CoreRangeWidthMaterial W 1)) x y,
      let C:=texActualLateCodeThreeSelectedBanksMaterial hN hw ha hA hp hd hh hr gr E filler F shortLoB shortHiB oldHome
      let cm:=texActualR6CoreModeMaterial q W 1 loc
      let z:=texActualR6RangeExtraIndexMaterial W 1 loc
      let row:=texActualR6LateCodeThreeRangeOneDirectMaterial W hk C (texActualR6FailedLateContinuationDirectMaterial W hw ha hA hp F loB hiB guide low homeA stop homeB (texActualR6LateRangeThreeDirectMaterial W ha0 hN hw ha hA hp loB hiB baseBefore)) z x y
      S (lift cm) x y=⟨lift row.state,row.writeA,row.writeB,row.moveA,row.moveB⟩)
    (paintNonzero:∀ loc:Fin (texActualR6CoreRangeWidthMaterial W 3),lift (texActualR6CoreModeMaterial q W 3 loc)≠zero)
    (paintRows:∀ (loc:Fin (texActualR6CoreRangeWidthMaterial W 3)) x y,
      let C:=texActualLateCodeThreeSelectedBanksMaterial hN hw ha hA hp hd hh hr gr E filler F shortLoB shortHiB oldHome
      let cm:=texActualR6CoreModeMaterial q W 3 loc
      let z:=texActualR6RangeExtraIndexMaterial W 3 loc
      let row:=texActualR6LateCodeThreeRangeOneDirectMaterial W hk C (texActualR6FailedLateContinuationDirectMaterial W hw ha hA hp F loB hiB guide low homeA stop homeB (texActualR6LateRangeThreeDirectMaterial W ha0 hN hw ha hA hp loB hiB baseBefore)) z x y
      S (lift cm) x y=⟨lift row.state,row.writeA,row.writeB,row.moveA,row.moveB⟩)
    (maxBound:maxB≤Bc-2)
    (zeroEntry returned peek:Fin Q)
    (retAway:returned≠zero)
    (peekAway:peek≠zero)
    (returnedCore:returned=lift (texActualR6ReturnedModeMaterial q W))
    (liftInj:Function.Injective lift)
    (nonreturn:∀ loc:Fin (texActualR6CoreRangeWidthMaterial W 1),lift (texActualR6CoreModeMaterial q W 1 loc)≠lift (texActualR6ReturnedModeMaterial q W))
    (resumeFor:Fin 4 → Fin Q)
    (resumeCode3:resumeFor 3=lift (texActualR6MovingRangeSubModeMaterial q W 3 0
      (texActualR6LateReturnRepaintRoomMaterial W) (0:Fin (3+(W.slotFactor+11)+3))))
    (retRow:∀ x y,S returned x y=⟨peek,x,y,.stay,.left⟩)
    (peekRow:∀ x y,texActualLaneGuideCallerCode gr y≠0 → S peek x y=⟨resumeFor (texActualLaneGuideCallerCode gr y),x,y,.stay,.right⟩)
    (launch:Fin uUnit)
    (workHigh:Fin (TexActualSuccessShiftA p a) → Bool)
    (unit:OriginalPaperPreWorkProgram 2 W.lanes (TexUnitMountedControl uUnit vUnit W.lanes g)
      (TexTwoTapeOriginalWord (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize hGuide*TexFixedArithFullB p b0)) (Fin g))
    (ctrl:Fin vUnit)
    (source:CommandSchedule (OriginalPaperParallelAction W.lanes (Fin g)))
    (coins:CoinTable)
    (childOrdinal childCoin childCursor:Nat)
    (childLatch:Option (LatchedInput (OriginalPaperParallelAction W.lanes (Fin g))))
    (epochStart price parentRow SB:Nat)
    (strict:e<s)
    (parentScale:L=2^s)
    (parent:Configuration Q (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize hGuide*TexFixedArithFullB p b0))
    (parentOrdinal parentCursor:Nat)
    (parentEntry logical:TexActualVirtualRecordMaterial W.lanes g)
    (eScale:e=texShortExponent s)
    (arityScale:2^u=arity s)
    (blocksScale:SB=W.blocks+15)
    (bLayout:Bc=Bp+Int.ofNat s+Int.ofNat (4*L+1+(W.blocks+2)*m))
    (origin:TrailingState 2 (OriginalPaperPreDriverPhase (TexUnitSplitControl Q uUnit vUnit W.lanes g))
      (TexTwoTapeOriginalWord (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize hGuide*TexFixedArithFullB p b0)) (OriginalPaperParallelAction W.lanes (Fin g)))
    (writesA writesB:Int → Prop)
    (insideParentA:∀ z,ownsA z → A1≤z ∧ z<A1+Int.ofNat (K*L))
    (insideParentB:∀ z,ownsB z → Bp≤z ∧ z<Bp+Int.ofNat (SB*L))
    (entryCore:zeroEntry=lift (texActualR6PreparedModeMaterial q W))
    (headerBelow:∀ i<s,Bp+Int.ofNat i<Bc-1)
    (fit:u≤2*m)
    (preRest:Fin (texActualR6CoreExtraMaterial W) → Fin (TexActualSuccessShiftA p a) → Fin (TexEpochRecordGuideSize hGuide*TexFixedArithFullB p b0) →
      Instruction (q+texActualR6CoreExtraMaterial W) (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize hGuide*TexFixedArithFullB p b0))
    (nonzero2:∀ loc:Fin (texActualR6CoreRangeWidthMaterial W 2),lift (texActualR6CoreModeMaterial q W 2 loc)≠zero)
    (nonzero4:∀ loc:Fin (texActualR6CoreRangeWidthMaterial W 4),lift (texActualR6CoreModeMaterial q W 4 loc)≠zero)
    (nonreturn2:∀ loc:Fin (texActualR6CoreRangeWidthMaterial W 2),lift (texActualR6CoreModeMaterial q W 2 loc)≠returned)
    (nonreturn4:∀ loc:Fin (texActualR6CoreRangeWidthMaterial W 4),lift (texActualR6CoreModeMaterial q W 4 loc)≠returned)
    (covered2:let C:=texActualR6SelectedLateRangeTwoConcreteBanksMaterial W hp hN hw ha hA h0 hc hb hB hd hh hr hg hk E
      ∀ (loc:Fin (texActualR6CoreRangeWidthMaterial W 2)) x y,
      let cm:=texActualR6CoreModeMaterial q W 2 loc
      let zz:=texActualR6RangeExtraIndexMaterial W 2 loc
      let row:=texActualR6LateRangeTwoDirectMaterial W C preRest zz x y
      S (lift cm) x y=⟨lift row.state,row.writeA,row.writeB,row.moveA,row.moveB⟩)
    (covered4:∀ (loc:Fin (texActualR6CoreRangeWidthMaterial W 4)) x y,
      let C:=texActualLateCodeThreeSelectedBanksMaterial hN hw ha hA hp hd hh hr gr E filler F shortLoB shortHiB oldHome
      let cm:=texActualR6CoreModeMaterial q W 4 loc
      let zz:=texActualR6RangeExtraIndexMaterial W 4 loc
      let row:=texActualR6LateCodeThreeRangeOneDirectMaterial W hk C (texActualR6FailedLateContinuationDirectMaterial W hw ha hA hp F loB hiB guide low homeA stop homeB preRest) zz x y
      S (lift cm) x y=⟨lift row.state,row.writeA,row.writeB,row.moveA,row.moveB⟩)
    (maxAExact:maxA=A1+Int.ofNat (K*L)-1) (maxBExact:maxB=Bc-2)
    (frameWidth:L=2^u*m) (shortLo:Bp≤B0)
    (oldHomeExact:oldHome=texActualSelectedLateCodeThreeOldHomeReadMaterial h0 hc hb hB)
    (shortLoRead:∀ w,loB w=rulerLowBit (unitRulerBits (texFixedSecondBRead hb hp hB hd hr (stationarySlotOld gr w))))
    (shortHiRead:∀ w,hiB w=rulerHighBit (unitRulerBits (texFixedSecondBRead hb hp hB hd hr (stationarySlotOld gr w))))
    (homeBRead:∀ w,homeB (F.oldWord w)=guide w)
    (grantA:∀ z,writesA z → grant z) (grantB:∀ z,writesB z → grant z)
    (counterGrant:∀ z,writesB z → counterWrite z) :
    let A:=TexActualSuccessShiftA p a
    let B:=TexEpochRecordGuideSize hGuide*TexFixedArithFullB p b0
    let P:=texUnitSplitOriginalProgram S zero returned launch workHigh unit
    let Work:=texUnitOriginalRunWork (originalPaperPreDriver P) source coins
    let wrap:=fun z:Configuration Q A B=>texActualNonrootPhysicalWrap (u:=uUnit) z ctrl childOrdinal childCoin childCursor childLatch
    let x:=wrap station
    let rawCodec:=packedUnaryCount (ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))
      (UnitRulerB (UnaryShortShelfB (ConsumedPackedB (TexFixedArithBase b0)))) ha hinner
      (fun _=>false) (fun _=>false) (fun _=>false)
    let U:=texActualOuterASelectedCountCodecMaterial (texOriginalActualOuterGuideCountCodec (texPreparedBankCountCodec hA hp hB hp hd hr rawCodec) hg)
    let V:=texNestedChildRecordView hp (⟨fun d l=>(E d l).1,fun d l=>(E d l).2⟩ : TexStationaryRecordView p W.lanes g)
    let token:=fun w=>U.token (U.keepB w)
    let first:=fun w=>U.first (U.keepB w)
    let last:=fun w=>U.last (U.keepB w)
    let read:=fun w l=>V.symbol (U.keepB w) l
    let markedRead:=fun w l=>V.marked (U.keepB w) l
    let recordLeft:=texEpochRecordLeftRead hg
    let recordEnd:=fun w=>stationaryTaggedSlotLast (texHeaderBody hd (unitRulerOld hr (stationarySlotOld gr w)))
    let permanentA:=fun w:Option (TexTwoTapeOriginalWord A B)=>match w with
      | some (.inl x)=>some (texActualRootSelectedDeepAReadMaterial ha0 hN hw ha hA hp x)
      | _=>none
    let stationaryB:=texActualSelectedStationaryEndpointObserveMaterial (a:=A) hp h0 hc hb hB hd hh hr hg
    let headerObserve:=fun w:Option (TexTwoTapeOriginalWord A B)=>match w with
      | some (.inr y)=>some (token y,first y,last y)
      | _=>none
    let fence:=fun z:TrailingState 2 (OriginalPaperPreDriverPhase (TexUnitSplitControl Q uUnit vUnit W.lanes g)) (TexTwoTapeOriginalWord A B) (OriginalPaperParallelAction W.lanes (Fin g))=>
      ((ownsA (z.work.header.heads 0)∧ownsB (z.work.header.heads 1))∧
        A1≤z.work.header.heads 0∧z.work.header.heads 0<A1+Int.ofNat (K*L)∧
        Bp≤z.work.header.heads 1∧z.work.header.heads 1<Bp+Int.ofNat (SB*L)) ∧
      (∀ i<s,headerObserve (z.work.tape (1,Bp+Int.ofNat i))=headerObserve (origin.work.tape (1,Bp+Int.ofNat i))) ∧
      (∀ j0,permanentA (z.work.tape (0,j0))=permanentA (origin.work.tape (0,j0)))
    let word:=fun w=>texSharedWindowLaneWord hp hd hh hr E (stationarySlotOld gr w)
    let pRead:=fun w l=>(word w l).1
    let pMarked:=fun w l=>(word w l).2
    let startPacket:TexActualLateFramePacketMaterial Q vUnit A B W.lanes g:=⟨station,ctrl,childOrdinal,childCoin,childCursor,childLatch,logical⟩
    let physicalChart:=TexActualLatePhysicalChartMaterial ha0 hN hw ha hA hp hg h0 hc hb hB hd hr
      (lift (texActualR6CoreModeMaterial q W 4 ⟨0,by change 0<10; decide⟩)) returned allocated
      A1 maxA Bp Bc B0 ALo s e K m u
    let I:=TexActualLateStationCausalInvariantMaterial (uUnit:=uUnit) source parentCursor parentOrdinal L m
    I j (Bp+Int.ofNat s) pRead pMarked stationaryB recordLeft origin parentEntry fence physicalChart startPacket →
    TexActualRecursiveFrameInputMaterial zero zeroEntry workHigh token first last U V source epochStart parentRow s K SB
      A1 Bp parent parentEntry parentOrdinal parentCursor ownsA ownsB writesA writesB →
    (∀ t row,t<s → ∀ (Ac Bchild:Int)(c:Configuration Q A B)(lg:TexActualVirtualRecordMaterial W.lanes g)
      (virtual:Fin vUnit)(o co cur:Nat)(lat:Option (LatchedInput (OriginalPaperParallelAction W.lanes (Fin g)))),
      TexActualRecursiveFrameInputMaterial zero zeroEntry workHigh token first last U V source epochStart row t K SB
        Ac Bchild c lg o cur ownsA ownsB writesA writesB →
      (∀ i≤4*2^t,recordEnd (c.tapeB (Bchild+Int.ofNat t+Int.ofNat i))=(if i=4*2^t then (1:Fin 2) else 0)) →
      (∀ i≤4*2^t,recordLeft (c.tapeB (Bchild+Int.ofNat t+Int.ofNat i))=decide (i=0)) →
      TexActualRecursiveI4EndpointReceiptMaterial P source coins returned read markedRead token first last permanentA stationaryB recordLeft
        epochStart price row t K SB Ac Bchild c lg virtual o co cur lat ownsA ownsB) →
    ∃ (next:TexActualLateFramePacketMaterial Q vUnit A B W.lanes g)
      (d:TexActualCausalFrameSlotDatumMaterial (TrailingReport 2 (OriginalPaperParallelAction W.lanes (Fin g)) (Fin W.lanes → Fin g)) (Fin W.lanes → Fin g)),
      let y:=texActualLateFramePacketWrapMaterial (u:=uUnit) next
      Work (d.prePaid+2+d.postPaid+d.childPaid) x=some (y,d.rows) ∧
      texActualVirtualRun source m x.cursor logical=some (next.logical,d.reports) ∧
      texActualExpectedEvents source x.cursor d.reports=some (texActualPhysicalEventTrace d.rows) ∧
      (∀ t≤d.prePaid+2+d.postPaid+d.childPaid,∀ z rs,Work t x=some (z,rs) → fence z) ∧
      TexActualCausalStrictSlotChildEvidenceMaterial P source coins read markedRead epochStart price e parentRow (2^u) j
        (x,logical) (y,next.logical) d ∧
      (∀ t<d.prePaid+2+d.postPaid+d.childPaid,∀ z rs,Work t x=some (z,rs) → ¬TexActualWrappedFrameAtReturned returned A1 Bp z) ∧
      (∀ i≤4*L,stationaryB (y.work.tape (1,Bp+Int.ofNat s+Int.ofNat i))=stationaryB (x.work.tape (1,Bp+Int.ofNat s+Int.ofNat i))) ∧
      (∀ i≤4*L,recordLeft (next.cfg.tapeB (Bp+Int.ofNat s+Int.ofNat i))=recordLeft (station.tapeB (Bp+Int.ofNat s+Int.ofNat i))) ∧
      d.prePaid+2+d.postPaid≤(5*K+150+6*(W.blocks+2)+56*W.lanes)*L ∧
      I (j+1) (Bp+Int.ofNat s) pRead pMarked stationaryB recordLeft origin parentEntry fence physicalChart next := by
  intro A B P Work wrap x rawCodec U V token first last read markedRead recordLeft recordEnd permanentA stationaryB headerObserve fence word pRead pMarked startPacket physicalChart I inv parentInput ih
  obtain ⟨childDate,childOrder,⟨priorRows,priorRun⟩,prior,atFence,_priorStation,_priorLeft,chart⟩:=inv
  have physical:TexActualLatePhysicalChartMaterial ha0 hN hw ha hA hp hg h0 hc hb hB hd hr
      (lift (texActualR6CoreModeMaterial q W 4 ⟨0,by change 0<10; decide⟩)) returned allocated
      A1 maxA Bp Bc B0 ALo s e K m u j station:=chart
  have current:=physical
  unfold TexActualLatePhysicalChartMaterial at current
  have liveFields:=current.resolve_right (by intro h; exact Nat.ne_of_lt jLive h.1)
  obtain ⟨_,atMode4,aLayout,atALo,index,allLow,allHome,arithRuler,arithHigh,shortBChart,rawGuide,parentChart,corrected⟩:=liveFields
  have remain:j*m+m≤L:=by
    rw [frameWidth,←Nat.succ_mul]
    exact Nat.mul_le_mul_right m (Nat.succ_le_of_lt jLive)
  let center:=fun l:Fin W.lanes=>(Int.ofNat (2*L)+logical.head l-parentEntry.head l).toNat
  have atA:station.headA=allocatedSeed.headA+Int.ofNat (j*(K*m)):=by rw [allocBase]; exact aLayout
  have arithLo:ALo≤Bc-2:=calc
    ALo≤ALo+Int.ofNat (u-1):=Int.le_add_of_nonneg_right (Int.natCast_nonneg _)
    _=Bc-2:=high
  have readFirstExact:∀ w lo hi,rulerLowBit (unitRulerBits (texActualMovingStageNavReadMaterial hN hw ha hA hp (putFirst w lo hi)))=lo:=by
    intro w lo hi; rw [←lowCanonical]; exact readFirst w lo hi
  have readLaterExact:∀ w lo hi,rulerLowBit (unitRulerBits (texActualMovingStageNavReadMaterial hN hw ha hA hp (putLater w lo hi)))=lo:=by
    intro w lo hi; rw [←lowCanonical]; exact readLater w lo hi
  have reachedRead:=texActualLateStationLiveReadbackMaterial ha0 hN hw ha hA hp hg h0 hc hb hB hd hh hr
    (lift (texActualR6CoreModeMaterial q W 4 ⟨0,by change 0<10; decide⟩)) returned
    allocatedSeed allocated A1 maxA Bp Bc B0 ALo maxB s e K m u j L station
    putFirst putLater guides allocBase jLive sp separate arithLo maxBound physical source parentCursor parentEntry logical priorRows priorRun remain
      pRead pMarked prior readFirstExact readLaterExact
  obtain ⟨tileLow,centers,marks,homes,writerHomes⟩:=reachedRead
  have left:∀ l,2*m≤center l:=fun l=>(centers l).1
  have right:∀ l,center l+2*m≤4*L:=fun l=>(centers l).2.1
  have centerEq:∀ l,texActualFixedRecordCoordinate parentEntry L (center l) l=logical.head l:=fun l=>(centers l).2.2
  have marked:∀ l i,i≤4*L → (word (station.tapeB (Bp+Int.ofNat s+Int.ofNat i)) l).2=decide (i=center l):=fun l i hi=>marks i hi l
  have tileChart:∀ i<K*m,let w:=stationarySlotOld (by decide:0<2) (station.tapeA (station.headA+Int.ofNat i))
      let nav:=texSelectedAllocatorNavRead hN hw ha hA hp w
      rulerLowBit (unitRulerBits nav)=decide (i=0):=tileLow
  have homeChart:∀ z,Bp≤z → z≤Bc-2 → oldHome (stationaryTaggedSlotOld hp (texHeaderBody hd (unitRulerOld hr (stationarySlotOld gr (station.tapeB z)))))=decide (z=Bp):=by
    rw [oldHomeExact]; exact homes
  have writerHome:∀ i≤s+4*L,oldHome (stationaryTaggedSlotOld hp (unitRulerOld hd (unitRulerOld hh (unitRulerOld hr
      (stationarySlotOld gr (station.tapeB (Bp+Int.ofNat i)))))))=decide (i=0):=by rw [oldHomeExact]; exact writerHomes
  have ruler:∀ i<u,let w:=station.tapeB (ALo+Int.ofNat i);F.lo w=decide (i=0)∧F.hi w=decide (i+1=u):=by rw [Fexact]; exact arithRuler
  have actualIndex:texSlotCounterValue u (fun i=>F.digit (station.tapeB (ALo+Int.ofNat i)))=j:=by rw [Fexact]; exact index
  have shortChart:∀ i<m,let w:=station.tapeB (B0+Int.ofNat i);shortLoB (F.oldWord w)=decide (i=0)∧shortHiB (F.oldWord w)=decide (i+1=m):=by
    intro i hi
    let w:=station.tapeB (B0+Int.ofNat i)
    have actual:=shortBChart i hi
    exact ⟨(shortLoFactor w).symm.trans ((shortLoRead w).trans actual.1),
      (shortHiFactor w).symm.trans ((shortHiRead w).trans actual.2)⟩
  have oldLow:∀ z,(∀ i<K*m,z≠station.headA+Int.ofNat i) → low (station.tapeA z)=low (allocated.tapeA z):=by
    intro z _
    simp only [lowCanonical]
    exact allLow z
  have oldOrigin:∀ z,A1≤z → z≤maxA → (∀ i<K*m,z≠station.headA+Int.ofNat i) → homeA (station.tapeA z)=decide (z=A1):=by
    intro z lo hi _
    rw [homeCanonical]
    exact allHome z lo hi
  have guideAt (z:Int)(lo:Bp≤z)(hi:z≤Bc-1):guide (station.tapeB z)=decide (z=Bp∨z=Bc-1):=by
    rw [guideFactor,rawGuide z lo hi]
    by_cases h:z=Bp∨z=Bc-1 <;> simp [h]
  have rightChart:∀ z,Bp+Int.ofNat s≤z → z≤Bc-1 → guide (station.tapeB z)=decide (z=Bc-1):=by
    intro z lo hi
    have pos:Int.ofNat s>0:=Int.ofNat_lt.mpr sp
    have away:z≠Bp:=by omega
    simpa only [away,false_or] using guideAt z (by omega) hi
  have bChart:∀ z,Bp≤z → z≤maxB → homeB (F.oldWord (station.tapeB z))=decide (z=Bp):=by
    intro z lo hi
    have away:z≠Bc-1:=by omega
    rw [homeBRead]
    simpa only [away,or_false] using guideAt z lo (by omega)
  have rectA:∀ z,A1≤z → z<A1+Int.ofNat (K*L) → ownsA z∧writesA z:=by
    rw [parentScale]; exact parentInput.2.2.2.2.2.2.2.1
  have rectB:∀ z,Bp≤z → z<Bp+Int.ofNat ((W.blocks+15)*L) → ownsB z∧writesB z:=by
    rw [parentScale,←blocksScale]; exact parentInput.2.2.2.2.2.2.2.2
  have slotsTwo:2≤2^u:=by
    change 2^1≤2^u
    exact Nat.pow_le_pow_right (by decide:0<2) up
  have eLe:e≤m:=by rw [scale]; exact unaryCountSizeBound e
  have sLe:s≤L:=by rw [parentScale]; exact unaryCountSizeBound s
  have grants:=texActualLateSlotRectangleGrantsMaterial A1 Bp Bc B0 ALo station.headA s L m e u (2^u) j K W.blocks
    mp slotsTwo frameWidth sLe jLive room eLe up bLayout aLayout align high shortLo separate ownsA ownsB writesA writesB rectA rectB
  obtain ⟨insideA,insideB,leaseA,recordBoth,leaseBoth,cross,childBoth,recordBBoth,opcodeBoth,parentLease,writerBoth,park,back,shortLease,corridor,arithBoth,wholeA,
    aRange0,bRange0,aLease0,bLease0,preBackLease⟩:=grants
  rw [←blocksScale] at insideB
  have recordGrant:∀ i≤4*m,ownsA (station.headA+Int.ofNat i)∧grant (station.headA+Int.ofNat i):=by
    intro i hi
    obtain ⟨h,hg⟩:=recordBoth i hi
    exact ⟨h,hg.elim (grantA _) (grantB _)⟩
  have lease:∀ i<K*m,ownsA (station.headA+Int.ofNat i)∧grant (station.headA+Int.ofNat i):=by
    intro i hi
    obtain ⟨h,hg⟩:=leaseBoth i hi
    exact ⟨h,hg.elim (grantA _) (grantB _)⟩
  have childLease:∀ i≤e,ownsB (Bc+Int.ofNat i):=fun i hi=>(childBoth i hi).1
  have recordLease:∀ i≤4*m,ownsB ((Bc+Int.ofNat e)+Int.ofNat i):=fun i hi=>(recordBBoth i hi).1
  have opcodeLease:=opcodeBoth.1
  have parentRead:∀ i≤s,ownsB (Bp+Int.ofNat i):=fun i hi=>(writerBoth i (by omega)).1
  have writerLease:∀ i≤s+4*L,ownsB (Bp+Int.ofNat i):=fun i hi=>(writerBoth i hi).1
  have writeStationary:∀ l i,i<4*m+1 → grant (Bp+Int.ofNat s+Int.ofNat (center l-2*m+i)):=by
    intro l i hi
    have bound:center l-2*m+i≤4*L:=by have hl:=left l; have hr:=right l; omega
    have h:ownsB (Bp+Int.ofNat (s+(center l-2*m+i)))∧writesB (Bp+Int.ofNat (s+(center l-2*m+i))):=writerBoth _ (by omega)
    have eq:Bp+Int.ofNat s+Int.ofNat (center l-2*m+i)=Bp+Int.ofNat (s+(center l-2*m+i)):=calc
      _=Bp+(Int.ofNat s+Int.ofNat (center l-2*m+i)):=Int.add_assoc _ _ _
      _=_:=congrArg (fun z:Int=>Bp+z) (Int.ofNat_add_ofNat _ _)
    rw [eq]
    exact grantB _ h.2
  have ownA:ownsA station.headA:=leaseA _ le_rfl (Int.le_add_of_nonneg_right (Int.natCast_nonneg _))
  have arith:∀ i<u,ownsB (ALo+Int.ofNat i)∧counterWrite (ALo+Int.ofNat i):=fun i hi=>⟨(arithBoth i hi).1,counterGrant _ (arithBoth i hi).2⟩
  have wholeLease:∀ i<2^u,∀ t<K*m,ownsA (allocatedSeed.headA+Int.ofNat (i*(K*m)+t)):=by rw [allocBase]; exact wholeA
  have aRange:A1≤station.headA∧station.headA≤maxA:=by rw [maxAExact]; exact aRange0
  have bRange:Bp≤ALo∧ALo≤maxB:=by rw [maxBExact]; exact bRange0
  have aLease:∀ z,A1≤z → z≤maxA → ownsA z:=by rw [maxAExact]; exact aLease0
  have bLease:∀ z,Bp≤z → z≤maxB → ownsB z:=by rw [maxBExact]; exact bLease0
  have preDonorCorridor:∀ z,Bp≤z → z≤Bp+Int.ofNat s → ownsB z:=by
    intro z lo hi
    have endOfHeader:Bp+Int.ofNat s≤Bc-2:=calc
      _≤Bp+Int.ofNat s+Int.ofNat (4*L):=Int.le_add_of_nonneg_right (Int.natCast_nonneg _)
      _≤ALo:=Int.le_of_lt separate
      _≤Bc-2:=arithLo
    exact parentLease z lo (Int.le_trans hi endOfHeader)
  have preCodeWrite:=opcodeBoth.2
  have preChildWrite:∀ i<e,writesB (Bc+Int.ofNat i):=fun i hi=>(childBoth i (Nat.le_of_lt hi)).2
  have preRecordWrite:∀ i≤4*m,writesB (Bc+Int.ofNat e+Int.ofNat i):=fun i hi=>(recordBBoth i hi).2
  let D:=TexActualCausalFrameSlotDatumMaterial (TrailingReport 2 (OriginalPaperParallelAction W.lanes (Fin g)) (Fin W.lanes → Fin g)) (Fin W.lanes → Fin g)
  let X:=TexActualLateFramePacketMaterial Q vUnit A B W.lanes g
  let witness:=fun (n:X) (d:D)=>
    let y:=texActualLateFramePacketWrapMaterial (u:=uUnit) n
    Work (d.prePaid+2+d.postPaid+d.childPaid) x=some (y,d.rows) ∧
    texActualVirtualRun source (2^e) x.cursor logical=some (n.logical,d.reports) ∧
    texActualExpectedEvents source x.cursor d.reports=some (texActualPhysicalEventTrace d.rows) ∧
    (∀ t≤d.prePaid+2+d.postPaid+d.childPaid,∀ z rs,Work t x=some (z,rs) → fence z) ∧
    TexActualCausalStrictSlotChildEvidenceMaterial P source coins read markedRead epochStart price e parentRow (2^u) j
      (x,logical) (y,n.logical) d ∧
    (∀ t<d.prePaid+2+d.postPaid+d.childPaid,∀ z rs,Work t x=some (z,rs) → ¬TexActualWrappedFrameAtReturned returned A1 Bp z) ∧
    (∀ i≤4*L,stationaryB (y.work.tape (1,Bp+Int.ofNat s+Int.ofNat i))=stationaryB (x.work.tape (1,Bp+Int.ofNat s+Int.ofNat i))) ∧
    (∀ i≤4*L,recordLeft (n.cfg.tapeB (Bp+Int.ofNat s+Int.ofNat i))=recordLeft (station.tapeB (Bp+Int.ofNat s+Int.ofNat i))) ∧
    TexActualVirtualStationaryColumns L pRead pMarked (fun i=>n.cfg.tapeB (Bp+Int.ofNat s+Int.ofNat i.val)) parentEntry n.logical ∧
    physicalChart (j+1) n.cfg ∧
    d.prePaid+2+d.postPaid≤(5*K+150+6*(W.blocks+2)+56*W.lanes)*L
  have edge:∃ n d,witness n d:=by
    by_cases more:j+1<2^u
    · have result:=texActualSelectedLatePositiveConcreteNonfirstSlotMaterialFrameCustodyAndNextChart
        W hk hg h0 hc hb hB hN hw ha hA hinner ha0 hp hd hh hr gr E filler F Fexact shortLoB shortHiB oldHome station Bp
        Bc B0 K m s room mp sp e ep scale align shortChart parentSpan homeChart parentChart ownsA ownsB grant leaseA
        recordGrant cross childLease recordLease opcodeLease parentLease parentRead lease park back shortLease L center
        left right marked writerHome writerLease writeStationary loB hiB guide low homeA stop homeB u j up width ALo span
        high separate rightChart ruler actualIndex putFirst putLater allocatedSeed allocated guides readFirst readLater
        atA ownA corridor counterWrite arith wholeLease A1 maxA maxB aRange bRange bChart aLease bLease guideFactor
        lowFactor homeAFactor homeBFactor slotWidth jpos jLive allocBase lowCanonical homeCanonical shortLoFactor
        shortHiFactor oldLow oldOrigin baseBefore lift S zero nonzero covered paintNonzero paintRows maxBound zeroEntry
        returned peek retAway peekAway returnedCore liftInj nonreturn resumeFor resumeCode3 retRow peekRow launch
        workHigh unit ctrl source coins childOrdinal childCoin childCursor childLatch epochStart price parentRow SB
        strict parentScale more parent parentOrdinal parentCursor parentEntry logical centerEq eScale arityScale
        blocksScale bLayout aLayout childDate childOrder origin writesA writesB insideA insideB insideParentA
        insideParentB entryCore headerBelow atALo atMode4 fit arithHigh shortBChart rawGuide tileChart corrected
        preDonorCorridor preCodeWrite preChildWrite preRecordWrite preBackLease preRest nonzero2 nonzero4 nonreturn2
        nonreturn4 covered2 covered4
        atFence parentInput prior ih
      obtain ⟨y,n,nCtrl,nOrd,nCoin,nCur,nLatch,out,d,_pre,_post,work,virtual,events,allFence,evidence,proper,wrapped,_mode,_A,_B,_index,stationKeep,leftKeep,nextChart,nextPhysical,bill⟩:=result
      let packet:X:=⟨n,nCtrl,nOrd,nCoin,nCur,nLatch,out⟩
      rw [wrapped] at work evidence stationKeep
      exact ⟨packet,d,work,virtual,events,allFence,evidence,proper,stationKeep,leftKeep,nextChart,nextPhysical,bill⟩
    · have lastSlot:j+1=2^u:=by omega
      have result:=texActualSelectedLatePositiveConcreteLastSlotMaterialAndBudget
        W hk hg h0 hc hb hB hN hw ha hA hinner ha0 hp hd hh hr gr E filler F Fexact shortLoB shortHiB oldHome station Bp
        Bc B0 K m s room mp sp e ep scale align shortChart parentSpan homeChart parentChart ownsA ownsB grant leaseA
        recordGrant cross childLease recordLease opcodeLease parentLease parentRead lease park back shortLease L center
        left right marked writerHome writerLease writeStationary loB hiB guide low homeA stop homeB u j up width ALo span
        high separate rightChart ruler actualIndex putFirst putLater allocatedSeed allocated guides readFirst readLater
        atA ownA corridor counterWrite arith wholeLease A1 maxA maxB aRange bRange bChart aLease bLease guideFactor
        lowFactor homeAFactor homeBFactor slotWidth jpos jLive allocBase lowCanonical homeCanonical shortLoFactor
        shortHiFactor oldLow oldOrigin baseBefore lift S zero nonzero covered paintNonzero paintRows maxBound zeroEntry
        returned peek retAway peekAway returnedCore liftInj nonreturn resumeFor resumeCode3 retRow peekRow launch
        workHigh unit ctrl source coins childOrdinal childCoin childCursor childLatch epochStart price parentRow SB
        strict parentScale lastSlot parent parentOrdinal parentCursor parentEntry logical centerEq eScale arityScale
        blocksScale bLayout aLayout childDate childOrder origin writesA writesB insideA insideB insideParentA
        insideParentB entryCore headerBelow atALo atMode4 fit arithHigh shortBChart rawGuide tileChart corrected
        preDonorCorridor preCodeWrite preChildWrite preRecordWrite preBackLease preRest nonzero2 nonzero4 nonreturn2
        nonreturn4 covered2 covered4
        atFence parentInput prior ih
      obtain ⟨y,n,nCtrl,nOrd,nCoin,nCur,nLatch,out,_writerHead,d,_pre,_post,_writerLo,_writerHi,work,virtual,events,allFence,evidence,proper,wrapped,mode,headA,headB,idx,stationKeep,leftKeep,nextChart,bill⟩:=result
      let packet:X:=⟨n,nCtrl,nOrd,nCoin,nCur,nLatch,out⟩
      have nextPhysical:physicalChart (j+1) n:=by
        unfold physicalChart TexActualLatePhysicalChartMaterial
        right
        rw [Fexact] at idx
        exact ⟨lastSlot,mode,headA,headB,idx⟩
      rw [wrapped] at work evidence stationKeep
      exact ⟨packet,d,work,virtual,events,allFence,evidence,proper,stationKeep,leftKeep,nextChart,nextPhysical,bill⟩
  obtain ⟨next,d,work,virtual,events,allFence,evidence,proper,stationKeep,leftKeep,nextChart,nextPhysical,bill⟩:=edge
  have virtualM:texActualVirtualRun source m x.cursor logical=some (next.logical,d.reports):=by rw [scale]; exact virtual
  have invExact:I j (Bp+Int.ofNat s) pRead pMarked stationaryB recordLeft origin parentEntry fence physicalChart startPacket:=
    ⟨childDate,childOrder,⟨priorRows,priorRun⟩,prior,atFence,_priorStation,_priorLeft,chart⟩
  have nextInv:=texActualLateStationCausalInvariantCarryMaterial P source coins parentCursor parentOrdinal L m j (Bp+Int.ofNat s)
    pRead pMarked stationaryB recordLeft origin parentEntry fence physicalChart startPacket next d invExact
      work virtualM events allFence nextChart stationKeep leftKeep nextPhysical
  exact ⟨next,d,work,virtualM,events,allFence,evidence,proper,stationKeep,leftKeep,bill,nextInv⟩
end TwoTapes.Physical.Preparation
