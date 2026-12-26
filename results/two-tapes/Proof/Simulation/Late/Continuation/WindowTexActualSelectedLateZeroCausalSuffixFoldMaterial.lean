module
public import WindowTexActualSelectedLateZeroCausalInvariantStepMaterial
public import WindowTexActualCausalReachedSlotPathMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback
open TwoTapes.TrailingInput TwoTapes.StagedDecoder TwoTapes.Schedule

/-- Iterate the actual zero late-bank causal step only on the attained successor packet, starting at the genuinely measured failure handoff. Each call uses the same fixed S and strictly smaller enriched IH; no complete future path is supplied. The exact offset is retained in the strict-child certificate, and the parent-only paid sum is bounded by the actual late tariff. -/
theorem texActualSelectedLateZeroCausalSuffixFoldMaterial {q Q p a b0 hGuide g qa uUnit vUnit:Nat}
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
    (Bp Bc B0:Int)
    (K m s:Nat)
    (room:8≤K)
    (mp:0<m)
    (sp:0<s)
    (e:Nat)
    (ez:e=0)
    (scale:m=2^e)
    (align:B0+Int.ofNat (m-1)=Bc-2)
    (parentSpan:Bp≤Bc-2)
    (ownsA ownsB grant:Int → Prop)
    (L:Nat)
    (loB hiB guide:Fin (TexEpochRecordGuideSize hGuide*TexFixedArithFullB p b0) → Bool)
    (low homeA stop:Fin (TexActualSuccessShiftA p a) → Bool)
    (homeB:Fin (TexEpochRecordGuideSize hGuide*(8*(2*(p*(4*(4*(4*(4*(2*b0))))))))) → Bool)
    (u:Nat)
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
    (workHighExact:∀ w,workHigh w=rulerHighBit (unitRulerBits (texFixedSecondARead ha hA hp
      (stationarySlotOld (by decide : 0<2) w))))
    (unit:OriginalPaperPreWorkProgram 2 W.lanes (TexUnitMountedControl uUnit vUnit W.lanes g)
      (TexTwoTapeOriginalWord (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize hGuide*TexFixedArithFullB p b0)) (Fin g))
    (source:CommandSchedule (OriginalPaperParallelAction W.lanes (Fin g)))
    (coins:CoinTable)
    (epochStart price parentRow SB:Nat)
    (strict:e<s)
    (parentScale:L=2^s)
    (parent:Configuration Q (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize hGuide*TexFixedArithFullB p b0))
    (parentOrdinal parentCursor:Nat)
    (parentEntry:TexActualVirtualRecordMaterial W.lanes g)
    (eScale:e=texShortExponent s)
    (arityScale:2^u=arity s)
    (blocksScale:SB=W.blocks+15)
    (bLayout:Bc=Bp+Int.ofNat s+Int.ofNat (4*L+1+(W.blocks+2)*m))
    (origin:TrailingState 2 (OriginalPaperPreDriverPhase (TexUnitSplitControl Q uUnit vUnit W.lanes g))
      (TexTwoTapeOriginalWord (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize hGuide*TexFixedArithFullB p b0)) (OriginalPaperParallelAction W.lanes (Fin g)))
    (writesA writesB:Int → Prop)
    (insideParentA:∀ z,ownsA z → A1≤z ∧ z<A1+Int.ofNat (K*L))
    (insideParentB:∀ z,ownsB z → Bp≤z ∧ z<Bp+Int.ofNat (SB*L))
    (zeroCore:zero=lift (texActualR6ZeroModeMaterial q W))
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
    (maxAExact:maxA=A1+Int.ofNat (K*L)-1)
    (maxBExact:maxB=Bc-2)
    (frameWidth:L=2^u*m)
    (shortLo:Bp≤B0)
    (oldHomeExact:oldHome=texActualSelectedLateCodeThreeOldHomeReadMaterial h0 hc hb hB)
    (shortLoRead:∀ w,loB w=rulerLowBit (unitRulerBits (texFixedSecondBRead hb hp hB hd hr (stationarySlotOld gr w))))
    (shortHiRead:∀ w,hiB w=rulerHighBit (unitRulerBits (texFixedSecondBRead hb hp hB hd hr (stationarySlotOld gr w))))
    (homeBRead:∀ w,homeB (F.oldWord w)=guide w)
    (grantA:∀ z,writesA z → grant z)
    (grantB:∀ z,writesB z → grant z)
    (counterGrant:∀ z,writesB z → counterWrite z)
    (firstIndex:Nat) (firstPos:0<firstIndex) (firstBound:firstIndex≤2^u)
    (initial:TexActualLateFramePacketMaterial Q vUnit (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize hGuide*TexFixedArithFullB p b0) W.lanes g) :
    let A:=TexActualSuccessShiftA p a
    let B:=TexEpochRecordGuideSize hGuide*TexFixedArithFullB p b0
    let P:=texUnitSplitOriginalProgram S zero returned launch workHigh unit
    let Work:=texUnitOriginalRunWork (originalPaperPreDriver P) source coins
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
    let physicalChart:=TexActualLatePhysicalChartMaterial ha0 hN hw ha hA hp hg h0 hc hb hB hd hr
      (lift (texActualR6CoreModeMaterial q W 4 ⟨0,by change 0<10; decide⟩)) returned allocated
      A1 maxA Bp Bc B0 ALo s e K m u
    let X:=TexActualLateFramePacketMaterial Q vUnit A B W.lanes g
    let D:=TexActualCausalFrameSlotDatumMaterial (TrailingReport 2 (OriginalPaperParallelAction W.lanes (Fin g)) (Fin W.lanes → Fin g)) (Fin W.lanes → Fin g)
    let wrapped:=fun (x:X)=>texActualLateFramePacketWrapMaterial (u:=uUnit) x
    let I:=fun j (x:X)=>TexActualLateStationCausalInvariantMaterial (uUnit:=uUnit) source parentCursor parentOrdinal L m
      (firstIndex+j) (Bp+Int.ofNat s) pRead pMarked stationaryB recordLeft origin parentEntry fence physicalChart x
    let edge:=fun j (x y:X) (d:D)=>
      Work (d.prePaid+2+d.postPaid+d.childPaid) (wrapped x)=some (wrapped y,d.rows) ∧
      texActualVirtualRun source m (wrapped x).cursor x.logical=some (y.logical,d.reports) ∧
      texActualExpectedEvents source (wrapped x).cursor d.reports=some (texActualPhysicalEventTrace d.rows) ∧
      (∀ t≤d.prePaid+2+d.postPaid+d.childPaid,∀ z rs,Work t (wrapped x)=some (z,rs) → fence z) ∧
      TexActualCausalStrictSlotChildEvidenceMaterial P source coins read markedRead epochStart price e parentRow (2^u) (firstIndex+j)
        (wrapped x,x.logical) (wrapped y,y.logical) d ∧
      (∀ t<d.prePaid+2+d.postPaid+d.childPaid,∀ z rs,Work t (wrapped x)=some (z,rs) → ¬TexActualWrappedFrameAtReturned returned A1 Bp z) ∧
      (∀ i≤4*L,stationaryB ((wrapped y).work.tape (1,Bp+Int.ofNat s+Int.ofNat i))=
        stationaryB ((wrapped x).work.tape (1,Bp+Int.ofNat s+Int.ofNat i))) ∧
      (∀ i≤4*L,recordLeft (y.cfg.tapeB (Bp+Int.ofNat s+Int.ofNat i))=recordLeft (x.cfg.tapeB (Bp+Int.ofNat s+Int.ofNat i))) ∧
      d.prePaid+2+d.postPaid≤(5*K+150+6*(W.blocks+2)+56*W.lanes)*L
    let count:=2^u-firstIndex
    I 0 initial →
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
    ∃ (path:Nat → X) (data:Nat → D),
      path 0=initial ∧ I count (path count) ∧
      (∀ j<count,edge j (path j) (path (j+1)) (data j)) ∧
      clockSum (fun j=>(data j).prePaid+2+(data j).postPaid) count≤count*((5*K+150+6*(W.blocks+2)+56*W.lanes)*L) :=by
  intro A B P Work rawCodec U V token first last read markedRead recordLeft recordEnd permanentA stationaryB headerObserve fence word pRead pMarked physicalChart X D wrapped I edge count base parentInput ih
  have step (j:Nat)(hj:j<count)(x:X)(current:I j x):∃ y d,edge j x y d∧I (j+1) y:=by
    have jPos:0<firstIndex+j:=by omega
    have jLive:firstIndex+j<2^u:=by dsimp [count] at hj; omega
    have actual:=texActualSelectedLateZeroCausalInvariantStepMaterial
      W hk hg h0 hc hb hB hN hw ha hA hinner ha0 hp hd hh hr gr E filler F Fexact shortLoB shortHiB oldHome x.cfg
      Bp Bc B0 K m s room mp sp e ez scale align parentSpan ownsA ownsB grant L loB hiB guide low homeA stop homeB
      u (firstIndex+j) up width ALo span high separate putFirst putLater allocatedSeed allocated guides readFirst
      readLater counterWrite A1 maxA maxB guideFactor lowFactor homeAFactor homeBFactor slotWidth jPos jLive
      allocBase lowCanonical homeCanonical shortLoFactor shortHiFactor baseBefore lift S zero nonzero covered
      paintNonzero paintRows maxBound zeroEntry returned peek retAway peekAway returnedCore liftInj nonreturn
      resumeFor resumeCode3 retRow peekRow launch workHigh workHighExact unit x.ctrl source coins x.ordinal x.coin x.cursor x.latch
      epochStart price parentRow SB strict parentScale parent parentOrdinal parentCursor parentEntry x.logical eScale
      arityScale blocksScale bLayout origin writesA writesB insideParentA insideParentB zeroCore headerBelow fit
      preRest nonzero2 nonzero4 nonreturn2 nonreturn4 covered2 covered4 maxAExact maxBExact frameWidth shortLo
      oldHomeExact shortLoRead shortHiRead homeBRead grantA grantB counterGrant
      current parentInput ih
    obtain ⟨y,d,work,virtual,events,allFence,evidence,proper,stationKeep,leftKeep,bill,nextInv⟩:=actual
    have indexEq:firstIndex+j+1=firstIndex+(j+1):=by omega
    rw [indexEq] at nextInv
    exact ⟨y,d,⟨work,virtual,events,allFence,evidence,proper,stationKeep,leftKeep,bill⟩,nextInv⟩
  let fill:D:=⟨0,0,0,[],[],.leaf 0 0⟩
  obtain ⟨path,data,originPath,final,edges⟩:=texActualCausalReachedSlotPathMaterial count initial fill I edge base
    (fun j hj x h=>step j hj x h) count le_rfl
  let paid:=fun j=>(data j).prePaid+2+(data j).postPaid
  let tariff:=(5*K+150+6*(W.blocks+2)+56*W.lanes)*L
  have bound (n:Nat)(hn:n≤count):clockSum paid n≤n*tariff:=by
    induction n with
    | zero => simp only [clockSum,Nat.zero_mul]; exact Nat.le_refl 0
    | succ n ih =>
      have h:=ih (by omega)
      have b:paid n≤tariff:=(edges n (by omega)).2.2.2.2.2.2.2.2
      rw [clockSum,Nat.succ_mul]
      omega
  exact ⟨path,data,originPath,final,edges,bound count le_rfl⟩
end TwoTapes.Physical.Preparation
