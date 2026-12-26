module
public import WindowTexActualSelectedCompleteFixedFirstLiveDriverSeedMaterial
public import WindowTexActualSelectedCompleteFixedFirstReferenceShelfAtCostMaterial
public import WindowTexActualSelectedCompleteFixedFirstLiveHistoryAtCostMaterial
public import WindowTexActualSelectedCompleteFixedFirstPhysicalEdgeAtCostMaterial
public import WindowTexActualSelectedCompleteFixedFirstDecisionSlicesTimelineRawOutputMaterial
public import WindowTexActualMeasuredMovingSignedPredictionMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback
open TwoTapes.TrailingInput TwoTapes.StagedDecoder TwoTapes.Schedule

theorem texActualSelectedCompleteFixedFirstLiveDriverSeedFromTimelineMaterial {k g K:Nat}
    (X:TexActualFiniteSelectedRootPhysicalAlphabetChoiceMaterial k g) (hk:0<k)
    (source:CommandSchedule (OriginalPaperParallelAction k (Fin g))) (coins:CoinTable)
    (s epochStart parentRow startupConstant:Nat) (positive:0<s) (room:8≤K) (A1 Bp:Int)
    (parentEntry:TexActualVirtualRecordMaterial k g) (parentOrdinal coin parentCursor:Nat)
    (latch:Option (LatchedInput (OriginalPaperParallelAction k (Fin g))))
    (ownsA ownsB writesA writesB:Int→Prop):
    let a:=TexActualEpochBaseAMaterial X.C.perm X.C.guides
    let b0:=UnitRulerB X.base
    let A:=2*TexSelectedAllocatorFullA X.C.p a
    let B:=TexEpochRecordGuideSize X.C.h*TexFixedArithFullB X.C.p b0
    let W:=texActualSelectedEnlargedCompleteControllerWidthsMaterial k K
    let pos:=texActualRootSelectedEpochPositiveOpenBankMaterial X.A.ha0 X.A.hN X.A.hw X.A.ha X.A.hA X.C.pPositive
      X.B.h0 X.B.hc X.B.hb X.B.hB X.B.hd X.B.hh X.B.hr X.C.hPositive X.C.EP X.C.EG X.C.D X.C.E X.last
    let close:=texActualSelectedEpochPositiveCloseBankOnMasterMaterial X.A.ha0 X.A.hN X.A.hw X.A.ha X.A.hA X.C.pPositive
      X.basePositive X.B.h0 X.B.hc X.B.hb X.B.hB X.B.hd X.B.hh X.B.hr X.C.hPositive X.C.EP X.C.EG X.C.E
    let Q:=0+texActualR6CoreExtraMaterial W+texActualEpochGlobalExtraMaterial pos.count close.count+1
    let _S:=texActualSelectedCompleteFixedDecodedSentinelChoiceMaterial X hk K
    let _P:=texActualSelectedCompleteFixedDecodedProgramChoiceMaterial X hk K
    let gr:=texEpochRecordGuidePos X.C.hPositive
    let rawCodec:=packedUnaryCount (ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))
      (UnitRulerB (UnaryShortShelfB (ConsumedPackedB (TexFixedArithBase b0)))) X.A.ha X.B.hinner
      (fun _=>false) (fun _=>false) (fun _=>false)
    let rawBase:=texPreparedBankCountCodec X.A.hA X.C.pPositive X.B.hB X.C.pPositive X.B.hd X.B.hr rawCodec
    let U:=texActualOuterASelectedCountCodecMaterial (texOriginalActualOuterGuideCountCodec rawBase X.C.hPositive)
    let V:=texNestedChildRecordView X.C.pPositive (⟨fun d l=>(X.C.E d l).1,fun d l=>(X.C.E d l).2⟩ : TexStationaryRecordView X.C.p k g)
    let _read:=fun w l=>V.symbol (U.keepB w) l
    let _markedRead:=fun w l=>V.marked (U.keepB w) l
    let token:=fun w=>U.token (U.keepB w)
    let first:=fun w=>U.first (U.keepB w)
    let last:=fun w=>U.last (U.keepB w)
    let _recordLeft:=fun w:Fin B=>texEpochRecordLeftRead X.C.hPositive w
    let _recordEnd:=fun w:Fin B=>stationaryTaggedSlotLast (texHeaderBody X.B.hd (unitRulerOld X.B.hr (stationarySlotOld gr w)))
    let lift:=@texActualEpochSentinelOldModeMaterial (0+texActualR6CoreExtraMaterial W) pos.count close.count
    let _returned:=lift (texActualR6ReturnedModeMaterial 0 W)
    let zero:=lift (texActualR6ZeroModeMaterial 0 W)
    let zeroEntry:=lift (texActualR6PreparedModeMaterial 0 W)
    let workHigh:=fun w:Fin A=>rulerHighBit (unitRulerBits (texFixedSecondARead X.A.ha X.A.hA X.C.pPositive (stationarySlotOld (by decide:0<2) w)))
    let permanentA:=fun w:Option (TexTwoTapeOriginalWord A B)=>match w with
      | some (.inl x)=>some (texActualRootSelectedDeepAReadMaterial X.A.ha0 X.A.hN X.A.hw X.A.ha X.A.hA X.C.pPositive x)
      | _=>none
    let _stationaryB:=texActualSelectedStationaryEndpointObserveMaterial (a:=A) X.C.pPositive X.B.h0 X.B.hc X.B.hb X.B.hB X.B.hd X.B.hh X.B.hr X.C.hPositive
    let State:=TrailingState 2 (OriginalPaperPreDriverPhase (TexUnitSplitControl Q (10*B^5+1) 1 k g))
      (TexTwoTapeOriginalWord A B) (OriginalPaperParallelAction k (Fin g))
    let _Packet:=TexActualLateFramePacketMaterial Q 1 A B k g
    let Datum:=TexActualCausalFrameSlotDatumMaterial (TrailingReport 2 (OriginalPaperParallelAction k (Fin g)) (Fin k→Fin g)) (Fin k→Fin g)
    let L:=2^s
    let e:=texShortExponent s
    let m:=2^e
    let u:=texShortScale s
    let blocks:=k+10
    let SB:=blocks+15
    let _slots:=arity s
    let price:=texOriginalActualFixedGlobalPrice k K blocks startupConstant
    let _firstBill:=7*K+8*blocks+166+48*k+k*(7*K+190+2*(blocks+2)+2*k)
    let _movingBill:=8*blocks+3*K+122+k*(221+2*blocks+4*k)
    let _endingBill:=5*blocks+4*K+86+k*(102+3*K+2*k)
    let _lateBill:=5*K+150+6*(blocks+2)+56*k
    let _bill:=fun (d:Datum)=>d.prePaid+2+d.postPaid
    let _XState:=State×TexActualVirtualRecordMaterial k g
    let _B0:=Bp+Int.ofNat s+Int.ofNat (4*L+1+((blocks+1)*m-1))
    let Bc:=Bp+Int.ofNat s+Int.ofNat (4*L+1+(blocks+2)*m)
    let _ALo:=Bc-2-Int.ofNat (u-1)
    let _maxA:=A1+Int.ofNat (K*L)-1
    let _maxB:=Bc-2
    let hs:0<UnaryShortShelfB (ConsumedPackedB (TexFixedArithBase b0)):=Nat.mul_pos (Nat.mul_pos X.B.hb (by decide)) (by decide)
    let rawFull:=texActualSelectedFullStartupRawTable X.A.ha0 X.A.hN X.A.hw X.A.ha X.A.hA X.C.pPositive X.B.h0 X.B.hc X.B.hb X.C.pPositive
      X.B.hB X.B.hd X.B.hr hs X.B.hinner
      (texFixedActualOriginalPrepared116Material X.A.ha X.A.hA X.C.pPositive X.B.hb X.C.pPositive X.B.hB X.B.hd X.B.hr hs X.B.hinner) blocks K
    let _oldFull:=texActualSelectedOuterStartupTable X.C.hPositive rawFull
    let _allocatorStop:=texActualSelectedCompleteFixedAllocatorStopChoiceMaterial k K
    ∀ (parent:Configuration Q A B),
    TexActualRecursiveFrameInputMaterial zero zeroEntry workHigh token first last U V source epochStart parentRow s K SB
      A1 Bp parent parentEntry parentOrdinal parentCursor ownsA ownsB writesA writesB →
    (∀ z,ownsA z→A1≤z∧z<A1+Int.ofNat (K*L)) →
    (∀ z,ownsB z→Bp≤z∧z<Bp+Int.ofNat (SB*L)) →
    (4*(k+10)+2*K+115≤startupConstant) →
    TexActualSelectedCompleteFixedFirstDecisionSlicesTimelineRawOutputMaterial (K:=K) X hk source coins s epochStart parentRow price positive room
      A1 Bp parentEntry parentOrdinal coin parentCursor latch permanentA ownsA ownsB writesA writesB parent →
    TexActualSelectedCompleteFixedFirstLiveDriverSeedMaterial (K:=K) X hk source coins s epochStart parentRow startupConstant positive room
      A1 Bp parentEntry parentOrdinal coin parentCursor latch ownsA ownsB writesA writesB parent :=by
  intro a b0 A B W pos close Q S P gr rawCodec rawBase U V read markedRead token first last recordLeft recordEnd lift returned zero zeroEntry workHigh permanentA stationaryB
    State Packet Datum L e m u blocks SB slots price firstBill movingBill endingBill lateBill bill XState B0 Bc ALo maxA maxB hs rawFull oldFull allocatorStop
    parent input insideA insideB startupRoom actual
  let start:=texActualNonrootPhysicalWrap (u:=10*B^5+1) parent (0:Fin 1) parentOrdinal coin parentCursor latch
  let seed:=texActualSelectedFullStartupOuterSeed blocks K (phaseSpliceView (0:Fin 116) parent)
  unfold TexActualSelectedCompleteFixedFirstDecisionSlicesTimelineRawOutputMaterial at actual
  let pack:=Classical.choose actual
  have picked:=Classical.choose_spec actual
  let cost:=Classical.choose picked
  have fields:=Classical.choose_spec picked
  have chosen:=fields.1
  have dChart:=fields.2.1
  have binding:=fields.2.2.1
  have navChart:=fields.2.2.2.1
  have rightTag:=fields.2.2.2.2.1
  have acquired:=fields.2.2.2.2.2.1
  have localRun:=fields.2.2.2.2.2.2.1
  have rawEvidence:=fields.2.2.2.2.2.2.2.1
  have timeline:=fields.2.2.2.2.2.2.2.2
  have shelfEvidence:=timeline.1
  have resetMode:=timeline.2.1
  have cueClock:=timeline.2.2.1
  have resetEq:=timeline.2.2.2.1
  have rawHold:=timeline.2.2.2.2.2.1
  have stop:=timeline.2.2.2.2.2.2.1
  have ingressDate:=timeline.2.2.2.2.2.2.2.1
  have resetDate:=timeline.2.2.2.2.2.2.2.2.1
  let observed:=Classical.choose stop
  have observedFields:=Classical.choose_spec stop
  have firstOld:=observedFields.1
  have hitOld:=observedFields.2.1
  have startupDate:=observedFields.2.2.1
  have reachedEq:=observedFields.2.2.2.1
  have modeEq:pack.reset.state=lift (texActualR6Cue79ReturnModeMaterial 0 W hk 0):=resetMode
  have reachedAt:=reachedEq.trans (congrArg (run S parent) startupDate)
  have edge:=texActualSelectedCompleteFixedFirstPhysicalEdgeAtCostMaterial X hk source coins s epochStart parentRow price startupConstant positive room A1 Bp
    parentEntry parentOrdinal parentCursor ownsA ownsB writesA writesB start pack parent coin latch cost localRun rfl input observed firstOld hitOld
    startupDate ingressDate reachedAt rawHold acquired binding modeEq cueClock resetDate resetEq insideA insideB startupRoom
  have history:=texActualSelectedCompleteFixedFirstLiveHistoryAtCostMaterial X hk source coins s epochStart parentRow price positive room A1 Bp
    parentEntry parentOrdinal parentCursor ownsA ownsB writesA writesB start pack parent coin latch cost chosen rfl input observed firstOld hitOld
    binding dChart (fun j hj t ht=>(navChart j hj t ht).1) rightTag rawEvidence
  let Dp:=Bp+Int.ofNat s
  let W0:=Dp+Int.ofNat (4*L+1)
  let H:=W0+Int.ofNat (6*m)
  let lanePaid:=texActualLaneClockMaterial cost (k-1+1)+((4*L+1)+(m+m)+(K*m+1))
  let ready:=run S pack.cue lanePaid
  let pPaid:=(5*m+1)+1+((Bc-1)-H).toNat+1+1
  let rPaid:=((Bc-2)-H).toNat+1+1
  let readyPaid:=pPaid+3*m+(4*m+2+4*m+1)+rPaid
  let d:=((Bc-1)-H).toNat+1+(1+((Bc-1)-1-ALo).toNat+1)+u
  let decisionPaid:=1+d+rPaid
  let firstCfg:=run S ready (readyPaid+decisionPaid)
  let qAt:=fun l:Fin k=>(Int.ofNat (2*L)+pack.logicalOut.head l-parentEntry.head l).toNat
  let sign:=fun l=>texActualInitialLaneReverseMaterial L (qAt l)
  let used:=fun l=>texActualInitialLaneUsedMaterial L (qAt l)
  let trail:=fun l=>texActualInitialLaneTrailingAtMaterial Dp m L (qAt l)
  have shelf:=texActualSelectedCompleteFixedFirstReferenceShelfAtCostMaterial X hk source coins s epochStart parentRow price positive room A1 Bp
    parentEntry parentOrdinal parentCursor ownsA ownsB writesA writesB start pack parent coin latch cost chosen rfl input observed firstOld hitOld binding shelfEvidence
  let datum:=Classical.choose edge
  have edgeFields:=Classical.choose_spec edge
  obtain ⟨reports,virtual,_,_,_⟩:=pack.virtualExit
  have radius:∀ l,parentEntry.head l-Int.ofNat m≤pack.logicalOut.head l∧pack.logicalOut.head l≤parentEntry.head l+Int.ofNat m:=
    (texActualVirtualRunLengthAndHeadEnvelope source m parentCursor parentEntry pack.logicalOut reports virtual).2
  have mLe:m≤L:=Nat.pow_le_pow_right (by decide:0<2) (Nat.sub_le _ _)
  have signed:=texActualInitialMeasuredSignedDisplacementMaterial source parentCursor L m mLe parentEntry pack.logicalOut reports virtual
  have usedBound:∀l,used l≤m:=signed.1
  have virt:pack.virt=(0:Fin 1):=Subsingleton.elim _ _
  let oldWrap:State:=texActualNonrootPhysicalWrap (u:=10*B^5+1) firstCfg pack.virt pack.ord pack.co pack.cur pack.lat
  let newWrap:State:=texActualNonrootPhysicalWrap (u:=10*B^5+1) firstCfg (0:Fin 1) (parentOrdinal+m) pack.co (parentCursor+m) pack.lat
  have fieldsEq : ((pack.virt,pack.ord,pack.cur):Fin 1×Nat×Nat)=((0:Fin 1),parentOrdinal+m,parentCursor+m):=
    Prod.ext virt (Prod.ext pack.ordEq pack.curEq)
  have wrapEq:oldWrap=newWrap:=by
    change texActualNonrootPhysicalWrap (u:=10*B^5+1) firstCfg pack.virt pack.ord pack.co pack.cur pack.lat=
      texActualNonrootPhysicalWrap (u:=10*B^5+1) firstCfg (0:Fin 1) (parentOrdinal+m) pack.co (parentCursor+m) pack.lat
    exact congrArg
      (fun fields:Fin 1×Nat×Nat=>(texActualNonrootPhysicalWrap (u:=10*B^5+1) firstCfg fields.1 fields.2.1 pack.co fields.2.2 pack.lat:State))
      fieldsEq
  let headerObserve:=fun w:Option (TexTwoTapeOriginalWord A B)=>match w with
    | some (.inr y)=>some (token y,first y,last y)
    | _=>none
  let fence:=fun z:State=>
    ((ownsA (z.work.header.heads 0)∧ownsB (z.work.header.heads 1))∧
      A1≤z.work.header.heads 0∧z.work.header.heads 0<A1+Int.ofNat (K*L)∧
      Bp≤z.work.header.heads 1∧z.work.header.heads 1<Bp+Int.ofNat (SB*L))∧
    (∀ i<s,headerObserve (z.work.tape (1,Bp+Int.ofNat i))=headerObserve (start.work.tape (1,Bp+Int.ofNat i)))∧
    (∀ j0,permanentA (z.work.tape (0,j0))=permanentA (start.work.tape (0,j0)))
  let EdgeAt (y:State):Prop:=TexActualCausalParentPhysicalEdgeMaterial P source coins stationaryB Dp L fence
    (TexActualWrappedFrameAtReturned returned A1 Bp) read markedRead epochStart price e parentRow slots 0 (start,parentEntry) (y,pack.logicalOut) datum
  have oldEdge:EdgeAt oldWrap:=edgeFields.1
  have newEdge:EdgeAt newWrap:=Eq.mp (congrArg EdgeAt wrapEq) oldEdge
  have hEdge:=edgeFields.1
  have sourceFence:=hEdge.2.2.2.1 _ le_rfl _ _ hEdge.1
  have oldFence:fence oldWrap:=sourceFence
  have newFence:fence newWrap:=Eq.mp (congrArg fence wrapEq) oldFence
  have headerLast(i:Nat)(hi:i<s):(texChildHeaderPackedWriter X.B.hd).last
      (unitRulerOld X.B.hr (stationarySlotOld gr (firstCfg.tapeB (Bp+Int.ofNat i))))=decide (i+1=s):=by
    have held:=sourceFence.2.1 i hi
    change some (token (firstCfg.tapeB (Bp+Int.ofNat i)),first (firstCfg.tapeB (Bp+Int.ofNat i)),last (firstCfg.tapeB (Bp+Int.ofNat i)))=
      some (token (parent.tapeB (Bp+Int.ofNat i)),first (parent.tapeB (Bp+Int.ofNat i)),last (parent.tapeB (Bp+Int.ofNat i))) at held
    have lastEq:=congrArg (fun v:Bool×Bool×Bool=>v.2.2) (Option.some.inj held)
    have initial: last (parent.tapeB (Bp+Int.ofNat i))=decide (i+1=s):=(input.2.1.header i hi).2.2
    have factor: last (firstCfg.tapeB (Bp+Int.ofNat i))=
        (texChildHeaderPackedWriter X.B.hd).last (unitRulerOld X.B.hr (stationarySlotOld gr (firstCfg.tapeB (Bp+Int.ofNat i)))):=
      (texActualSelectedFullReaderColumnMaterial X.A.hA X.C.pPositive X.B.hB X.C.pPositive X.B.hd X.B.hr X.C.hPositive rawCodec X.C.E
        (firstCfg.tapeB (Bp+Int.ofNat i)) (⟨0,hk⟩:Fin k)).2.2.2.2
    exact factor.symm.trans (lastEq.trans initial)
  have bcEq:Bc=W0+Int.ofNat ((k+10+2)*m):=by
    change Dp+Int.ofNat (4*L+1+(k+10+2)*m)=Dp+Int.ofNat (4*L+1)+Int.ofNat ((k+10+2)*m)
    calc
      _=Dp+(Int.ofNat (4*L+1)+Int.ofNat ((k+10+2)*m)):=congrArg (fun z:Int=>Dp+z) (Int.ofNat_add_ofNat _ _).symm
      _=_:=(Int.add_assoc _ _ _).symm
  have b0Eq:B0=W0+Int.ofNat ((k+10+1)*m-1):=by
    change Dp+Int.ofNat (4*L+1+((k+10+1)*m-1))=Dp+Int.ofNat (4*L+1)+Int.ofNat ((k+10+1)*m-1)
    calc
      _=Dp+(Int.ofNat (4*L+1)+Int.ofNat ((k+10+1)*m-1)):=congrArg (fun z:Int=>Dp+z) (Int.ofNat_add_ofNat _ _).symm
      _=_:=(Int.add_assoc _ _ _).symm
  have live:1<2^u:=by
    have up:0<u:=by change 0<min s (2+s.log2/5); exact Nat.lt_min.mpr ⟨positive,by omega⟩
    have h:=Nat.pow_le_pow_right (by decide:0<2) (show 1≤u from up)
    have bound:2≤2^u:=by simpa only [Nat.pow_one] using h
    omega
  unfold TexActualSelectedCompleteFixedFirstLiveDriverSeedMaterial
  refine ⟨observed,firstCfg,pack.co,pack.lat,pack.logicalOut,sign,used,trail,datum,firstOld,hitOld,?_,?_,radius,usedBound,?_,signed.2,headerLast,shelf,?_⟩
  · exact newEdge
  · exact edgeFields.2.2.2.2.2.1
  · exact edgeFields.2.2.2.2.2.2
  · unfold TexActualSelectedCompleteFixedMovingLiveRelationMaterial
    refine ⟨by decide,live,?_,?_,?_⟩
    · exact newFence
    · exact ⟨reports,by rw [Nat.one_mul]; exact virtual⟩
    · refine ⟨firstCfg,pack.co,pack.lat,?_,?_⟩
      · simp only [Nat.one_mul]
      · let HistAt (geo:Int×Int):Prop:=TexActualMovingLiveHistoryFullReferenceMaterial X.A.ha0 X.C.pPositive X.A.hN X.A.hw X.A.ha X.A.hA
          X.B.h0 X.B.hc X.B.hb X.B.hB X.B.hd X.B.hh X.B.hr X.C.hPositive X.C.D X.C.E X.blank
          (lift (if 1+1=2^u then texActualR6MovingIncomingModeMaterial 0 W else texActualR6MovingSaverModeMaterial 0 W))
          A1 Bp Dp W0 geo.1 geo.2 (geo.1-2-Int.ofNat (u-1)) K L m u e 0 parentEntry pack.logicalOut pack.logicalOut.head sign used trail
          (run oldFull seed observed).tapeA firstCfg.tapeB firstCfg
        have oldHist:HistAt (Bc,B0):=history
        have newHist:HistAt (W0+Int.ofNat ((k+10+2)*m),W0+Int.ofNat ((k+10+1)*m-1)):=
          Eq.mp (congrArg HistAt (Prod.ext bcEq b0Eq)) oldHist
        exact newHist

end TwoTapes.Physical.Preparation
