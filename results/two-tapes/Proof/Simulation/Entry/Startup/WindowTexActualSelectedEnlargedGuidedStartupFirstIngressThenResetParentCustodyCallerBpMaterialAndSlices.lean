module
public import WindowTexActualSelectedEnlargedGuidedStartupFirstIngressThenResetParentEnrichedIHCallerBpMaterialAndSlices
public import WindowTexActualR6EpochSentinelFirstIngressAtReachedMaterial
public import WindowTexActualEnlargedFirstParentRecordChartThroughResetMaterial
public import WindowTexActualCleanParentHeaderAndBpGuideAfterResetMaterial
public import WindowTexActualCleanParentRecordEndAfterResetMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback
open TwoTapes.TrailingInput TwoTapes.StagedDecoder TwoTapes.Schedule

/-- Actual acquired selected same-P first local ingress, one strict
child and reset has true persistent raw right Bp bit at Bc−1.
Read the same local measured caller bit and transport via genuine
mounted child tape equality and actual strict return/reset exterior
for every cell below Bc. No assumption caller code implies Bp. -/
theorem texActualSelectedEnlargedGuidedStartupFirstIngressThenResetParentCustodyCallerBpMaterialAndSlices
    {q a b p h g k blocks K movingCopy movingFit movingShift movingWrite allLanes opening closing : Nat}{OA : Type}
    (hg : 0<h) (ha0 : 0<a) (hN : 0<ConsumedPackedB a) (hw : 0<UnitRulerB (ConsumedPackedB a))
    (ha : 0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))
    (hA : 0<ConsumedPackedA (ConsumedPackedA (UnitRulerB (ConsumedPackedB a))))
    (h0 : 0<2*b) (hc : 0<TexFixedArithBase b) (hb : 0<ConsumedPackedB (TexFixedArithBase b))
    (hp : 0<p) (hB : 0<TexFixedArithRaw b)
    (hd : 0<2*(p*(UnitRulerB (TexFixedArithRaw b))))
    (hh : 0<UnitRulerB (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (hs : 0<UnaryShortShelfB (ConsumedPackedB (TexFixedArithBase b)))
    (hinner : 0<UnitRulerB (UnaryShortShelfB (ConsumedPackedB (TexFixedArithBase b))))
    (mirrorCodec : (Fin (k+1) → Bool)≃Fin h)
    (enc : Fin p≃(Fin k → Fin g×Bool)) (kPos : 0<k) (Kroom : 8≤K)
    (source : CommandSchedule (OriginalPaperParallelAction k (Fin g))) (coins : CoinTable)
    (s epochStart row price : Nat) (positive : 0<s)
    (A1 Bparent : Int) (logical : TexActualVirtualRecordMaterial k g)
    (ordinal coin cursor : Nat) (latch : Option (LatchedInput (OriginalPaperParallelAction k (Fin g))))
    (ownsA ownsB writesA writesB scratchA scratchB countLease stripeLease shelfLease arithB navA writeGuide : Int → Prop) :
    let ingress:=texActualR6FirstDirectIngressModeCountMaterial k
    let W:=texActualR6EnlargedSelectedStartupWidthsMaterial blocks K k movingCopy movingFit movingShift movingWrite allLanes ingress
    let E:=texActualEpochGlobalExtraMaterial opening closing
    let A:=2*TexSelectedAllocatorFullA p a
    let D:=TexEpochRecordGuideSize h*TexFixedArithFullB p b
    let Q:=q+texActualR6CoreExtraMaterial W+E+1
    let rawFull:=texActualSelectedFullStartupRawTable ha0 hN hw ha hA hp h0 hc hb hp hB hd hr hs hinner
      (texFixedActualOriginalPrepared116Material ha hA hp hb hp hB hd hr hs hinner) blocks K
    let oldFull:=texActualSelectedOuterStartupTable hg rawFull
    let full:=texActualR6EnlargedCleanGuidedFullStartupMaterial mirrorCodec hg blocks rawFull
      (fun w : Fin A=>rulerLowBit (unitRulerBits (texFixedSecondARead ha hA hp (stationarySlotOld (by decide : 0<2) w))))
    let allocatorStop:=texActualR6EnlargedSelectedStartupStopMaterial blocks K k movingCopy movingFit movingShift movingWrite allLanes ingress
    let home:=texActualSelectedStartupHomeMaterial ha0 hN hw ha hA hp
    let low:=texActualSelectedStartupSlotLowMaterial hN hw ha hA hp
    let high:=fun w : Fin A=>rulerHighBit (unitRulerBits (texFixedSecondARead ha hA hp (stationarySlotOld (by decide : 0<2) w)))
    let oldA:=texActualParkedASeekMaterial (b:=D) (fun w : Fin A=>home (stationarySlotOld (by decide : 0<2) w)) .reverse
    let gr:=texEpochRecordGuidePos hg
    let highB:=fun w : Fin D=>rulerHighBit (unitRulerBits (texFixedSecondBRead hb hp hB hd hr (stationarySlotOld gr w)))
    let H:=texRefinedActualPostAllocatorRightCornerTable (a:=A) highB
    let longLo:=fun w : Fin A=>rulerLowBit (unitRulerBits (texPreparedChildRawA hA hp (stationarySlotOld (by decide : 0<2) w)))
    let longHi:=fun w : Fin A=>rulerHighBit (unitRulerBits (texPreparedChildRawA hA hp (stationarySlotOld (by decide : 0<2) w)))
    let shortLo:=fun w : Fin A=>rulerLowBit (unitRulerBits (texFixedSecondARead ha hA hp (stationarySlotOld (by decide : 0<2) w)))
    let shortHi:=high
    let B:=texRefinedActualReverseTwoSidedBpBank hg h0 hc hb hp hB hd hr blocks longLo longHi shortLo shortHi
    let raw:=packedUnaryCount (ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))
      (UnitRulerB (UnaryShortShelfB (ConsumedPackedB (TexFixedArithBase b)))) ha hinner
      (fun _=>false) (fun _=>false) (fun _=>false)
    let base:=texPreparedBankCountCodec hA hp hB hp hd hr raw
    let U:=texActualOuterASelectedCountCodecMaterial (texOriginalActualOuterGuideCountCodec base hg)
    let V:=texNestedChildRecordView hp
      (⟨fun d l=>(enc d l).1,fun d l=>(enc d l).2⟩ : TexStationaryRecordView p k g)
    let read:=fun w l=>V.symbol (U.keepB w) l
    let marked:=fun w l=>V.marked (U.keepB w) l
    let token:=fun w=>U.token (U.keepB w)
    let first:=fun w=>U.first (U.keepB w)
    let last:=fun w=>U.last (U.keepB w)
    let put:=texActualSharedUnitPutMaterial hp hd hh hr gr enc
    let stationaryB:=texActualSelectedStationaryEndpointObserveMaterial (a:=A) hp h0 hc hb hB hd hh hr hg
    let recordLeft:=texEpochRecordLeftRead hg
    ∀ (old : Table q A D)
      (restDirect rest : Fin (texActualR6CoreExtraMaterial W) → Fin A → Fin D → Instruction (q+texActualR6CoreExtraMaterial W) A D)
      (next : Fin (texActualR6CoreRangeWidthMaterial W 6)) (movingEntry : Fin W.movingCopy)
      (T : TexActualEpochGlobalPhaseTablesMaterial A D opening closing)
      (rootEntry : Fin (q+texActualR6CoreExtraMaterial W))
      (blank : Fin g) (blankWord : Fin D)
      (permanentA : Option (TexTwoTapeOriginalWord A D) → OA)
      (c : Configuration Q A D),
    let width : texActualR6CoreRangeWidthMaterial W 14=texActualR6FirstDirectIngressModeCountMaterial k :=rfl
    let C:=texActualSelectedCleanFirstDirectConcreteBanksMaterial hp hN hw ha hA h0 hc hb hB hd hh hr hg kPos mirrorCodec enc
    let ingressEntry:=texActualR6FirstIngressEntryMaterial W width
    let suffix:=texActualR6FirstIngressSuffixMaterial W width C rest
    let unit:=texActualEpochFixedUnitBankMaterial (a:=A) blank read put
    let launch:=texActualEpochFixedUnitLaunchMaterial blankWord
    let resetPut:=texActualFirstReturnRepaintPutMaterial (r:=p) (a:=a) ha0 hN hw ha hA hp
    let bBits:=texActualFirstReturnSelectedBShortBitsMaterial (p:=p) (b:=b) (g:=h) hb hp hB hd hr hg
    let loB:=fun w : Fin D=>rulerLowBit (bBits w)
    let hiB:=fun w : Fin D=>rulerHighBit (bBits w)
    let aBits:=texActualFirstReturnSelectedANavBitsMaterial (r:=p) (a:=a) hN hw ha hA hp
    let lowA:=fun w : Fin A=>rulerLowBit (aBits w)
    let highA:=fun w : Fin A=>rulerHighBit (aBits w)
    let originA:=fun w : Fin A=>texSelectedAllocatorRawOrigin ha0
      (texActualFirstReturnSelectedANavWordMaterial (r:=p) (a:=a) hN hw ha hA hp w)
    let edgeA:=fun w : Fin A=>stationarySlotPayload (p:=2) (h:=TexSelectedAllocatorFullA p a) (by decide) w
    let repaintStart:=texActualR6FirstResetEmbedIndexMaterial W 0
    let direct:=texActualR6FirstResetDirectMaterial W resetPut loB hiB lowA next restDirect
    let core:=texActualR6CoreDispatchedRowsMaterial W gr hd hr old full allocatorStop oldA H B ingressEntry direct suffix repaintStart movingEntry
    let lift:=@texActualEpochSentinelOldModeMaterial (q+texActualR6CoreExtraMaterial W) opening closing
    let zero:=lift (texActualR6ZeroModeMaterial q W)
    let returned:=lift (texActualR6ReturnedModeMaterial q W)
    let entry:=lift (texActualR6PreparedModeMaterial q W)
    let code:=@texActualLaneGuideCallerCode (TexEpochRecordGuideSize h)
      (TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw b))))) gr
    let prod:=texActualR6StartupSentinelProducerEpochMaterial q opening closing W allocatorStop
    let live:=texActualR6StartupSentinelHomeEpochMaterial q opening closing W 0
    let done:=texActualR6StartupSentinelHomeEpochMaterial q opening closing W 1
    let S:=texActualEpochSentinelTableMaterial core code token T (texActualR6PeekModeMaterial q W)
      rootEntry (texActualR6ZeroModeMaterial q W) prod live done home low
    let P:=texUnitSplitOriginalProgram S zero returned launch high unit
    let R:=run S c
    let wrap (x : Configuration Q A D):=texActualNonrootPhysicalWrap (u:=10*D^5+1) x (0:Fin 1) ordinal coin cursor latch
    let L:=2^s
    let e:=texShortExponent s
    let m:=2^e
    let SB:=blocks+15
    let B0:=Bparent+Int.ofNat s+Int.ofNat (4*L+1+((blocks+1)*m-1))
    let Bc:=Bparent+Int.ofNat s+Int.ofNat (4*L+1+(blocks+2)*m)
    let readEnd:=fun w : Fin D=>stationaryTaggedSlotLast
      (unitRulerOld hd (unitRulerOld hh (unitRulerOld hr (stationarySlotOld gr w))))
    let u:=texShortScale s
    let Bp:=c.headB+Int.ofNat s
    let rawB0:=Bp+Int.ofNat (4*L+1+((blocks+1)*m-1))
    let rawBc:=Bp+Int.ofNat (4*L+1+(blocks+2)*m)
    let q50:=unaryCountCompleteAt s+L+L+L+L+1+2*s
    (∀ sz ix,sz<s → ∀ (aHome bHome:Int)(x:Configuration Q A D)(data:TexActualVirtualRecordMaterial k g)
      (ctrl:Fin 1)(ord co cur:Nat)(lat:Option (LatchedInput (OriginalPaperParallelAction k (Fin g)))),
      TexActualRecursiveFrameInputMaterial zero entry high token first last U V source epochStart ix sz K SB
        aHome bHome x data ord cur ownsA ownsB writesA writesB →
      (∀ i≤4*2^sz,readEnd (x.tapeB (bHome+Int.ofNat sz+Int.ofNat i))=(if i=4*2^sz then (1:Fin 2) else 0)) →
      (∀ i≤4*2^sz,recordLeft (x.tapeB (bHome+Int.ofNat sz+Int.ofNat i))=decide (i=0)) →
      TexActualRecursiveI4EndpointReceiptMaterial P source coins returned read marked token first last permanentA stationaryB recordLeft
        epochStart price ix sz K SB aHome bHome x data ctrl ord co cur lat ownsA ownsB) →
    TexActualRecursiveFrameInputMaterial zero entry high token first last U V source epochStart row s K SB
      A1 Bparent c logical ordinal cursor ownsA ownsB writesA writesB →
    (∀ i<L,ownsA (unaryCountAddress c.headA i) ∧ scratchA (unaryCountAddress c.headA i)) →
    (∀ i<L,ownsB (unaryCountAddress c.headB i) ∧ scratchB (unaryCountAddress c.headB i)) →
    (∀ i<s,countLease (unaryCountAddress c.headB i)) →
    (∀ i<L,stripeLease (unaryCountAddress c.headB i)) →
    (∀ i<s,shelfLease (unaryCountAddress c.headB i)) →
    (∀ i<s,scratchB (unaryCountAddress c.headB i)) →
    (∀ i≤4*L+1+((blocks+1)*m-1),ownsB (Bp+Int.ofNat i)) →
    (∀ i<m,ownsB (rawB0+Int.ofNat i) ∧ scratchB (rawB0+Int.ofNat i)) →
    (∀ i<u,arithB (texSelectedArithReverseAddress (rawBc-2) i)) →
    (∀ i<K*L,ownsA (c.headA+Int.ofNat i) ∧ navA (c.headA+Int.ofNat i)) →
    (s+4*L+1+(blocks+2)*m≤SB*L) →
    (∀ z,Bparent≤z → z≤rawBc-1 → writeGuide z) →
    ∃ firstPaid,q50<firstPaid ∧ firstPaid≤q50+literalScaleClock s (unaryHalvingDepth s)+2*s+1+
      extraTrimClock (s-(unaryHalvingDepth s)/5) ∧
    let startupLocalPaid:=(if e=0 then 0 else s+(s-e+s))+(1+(if e=0 then 0 else unaryCountCompleteAt e)+m+(m+m)+s)
    let startupCut:=firstPaid+startupLocalPaid+(4*(L+L)+1+(blocks+1)*(m+m)+m+m)
    let arithPaid:=if e=0 then 2+s else u+u
    ∃ allocPaid,0<allocPaid ∧ allocPaid≤(K+11)*L ∧
    let firstCut:=startupCut+arithPaid+allocPaid+1
    let homeLen:=K*L
    let cornerPaid:=(if K%2=0 then 1 else m)+1
    let cornerAt:=firstCut+(homeLen+cornerPaid)
    let stampedSeed:=texActualSelectedFullStartupOuterSeed blocks K (phaseSpliceView (0:Fin 116) c)
    let producer:=R firstCut
    let beforeBp:=R cornerAt
    let bpPaid:=1+((blocks+2)*(m+m)+4*(L+L))+(s+1)
    let preCut:=cornerAt+(bpPaid+1)
    let reached:=R preCut
    let stageCfg : Configuration 2 A D:=⟨0,reached.tapeA,reached.tapeB,reached.headA,reached.headB⟩
    let stageSeed:=phaseSpliceOldCfg (15+(11*k+1)) stageCfg
    let center:=fun _ : Fin k=>2*L
    let stageLen:=((Bc-2)-Bparent).toNat+1
    let stageCut:=(1+(4*m+2))+((4*m+1)+((Bc-2-Bparent).toNat+1+s))
    let n:=4*m+1
    let bill:=fun j : Fin k=>center j+1+4*m+n+n+(s+center j+2*m+1+s)
    let stagePaid:=stageLen+(stageCut+(List.ofFn bill).sum)
    let aTime:=((Bc-1)-(Bparent+Int.ofNat s)).toNat+1+1
    let pTime:=(s+1)+(e+(e+e))+s
    let localPaid:=if e=0 then aTime+11+2 else pTime+aTime+(e+(e+e)+2+e)+(n+(n+n+(e+e)))
    let stageOut:=run C.stage stageSeed stagePaid
    let localRun:=run (texActualR6FirstDirectFixedIngressTableMaterial C)
      (phaseSpliceOldCfg 13 (phaseSpliceOldCfg 35 (phaseSpliceOldCfg 3 stageSeed)))
    let cut:=stagePaid+1+localPaid
    let localEnd:=localRun cut
    let child:=R (preCut+cut)
    preCut≤(4*blocks+2*K+115)*L ∧
    reached.state=lift (texActualR6CoreModeMaterial q W 14 ingressEntry) ∧
    (∀ t≤preCut,texUnitOriginalRunWork (originalPaperPreDriver P) source coins t (wrap c)=
      some (wrap (R t),texTwoTapeOriginalQuietReports R cursor ordinal 0 t)) ∧
    (∀ t≤preCut,ownsA (R t).headA ∧ ownsB (R t).headB) ∧
    (∀ z,readEnd (reached.tapeB z)=readEnd (c.tapeB z)) ∧
    (∀ i<4*L+1,∀ j : Fin k,
      texActualSelectedRecordColumnMaterial hp hd hr hg enc (reached.tapeB (Bparent+Int.ofNat s+Int.ofNat i)) j=
        (logical.data j (logical.head j+Int.ofNat i-Int.ofNat (2*L)),decide (i=2*L))) ∧
    (∀ z,Bparent≤z → z≤Bc-1 → texRefinedActualFullBpRead hg h0 hc hb hp hB hd hr (reached.tapeB z)=
      (if z=Bparent ∨ z=Bc-1 then 1 else 0)) ∧
    (∀ i<s,let w:=reached.tapeB (Bparent+Int.ofNat i)
      let headWord:=unitRulerOld hr (stationarySlotOld gr w)
      texActualSharedUnitTokenMaterial hr gr w=true ∧
      rulerLowBit (texHeaderFlags hd headWord)=decide (i=0) ∧
      rulerHighBit (texHeaderFlags hd headWord)=decide (i+1=s)) ∧
    (∀ i<m,let w:=stationarySlotOld gr (reached.tapeB (B0+Int.ofNat i))
      rulerLowBit (unitRulerBits (texFixedSecondBRead hb hp hB hd hr w))=decide (i=0) ∧
      rulerHighBit (unitRulerBits (texFixedSecondBRead hb hp hB hd hr w))=decide (i+1=m)) ∧
    stageOut.headA=A1 ∧
    (∀ i<2^e,high (stageOut.tapeA (stageOut.headA+Int.ofNat i))=decide (i+1=2^e)) ∧
    (∀ z,stationarySlotOld gr (stageOut.tapeB z)=stationarySlotOld gr (reached.tapeB z)) ∧
    (∀ z,Bparent≤z → z≤Bc-2 → texEpochMirrorHighMarker mirrorCodec hg (stageOut.tapeB z)=false) ∧
    TexActualFirstIngressMeasuredOutcomeMaterial hp hA hd hr hg C stageSeed stagePaid localPaid e m Bc ownsA ownsB ∧
    (∀ i<4*m+1,∀ j : Fin k,
      texActualSelectedRecordColumnMaterial hp hd hr hg enc (localEnd.tapeB (Bc+Int.ofNat e+Int.ofNat i)) j=
        (logical.data j (logical.head j+Int.ofNat i-Int.ofNat (2*m)),decide (i=2*m))) ∧
    (∀ i≤4*m,recordLeft (localEnd.tapeB (Bc+Int.ofNat e+Int.ofNat i))=decide (i=0)) ∧
    (∀ z,z≠Bc-2 → stageOut.tapeB z=reached.tapeB z) ∧
    (∀ z,Bparent≤z → z≤Bc-2 → texEpochMirrorHighMarker mirrorCodec hg (reached.tapeB z)=decide (z=Bc-2)) ∧
    (∀ i<homeLen,stationarySlotPayload (by decide : 0<2) (reached.tapeA (producer.headA-Int.ofNat i))=
      if i=K*m-1 then (1:Fin 2) else 0) ∧
    (∀ j<2^u,∀ t<K*m,rulerHighBit (unitRulerBits (texSelectedAllocatorNavRead hN hw ha hA hp
      (stationarySlotOld (by decide : 0<2) (reached.tapeA (c.headA+Int.ofNat (j*(K*m)+t))))))=decide (t+1=K*m)) ∧
    (∀ z,c.headA≤z → z≤c.headA+Int.ofNat (K*L-1) →
      home (stationarySlotOld (by decide : 0<2) (reached.tapeA z))=decide (z=c.headA)) ∧
    (∀ z,stationarySlotOld (by decide : 0<2) (reached.tapeA z)=stationarySlotOld (by decide : 0<2)
      ((run oldFull stampedSeed (startupCut+arithPaid+allocPaid)).tapeA z)) ∧
    beforeBp.tapeB=(run full stampedSeed (startupCut+arithPaid+allocPaid)).tapeB ∧
    (∀ z,texActualBpIngressProtectedFieldsMaterial hg h0 hc hb hp hB hd hr (reached.tapeB z)=
      texActualBpIngressProtectedFieldsMaterial hg h0 hc hb hp hB hd hr (beforeBp.tapeB z)) ∧
    (∀ t<startupCut+arithPaid+allocPaid,(run oldFull stampedSeed t).state≠allocatorStop) ∧
    (run oldFull stampedSeed (startupCut+arithPaid+allocPaid)).state=allocatorStop ∧
    (∀ t≤cut,A1≤(localRun t).headA ∧ (localRun t).headA≤A1+Int.ofNat (4*m)) ∧
    (∀ t≤cut,∀ z,z<A1 ∨ A1+Int.ofNat (4*m)<z → (localRun t).tapeA z=reached.tapeA z) ∧
    ∃ (paid : Nat)(finish : Configuration Q A D)(virt : Fin 1)(ord co cur : Nat)
      (lat : Option (LatchedInput (OriginalPaperParallelAction k (Fin g))))
      (rows : List (TrailingReport 2 (OriginalPaperParallelAction k (Fin g)) (Fin k → Fin g)))
      (logicalOut : TexActualVirtualRecordMaterial k g)(tree : ClockTree),
      let retRun:=run S finish
      let resumed:=retRun 2
      let Reset:=run S resumed
      let offset:=if K%2=0 then m-1 else 0
      let resetPaid:=2+K*m+(K*m+(m-offset)+2)
      let out:=Reset resetPaid
      let afterWrap (x : Configuration Q A D):=texActualNonrootPhysicalWrap (u:=10*D^5+1) x virt ord co cur lat
      let reports:=rows++texTwoTapeOriginalQuietReports retRun cur ord 0 2++texTwoTapeOriginalQuietReports Reset cur ord 0 resetPaid
      let prefixRows:=texTwoTapeOriginalQuietReports (Cmd:=OriginalPaperParallelAction k (Fin g)) (Reply:=Fin k → Fin g) R cursor ordinal 0 (preCut+cut)
      (0<paid ∧ finish.state=returned ∧ finish.headA=A1 ∧ finish.headB=Bc ∧
      TexActualRelativeChildEvidenceMaterial P source coins read marked epochStart price e
        row (arity s) 0 paid finish rows ∧
      texActualTreeBegin tree=0 ∧ texActualTreeStop tree=paid ∧
      ClockTree.TexActualExponentCertificate source epochStart price e (row*arity s) tree ∧
      texUnitOriginalRunWork (originalPaperPreDriver P) source coins ((preCut+cut)+((paid+2)+resetPaid)) (wrap c)=
        some (afterWrap out,prefixRows++reports) ∧
      (∀ t≤(preCut+cut)+((paid+2)+resetPaid),∀ z rs,texUnitOriginalRunWork (originalPaperPreDriver P) source coins t (wrap c)=some (z,rs) →
        ownsA (z.work.header.heads 0) ∧ ownsB (z.work.header.heads 1)) ∧
      TexActualVirtualExitMaterial source m cursor (Bc+Int.ofNat e) read marked child out logical logicalOut reports ∧
      cur=cursor+m ∧ ord=ordinal+m ∧
      out.state=lift (texActualR6CoreModeMaterial q W 6 next) ∧ out.headA=A1 ∧ out.headB=Bc ∧
      resetPaid≤(2*K+5)*m ∧
      (∀ i<e,token (out.tapeB (Bc+Int.ofNat i))=true ∧
        first (out.tapeB (Bc+Int.ofNat i))=decide (i=0) ∧
        last (out.tapeB (Bc+Int.ofNat i))=decide (i+1=e)) ∧
      (e=0 → token (out.tapeB Bc)=false ∧ paid=13) ∧
      (∀ i<4*m+1,readEnd (out.tapeB (Bc+Int.ofNat e+Int.ofNat i))=(if i+1=4*m+1 then 1 else 0)) ∧
      (∀ i<K*m,let w:=out.tapeA (A1+Int.ofNat i)
        lowA w=decide (i=0) ∧ highA w=decide (i+1=K*m) ∧
        originA w=decide (i=0) ∧ edgeA w=(if i+1=K*m then 1 else 0)) ∧
      (∀ z,z<A1 ∨ A1+Int.ofNat (K*m)≤z → out.tapeA z=child.tapeA z) ∧
      (∀ z,z<Bc ∨ Bc+Int.ofNat (SB*m)≤z → out.tapeB z=child.tapeB z) ∧
      (∀ i≤4*m,recordLeft (out.tapeB (Bc+Int.ofNat e+Int.ofNat i))=decide (i=0)) ∧
      TexActualFirstAcquiredSlicesMaterial S P source coins read marked permanentA A1 Bc e K SB (preCut+cut) paid resetPaid
        c child finish (0:Fin 1) virt ordinal coin cursor ord co cur latch lat logical logicalOut rows ownsA ownsB) ∧
      (∀ z,z<Bc-1 → stationarySlotOld gr (out.tapeB z)=stationarySlotOld gr (reached.tapeB z)) ∧
      (∀ i<4*L+1,∀ j : Fin k,
        texActualSelectedRecordColumnMaterial hp hd hr hg enc (out.tapeB (Bparent+Int.ofNat s+Int.ofNat i)) j=
          (logical.data j (logical.head j+Int.ofNat i-Int.ofNat (2*L)),decide (i=2*L))) ∧
      (∀ z,Bparent≤z → z≤Bc-2 →
        decide (texRefinedActualFullBpRead hg h0 hc hb hp hB hd hr (out.tapeB z)=(1:Fin 2))=decide (z=Bparent)) ∧
      (∀ i<s,let w:=out.tapeB (Bparent+Int.ofNat i)
        let headWord:=unitRulerOld hr (stationarySlotOld gr w)
        texActualSharedUnitTokenMaterial hr gr w=true ∧
        rulerLowBit (texHeaderFlags hd headWord)=decide (i=0) ∧
        rulerHighBit (texHeaderFlags hd headWord)=decide (i+1=s)) ∧
      ((∀ i≤4*L,readEnd (c.tapeB (Bparent+Int.ofNat s+Int.ofNat i))=(if i=4*L then (1:Fin 2) else 0)) →
        ∀ i≤4*L,readEnd (out.tapeB (Bparent+Int.ofNat s+Int.ofNat i))=(if i=4*L then (1:Fin 2) else 0)) ∧
      (∀ z,Bparent≤z → z≤Bc-2 → texEpochMirrorHighMarker mirrorCodec hg (out.tapeB z)=false) ∧
      child.tapeA=localEnd.tapeA ∧ child.tapeB=localEnd.tapeB ∧
      (∀ z,z<Bc-1 → z≠Bc-2 → out.tapeB z=reached.tapeB z) ∧
      (∀ z,z<A1 ∨ A1+Int.ofNat (K*m)≤z → out.tapeA z=reached.tapeA z) ∧
      texRefinedActualFullBpRead hg h0 hc hb hp hB hd hr (out.tapeB (Bc-1))=1 := by
  intro ingress W E A D Q rawFull oldFull full allocatorStop home low high oldA gr highB H longLo longHi shortLo shortHi B raw base U V read marked token first last put stationaryB recordLeft
    old restDirect rest next movingEntry T rootEntry blank blankWord permanentA c width C ingressEntry suffix unit launch
    resetPut bBits loB hiB aBits lowA highA originA edgeA repaintStart direct core lift zero returned entry code prod live done S P R wrap L e m SB B0 Bc readEnd
    u Bp rawB0 rawBc q50 smaller input frameA frameB countGrant stripeGrant shelfGrant trimGrant corridor deposit author navGrant room guideGrant
  have measured:=texActualSelectedEnlargedGuidedStartupFirstIngressThenResetParentEnrichedIHCallerBpMaterialAndSlices (blocks:=blocks)
    hg ha0 hN hw ha hA h0 hc hb hp hB hd hh hr hs hinner mirrorCodec enc kPos Kroom source coins
    s epochStart row price positive A1 Bparent logical ordinal coin cursor latch
    ownsA ownsB writesA writesB scratchA scratchB countLease stripeLease shelfLease arithB navA writeGuide
    old restDirect rest next movingEntry T rootEntry blank blankWord permanentA c
    smaller input frameA frameB countGrant stripeGrant shelfGrant trimGrant corridor deposit author navGrant room guideGrant
  obtain ⟨firstPaid,late,firstBound,tail⟩:=measured
  refine ⟨firstPaid,late,firstBound,?_⟩
  intro startupLocalPaid startupCut arithPaid
  obtain ⟨allocPaid,allocPos,allocBound,allFields⟩:=tail
  refine ⟨allocPaid,allocPos,allocBound,?_⟩
  intro firstCut homeLen cornerPaid cornerAt stampedSeed producer beforeBp bpPaid preCut reached stageCfg stageSeed center stageLen stageCut n bill stagePaid
    aTime pTime localPaid stageOut localRun cut localEnd child
  obtain ⟨startupBound,hit,priorWork,visits,startupEnd,parentCols,guide,parentHeader,shortB,stageHead,choiceChart,stageRaw,
    stageMirror,outcome,childColumns,localRecordLeft,stageOther,beforeMarker,markerA,navHigh,navOrigin,rawA,beforeEq,held,firstOld,hitOld,localVisitsA,localExteriorA,callerBp,actualParent⟩:=allFields
  refine ⟨startupBound,hit,priorWork,visits,startupEnd,parentCols,guide,parentHeader,shortB,stageHead,choiceChart,stageRaw,
    stageMirror,outcome,childColumns,localRecordLeft,stageOther,beforeMarker,markerA,navHigh,navOrigin,rawA,beforeEq,held,firstOld,hitOld,localVisitsA,localExteriorA,?_⟩
  obtain ⟨paid,finish,virt,ord,co,cur,lat,rows,logicalOut,tree,parentFields⟩:=actualParent
  refine ⟨paid,finish,virt,ord,co,cur,lat,rows,logicalOut,tree,?_⟩
  intro retRun resumed Reset offset resetPaid out afterWrap reports prefixRows
  refine ⟨parentFields,?_⟩
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,exteriorA,exteriorB,_returnedLeft,_acquired⟩:=parentFields
  obtain ⟨early,_,_,_,_,_,_,_,_,branchExterior,_⟩:=outcome
  have cutPos : 0<cut :=
    (Nat.succ_pos stagePaid).trans_le (Nat.le_add_right (stagePaid+1) localPaid)
  have mounted:=texActualR6EpochSentinelFirstIngressAtReachedMaterial W gr hd hr old full allocatorStop oldA H B
    width C direct rest repaintStart movingEntry token T rootEntry home low c preCut cut cutPos hit early
  have sameA : child.tapeA=localEnd.tapeA :=
    congrArg (fun z : Configuration Q A D=>z.tapeA) (mounted.1 cut le_rfl)
  have sameB : child.tapeB=localEnd.tapeB :=
    congrArg (fun z : Configuration Q A D=>z.tapeB) (mounted.1 cut le_rfl)
  have resetExterior : ∀ z,z<Bc → out.tapeB z=child.tapeB z :=fun z hz=>exteriorB z (.inl hz)
  have mPos : 0<m :=Nat.two_pow_pos e
  obtain ⟨rawHeld,returnedCols⟩:=texActualEnlargedFirstParentRecordChartThroughResetMaterial (blocks:=blocks) hp hd hh hr hg enc logical
    Bparent Bc s L m mPos rfl reached.tapeB stageOut.tapeB localEnd.tapeB child.tapeB out.tapeB
    parentCols stageRaw branchExterior sameB resetExterior
  obtain ⟨guideAfter,headerAfter⟩:=texActualCleanParentHeaderAndBpGuideAfterResetMaterial (k:=blocks) hg h0 hc hb hp hB hd hr
    Bparent Bc s L m mPos rfl reached.tapeB out.tapeB guide parentHeader rawHeld
  refine ⟨rawHeld,returnedCols,guideAfter,headerAfter,?_,?_,sameA,sameB,?_,?_,?_⟩
  · intro originalEnd
    exact texActualCleanParentRecordEndAfterResetMaterial (k:=blocks) hd hh hr hg Bparent Bc s L m mPos rfl c.tapeB reached.tapeB out.tapeB
      originalEnd startupEnd rawHeld
  · intro z lo hi
    have beforeCode : z<Bc-1 :=by omega
    have beforeChild : z<Bc :=by omega
    have same : out.tapeB z=stageOut.tapeB z :=
      (resetExterior z beforeChild).trans ((congrFun sameB z).trans (branchExterior z beforeCode))
    rw [same]
    exact stageMirror z lo hi

  · intro z before noMirror
    have beforeChild : z<Bc :=by omega
    exact (resetExterior z beforeChild).trans ((congrFun sameB z).trans ((branchExterior z before).trans (stageOther z noMirror)))
  · intro z exterior
    have strictSlot : 4*m<K*m := by
      have h : 4<K := by omega
      exact Nat.mul_lt_mul_of_pos_right h mPos
    have castSlot : (Int.ofNat (4*m))<Int.ofNat (K*m) := Int.ofNat_lt.mpr strictSlot
    have outside : z<A1 ∨ A1+Int.ofNat (4*m)<z := by omega
    exact (exteriorA z exterior).trans ((congrFun sameA z).trans (localExteriorA cut le_rfl z outside))
  · rw [resetExterior (Bc-1) (sub_lt_self _ (by decide : (0:Int)<1)),sameB]
    exact callerBp

end TwoTapes.Physical.Preparation
