module
public import WindowTexActualSelectedFirstCueMeasuredDatumMaterial
public import WindowTexActualSelectedFirstCueCounterPacketBoundaryMaterial
public import WindowTexActualSelectedFirstCueCounterMountedBoundaryMaterial
public import WindowTexActualFirstAcquiredSlicesMaterial
public import WindowTexActualSelectedEnlargedGuidedStartupThroughFirstCue79GuideChartCallerBpMaterialAndSlices
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback
open TwoTapes.TrailingInput TwoTapes.StagedDecoder TwoTapes.Schedule

def TexActualSelectedFirstCueMeasuredTailMaterialAndSlices
    {q a b p h g k blocks K movingCopy movingFit movingShift movingWrite allLanes opening closing : Nat}{OA:Type}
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
    (enc : Fin p≃(Fin k → Fin g×Bool)) (kPos : 0<k) (_Kroom : 8≤K)
    (allLanesShape : allLanes=k*(315+2*k)+10) (_blocksRoom : 10≤blocks)
    (source : CommandSchedule (OriginalPaperParallelAction k (Fin g))) (coins : CoinTable)
    (s epochStart row price : Nat) (_positive : 0<s)
    (A1 Bparent : Int) (logical : TexActualVirtualRecordMaterial k g)
    (ordinal coin cursor : Nat) (latch : Option (LatchedInput (OriginalPaperParallelAction k (Fin g))))
    (ownsA ownsB writesA writesB : Int → Prop)
    (permanentA:Option (TexTwoTapeOriginalWord (2*TexSelectedAllocatorFullA p a) (TexEpochRecordGuideSize h*TexFixedArithFullB p b))→OA) :
    let ingress:=texActualR6FirstDirectIngressModeCountMaterial k
    let W:=texActualR6EnlargedSelectedStartupWidthsMaterial blocks K k movingCopy movingFit movingShift movingWrite allLanes ingress
    let E:=texActualEpochGlobalExtraMaterial opening closing
    let A:=2*TexSelectedAllocatorFullA p a
    let D:=TexEpochRecordGuideSize h*TexFixedArithFullB p b
    let Q:=q+texActualR6CoreExtraMaterial W+E+1
    ∀ (_c : Configuration Q A D) (_blank : Fin g)
      (_S : Table Q A D)
      (_P : OriginalPaperPreWorkProgram 2 k (TexUnitSplitControl Q (10*D^5+1) 1 k g)
        (TexTwoTapeOriginalWord A D) (Fin g)),
    TexActualFirstCueMeasuredDatumMaterial Q A D k g→Prop :=
  fun c blank S P datum =>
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
    let _gr:=texEpochRecordGuidePos hg
    let raw:=packedUnaryCount (ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))
      (UnitRulerB (UnaryShortShelfB (ConsumedPackedB (TexFixedArithBase b)))) ha hinner
      (fun _=>false) (fun _=>false) (fun _=>false)
    let base:=texPreparedBankCountCodec hA hp hB hp hd hr raw
    let U:=texActualOuterASelectedCountCodecMaterial (texOriginalActualOuterGuideCountCodec base hg)
    let V:=texNestedChildRecordView hp
      (⟨fun d l=>(enc d l).1,fun d l=>(enc d l).2⟩ : TexStationaryRecordView p k g)
    let read:=fun w l=>V.symbol (U.keepB w) l
    let marked:=fun w l=>V.marked (U.keepB w) l
    let recordLeft:=texEpochRecordLeftRead hg
    let hFirstWidth : 13≤W.epochAllLaneModes:=by change 13≤allLanes; rw [allLanesShape]; exact texActualFirstOrderAllLaneRoomMaterial k kPos
    let local79:=texActualFirstReturnSelectedCue79TableMaterial kPos mirrorCodec hg hp h0 hc hb hB hN hw ha hA hd hh hr enc
    let firstOrderEntry:=texActualR6FirstOrderEntryMaterial q W hFirstWidth
    let next:=texActualR6Cue79ReturnEmbedIndexMaterial W kPos 0
    let C:=texActualSelectedCleanFirstDirectConcreteBanksMaterial hp hN hw ha hA h0 hc hb hB hd hh hr hg kPos mirrorCodec enc
    let aBits:=texActualFirstReturnSelectedANavBitsMaterial (r:=p) (a:=a) hN hw ha hA hp
    let lowA:=fun w : Fin A=>rulerLowBit (aBits w)
    let highA:=fun w : Fin A=>rulerHighBit (aBits w)
    let originA:=fun w : Fin A=>texSelectedAllocatorRawOrigin ha0
      (texActualFirstReturnSelectedANavWordMaterial (r:=p) (a:=a) hN hw ha hA hp w)
    let edgeA:=fun w : Fin A=>stationarySlotPayload (p:=2) (h:=TexSelectedAllocatorFullA p a) (by decide) w
    let lift:=@texActualEpochSentinelOldModeMaterial (q+texActualR6CoreExtraMaterial W) opening closing
    let returned:=lift (texActualR6ReturnedModeMaterial q W)
    let R:=run S c
    let wrap (x : Configuration Q A D):=texActualNonrootPhysicalWrap (u:=10*D^5+1) x (0:Fin 1) ordinal coin cursor latch
    let L:=2^s
    let e:=texShortExponent s
    let m:=2^e
    let _B0:=Bparent+Int.ofNat s+Int.ofNat (4*L+1+((blocks+1)*m-1))
    let Bc:=Bparent+Int.ofNat s+Int.ofNat (4*L+1+(blocks+2)*m)
    let u:=texShortScale s
    let _q50:=unaryCountCompleteAt s+L+L+L+L+1+2*s
    let firstPaid:=datum.firstPaid
    let startupLocalPaid:=(if e=0 then 0 else s+(s-e+s))+(1+(if e=0 then 0 else unaryCountCompleteAt e)+m+(m+m)+s)
    let startupCut:=firstPaid+startupLocalPaid+(4*(L+L)+1+(blocks+1)*(m+m)+m+m)
    let arithPaid:=if e=0 then 2+s else u+u
    let allocPaid:=datum.allocPaid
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
    let _stageOut:=run C.stage stageSeed stagePaid
    let localRun:=run (texActualR6FirstDirectFixedIngressTableMaterial C)
      (phaseSpliceOldCfg 13 (phaseSpliceOldCfg 35 (phaseSpliceOldCfg 3 stageSeed)))
    let cut:=stagePaid+1+localPaid
    let _localEnd:=localRun cut
    let child:=R (preCut+cut)
    let paid:=datum.paid
    let finish:=datum.finish
    let virt:=datum.virt
    let ord:=datum.ord
    let co:=datum.co
    let cur:=datum.cur
    let lat:=datum.lat
    let rows:=datum.rows
    let logicalOut:=datum.logicalOut
    let tree:=datum.tree
      let retRun:=run S finish
      let resumed:=retRun 2
      let Reset:=run S resumed
      let offset:=if K%2=0 then m-1 else 0
      let resetPaid:=2+K*m+(K*m+(m-offset)+2)
      let out:=Reset resetPaid
      let afterWrap (x : Configuration Q A D):=texActualNonrootPhysicalWrap (u:=10*D^5+1) x virt ord co cur lat
      let reports:=rows++texTwoTapeOriginalQuietReports retRun cur ord 0 2++texTwoTapeOriginalQuietReports Reset cur ord 0 resetPaid
      let prefixRows:=texTwoTapeOriginalQuietReports (Cmd:=OriginalPaperParallelAction k (Fin g)) (Reply:=Fin k→Fin g) R cursor ordinal 0 (preCut+cut)
      let c3 : Configuration 3 A D:=⟨0,out.tapeA,out.tapeB,out.headA,out.headB⟩
      let priorPaid:=(preCut+cut)+((paid+2)+resetPaid)
      TexActualSelectedEnlargedCue79InputReceiptMaterial (K:=K) hg hp h0 hc hb hB hN hw ha hA hd hh hr enc c3 s blocks Bparent logical reached.tapeB ownsA ownsB writesA writesB ∧
      (0<paid ∧ finish.state=returned ∧ finish.headA=A1 ∧ finish.headB=Bc ∧
      TexActualRelativeChildEvidenceMaterial P source coins read marked epochStart price e row (arity s) 0 paid finish rows ∧
      texActualTreeBegin tree=0 ∧ texActualTreeStop tree=paid ∧ ClockTree.TexActualExponentCertificate source epochStart price e (row*arity s) tree) ∧
      texUnitOriginalRunWork (originalPaperPreDriver P) source coins priorPaid (wrap c)=some (afterWrap out,prefixRows++reports) ∧
      (∀ t≤priorPaid,∀ z rs,texUnitOriginalRunWork (originalPaperPreDriver P) source coins t (wrap c)=some (z,rs) →
        ownsA (z.work.header.heads 0) ∧ ownsB (z.work.header.heads 1)) ∧
      TexActualVirtualExitMaterial source m cursor (Bc+Int.ofNat e) read marked child out logical logicalOut reports ∧
      cur=cursor+m ∧ ord=ordinal+m ∧
      out.state=lift (texActualR6CoreModeMaterial q W 6 next) ∧ out.headA=A1 ∧ out.headB=Bc ∧
      resetPaid≤(2*K+5)*m ∧
      (∀ i<K*m,let w:=out.tapeA (A1+Int.ofNat i)
        lowA w=decide (i=0) ∧ highA w=decide (i+1=K*m) ∧
        originA w=decide (i=0) ∧ edgeA w=(if i+1=K*m then 1 else 0)) ∧
      (∀ i≤4*m,recordLeft (out.tapeB (Bc+Int.ofNat e+Int.ofNat i))=decide (i=0)) ∧
      (∀ z,Bparent≤z → z≤Bc-2 → texEpochMirrorHighMarker mirrorCodec hg (out.tapeB z)=false) ∧
      (∀ z,z<Bc-1 → z≠Bc-2 → out.tapeB z=reached.tapeB z) ∧
      (∀ z,z<A1 ∨ A1+Int.ofNat (K*m)≤z → out.tapeA z=reached.tapeA z) ∧
      child.tapeA=(localRun cut).tapeA ∧ child.tapeB=(localRun cut).tapeB ∧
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
      TexActualFirstAcquiredSlicesMaterial S P source coins read marked permanentA A1 Bc e K (blocks+15) (preCut+cut) paid resetPaid
        c child finish (0:Fin 1) virt ordinal coin cursor ord co cur latch lat logical logicalOut rows ownsA ownsB ∧
      let cueSeed:=phaseSpliceOldCfg 67 (phaseSpliceOldCfg 7 (phaseSpliceOldCfg 2 c3))
      let cueN:=2*(2*m)+1
      let cueDp:=Bparent+Int.ofNat s
      let cueLeft:=cueDp+Int.ofNat (2*L)-Int.ofNat (2*m)
      let cueHigh:=cueLeft+Int.ofNat (2*(2*m))
      let capPaid:=2+m+(m+m+2)
      let cueStage:=(if e=0 then 1 else e)+cueN+cueN
      let destPaid:=((2+((Bc-2-Bparent).toNat+1)+s)+((4*L+1)+(4*L+1-2*L)))+(cueN+cueN)
      let cueHome:=cueN+((cueHigh-Bparent).toNat+1)+s
      let cuePaid:=capPaid+(1+(cueStage+(if e=0 then 0 else 1+e)+(destPaid+cueN+cueHome)))
      let cueLocal:=run local79 cueSeed cuePaid
      let cueRun:=run S out
      let cueOut:=cueRun cuePaid
      (0<cuePaid ∧ TexOriginalMeasuredWriteBank local79 cueSeed cuePaid cueLocal ownsA ownsB ∧
        (∀ t<cuePaid,(run local79 cueSeed t).state≠44 ∧ (run local79 cueSeed t).state≠78) ∧
        ((run local79 cueSeed cuePaid).state=44 ∨ (run local79 cueSeed cuePaid).state=78)) ∧
      texUnitOriginalRunWork (originalPaperPreDriver P) source coins (priorPaid+cuePaid) (wrap c)=
        some (afterWrap cueOut,(prefixRows++reports)++texTwoTapeOriginalQuietReports cueRun cur ord 0 cuePaid) ∧
      (∀ t≤priorPaid+cuePaid,∀ z rs,texUnitOriginalRunWork (originalPaperPreDriver P) source coins t (wrap c)=some (z,rs) →
        ownsA (z.work.header.heads 0) ∧ ownsB (z.work.header.heads 1)) ∧
      cueOut.state=lift firstOrderEntry ∧ cueOut.tapeA=cueLocal.tapeA ∧ cueOut.tapeB=cueLocal.tapeB ∧
      cueOut.headA=cueLocal.headA ∧ cueOut.headB=cueLocal.headB ∧
      (∀ z,cueDp+Int.ofNat (4*L+1)≤z → z<Bc-2 → cueOut.tapeB z=reached.tapeB z) ∧
      (∀ z,cueDp+Int.ofNat (4*L+1)≤z → z<Bc-2 →
        texEpochRecordLeftRead hg (cueOut.tapeB z)=decide (z=cueDp+Int.ofNat (4*L+1)) ∧
        (∀ l,texEpochLaneGuideRead mirrorCodec hg (cueOut.tapeB z) l=
          decide (l=Fin.last k ∧ z=cueDp+Int.ofNat (4*L+1)+Int.ofNat (6*m))) ∧
        texEpochMirrorHighMarker mirrorCodec hg (cueOut.tapeB z)=false) ∧
      texEpochMirrorHighMarker mirrorCodec hg (cueOut.tapeB (Bc-2))=true ∧
      texRefinedActualFullBpRead hg h0 hc hb hp hB hd hr (cueOut.tapeB (Bc-1))=1

def TexActualSelectedFirstCueMeasuredWitnessMaterialAndSlices
    {q a b p h g k blocks K movingCopy movingFit movingShift movingWrite allLanes opening closing : Nat}{OA:Type}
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
    (enc : Fin p≃(Fin k → Fin g×Bool)) (kPos : 0<k) (_Kroom : 8≤K)
    (allLanesShape : allLanes=k*(315+2*k)+10) (_blocksRoom : 10≤blocks)
    (source : CommandSchedule (OriginalPaperParallelAction k (Fin g))) (coins : CoinTable)
    (s epochStart row price : Nat) (_positive : 0<s)
    (A1 Bparent : Int) (logical : TexActualVirtualRecordMaterial k g)
    (ordinal coin cursor : Nat) (latch : Option (LatchedInput (OriginalPaperParallelAction k (Fin g))))
    (ownsA ownsB writesA writesB : Int → Prop)
    (permanentA:Option (TexTwoTapeOriginalWord (2*TexSelectedAllocatorFullA p a) (TexEpochRecordGuideSize h*TexFixedArithFullB p b))→OA) :
    let ingress:=texActualR6FirstDirectIngressModeCountMaterial k
    let W:=texActualR6EnlargedSelectedStartupWidthsMaterial blocks K k movingCopy movingFit movingShift movingWrite allLanes ingress
    let E:=texActualEpochGlobalExtraMaterial opening closing
    let A:=2*TexSelectedAllocatorFullA p a
    let D:=TexEpochRecordGuideSize h*TexFixedArithFullB p b
    let Q:=q+texActualR6CoreExtraMaterial W+E+1
    ∀ (_c : Configuration Q A D) (_blank : Fin g)
      (_S : Table Q A D)
      (_P : OriginalPaperPreWorkProgram 2 k (TexUnitSplitControl Q (10*D^5+1) 1 k g)
        (TexTwoTapeOriginalWord A D) (Fin g)),
    Prop :=
  fun c blank S P =>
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
    let _gr:=texEpochRecordGuidePos hg
    let raw:=packedUnaryCount (ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))
      (UnitRulerB (UnaryShortShelfB (ConsumedPackedB (TexFixedArithBase b)))) ha hinner
      (fun _=>false) (fun _=>false) (fun _=>false)
    let base:=texPreparedBankCountCodec hA hp hB hp hd hr raw
    let U:=texActualOuterASelectedCountCodecMaterial (texOriginalActualOuterGuideCountCodec base hg)
    let V:=texNestedChildRecordView hp
      (⟨fun d l=>(enc d l).1,fun d l=>(enc d l).2⟩ : TexStationaryRecordView p k g)
    let read:=fun w l=>V.symbol (U.keepB w) l
    let marked:=fun w l=>V.marked (U.keepB w) l
    let recordLeft:=texEpochRecordLeftRead hg
    let hFirstWidth : 13≤W.epochAllLaneModes:=by change 13≤allLanes; rw [allLanesShape]; exact texActualFirstOrderAllLaneRoomMaterial k kPos
    let local79:=texActualFirstReturnSelectedCue79TableMaterial kPos mirrorCodec hg hp h0 hc hb hB hN hw ha hA hd hh hr enc
    let firstOrderEntry:=texActualR6FirstOrderEntryMaterial q W hFirstWidth
    let next:=texActualR6Cue79ReturnEmbedIndexMaterial W kPos 0
    let C:=texActualSelectedCleanFirstDirectConcreteBanksMaterial hp hN hw ha hA h0 hc hb hB hd hh hr hg kPos mirrorCodec enc
    let aBits:=texActualFirstReturnSelectedANavBitsMaterial (r:=p) (a:=a) hN hw ha hA hp
    let lowA:=fun w : Fin A=>rulerLowBit (aBits w)
    let highA:=fun w : Fin A=>rulerHighBit (aBits w)
    let originA:=fun w : Fin A=>texSelectedAllocatorRawOrigin ha0
      (texActualFirstReturnSelectedANavWordMaterial (r:=p) (a:=a) hN hw ha hA hp w)
    let edgeA:=fun w : Fin A=>stationarySlotPayload (p:=2) (h:=TexSelectedAllocatorFullA p a) (by decide) w
    let lift:=@texActualEpochSentinelOldModeMaterial (q+texActualR6CoreExtraMaterial W) opening closing
    let returned:=lift (texActualR6ReturnedModeMaterial q W)
    let R:=run S c
    let wrap (x : Configuration Q A D):=texActualNonrootPhysicalWrap (u:=10*D^5+1) x (0:Fin 1) ordinal coin cursor latch
    let L:=2^s
    let e:=texShortExponent s
    let m:=2^e
    let _B0:=Bparent+Int.ofNat s+Int.ofNat (4*L+1+((blocks+1)*m-1))
    let Bc:=Bparent+Int.ofNat s+Int.ofNat (4*L+1+(blocks+2)*m)
    let u:=texShortScale s
    let q50:=unaryCountCompleteAt s+L+L+L+L+1+2*s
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
    let _stageOut:=run C.stage stageSeed stagePaid
    let localRun:=run (texActualR6FirstDirectFixedIngressTableMaterial C)
      (phaseSpliceOldCfg 13 (phaseSpliceOldCfg 35 (phaseSpliceOldCfg 3 stageSeed)))
    let cut:=stagePaid+1+localPaid
    let _localEnd:=localRun cut
    let child:=R (preCut+cut)
    ∃ (paid : Nat)(finish : Configuration Q A D)(virt : Fin 1)(ord co cur : Nat)
      (lat : Option (LatchedInput (OriginalPaperParallelAction k (Fin g))))
      (rows : List (TrailingReport 2 (OriginalPaperParallelAction k (Fin g)) (Fin k→Fin g)))
      (logicalOut : TexActualVirtualRecordMaterial k g)(tree : ClockTree),
      let retRun:=run S finish
      let resumed:=retRun 2
      let Reset:=run S resumed
      let offset:=if K%2=0 then m-1 else 0
      let resetPaid:=2+K*m+(K*m+(m-offset)+2)
      let out:=Reset resetPaid
      let afterWrap (x : Configuration Q A D):=texActualNonrootPhysicalWrap (u:=10*D^5+1) x virt ord co cur lat
      let reports:=rows++texTwoTapeOriginalQuietReports retRun cur ord 0 2++texTwoTapeOriginalQuietReports Reset cur ord 0 resetPaid
      let prefixRows:=texTwoTapeOriginalQuietReports (Cmd:=OriginalPaperParallelAction k (Fin g)) (Reply:=Fin k→Fin g) R cursor ordinal 0 (preCut+cut)
      let c3 : Configuration 3 A D:=⟨0,out.tapeA,out.tapeB,out.headA,out.headB⟩
      let priorPaid:=(preCut+cut)+((paid+2)+resetPaid)
      TexActualSelectedEnlargedCue79InputReceiptMaterial (K:=K) hg hp h0 hc hb hB hN hw ha hA hd hh hr enc c3 s blocks Bparent logical reached.tapeB ownsA ownsB writesA writesB ∧
      (0<paid ∧ finish.state=returned ∧ finish.headA=A1 ∧ finish.headB=Bc ∧
      TexActualRelativeChildEvidenceMaterial P source coins read marked epochStart price e row (arity s) 0 paid finish rows ∧
      texActualTreeBegin tree=0 ∧ texActualTreeStop tree=paid ∧ ClockTree.TexActualExponentCertificate source epochStart price e (row*arity s) tree) ∧
      texUnitOriginalRunWork (originalPaperPreDriver P) source coins priorPaid (wrap c)=some (afterWrap out,prefixRows++reports) ∧
      (∀ t≤priorPaid,∀ z rs,texUnitOriginalRunWork (originalPaperPreDriver P) source coins t (wrap c)=some (z,rs) →
        ownsA (z.work.header.heads 0) ∧ ownsB (z.work.header.heads 1)) ∧
      TexActualVirtualExitMaterial source m cursor (Bc+Int.ofNat e) read marked child out logical logicalOut reports ∧
      cur=cursor+m ∧ ord=ordinal+m ∧
      out.state=lift (texActualR6CoreModeMaterial q W 6 next) ∧ out.headA=A1 ∧ out.headB=Bc ∧
      resetPaid≤(2*K+5)*m ∧
      (∀ i<K*m,let w:=out.tapeA (A1+Int.ofNat i)
        lowA w=decide (i=0) ∧ highA w=decide (i+1=K*m) ∧
        originA w=decide (i=0) ∧ edgeA w=(if i+1=K*m then 1 else 0)) ∧
      (∀ i≤4*m,recordLeft (out.tapeB (Bc+Int.ofNat e+Int.ofNat i))=decide (i=0)) ∧
      (∀ z,Bparent≤z → z≤Bc-2 → texEpochMirrorHighMarker mirrorCodec hg (out.tapeB z)=false) ∧
      (∀ z,z<Bc-1 → z≠Bc-2 → out.tapeB z=reached.tapeB z) ∧
      (∀ z,z<A1 ∨ A1+Int.ofNat (K*m)≤z → out.tapeA z=reached.tapeA z) ∧
      child.tapeA=(localRun cut).tapeA ∧ child.tapeB=(localRun cut).tapeB ∧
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
      TexActualFirstAcquiredSlicesMaterial S P source coins read marked permanentA A1 Bc e K (blocks+15) (preCut+cut) paid resetPaid
        c child finish (0:Fin 1) virt ordinal coin cursor ord co cur latch lat logical logicalOut rows ownsA ownsB ∧
      let cueSeed:=phaseSpliceOldCfg 67 (phaseSpliceOldCfg 7 (phaseSpliceOldCfg 2 c3))
      let cueN:=2*(2*m)+1
      let cueDp:=Bparent+Int.ofNat s
      let cueLeft:=cueDp+Int.ofNat (2*L)-Int.ofNat (2*m)
      let cueHigh:=cueLeft+Int.ofNat (2*(2*m))
      let capPaid:=2+m+(m+m+2)
      let cueStage:=(if e=0 then 1 else e)+cueN+cueN
      let destPaid:=((2+((Bc-2-Bparent).toNat+1)+s)+((4*L+1)+(4*L+1-2*L)))+(cueN+cueN)
      let cueHome:=cueN+((cueHigh-Bparent).toNat+1)+s
      let cuePaid:=capPaid+(1+(cueStage+(if e=0 then 0 else 1+e)+(destPaid+cueN+cueHome)))
      let cueLocal:=run local79 cueSeed cuePaid
      let cueRun:=run S out
      let cueOut:=cueRun cuePaid
      (0<cuePaid ∧ TexOriginalMeasuredWriteBank local79 cueSeed cuePaid cueLocal ownsA ownsB ∧
        (∀ t<cuePaid,(run local79 cueSeed t).state≠44 ∧ (run local79 cueSeed t).state≠78) ∧
        ((run local79 cueSeed cuePaid).state=44 ∨ (run local79 cueSeed cuePaid).state=78)) ∧
      texUnitOriginalRunWork (originalPaperPreDriver P) source coins (priorPaid+cuePaid) (wrap c)=
        some (afterWrap cueOut,(prefixRows++reports)++texTwoTapeOriginalQuietReports cueRun cur ord 0 cuePaid) ∧
      (∀ t≤priorPaid+cuePaid,∀ z rs,texUnitOriginalRunWork (originalPaperPreDriver P) source coins t (wrap c)=some (z,rs) →
        ownsA (z.work.header.heads 0) ∧ ownsB (z.work.header.heads 1)) ∧
      cueOut.state=lift firstOrderEntry ∧ cueOut.tapeA=cueLocal.tapeA ∧ cueOut.tapeB=cueLocal.tapeB ∧
      cueOut.headA=cueLocal.headA ∧ cueOut.headB=cueLocal.headB ∧
      (∀ z,cueDp+Int.ofNat (4*L+1)≤z → z<Bc-2 → cueOut.tapeB z=reached.tapeB z) ∧
      (∀ z,cueDp+Int.ofNat (4*L+1)≤z → z<Bc-2 →
        texEpochRecordLeftRead hg (cueOut.tapeB z)=decide (z=cueDp+Int.ofNat (4*L+1)) ∧
        (∀ l,texEpochLaneGuideRead mirrorCodec hg (cueOut.tapeB z) l=
          decide (l=Fin.last k ∧ z=cueDp+Int.ofNat (4*L+1)+Int.ofNat (6*m))) ∧
        texEpochMirrorHighMarker mirrorCodec hg (cueOut.tapeB z)=false) ∧
      texEpochMirrorHighMarker mirrorCodec hg (cueOut.tapeB (Bc-2))=true ∧
      texRefinedActualFullBpRead hg h0 hc hb hp hB hd hr (cueOut.tapeB (Bc-1))=1

def TexActualSelectedFirstCueCounterPacketOutputMaterialAndSlices
    {q a b p h g k blocks K movingCopy movingFit movingShift movingWrite allLanes opening closing : Nat}{OA:Type}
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
    (enc : Fin p≃(Fin k → Fin g×Bool)) (kPos : 0<k) (_Kroom : 8≤K)
    (allLanesShape : allLanes=k*(315+2*k)+10) (_blocksRoom : 10≤blocks)
    (source : CommandSchedule (OriginalPaperParallelAction k (Fin g))) (coins : CoinTable)
    (s epochStart row price : Nat) (_positive : 0<s)
    (A1 Bparent : Int) (logical : TexActualVirtualRecordMaterial k g)
    (ordinal coin cursor : Nat) (latch : Option (LatchedInput (OriginalPaperParallelAction k (Fin g))))
    (ownsA ownsB writesA writesB : Int → Prop)
    (permanentA:Option (TexTwoTapeOriginalWord (2*TexSelectedAllocatorFullA p a) (TexEpochRecordGuideSize h*TexFixedArithFullB p b))→OA) :
    let ingress:=texActualR6FirstDirectIngressModeCountMaterial k
    let W:=texActualR6EnlargedSelectedStartupWidthsMaterial blocks K k movingCopy movingFit movingShift movingWrite allLanes ingress
    let E:=texActualEpochGlobalExtraMaterial opening closing
    let A:=2*TexSelectedAllocatorFullA p a
    let D:=TexEpochRecordGuideSize h*TexFixedArithFullB p b
    let Q:=q+texActualR6CoreExtraMaterial W+E+1
    ∀ (_c : Configuration Q A D) (_blank : Fin g)
      (_S : Table Q A D)
      (_P : OriginalPaperPreWorkProgram 2 k (TexUnitSplitControl Q (10*D^5+1) 1 k g)
        (TexTwoTapeOriginalWord A D) (Fin g)),
    Prop :=
  fun c blank S P =>
    let ingress:=texActualR6FirstDirectIngressModeCountMaterial k
    let W:=texActualR6EnlargedSelectedStartupWidthsMaterial blocks K k movingCopy movingFit movingShift movingWrite allLanes ingress
    let E:=texActualEpochGlobalExtraMaterial opening closing
    let A:=2*TexSelectedAllocatorFullA p a
    let D:=TexEpochRecordGuideSize h*TexFixedArithFullB p b
    let Q:=q+texActualR6CoreExtraMaterial W+E+1
    let rawFull:=texActualSelectedFullStartupRawTable ha0 hN hw ha hA hp h0 hc hb hp hB hd hr hs hinner
      (texFixedActualOriginalPrepared116Material ha hA hp hb hp hB hd hr hs hinner) blocks K
    let oldFull:=texActualSelectedOuterStartupTable hg rawFull
    let _full:=texActualR6EnlargedCleanGuidedFullStartupMaterial mirrorCodec hg blocks rawFull
      (fun w : Fin A=>rulerLowBit (unitRulerBits (texFixedSecondARead ha hA hp (stationarySlotOld (by decide : 0<2) w))))
    let allocatorStop:=texActualR6EnlargedSelectedStartupStopMaterial blocks K k movingCopy movingFit movingShift movingWrite allLanes ingress
    let _home:=texActualSelectedStartupHomeMaterial ha0 hN hw ha hA hp
    let _gr:=texEpochRecordGuidePos hg
    let raw:=packedUnaryCount (ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))
      (UnitRulerB (UnaryShortShelfB (ConsumedPackedB (TexFixedArithBase b)))) ha hinner
      (fun _=>false) (fun _=>false) (fun _=>false)
    let base:=texPreparedBankCountCodec hA hp hB hp hd hr raw
    let U:=texActualOuterASelectedCountCodecMaterial (texOriginalActualOuterGuideCountCodec base hg)
    let V:=texNestedChildRecordView hp
      (⟨fun d l=>(enc d l).1,fun d l=>(enc d l).2⟩ : TexStationaryRecordView p k g)
    let read:=fun w l=>V.symbol (U.keepB w) l
    let marked:=fun w l=>V.marked (U.keepB w) l
    let recordLeft:=texEpochRecordLeftRead hg
    let hFirstWidth : 13≤W.epochAllLaneModes:=by change 13≤allLanes; rw [allLanesShape]; exact texActualFirstOrderAllLaneRoomMaterial k kPos
    let _local79:=texActualFirstReturnSelectedCue79TableMaterial kPos mirrorCodec hg hp h0 hc hb hB hN hw ha hA hd hh hr enc
    let firstOrderEntry:=texActualR6FirstOrderEntryMaterial q W hFirstWidth
    let _next:=texActualR6Cue79ReturnEmbedIndexMaterial W kPos 0
    let _C:=texActualSelectedCleanFirstDirectConcreteBanksMaterial hp hN hw ha hA h0 hc hb hB hd hh hr hg kPos mirrorCodec enc
    let aBits:=texActualFirstReturnSelectedANavBitsMaterial (r:=p) (a:=a) hN hw ha hA hp
    let _lowA:=fun w : Fin A=>rulerLowBit (aBits w)
    let _highA:=fun w : Fin A=>rulerHighBit (aBits w)
    let _originA:=fun w : Fin A=>texSelectedAllocatorRawOrigin ha0
      (texActualFirstReturnSelectedANavWordMaterial (r:=p) (a:=a) hN hw ha hA hp w)
    let _edgeA:=fun w : Fin A=>stationarySlotPayload (p:=2) (h:=TexSelectedAllocatorFullA p a) (by decide) w
    let lift:=@texActualEpochSentinelOldModeMaterial (q+texActualR6CoreExtraMaterial W) opening closing
    let returned:=lift (texActualR6ReturnedModeMaterial q W)
    let _R:=run S c
    let wrap (x : Configuration Q A D):=texActualNonrootPhysicalWrap (u:=10*D^5+1) x (0:Fin 1) ordinal coin cursor latch
    let L:=2^s
    let e:=texShortExponent s
    let m:=2^e
    let _B0:=Bparent+Int.ofNat s+Int.ofNat (4*L+1+((blocks+1)*m-1))
    let Bc:=Bparent+Int.ofNat s+Int.ofNat (4*L+1+(blocks+2)*m)
    let u:=texShortScale s
    let _q50:=unaryCountCompleteAt s+L+L+L+L+1+2*s
    ∃ pack : TexActualSelectedFirstCueParentPacketMaterial hp ha0 hN hw ha hA h0 hc hb hB hd hh hr hg mirrorCodec enc
      (⟨0,kPos⟩:Fin k) blank S P source coins epochStart price row s K blocks A1 Bparent (wrap c) logical ordinal cursor read marked recordLeft
      returned (lift firstOrderEntry) ownsA ownsB writesA writesB,
      (∀ i≤4*L,recordLeft (pack.cue.tapeB (Bparent+Int.ofNat s+Int.ofNat i))=decide (i=0) ∧
        texActualFirstReturnBEndMaterial hd hh hr (texEpochRecordGuidePos hg) (pack.cue.tapeB (Bparent+Int.ofNat s+Int.ofNat i))=(if i=4*L then (1:Fin 2) else 0)) ∧
      TexActualSelectedFirstCueLocalBindingMaterial kPos mirrorCodec hg hp h0 hc hb hB hN hw ha hA hd hh hr enc
        pack.reset pack.cue s blocks Bparent ∧
      TexActualCueRawStopAndResetEvidenceMaterial hN hw ha hA hp oldFull
        (texActualSelectedFullStartupOuterSeed blocks K (phaseSpliceView (0:Fin 116) c)) allocatorStop A1 (K*m)
        pack.reached.tapeA pack.reset.tapeA ∧
      texRefinedActualFullBpRead hg h0 hc hb hp hB hd hr (pack.cue.tapeB (Bc-1))=1 ∧
      TexActualCueCounterRawStopEvidenceMaterial
        (texActualOuterGuideSlotCounterLens (texEpochRecordGuidePos hg) (texFixedAllocatorLensWithAncestors h0 hc hb hp hB hd hr))
        oldFull (texActualSelectedFullStartupOuterSeed blocks K (phaseSpliceView (0:Fin 116) c)) allocatorStop
        (Bc-2-Int.ofNat (u-1)) u pack.cue.tapeB ∧
      TexActualFirstAcquiredSlicesMaterial S P source coins read marked permanentA A1 Bc e K (blocks+15)
        (pack.startupPaid+pack.ingressPaid) pack.childPaid pack.resetPaid c pack.child pack.finish
        (0:Fin 1) pack.virt ordinal coin cursor pack.ord pack.co pack.cur latch pack.lat logical pack.logicalOut pack.childRows ownsA ownsB

def TexActualSelectedFirstCueCounterMountedOutputMaterialAndSlices
    {q a b p h g k blocks K movingCopy movingFit movingShift movingWrite allLanes opening closing : Nat}{OA:Type}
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
    (enc : Fin p≃(Fin k → Fin g×Bool)) (kPos : 0<k) (_Kroom : 8≤K)
    (allLanesShape : allLanes=k*(315+2*k)+10) (_blocksRoom : 10≤blocks)
    (source : CommandSchedule (OriginalPaperParallelAction k (Fin g))) (coins : CoinTable)
    (s epochStart row price : Nat) (_positive : 0<s)
    (A1 Bparent : Int) (logical : TexActualVirtualRecordMaterial k g)
    (ordinal coin cursor : Nat) (latch : Option (LatchedInput (OriginalPaperParallelAction k (Fin g))))
    (ownsA ownsB writesA writesB : Int → Prop)
    (permanentA:Option (TexTwoTapeOriginalWord (2*TexSelectedAllocatorFullA p a) (TexEpochRecordGuideSize h*TexFixedArithFullB p b))→OA) :
    let ingress:=texActualR6FirstDirectIngressModeCountMaterial k
    let W:=texActualR6EnlargedSelectedStartupWidthsMaterial blocks K k movingCopy movingFit movingShift movingWrite allLanes ingress
    let E:=texActualEpochGlobalExtraMaterial opening closing
    let A:=2*TexSelectedAllocatorFullA p a
    let D:=TexEpochRecordGuideSize h*TexFixedArithFullB p b
    let Q:=q+texActualR6CoreExtraMaterial W+E+1
    ∀ (_c : Configuration Q A D) (_blank : Fin g)
      (_S : Table Q A D)
      (_P : OriginalPaperPreWorkProgram 2 k (TexUnitSplitControl Q (10*D^5+1) 1 k g)
        (TexTwoTapeOriginalWord A D) (Fin g)),
    Prop :=
  fun c blank S P =>
    let ingress:=texActualR6FirstDirectIngressModeCountMaterial k
    let W:=texActualR6EnlargedSelectedStartupWidthsMaterial blocks K k movingCopy movingFit movingShift movingWrite allLanes ingress
    let E:=texActualEpochGlobalExtraMaterial opening closing
    let A:=2*TexSelectedAllocatorFullA p a
    let D:=TexEpochRecordGuideSize h*TexFixedArithFullB p b
    let Q:=q+texActualR6CoreExtraMaterial W+E+1
    let rawFull:=texActualSelectedFullStartupRawTable ha0 hN hw ha hA hp h0 hc hb hp hB hd hr hs hinner
      (texFixedActualOriginalPrepared116Material ha hA hp hb hp hB hd hr hs hinner) blocks K
    let oldFull:=texActualSelectedOuterStartupTable hg rawFull
    let _full:=texActualR6EnlargedCleanGuidedFullStartupMaterial mirrorCodec hg blocks rawFull
      (fun w : Fin A=>rulerLowBit (unitRulerBits (texFixedSecondARead ha hA hp (stationarySlotOld (by decide : 0<2) w))))
    let allocatorStop:=texActualR6EnlargedSelectedStartupStopMaterial blocks K k movingCopy movingFit movingShift movingWrite allLanes ingress
    let _home:=texActualSelectedStartupHomeMaterial ha0 hN hw ha hA hp
    let _gr:=texEpochRecordGuidePos hg
    let raw:=packedUnaryCount (ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))
      (UnitRulerB (UnaryShortShelfB (ConsumedPackedB (TexFixedArithBase b)))) ha hinner
      (fun _=>false) (fun _=>false) (fun _=>false)
    let base:=texPreparedBankCountCodec hA hp hB hp hd hr raw
    let U:=texActualOuterASelectedCountCodecMaterial (texOriginalActualOuterGuideCountCodec base hg)
    let V:=texNestedChildRecordView hp
      (⟨fun d l=>(enc d l).1,fun d l=>(enc d l).2⟩ : TexStationaryRecordView p k g)
    let read:=fun w l=>V.symbol (U.keepB w) l
    let marked:=fun w l=>V.marked (U.keepB w) l
    let recordLeft:=texEpochRecordLeftRead hg
    let hFirstWidth : 13≤W.epochAllLaneModes:=by change 13≤allLanes; rw [allLanesShape]; exact texActualFirstOrderAllLaneRoomMaterial k kPos
    let _local79:=texActualFirstReturnSelectedCue79TableMaterial kPos mirrorCodec hg hp h0 hc hb hB hN hw ha hA hd hh hr enc
    let firstOrderEntry:=texActualR6FirstOrderEntryMaterial q W hFirstWidth
    let _next:=texActualR6Cue79ReturnEmbedIndexMaterial W kPos 0
    let _C:=texActualSelectedCleanFirstDirectConcreteBanksMaterial hp hN hw ha hA h0 hc hb hB hd hh hr hg kPos mirrorCodec enc
    let aBits:=texActualFirstReturnSelectedANavBitsMaterial (r:=p) (a:=a) hN hw ha hA hp
    let _lowA:=fun w : Fin A=>rulerLowBit (aBits w)
    let _highA:=fun w : Fin A=>rulerHighBit (aBits w)
    let _originA:=fun w : Fin A=>texSelectedAllocatorRawOrigin ha0
      (texActualFirstReturnSelectedANavWordMaterial (r:=p) (a:=a) hN hw ha hA hp w)
    let _edgeA:=fun w : Fin A=>stationarySlotPayload (p:=2) (h:=TexSelectedAllocatorFullA p a) (by decide) w
    let lift:=@texActualEpochSentinelOldModeMaterial (q+texActualR6CoreExtraMaterial W) opening closing
    let readyMode:=lift (texActualR6MovingFirstReadyModeMaterial q W)
    let returned:=lift (texActualR6ReturnedModeMaterial q W)
    let _R:=run S c
    let wrap (x : Configuration Q A D):=texActualNonrootPhysicalWrap (u:=10*D^5+1) x (0:Fin 1) ordinal coin cursor latch
    let L:=2^s
    let e:=texShortExponent s
    let m:=2^e
    let _B0:=Bparent+Int.ofNat s+Int.ofNat (4*L+1+((blocks+1)*m-1))
    let Bc:=Bparent+Int.ofNat s+Int.ofNat (4*L+1+(blocks+2)*m)
    let u:=texShortScale s
    let _q50:=unaryCountCompleteAt s+L+L+L+L+1+2*s
    ∃ pack : TexActualSelectedFirstCueParentPacketMaterial hp ha0 hN hw ha hA h0 hc hb hB hd hh hr hg mirrorCodec enc
      (⟨0,kPos⟩:Fin k) blank S P source coins epochStart price row s K blocks A1 Bparent (wrap c) logical ordinal cursor read marked recordLeft
      returned (lift firstOrderEntry) ownsA ownsB writesA writesB,
      (∀ i≤4*L,recordLeft (pack.cue.tapeB (Bparent+Int.ofNat s+Int.ofNat i))=decide (i=0) ∧
        texActualFirstReturnBEndMaterial hd hh hr (texEpochRecordGuidePos hg) (pack.cue.tapeB (Bparent+Int.ofNat s+Int.ofNat i))=(if i=4*L then (1:Fin 2) else 0)) ∧
      TexActualSelectedFirstCueLocalBindingMaterial kPos mirrorCodec hg hp h0 hc hb hB hN hw ha hA hd hh hr enc
        pack.reset pack.cue s blocks Bparent ∧
      TexActualCueRawStopAndResetEvidenceMaterial hN hw ha hA hp oldFull
        (texActualSelectedFullStartupOuterSeed blocks K (phaseSpliceView (0:Fin 116) c)) allocatorStop A1 (K*m)
        pack.reached.tapeA pack.reset.tapeA ∧
      texRefinedActualFullBpRead hg h0 hc hb hp hB hd hr (pack.cue.tapeB (Bc-1))=1 ∧
      TexActualCueCounterRawStopEvidenceMaterial
        (texActualOuterGuideSlotCounterLens (texEpochRecordGuidePos hg) (texFixedAllocatorLensWithAncestors h0 hc hb hp hB hd hr))
        oldFull (texActualSelectedFullStartupOuterSeed blocks K (phaseSpliceView (0:Fin 116) c)) allocatorStop
        (Bc-2-Int.ofNat (u-1)) u pack.cue.tapeB ∧
      TexActualSelectedFirstCuePacketMountedAllLaneMovingReceiptMaterial hp ha0 hN hw ha hA h0 hc hb hB hd hh hr hg mirrorCodec enc kPos (⟨0,kPos⟩:Fin k) blank
        S P source coins epochStart price row s K blocks A1 Bparent (wrap c) logical ordinal cursor read marked recordLeft
        returned (lift firstOrderEntry) readyMode ownsA ownsB writesA writesB pack ∧
      TexActualFirstAcquiredSlicesMaterial S P source coins read marked permanentA A1 Bc e K (blocks+15)
        (pack.startupPaid+pack.ingressPaid) pack.childPaid pack.resetPaid c pack.child pack.finish
        (0:Fin 1) pack.virt ordinal coin cursor pack.ord pack.co pack.cur latch pack.lat logical pack.logicalOut pack.childRows ownsA ownsB

def TexActualSelectedFirstCueCounterNavMountedOutputMaterialAndSlices
    {q a b p h g k blocks K movingCopy movingFit movingShift movingWrite allLanes opening closing : Nat}{OA:Type}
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
    (enc : Fin p≃(Fin k → Fin g×Bool)) (kPos : 0<k) (_Kroom : 8≤K)
    (allLanesShape : allLanes=k*(315+2*k)+10) (_blocksRoom : 10≤blocks)
    (source : CommandSchedule (OriginalPaperParallelAction k (Fin g))) (coins : CoinTable)
    (s epochStart row price : Nat) (_positive : 0<s)
    (A1 Bparent : Int) (logical : TexActualVirtualRecordMaterial k g)
    (ordinal coin cursor : Nat) (latch : Option (LatchedInput (OriginalPaperParallelAction k (Fin g))))
    (ownsA ownsB writesA writesB : Int → Prop)
    (permanentA:Option (TexTwoTapeOriginalWord (2*TexSelectedAllocatorFullA p a) (TexEpochRecordGuideSize h*TexFixedArithFullB p b))→OA) :
    let ingress:=texActualR6FirstDirectIngressModeCountMaterial k
    let W:=texActualR6EnlargedSelectedStartupWidthsMaterial blocks K k movingCopy movingFit movingShift movingWrite allLanes ingress
    let E:=texActualEpochGlobalExtraMaterial opening closing
    let A:=2*TexSelectedAllocatorFullA p a
    let D:=TexEpochRecordGuideSize h*TexFixedArithFullB p b
    let Q:=q+texActualR6CoreExtraMaterial W+E+1
    ∀ (_c : Configuration Q A D) (_blank : Fin g)
      (_S : Table Q A D)
      (_P : OriginalPaperPreWorkProgram 2 k (TexUnitSplitControl Q (10*D^5+1) 1 k g)
        (TexTwoTapeOriginalWord A D) (Fin g)),
    Prop :=
  fun c blank S P =>
    let ingress:=texActualR6FirstDirectIngressModeCountMaterial k
    let W:=texActualR6EnlargedSelectedStartupWidthsMaterial blocks K k movingCopy movingFit movingShift movingWrite allLanes ingress
    let E:=texActualEpochGlobalExtraMaterial opening closing
    let A:=2*TexSelectedAllocatorFullA p a
    let D:=TexEpochRecordGuideSize h*TexFixedArithFullB p b
    let Q:=q+texActualR6CoreExtraMaterial W+E+1
    let rawFull:=texActualSelectedFullStartupRawTable ha0 hN hw ha hA hp h0 hc hb hp hB hd hr hs hinner
      (texFixedActualOriginalPrepared116Material ha hA hp hb hp hB hd hr hs hinner) blocks K
    let oldFull:=texActualSelectedOuterStartupTable hg rawFull
    let _full:=texActualR6EnlargedCleanGuidedFullStartupMaterial mirrorCodec hg blocks rawFull
      (fun w : Fin A=>rulerLowBit (unitRulerBits (texFixedSecondARead ha hA hp (stationarySlotOld (by decide : 0<2) w))))
    let allocatorStop:=texActualR6EnlargedSelectedStartupStopMaterial blocks K k movingCopy movingFit movingShift movingWrite allLanes ingress
    let _home:=texActualSelectedStartupHomeMaterial ha0 hN hw ha hA hp
    let _gr:=texEpochRecordGuidePos hg
    let raw:=packedUnaryCount (ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))
      (UnitRulerB (UnaryShortShelfB (ConsumedPackedB (TexFixedArithBase b)))) ha hinner
      (fun _=>false) (fun _=>false) (fun _=>false)
    let base:=texPreparedBankCountCodec hA hp hB hp hd hr raw
    let U:=texActualOuterASelectedCountCodecMaterial (texOriginalActualOuterGuideCountCodec base hg)
    let V:=texNestedChildRecordView hp
      (⟨fun d l=>(enc d l).1,fun d l=>(enc d l).2⟩ : TexStationaryRecordView p k g)
    let read:=fun w l=>V.symbol (U.keepB w) l
    let marked:=fun w l=>V.marked (U.keepB w) l
    let recordLeft:=texEpochRecordLeftRead hg
    let hFirstWidth : 13≤W.epochAllLaneModes:=by change 13≤allLanes; rw [allLanesShape]; exact texActualFirstOrderAllLaneRoomMaterial k kPos
    let _local79:=texActualFirstReturnSelectedCue79TableMaterial kPos mirrorCodec hg hp h0 hc hb hB hN hw ha hA hd hh hr enc
    let firstOrderEntry:=texActualR6FirstOrderEntryMaterial q W hFirstWidth
    let _next:=texActualR6Cue79ReturnEmbedIndexMaterial W kPos 0
    let _C:=texActualSelectedCleanFirstDirectConcreteBanksMaterial hp hN hw ha hA h0 hc hb hB hd hh hr hg kPos mirrorCodec enc
    let aBits:=texActualFirstReturnSelectedANavBitsMaterial (r:=p) (a:=a) hN hw ha hA hp
    let _lowA:=fun w : Fin A=>rulerLowBit (aBits w)
    let _highA:=fun w : Fin A=>rulerHighBit (aBits w)
    let _originA:=fun w : Fin A=>texSelectedAllocatorRawOrigin ha0
      (texActualFirstReturnSelectedANavWordMaterial (r:=p) (a:=a) hN hw ha hA hp w)
    let _edgeA:=fun w : Fin A=>stationarySlotPayload (p:=2) (h:=TexSelectedAllocatorFullA p a) (by decide) w
    let lift:=@texActualEpochSentinelOldModeMaterial (q+texActualR6CoreExtraMaterial W) opening closing
    let readyMode:=lift (texActualR6MovingFirstReadyModeMaterial q W)
    let returned:=lift (texActualR6ReturnedModeMaterial q W)
    let _R:=run S c
    let wrap (x : Configuration Q A D):=texActualNonrootPhysicalWrap (u:=10*D^5+1) x (0:Fin 1) ordinal coin cursor latch
    let L:=2^s
    let e:=texShortExponent s
    let m:=2^e
    let _B0:=Bparent+Int.ofNat s+Int.ofNat (4*L+1+((blocks+1)*m-1))
    let Bc:=Bparent+Int.ofNat s+Int.ofNat (4*L+1+(blocks+2)*m)
    let u:=texShortScale s
    let _q50:=unaryCountCompleteAt s+L+L+L+L+1+2*s
    ∃ pack : TexActualSelectedFirstCueParentPacketMaterial hp ha0 hN hw ha hA h0 hc hb hB hd hh hr hg mirrorCodec enc
      (⟨0,kPos⟩:Fin k) blank S P source coins epochStart price row s K blocks A1 Bparent (wrap c) logical ordinal cursor read marked recordLeft
      returned (lift firstOrderEntry) ownsA ownsB writesA writesB,
      (∀ i≤4*L,recordLeft (pack.cue.tapeB (Bparent+Int.ofNat s+Int.ofNat i))=decide (i=0) ∧
        texActualFirstReturnBEndMaterial hd hh hr (texEpochRecordGuidePos hg) (pack.cue.tapeB (Bparent+Int.ofNat s+Int.ofNat i))=(if i=4*L then (1:Fin 2) else 0)) ∧
      TexActualSelectedFirstCueLocalBindingMaterial kPos mirrorCodec hg hp h0 hc hb hB hN hw ha hA hd hh hr enc
        pack.reset pack.cue s blocks Bparent ∧
      TexActualCueRawStopAndResetEvidenceMaterial hN hw ha hA hp oldFull
        (texActualSelectedFullStartupOuterSeed blocks K (phaseSpliceView (0:Fin 116) c)) allocatorStop A1 (K*m)
        pack.reached.tapeA pack.reset.tapeA ∧
      texRefinedActualFullBpRead hg h0 hc hb hp hB hd hr (pack.cue.tapeB (Bc-1))=1 ∧
      TexActualCueCounterRawStopEvidenceMaterial
        (texActualOuterGuideSlotCounterLens (texEpochRecordGuidePos hg) (texFixedAllocatorLensWithAncestors h0 hc hb hp hB hd hr))
        oldFull (texActualSelectedFullStartupOuterSeed blocks K (phaseSpliceView (0:Fin 116) c)) allocatorStop
        (Bc-2-Int.ofNat (u-1)) u pack.cue.tapeB ∧
      TexActualSelectedFirstCuePacketMountedAllLaneMovingReceiptMaterial hp ha0 hN hw ha hA h0 hc hb hB hd hh hr hg mirrorCodec enc kPos (⟨0,kPos⟩:Fin k) blank
        S P source coins epochStart price row s K blocks A1 Bparent (wrap c) logical ordinal cursor read marked recordLeft
        returned (lift firstOrderEntry) readyMode ownsA ownsB writesA writesB pack ∧
      (∀ j<2^u,∀ t<K*m,let z:=A1+Int.ofNat (j*(K*m)+t)
        rulerLowBit (unitRulerBits (texActualMovingStageNavReadMaterial hN hw ha hA hp (pack.cue.tapeA z)))=decide (t=0) ∧
        stationarySlotPayload (by decide : 0<2) (pack.cue.tapeA z)=
          (if j=0 then if t+1=K*m then (1:Fin 2) else 0 else if j+1=2^u ∧ t=0 then 1 else 0)) ∧
      (let F:=texActualOuterGuideSlotCounterLens (texEpochRecordGuidePos hg) (texFixedAllocatorLensWithAncestors h0 hc hb hp hB hd hr)
        let ALo:=Bc-2-Int.ofNat (u-1)
        (∀ i<u,let w:=pack.cue.tapeB (ALo+Int.ofNat i);F.lo w=decide (i=0)∧F.hi w=decide (i+1=u)) ∧
        texSlotCounterValue u (fun i=>F.digit (pack.cue.tapeB (ALo+Int.ofNat i)))=0) ∧
      TexActualFirstAcquiredSlicesMaterial S P source coins read marked permanentA A1 Bc e K (blocks+15)
        (pack.startupPaid+pack.ingressPaid) pack.childPaid pack.resetPaid c pack.child pack.finish
        (0:Fin 1) pack.virt ordinal coin cursor pack.ord pack.co pack.cur latch pack.lat logical pack.logicalOut pack.childRows ownsA ownsB

end TwoTapes.Physical.Preparation
