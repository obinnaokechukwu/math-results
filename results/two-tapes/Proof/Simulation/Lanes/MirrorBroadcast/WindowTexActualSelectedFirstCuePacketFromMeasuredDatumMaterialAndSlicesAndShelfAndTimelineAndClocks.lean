module
public import WindowTexActualSelectedFirstCueBoundariesAndSlicesAndShelfAndTimelineAndClocksMaterial
public import WindowTexActualSelectedEnlargedGuidedStartupThroughFirstCue79GuideChartCallerBpMaterial
public import WindowTexActualCueRawStopAndResetEvidenceMaterial
public import WindowTexActualSelectedEnlargedCue79FromInputReceiptMaterial
public import WindowTexActualSelectedFirstCueParentPacketMaterial
public import WindowTexActualSelectedFirstCueLocalBindingMaterial
public import WindowTexActualEnlargedCueCounterFromMeasuredTapesMaterial
public import WindowTexActualSelectedFirstCueMeasuredDatumMaterial
public import WindowTexActualSelectedFirstCueCounterPacketBoundaryMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback
open TwoTapes.TrailingInput TwoTapes.StagedDecoder TwoTapes.Schedule

/-- One actual already measured cue-only physical witness. This is
the original native packet extraction with only compact observed
raw-startup first-stop/physical reset low+edge evidence and true
measured right Bp tag retained. No new callback or additional chart
proof in the large existential eliminator. Later chart extraction
is a separate small theorem on this same actual packet. -/
theorem texActualSelectedFirstCuePacketFromMeasuredDatumMaterialAndSlicesAndShelfAndTimelineAndClocks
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
    (enc : Fin p≃(Fin k → Fin g×Bool)) (kPos : 0<k) (Kroom : 8≤K)
    (allLanesShape : allLanes=k*(315+2*k)+10) (blocksRoom : 10≤blocks)
    (source : CommandSchedule (OriginalPaperParallelAction k (Fin g))) (coins : CoinTable)
    (s epochStart row price : Nat) (positive : 0<s)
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
    let rawFull:=texActualSelectedFullStartupRawTable ha0 hN hw ha hA hp h0 hc hb hp hB hd hr hs hinner
      (texFixedActualOriginalPrepared116Material ha hA hp hb hp hB hd hr hs hinner) blocks K
    let oldFull:=texActualSelectedOuterStartupTable hg rawFull
    let full:=texActualR6EnlargedCleanGuidedFullStartupMaterial mirrorCodec hg blocks rawFull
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
    let _read:=fun w l=>V.symbol (U.keepB w) l
    let _marked:=fun w l=>V.marked (U.keepB w) l
    let _recordLeft : Fin D→Bool:=texEpochRecordLeftRead hg
    ∀ (c : Configuration Q A D) (blank : Fin g)
      (S : Table Q A D)
      (P : OriginalPaperPreWorkProgram 2 k (TexUnitSplitControl Q (10*D^5+1) 1 k g)
        (TexTwoTapeOriginalWord A D) (Fin g)),
    let hFirstWidth : 13≤W.epochAllLaneModes:=by change 13≤allLanes; rw [allLanesShape]; exact texActualFirstOrderAllLaneRoomMaterial k kPos
    let _local79:=texActualFirstReturnSelectedCue79TableMaterial kPos mirrorCodec hg hp h0 hc hb hB hN hw ha hA hd hh hr enc
    let _firstOrderEntry:=texActualR6FirstOrderEntryMaterial q W hFirstWidth
    let _next:=texActualR6Cue79ReturnEmbedIndexMaterial W kPos 0
    let _C:=texActualSelectedCleanFirstDirectConcreteBanksMaterial hp hN hw ha hA h0 hc hb hB hd hh hr hg kPos mirrorCodec enc
    let aBits:=texActualFirstReturnSelectedANavBitsMaterial (r:=p) (a:=a) hN hw ha hA hp
    let _lowA:=fun w : Fin A=>rulerLowBit (aBits w)
    let _highA:=fun w : Fin A=>rulerHighBit (aBits w)
    let _originA:=fun w : Fin A=>texSelectedAllocatorRawOrigin ha0
      (texActualFirstReturnSelectedANavWordMaterial (r:=p) (a:=a) hN hw ha hA hp w)
    let _edgeA:=fun w : Fin A=>stationarySlotPayload (p:=2) (h:=TexSelectedAllocatorFullA p a) (by decide) w
    let lift:=@texActualEpochSentinelOldModeMaterial (q+texActualR6CoreExtraMaterial W) opening closing
    let _returned:=lift (texActualR6ReturnedModeMaterial q W)
    let R:=run S c
    let _wrap (x : Configuration Q A D):=texActualNonrootPhysicalWrap (u:=10*D^5+1) x (0:Fin 1) ordinal coin cursor latch
    let L:=2^s
    let e:=texShortExponent s
    let m:=2^e
    let _B0:=Bparent+Int.ofNat s+Int.ofNat (4*L+1+((blocks+1)*m-1))
    let Bc:=Bparent+Int.ofNat s+Int.ofNat (4*L+1+(blocks+2)*m)
    let u:=texShortScale s
    let _q50:=unaryCountCompleteAt s+L+L+L+L+1+2*s
    c.headA=A1 →
    (∀ (firstPaid allocPaid : Nat),
      let startupLocalPaid:=(if e=0 then 0 else s+(s-e+s))+(1+(if e=0 then 0 else unaryCountCompleteAt e)+m+(m+m)+s)
      let startupCut:=firstPaid+startupLocalPaid+(4*(L+L)+1+(blocks+1)*(m+m)+m+m)
      let arithPaid:=if e=0 then 2+s else u+u
      let time:=startupCut+arithPaid+allocPaid
      let stampedSeed:=texActualSelectedFullStartupOuterSeed blocks K (phaseSpliceView (0:Fin 116) c)
      (∀ t<time,(run oldFull stampedSeed t).state≠allocatorStop) →
      (run oldFull stampedSeed time).state=allocatorStop →
      (R (time+1)).headA=A1+Int.ofNat (K*L-1)) →
    (∀ (time : Nat) (before after reset cue : Int→Fin D),
      let stampedSeed:=texActualSelectedFullStartupOuterSeed blocks K (phaseSpliceView (0:Fin 116) c)
      (∀ t<time,(run oldFull stampedSeed t).state≠allocatorStop) →
      (run oldFull stampedSeed time).state=allocatorStop →
      before=(run full stampedSeed time).tapeB →
      (∀ z,texActualBpIngressProtectedFieldsMaterial hg h0 hc hb hp hB hd hr (after z)=
        texActualBpIngressProtectedFieldsMaterial hg h0 hc hb hp hB hd hr (before z)) →
      (∀ z,z<Bc-1 → z≠Bc-2 → reset z=after z) →
      (∀ z,z≠Bc-2 → texEpochRecordLeftRead hg (cue z)=texEpochRecordLeftRead hg (reset z)) →
      ∀ i≤4*L,texEpochRecordLeftRead hg (cue (Bparent+Int.ofNat s+Int.ofNat i))=decide (i=0)) →
    ∀ datum:TexActualFirstCueMeasuredDatumMaterial Q A D k g,
    TexActualSelectedFirstCueMeasuredTailMaterialAndSlices (q:=q) (blocks:=blocks) (K:=K) (movingCopy:=movingCopy) (movingFit:=movingFit) (movingShift:=movingShift) (movingWrite:=movingWrite)
      (allLanes:=allLanes) (opening:=opening) (closing:=closing)
      hg ha0 hN hw ha hA h0 hc hb hp hB hd hh hr hs hinner mirrorCodec enc kPos Kroom allLanesShape blocksRoom
      source coins s epochStart row price positive A1 Bparent logical ordinal coin cursor latch ownsA ownsB writesA writesB permanentA c blank S P datum →
    TexActualSelectedFirstCueCounterPacketOutputMaterialAndSlicesAndShelfAndTimelineAndClocks (q:=q) (blocks:=blocks) (K:=K) (movingCopy:=movingCopy) (movingFit:=movingFit) (movingShift:=movingShift) (movingWrite:=movingWrite)
      (allLanes:=allLanes) (opening:=opening) (closing:=closing)
      hg ha0 hN hw ha hA h0 hc hb hp hB hd hh hr hs hinner mirrorCodec enc kPos Kroom allLanesShape blocksRoom
      source coins s epochStart row price positive A1 Bparent logical ordinal coin cursor latch ownsA ownsB writesA writesB permanentA c blank S P :=by
  intro ingress W E A D Q rawFull oldFull full allocatorStop home gr raw base U V read marked recordLeft c blank S P
    hFirstWidth local79 firstOrderEntry next C aBits lowA highA originA edgeA lift returned R wrap L e m B0 Bc u _q50
    poseA producerFact dLeftFact datum fields
  let firstPaid:=datum.firstPaid
  let allocPaid:=datum.allocPaid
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
  unfold TexActualSelectedFirstCueMeasuredTailMaterialAndSlices at fields
  let startupLocalPaid:=(if e=0 then 0 else s+(s-e+s))+(1+(if e=0 then 0 else unaryCountCompleteAt e)+m+(m+m)+s)
  let startupCut:=firstPaid+startupLocalPaid+(4*(L+L)+1+(blocks+1)*(m+m)+m+m)
  let arithPaid:=if e=0 then 2+s else u+u
  let firstCut:=startupCut+arithPaid+allocPaid+1
  let homeLen:=K*L
  let cornerPaid:=(if K%2=0 then 1 else m)+1
  let cornerAt:=firstCut+(homeLen+cornerPaid)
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
  let cut:=stagePaid+1+localPaid
  let child:=R (preCut+cut)
  let retRun:=run S finish
  let resumed:=retRun 2
  let Reset:=run S resumed
  let offset:=if K%2=0 then m-1 else 0
  let resetPaid:=2+K*m+(K*m+(m-offset)+2)
  let out:=Reset resetPaid
  let reports:=rows++texTwoTapeOriginalQuietReports retRun cur ord 0 2++texTwoTapeOriginalQuietReports Reset cur ord 0 resetPaid
  let prefixRows:=texTwoTapeOriginalQuietReports (Cmd:=OriginalPaperParallelAction k (Fin g)) (Reply:=Fin k→Fin g) R cursor ordinal 0 (preCut+cut)
  let c3:Configuration 3 A D:=⟨0,out.tapeA,out.tapeB,out.headA,out.headB⟩
  let priorPaid:=(preCut+cut)+((paid+2)+resetPaid)
  have actualCueInput:=fields.1
  have childCert:=fields.2.1
  have virtual:=fields.2.2.2.2.1
  have curEq:=fields.2.2.2.2.2.1
  have ordEq:=fields.2.2.2.2.2.2.1
  have outA:=fields.2.2.2.2.2.2.2.2.1
  have outB:=fields.2.2.2.2.2.2.2.2.2.1
  have resetCap:=fields.2.2.2.2.2.2.2.2.2.2.1
  have navChart:=fields.2.2.2.2.2.2.2.2.2.2.2.1
  have returnedLeft:=fields.2.2.2.2.2.2.2.2.2.2.2.2.1
  have mirrorAfter:=fields.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have offMirror:=fields.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have exteriorFromStartupA:=fields.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have markerA:=fields.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have navHigh:=fields.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have navOrigin:=fields.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have rawA:=fields.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have beforeEq:=fields.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have held:=fields.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have firstOld:=fields.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hitOld:=fields.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have acquired:=fields.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have restCue:=fields.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have paidPos:=childCert.1
  have retState:=childCert.2.1
  have retA:=childCert.2.2.1
  have retB:=childCert.2.2.2.1
  have childEv:=childCert.2.2.2.2.1
  have beginAt:=childCert.2.2.2.2.2.1
  have stopAt:=childCert.2.2.2.2.2.2.1
  have cert:=childCert.2.2.2.2.2.2.2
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
  have cueWork:=restCue.2.1
  have cueFence:=restCue.2.2.1
  have atOrder:=restCue.2.2.2.1
  have cueA:=restCue.2.2.2.2.1
  have cueB:=restCue.2.2.2.2.2.1
  have cueHeadA:=restCue.2.2.2.2.2.2.1
  have cueHeadB:=restCue.2.2.2.2.2.2.2.1
  have chartW:=restCue.2.2.2.2.2.2.2.2.2.1
  have cueTag:=restCue.2.2.2.2.2.2.2.2.2.2.2
  have actualLocal:=texActualSelectedEnlargedCue79FromInputReceiptMaterial kPos mirrorCodec hg hp h0 hc hb hB
    ha0 hN hw ha hA hd hh hr enc c3 rfl s blocks positive Kroom Bparent logical reached.tapeB ownsA ownsB writesA writesB actualCueInput
  have localHeadA:=actualLocal.2.2.2.2.1
  have localHeadB:=actualLocal.2.2.2.2.2.1
  have localCap:=actualLocal.2.2.2.2.2.2.2.2.2.2.1
  have heldB:=actualLocal.2.2.2.2.2.2.2.2.2.2.2.1
  have left:=actualLocal.2.2.2.2.2.2.2.2.2.2.2.2.1
  have cueHeldA:=actualLocal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have cuePayload:=actualLocal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have cueRaw:=actualLocal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have cueFlag (z : Int) : stationarySlotPayload (by decide : 0<2) (cueOut.tapeA z)=stationarySlotPayload (by decide : 0<2) (out.tapeA z) :=by
    rw [cueA]; exact cuePayload z
  have cueNav (z : Int) : texActualMovingStageNavReadMaterial hN hw ha hA hp (cueOut.tapeA z)=texActualMovingStageNavReadMaterial hN hw ha hA hp (out.tapeA z) :=by
    rw [cueA]; exact (cueHeldA z).1
  have cueCap (i : Nat) (hi : i<m) : let w:=texActualDetectorFixedShortRead hp ha hA (cueOut.tapeA (out.headA+Int.ofNat i))
      rulerLowBit w=decide (i=0) ∧ rulerHighBit w=decide (i+1=m) :=by
    rw [cueA]; exact localCap i hi
  have cueLeftEq (z : Int) (off : z≠Bc-2) : texEpochRecordLeftRead hg (cueOut.tapeB z)=texEpochRecordLeftRead hg (out.tapeB z):=by
    rw [cueB]; exact left z off
  have cueEnd (z : Int) : texActualFirstReturnBEndMaterial hd hh hr gr (cueOut.tapeB z)=texActualFirstReturnBEndMaterial hd hh hr gr (out.tapeB z):=by
    rw [cueB]; exact (heldB z).1
  have cuePoseA : cueOut.headA=A1:=cueHeadA.trans (localHeadA.trans outA)
  have cuePoseB : cueOut.headB=Bparent+Int.ofNat s:=cueHeadB.trans localHeadB
  have producerPose : producer.headA=A1+Int.ofNat (K*L-1):=producerFact firstPaid allocPaid firstOld hitOld
  have cueDLeft:=dLeftFact (startupCut+arithPaid+allocPaid) beforeBp.tapeB reached.tapeB out.tapeB cueOut.tapeB firstOld hitOld
    beforeEq held offMirror cueLeftEq
  have endAtReset (i : Nat) (hi : i≤4*L) : texActualFirstReturnBEndMaterial hd hh hr (texEpochRecordGuidePos hg)
      (out.tapeB (Bparent+Int.ofNat s+Int.ofNat i))=(if i=4*L then (1:Fin 2) else 0) :=
    actualCueInput.2.2.2.2.2.2.2.2.1 i hi
  have cueDChart (i : Nat) (hi : i≤4*L) :
      recordLeft (cueOut.tapeB (Bparent+Int.ofNat s+Int.ofNat i))=decide (i=0) ∧
      texActualFirstReturnBEndMaterial hd hh hr (texEpochRecordGuidePos hg) (cueOut.tapeB (Bparent+Int.ofNat s+Int.ofNat i))=(if i=4*L then (1:Fin 2) else 0) :=
    ⟨cueDLeft i hi,(cueEnd _).trans (endAtReset i hi)⟩
  have startupHigh (j : Nat) (hj : j<2^u) (i : Nat) (hi : i<K*m) :
      rulerHighBit (unitRulerBits (texActualMovingStageNavReadMaterial hN hw ha hA hp
        (reached.tapeA (A1+Int.ofNat (j*(K*m)+i)))))=decide (i+1=K*m) :=by
    have f:=navHigh j hj i hi
    change rulerHighBit (unitRulerBits (texActualMovingStageNavReadMaterial hN hw ha hA hp
      (reached.tapeA (c.headA+Int.ofNat (j*(K*m)+i)))))=decide (i+1=K*m) at f
    rw [poseA] at f
    exact f
  have startupOrigin (i : Nat) (hi : i<K*L) :
      texActualRetainedOriginReadMaterial ha0 hN hw ha hA hp (reached.tapeA (A1+Int.ofNat i))=decide (i=0) :=by
    let z:=c.headA+Int.ofNat i
    have lo:c.headA≤z :=le_add_of_nonneg_right (Int.ofNat_le.mpr (Nat.zero_le i))
    have upper : z≤c.headA+Int.ofNat (K*L-1) :=Int.add_le_add_left (Int.ofNat_le.mpr (by omega)) _
    have heldOrigin:=navOrigin z lo upper
    have eq : z=c.headA ↔ i=0 :=by
      dsimp [z]
      omega
    have localOrigin : texActualRetainedOriginReadMaterial ha0 hN hw ha hA hp (reached.tapeA z)=decide (i=0) :=
      heldOrigin.trans (decide_eq_decide.mpr eq)
    change texActualRetainedOriginReadMaterial ha0 hN hw ha hA hp (reached.tapeA (c.headA+Int.ofNat i))=_ at localOrigin
    rw [poseA] at localOrigin
    exact localOrigin
  have resetChart' (i : Nat) (hi : i<K*m) : let w:=out.tapeA (A1+Int.ofNat i)
      rulerHighBit (unitRulerBits (texActualMovingStageNavReadMaterial hN hw ha hA hp w))=decide (i+1=K*m) ∧
      texActualRetainedOriginReadMaterial ha0 hN hw ha hA hp w=decide (i=0) :=
    ⟨(navChart i hi).2.1,(navChart i hi).2.2.1⟩
  have resetLowEdge (i : Nat) (hi : i<K*m) : let w:=out.tapeA (A1+Int.ofNat i)
      rulerLowBit (unitRulerBits (texActualMovingStageNavReadMaterial hN hw ha hA hp w))=decide (i=0) ∧
      stationarySlotPayload (by decide : 0<2) w=(if i+1=K*m then (1:Fin 2) else 0):=
    ⟨(navChart i hi).1,(navChart i hi).2.2.2⟩
  have capChart (i : Nat) (hi : i<m) : let w:=cueOut.tapeA (A1+Int.ofNat i)
      rulerLowBit (texActualDetectorFixedShortRead hp ha hA w)=decide (i=0) ∧
      rulerHighBit (texActualDetectorFixedShortRead hp ha hA w)=decide (i+1=m) :=by
    have held:=cueCap i hi
    rw [outA] at held
    exact held
  have resetLeft : ∀ i≤4*m,recordLeft (out.tapeB (out.headB+Int.ofNat e+Int.ofNat i))=decide (i=0) :=by rw [outB]; exact returnedLeft
  have mirrorClean : ∀ z,Bparent≤z → z≤out.headB-2 → texEpochMirrorHighMarker mirrorCodec hg (out.tapeB z)=false :=by rw [outB]; exact mirrorAfter
  have cueGuide : ∀ z,cueDp+Int.ofNat (4*L+1)≤z → z<out.headB-2 →
    texEpochRecordLeftRead hg (cueOut.tapeB z)=decide (z=cueDp+Int.ofNat (4*L+1)) ∧
    (∀ l,texEpochLaneGuideRead mirrorCodec hg (cueOut.tapeB z) l=decide (l=Fin.last k ∧ z=cueDp+Int.ofNat (4*L+1)+Int.ofNat (6*m))) ∧
    texEpochMirrorHighMarker mirrorCodec hg (cueOut.tapeB z)=false :=by rw [outB]; exact chartW
  let time:=startupCut+arithPaid+allocPaid
  let seed:=texActualSelectedFullStartupOuterSeed blocks K (phaseSpliceView (0:Fin 116) c)
  let shortLow:=fun w : Fin A=>rulerLowBit (unitRulerBits (texFixedSecondARead ha hA hp (stationarySlotOld (by decide : 0<2) w)))
  have resetRaw : ∀ z,z<Bc-1 → stationarySlotOld gr (out.tapeB z)=stationarySlotOld gr (reached.tapeB z):=
    actualCueInput.2.2.2.2.2.2.2.2.2.2.1
  have cueRaw' : ∀ z,(∀ j<cueN,z≠cueLeft+Int.ofNat j) → stationarySlotOld gr (cueOut.tapeB z)=stationarySlotOld gr (out.tapeB z):=by
    intro z outside
    rw [cueB]
    exact cueRaw z outside
  have counterEvidence : TexActualCueCounterRawStopEvidenceMaterial
      (texActualOuterGuideSlotCounterLens gr (texFixedAllocatorLensWithAncestors h0 hc hb hp hB hd hr))
      oldFull seed allocatorStop (Bc-2-Int.ofNat (u-1)) u cueOut.tapeB :=
    texActualEnlargedCueCounterFromMeasuredTapesMaterial hg h0 hc hb hp hB hd hr mirrorCodec blocks s positive blocksRoom
      Bparent rawFull shortLow seed allocatorStop time beforeBp.tapeB reached.tapeB out.tapeB cueOut.tapeB
      firstOld hitOld beforeEq held resetRaw cueRaw'
  have shelfEvidence : TexActualCueShelfRawStopEvidenceMaterial
      (fun w=>texRefinedActualShortShelfObservation hb hp hB hd hr (stationarySlotOld gr w))
      oldFull seed allocatorStop Bparent e cueOut.tapeB :=
    texActualEnlargedCueShelfFromMeasuredTapesMaterial hg h0 hc hb hp hB hd hr mirrorCodec blocks s positive blocksRoom
      Bparent rawFull shortLow seed allocatorStop time beforeBp.tapeB reached.tapeB out.tapeB cueOut.tapeB
      firstOld hitOld beforeEq held resetRaw cueRaw'
  let packet : TexActualSelectedFirstCueParentPacketMaterial hp ha0 hN hw ha hA h0 hc hb hB hd hh hr hg mirrorCodec enc
      (⟨0,kPos⟩:Fin k) blank S P source coins epochStart price row s K blocks A1 Bparent (wrap c) logical ordinal cursor read marked recordLeft
      returned (lift firstOrderEntry) ownsA ownsB writesA writesB :={
    reached:=reached, producer:=producer, child:=child, finish:=finish, reset:=out, cue:=cueOut
    startupPaid:=preCut, ingressPaid:=cut, childPaid:=paid, resetPaid:=resetPaid, cuePaid:=cuePaid
    paid:=priorPaid+cuePaid, paidShape:=rfl, childPositive:=paidPos, returnState:=retState, returnA:=retA, returnB:=retB
    virt:=virt, ord:=ord, co:=co, cur:=cur, lat:=lat, logicalOut:=logicalOut, tree:=tree, childRows:=rows, childReports:=reports
    allReports:=(prefixRows++reports)++texTwoTapeOriginalQuietReports cueRun cur ord 0 cuePaid
    evidence:=childEv, treeBegin:=beginAt, treeStop:=stopAt, treeCert:=cert, virtualExit:=virtual, curEq:=curEq, ordEq:=ordEq
    resetA:=outA, resetB:=outB, resetLeft:=resetLeft, resetCap:=resetCap, inputCue:=actualCueInput, cleanMirror:=mirrorClean
    startupFlag:=markerA, producerPose:=producerPose, startupHigh:=startupHigh, startupOrigin:=startupOrigin, resetChart:=resetChart', resetExteriorA:=exteriorFromStartupA
    cueFlag:=cueFlag, cueNav:=cueNav, cueShort:=capChart, cueGuide:=cueGuide
    cueState:=atOrder, cueHeadA:=cuePoseA, cueHeadB:=cuePoseB, work:=cueWork, fence:=cueFence
  }
  unfold TexActualSelectedFirstCueCounterPacketOutputMaterialAndSlicesAndShelfAndTimelineAndClocks
  refine ⟨packet,?_⟩
  exact ⟨cueDChart,⟨cueB,cueA,cueHeadA,cueHeadB⟩,⟨⟨startupCut+arithPaid+allocPaid,firstOld,hitOld,rawA⟩,resetLowEdge⟩,cueTag,counterEvidence,acquired,⟨shelfEvidence,fields.2.2.2.2.2.2.2.1,rfl,rfl,rfl,resetRaw,⟨time,firstOld,hitOld,rfl,rfl,beforeEq,held⟩,rfl,rfl,offMirror⟩⟩

end TwoTapes.Physical.Preparation
