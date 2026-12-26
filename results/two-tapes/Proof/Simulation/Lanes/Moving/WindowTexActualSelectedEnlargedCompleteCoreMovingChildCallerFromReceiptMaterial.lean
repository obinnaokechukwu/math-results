module
public import WindowTexActualSelectedFixedR6StrictChildCallerExteriorHeaderTreeFromReceiptMaterial
public import WindowTexActualSelectedEnlargedCompleteCueCoreMaterial
public import WindowTexActualR6MovingFitShiftSeamMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback
open TwoTapes.TrailingInput TwoTapes.StagedDecoder TwoTapes.Schedule

/-- The literal same selected complete fixed P consumes exactly one genuine smaller moving-child receipt. The attained caller code2 dispatches at the two true paid ticks to range10, preserving the chosen child tree and raw exterior. -/
theorem texActualSelectedEnlargedCompleteCoreMovingChildCallerFromReceiptMaterial {q a b p h g k K opening closing:Nat}{OA:Type}
    (hg:0<h) (ha0:0<a) (hN:0<ConsumedPackedB a) (hw:0<UnitRulerB (ConsumedPackedB a))
    (ha:0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))
    (hA:0<ConsumedPackedA (ConsumedPackedA (UnitRulerB (ConsumedPackedB a))))
    (h0:0<2*b) (hc:0<TexFixedArithBase b) (hb:0<ConsumedPackedB (TexFixedArithBase b))
    (hp:0<p) (hB:0<TexFixedArithRaw b)
    (hd:0<2*(p*(UnitRulerB (TexFixedArithRaw b))))
    (hh:0<UnitRulerB (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (hr:0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (hs:0<UnaryShortShelfB (ConsumedPackedB (TexFixedArithBase b)))
    (hinner:0<UnitRulerB (UnaryShortShelfB (ConsumedPackedB (TexFixedArithBase b))))
    (D:(Fin (k+1)→Bool)≃Fin h) (enc:Fin p≃(Fin k→Fin g×Bool)) (hk:0<k)
    (source:CommandSchedule (OriginalPaperParallelAction k (Fin g))) (coins:CoinTable)
    (epochStart price parentRow s e j:Nat) (_strict:e<s) (Aj Bc:Int)
    (permanentA:Option (TexTwoTapeOriginalWord (2*TexSelectedAllocatorFullA p a) (TexEpochRecordGuideSize h*TexFixedArithFullB p b))→OA)
    (ownsA ownsB writesA writesB:Int→Prop) :
    let blocks:=k+10
    let allLanes:=k*(315+2*k)+10
    let ingress:=texActualR6FirstDirectIngressModeCountMaterial k
    let W:=texActualSelectedEnlargedCompleteControllerWidthsMaterial k K
    let A:=2*TexSelectedAllocatorFullA p a
    let BSize:=TexEpochRecordGuideSize h*TexFixedArithFullB p b
    let Q:=q+texActualR6CoreExtraMaterial W+texActualEpochGlobalExtraMaterial opening closing+1
    ∀ (old:Table q A BSize)
      (baseRest:Fin (texActualR6CoreExtraMaterial W)→Fin A→Fin BSize→Instruction (q+texActualR6CoreExtraMaterial W) A BSize)
      (T:TexActualEpochGlobalPhaseTablesMaterial A BSize opening closing)
      (rootEntry:Fin (q+texActualR6CoreExtraMaterial W)) (blank:Fin g) (blankWord:Fin BSize),

    let allocatorStop:=texActualR6EnlargedSelectedStartupStopMaterial blocks K k (texOriginalActualMovingFullReturnCount K k+20)
      (texActualDetectorAllFitCount k) (texOriginalActualAllSuccessfulShiftCount k) (112+(k+116)*(k-1+1)) allLanes ingress
    let home:=texActualSelectedStartupHomeMaterial ha0 hN hw ha hA hp
    let rootLow:=texActualSelectedStartupSlotLowMaterial hN hw ha hA hp
    let workHigh:=fun w:Fin A=>rulerHighBit (unitRulerBits (texFixedSecondARead ha hA hp (stationarySlotOld (by decide:0<2) w)))
    let gr:=texEpochRecordGuidePos hg
    let raw:=packedUnaryCount (ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))
      (UnitRulerB (UnaryShortShelfB (ConsumedPackedB (TexFixedArithBase b)))) ha hinner
      (fun _=>false) (fun _=>false) (fun _=>false)
    let base:=texPreparedBankCountCodec hA hp hB hp hd hr raw
    let U:=texActualOuterASelectedCountCodecMaterial (texOriginalActualOuterGuideCountCodec base hg)
    let V:=texNestedChildRecordView hp (⟨fun d l=>(enc d l).1,fun d l=>(enc d l).2⟩ : TexStationaryRecordView p k g)
    let read:=fun w l=>V.symbol (U.keepB w) l
    let token:=fun w=>U.token (U.keepB w)
    let first:=fun w=>U.first (U.keepB w)
    let last:=fun w=>U.last (U.keepB w)
    let marked:=fun w l=>V.marked (U.keepB w) l
    let stationaryB:=texActualSelectedStationaryEndpointObserveMaterial (a:=A) hp h0 hc hb hB hd hh hr hg
    let recordLeft:=texEpochRecordLeftRead hg
    let put:=texActualSharedUnitPutMaterial hp hd hh hr gr enc
    let unit:=texActualEpochFixedUnitBankMaterial (a:=A) blank read put
    let launch:=texActualEpochFixedUnitLaunchMaterial blankWord
    let core:=texActualSelectedEnlargedCompleteCueCoreMaterial (K:=K) hg ha0 hN hw ha hA h0 hc hb hp hB hd hh hr hs hinner D enc hk blank old baseRest
    let lift:=@texActualEpochSentinelOldModeMaterial (q+texActualR6CoreExtraMaterial W) opening closing
    let zero:=lift (texActualR6ZeroModeMaterial q W)
    let returned:=lift (texActualR6ReturnedModeMaterial q W)
    let peek:=lift (texActualR6PeekModeMaterial q W)
    let entry:=lift (texActualR6PreparedModeMaterial q W)
    let code:=@texActualLaneGuideCallerCode (TexEpochRecordGuideSize h) (TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw b))))) gr
    let resume:=lift (texActualR6CoreModeMaterial q W 10 (⟨0,by change 0<texOriginalActualMovingFullReturnCount K k+20; omega⟩ : Fin W.movingCopy))
    let prod:=texActualR6StartupSentinelProducerEpochMaterial q opening closing W allocatorStop
    let live:=texActualR6StartupSentinelHomeEpochMaterial q opening closing W 0
    let done:=texActualR6StartupSentinelHomeEpochMaterial q opening closing W 1
    let S:=texActualEpochSentinelTableMaterial core code token T (texActualR6PeekModeMaterial q W)
      rootEntry (texActualR6ZeroModeMaterial q W) prod live done home rootLow
    let P:=texUnitSplitOriginalProgram S zero returned launch workHigh unit
    ∀ (child : Configuration Q A BSize) (logical : TexActualVirtualRecordMaterial k g)
      (ctrl : Fin 1) (ordinal coin cursor : Nat)
      (latch : Option (LatchedInput (OriginalPaperParallelAction k (Fin g)))),
    ownsB (Bc-1) →
    code (child.tapeB (Bc-1))=(2:Fin 4) →
    TexActualRecursiveFrameInputMaterial zero entry workHigh token first last U V source epochStart (parentRow*arity s+j) e K (blocks+15)
      Aj Bc child logical ordinal cursor ownsA ownsB writesA writesB →
    TexActualRecursiveI4EndpointReceiptMaterial P source coins returned read marked token first last permanentA stationaryB recordLeft
      epochStart price (parentRow*arity s+j) e K (blocks+15) Aj Bc child logical ctrl ordinal coin cursor latch ownsA ownsB →
    let start:=texActualNonrootPhysicalWrap (u:=10*BSize^5+1) child ctrl ordinal coin cursor latch
    ∃ (paid : Nat)(finish : Configuration Q A BSize)(virt : Fin 1)(ord co cur : Nat)
      (lat : Option (LatchedInput (OriginalPaperParallelAction k (Fin g))))
      (rows : List (TrailingReport 2 (OriginalPaperParallelAction k (Fin g)) (Fin k→Fin g)))
      (out : TexActualVirtualRecordMaterial k g)(tree : ClockTree),
      let R:=run S finish
      let W (x : Configuration Q A BSize):=texActualNonrootPhysicalWrap (u:=10*BSize^5+1) x virt ord co cur lat
      0<paid ∧ finish.state=returned ∧ finish.headA=Aj ∧ finish.headB=Bc ∧
      texUnitOriginalRunWork (originalPaperPreDriver P) source coins paid start=some (W finish,rows) ∧
      finish.tapeB (Bc-1)=child.tapeB (Bc-1) ∧
      R 1=⟨peek,finish.tapeA,finish.tapeB,Aj,Bc-1⟩ ∧
      R 2=⟨resume,finish.tapeA,finish.tapeB,Aj,Bc⟩ ∧
      code ((R 1).tapeB (R 1).headB)=(2:Fin 4) ∧
      (∀ t≤2,texUnitOriginalRunWork (originalPaperPreDriver P) source coins (paid+t) start=
        some (W (R t),rows++texTwoTapeOriginalQuietReports R cur ord 0 t)) ∧
      (∀ t≤paid+2,∀ z rs,texUnitOriginalRunWork (originalPaperPreDriver P) source coins t start=some (z,rs)→
        ownsA (z.work.header.heads 0) ∧ ownsB (z.work.header.heads 1)) ∧
      TexActualVirtualExitMaterial source (2^e) cursor (Bc+Int.ofNat e) read marked
        child (R 2) logical out (rows++texTwoTapeOriginalQuietReports R cur ord 0 2) ∧
      cur=cursor+2^e ∧ ord=ordinal+2^e ∧
      TexActualRelativeChildTreeEvidenceMaterial P source coins read marked epochStart price e
        parentRow (arity s) j paid tree finish rows ∧
      texActualTreeBegin tree=0 ∧ texActualTreeStop tree=paid ∧
      ClockTree.TexActualExponentCertificate source epochStart price e (parentRow*arity s+j) tree ∧
      (∀ i≤4*2^e,stationaryB ((W (R 2)).work.tape (1,Bc+Int.ofNat e+Int.ofNat i))=
        stationaryB (start.work.tape (1,Bc+Int.ofNat e+Int.ofNat i))) ∧
      (0<e→∀ i≤4*2^e,recordLeft ((R 2).tapeB (Bc+Int.ofNat e+Int.ofNat i))=decide (i=0)) ∧
      (e=0→∀ i≤4*2^e,recordLeft ((R 2).tapeB (Bc+Int.ofNat e+Int.ofNat i))=
        recordLeft (child.tapeB (Bc+Int.ofNat e+Int.ofNat i))) ∧
      (∀ t≤paid,∀ z rs,texUnitOriginalRunWork (originalPaperPreDriver P) source coins t start=some (z,rs) →
        (∀ j,j<Aj ∨ Aj+Int.ofNat (K*2^e)≤j → z.work.tape (0,j)=start.work.tape (0,j)) ∧
        (∀ j,j<Bc ∨ Bc+Int.ofNat ((blocks+15)*2^e)≤j → z.work.tape (1,j)=start.work.tape (1,j)) ∧
        (∀ j,permanentA (z.work.tape (0,j))=permanentA (start.work.tape (0,j)))) ∧
      (∀ j,j<Aj ∨ Aj+Int.ofNat (K*2^e)≤j → (R 2).tapeA j=child.tapeA j) ∧
      (∀ j,j<Bc ∨ Bc+Int.ofNat ((blocks+15)*2^e)≤j → (R 2).tapeB j=child.tapeB j) ∧
      (∀ j,permanentA ((W (R 2)).work.tape (0,j))=permanentA (start.work.tape (0,j))) ∧
      (∀ i<e,
        let y:=(R 2).tapeB (Bc+Int.ofNat i)
        let x:=child.tapeB (Bc+Int.ofNat i)
        (token y,first y,last y)=(token x,first x,last x)) ∧
      (e=0 → token ((R 2).tapeB Bc)=false ∧ paid=13) ∧
      (∀ t≤paid,∀ z rs,texUnitOriginalRunWork (originalPaperPreDriver P) source coins t start=some (z,rs)→
        Aj≤z.work.header.heads 0 ∧ z.work.header.heads 0<Aj+Int.ofNat (K*2^e) ∧
        Bc≤z.work.header.heads 1 ∧ z.work.header.heads 1<Bc+Int.ofNat ((blocks+15)*2^e)) :=by
  intro blocks allLanes ingress W A BSize Q old baseRest T rootEntry blank blankWord
    allocatorStop home rootLow workHigh gr raw base U V read token first last marked stationaryB recordLeft
    put unit launch core lift zero returned peek entry code resume prod live done S P child logical ctrl ordinal coin cursor latch ownCode authored input chosen start
  let movingTable:=texActualR6ConcreteMovingEntryTableMaterial hN hw ha hA h0 hc hb hp hB hd hh hr hg D enc
  let rawFull:=texActualSelectedFullStartupRawTable ha0 hN hw ha hA hp h0 hc hb hp hB hd hr hs hinner
      (texFixedActualOriginalPrepared116Material ha hA hp hb hp hB hd hr hs hinner) blocks K
  let full:=texActualR6EnlargedCleanGuidedFullStartupMaterial D hg blocks rawFull
      (fun w:Fin A=>rulerLowBit (unitRulerBits (texFixedSecondARead ha hA hp (stationarySlotOld (by decide:0<2) w))))
  let oldA:=texActualParkedASeekMaterial (b:=BSize) (fun w:Fin A=>home (stationarySlotOld (by decide:0<2) w)) .reverse
  let hiB:=fun w:Fin BSize=>rulerHighBit (unitRulerBits (texFixedSecondBRead hb hp hB hd hr (stationarySlotOld gr w)))
  let loB:=fun w:Fin BSize=>rulerLowBit (unitRulerBits (texFixedSecondBRead hb hp hB hd hr (stationarySlotOld gr w)))
  let H:=texRefinedActualPostAllocatorRightCornerTable (a:=A) hiB
  let longLo:=fun w:Fin A=>rulerLowBit (unitRulerBits (texPreparedChildRawA hA hp (stationarySlotOld (by decide:0<2) w)))
  let longHi:=fun w:Fin A=>rulerHighBit (unitRulerBits (texPreparedChildRawA hA hp (stationarySlotOld (by decide:0<2) w)))
  let shortLo:=fun w:Fin A=>rulerLowBit (unitRulerBits (texFixedSecondARead ha hA hp (stationarySlotOld (by decide:0<2) w)))
  let B:=texRefinedActualReverseTwoSidedBpBank hg h0 hc hb hp hB hd hr blocks longLo longHi shortLo workHigh
  let F:=texActualOuterGuideSlotCounterLens gr (texFixedAllocatorLensWithAncestors h0 hc hb hp hB hd hr)
  let parentRight:=fun w=>decide (texRefinedActualFullBpRead hg h0 hc hb hp hB hd hr w=(1:Fin 2))
  let low:=fun w=>rulerLowBit (texActualDetectorFixedShortRead hp ha hA w)
  let high:=fun w=>rulerHighBit (texActualDetectorFixedShortRead hp ha hA w)
  let slotLow:=fun w=>rulerLowBit (unitRulerBits (texActualMovingStageNavReadMaterial hN hw ha hA hp w))
  let incoming:=texActualAllMovingIncomingTableMaterial hk hp hd hh hr hg D enc low high slotLow
  let post:=texActualR6ConcreteMovingPostBanksMaterial hk ha0 hN hw ha hA h0 hc hb hp hB hd hh hr hg D enc
  let late:=texActualSelectedEnlargedCompleteLateDirectMaterial W hk ha0 hN hw ha hA h0 hc hb hp hB hd hh hr hg enc blank baseRest
  let body:=texOriginalActualMovingFullReturnTable (K:=K) hk ha0 hN hw ha hA hp hd hh hr hg D enc loB hiB
  let decision:=texOriginalActualMovingLastDecisionTable (a:=A) F D hg ⟨0,hk⟩ parentRight
  let returnRest:=texActualR6MovingReturnSuffixMaterial (K:=K) (k:=k) W rfl rfl rfl body decision late
  let entryRest:=texActualR6MovingEntrySuffixMaterial W movingTable returnRest
  let prep:=texActualR6ConcreteFirstCounterMovingPreparationBanksMaterial hk hN hw ha hA h0 hc hb hp hB hd hh hr hg D enc blank
  let preRest:=texActualR6MovingPrefixSuffixMaterial W prep incoming entryRest
  let postRest:=texActualR6MovingPostSuffixMaterial W rfl post preRest
  let fitShift:=texActualR6MovingFitShiftSuffixMaterial W rfl rfl rfl hk hp hd hh hr hg D enc low high slotLow parentRight hiB loB postRest
  let n8:=texActualR6OneLaneCountMaterial k*(k-1+1)+10
  have exactWidth:n8=allLanes:=texActualSelectedDistinctHighAllLanePrefixWidthMaterial k hk
  have np8:0<n8:=by rw [exactWidth]; dsimp [allLanes]; omega
  have room8:n8≤W.epochAllLaneModes:=by rw [exactWidth]; rfl
  let bank8:=texActualSelectedAllLanePhysicalTableMaterial hk ha0 hN hw ha hA hp hb hB hd hh hr D hg enc blank
  let hOrder:13≤W.epochAllLaneModes:=texActualFirstOrderAllLaneRoomMaterial k hk
  let order:=texActualSelectedFirstOrderTableMaterial hk D hg hp ha hA hd hh hr enc
  let fallback:=texActualR6AllLanePhysicalRestMaterial W np8 room8 bank8 fitShift
  let rest:=texActualR6FirstOrderPrefixSuffixMaterial W hOrder order fallback
  let local79:=texActualFirstReturnSelectedCue79TableMaterial hk D hg hp h0 hc hb hB hN hw ha hA hd hh hr enc
  let firstOrderEntry:=texActualR6FirstOrderEntryMaterial q W hOrder
  let restDirect:=texActualR6Cue79ReturnDirectMaterial W hk local79 (44:Fin 79) (78:Fin 79) firstOrderEntry rest
  let next:=texActualR6Cue79ReturnEmbedIndexMaterial W hk 0
  let C:=texActualSelectedCleanFirstDirectConcreteBanksMaterial hp hN hw ha hA h0 hc hb hB hd hh hr hg hk D enc
  let resetPut:=texActualFirstReturnRepaintPutMaterial (r:=p) (a:=a) ha0 hN hw ha hA hp
  let bBits:=texActualFirstReturnSelectedBShortBitsMaterial (p:=p) (b:=b) (g:=h) hb hp hB hd hr hg
  let aBits:=texActualFirstReturnSelectedANavBitsMaterial (r:=p) (a:=a) hN hw ha hA hp
  let resetLoB:=fun w:Fin BSize=>rulerLowBit (bBits w)
  let resetHiB:=fun w:Fin BSize=>rulerHighBit (bBits w)
  let resetLowA:=fun w:Fin A=>rulerLowBit (aBits w)
  let repaintStart:=texActualR6FirstResetEmbedIndexMaterial W 0
  let direct:=texActualR6FirstResetDirectMaterial W resetPut resetLoB resetHiB resetLowA next restDirect
  let movingEntry:Fin W.movingCopy:=⟨0,by change 0<texOriginalActualMovingFullReturnCount K k+20; exact (by decide : 0<20).trans_le (Nat.le_add_left 20 _)⟩
  let ingressEntry:=texActualR6FirstIngressEntryMaterial W rfl
  let suffix:=texActualR6FirstIngressSuffixMaterial W rfl C rest
  exact texActualSelectedFixedR6StrictChildCallerExteriorHeaderTreeFromReceiptMaterial W ha0 hN hw ha hA hp h0 hc hb hB hp hd hh hr hg hinner enc
    old full allocatorStop H B ingressEntry direct suffix repaintStart movingEntry T rootEntry blank blankWord permanentA
    source coins epochStart price s e parentRow (arity s) j K (blocks+15) _strict Aj Bc (2:Fin 4) (by decide) ownsA ownsB writesA writesB
    child logical ctrl ordinal coin cursor latch ownCode authored input chosen

end TwoTapes.Physical.Preparation
