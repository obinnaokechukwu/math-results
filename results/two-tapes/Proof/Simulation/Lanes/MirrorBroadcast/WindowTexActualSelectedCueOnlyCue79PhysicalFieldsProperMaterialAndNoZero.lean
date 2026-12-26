module
public import WindowTexActualSelectedEnlargedGuidedCueOnlyParentPacketMaterial
public import WindowTexActualSelectedEnlargedCue79OriginalFieldsFromInputReceiptMaterial
public import WindowTexActualSelectedEnlargedCue79ReadyCutMaterial
public import WindowTexActualR6EpochSentinelCue79ReturnPaidMaterial
public import WindowTexActualSelectedFirstCueLocalBindingMaterial
public import WindowTexActualMeasuredMountedOriginalFieldsAndProperMaterial
public import WindowTexActualR6CueOnlyAllLaneRetagModeAndPoseMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

theorem texActualSelectedCueOnlyCue79PhysicalFieldsProperMaterialAndNoZero
    {q a b p h g k blocks K movingCopy movingFit movingShift movingWrite allLanes opening closing : Nat}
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
    (enc : Fin p≃(Fin k → Fin g×Bool)) (kPos : 0<k)
    (allLanesShape : allLanes=k*(315+2*k)+10) (Kroom:8≤K)
    (s:Nat) (positive:0<s) (Bparent:Int) (logical:TexActualVirtualRecordMaterial k g)
    (ownsA ownsB writesA writesB:Int→Prop) :
    let ingress:=texActualR6FirstDirectIngressModeCountMaterial k
    let W:=texActualR6EnlargedSelectedStartupWidthsMaterial blocks K k movingCopy movingFit movingShift movingWrite allLanes ingress
    let E:=texActualEpochGlobalExtraMaterial opening closing
    let A:=2*TexSelectedAllocatorFullA p a
    let D:=TexEpochRecordGuideSize h*TexFixedArithFullB p b
    let Q:=q+texActualR6CoreExtraMaterial W+E+1
    let rawFull:=texActualSelectedFullStartupRawTable ha0 hN hw ha hA hp h0 hc hb hp hB hd hr hs hinner
      (texFixedActualOriginalPrepared116Material ha hA hp hb hp hB hd hr hs hinner) blocks K
    let _oldFull:=texActualSelectedOuterStartupTable hg rawFull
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
    let token:=fun w=>U.token (U.keepB w)
    ∀ (old : Table q A D)
      (restLater : Fin (texActualR6CoreExtraMaterial W) → Fin A → Fin D → Instruction (q+texActualR6CoreExtraMaterial W) A D)
      (movingEntry : Fin W.movingCopy)
      (T : TexActualEpochGlobalPhaseTablesMaterial A D opening closing)
      (rootEntry : Fin (q+texActualR6CoreExtraMaterial W))
      (blank : Fin g) (reset cue : Configuration Q A D) (cuePaid:Nat) (reached:Int→Fin D),
    let hLane : 0<W.lanes:=kPos
    let hFirstWidth : 13≤W.epochAllLaneModes:=by change 13≤allLanes; rw [allLanesShape]; exact texActualFirstOrderAllLaneRoomMaterial k kPos
    let firstOrder:=texActualSelectedFirstOrderTableMaterial kPos mirrorCodec hg hp ha hA hd hh hr enc
    let allWidth : W.epochAllLaneModes=k*(315+2*k)+10:=allLanesShape
    let fallback:=texActualR6SelectedAllLanePhysicalRestMaterial W kPos allWidth ha0 hN hw ha hA hp hb hB hd hh hr mirrorCodec hg enc blank restLater
    let rest:=texActualR6FirstOrderPrefixSuffixMaterial W hFirstWidth firstOrder fallback
    let local79:=texActualFirstReturnSelectedCue79TableMaterial kPos mirrorCodec hg hp h0 hc hb hB hN hw ha hA hd hh hr enc
    let firstOrderEntry:=texActualR6FirstOrderEntryMaterial q W hFirstWidth
    let restDirect:=texActualR6Cue79ReturnDirectMaterial W hLane local79 (44:Fin 79) (78:Fin 79) firstOrderEntry rest
    let next:=texActualR6Cue79ReturnEmbedIndexMaterial W hLane 0
    let width : texActualR6CoreRangeWidthMaterial W 14=texActualR6FirstDirectIngressModeCountMaterial k :=rfl
    let C:=texActualSelectedCleanFirstDirectConcreteBanksMaterial hp hN hw ha hA h0 hc hb hB hd hh hr hg kPos mirrorCodec enc
    let ingressEntry:=texActualR6FirstIngressEntryMaterial W width
    let suffix:=texActualR6FirstIngressSuffixMaterial W width C rest
    let resetPut:=texActualFirstReturnRepaintPutMaterial (r:=p) (a:=a) ha0 hN hw ha hA hp
    let bBits:=texActualFirstReturnSelectedBShortBitsMaterial (p:=p) (b:=b) (g:=h) hb hp hB hd hr hg
    let loB:=fun w : Fin D=>rulerLowBit (bBits w)
    let hiB:=fun w : Fin D=>rulerHighBit (bBits w)
    let aBits:=texActualFirstReturnSelectedANavBitsMaterial (r:=p) (a:=a) hN hw ha hA hp
    let lowA:=fun w : Fin A=>rulerLowBit (aBits w)
    let _highA:=fun w : Fin A=>rulerHighBit (aBits w)
    let _originA:=fun w : Fin A=>texSelectedAllocatorRawOrigin ha0
      (texActualFirstReturnSelectedANavWordMaterial (r:=p) (a:=a) hN hw ha hA hp w)
    let _edgeA:=fun w : Fin A=>stationarySlotPayload (p:=2) (h:=TexSelectedAllocatorFullA p a) (by decide) w
    let repaintStart:=texActualR6FirstResetEmbedIndexMaterial W 0
    let direct:=texActualR6FirstResetDirectMaterial W resetPut loB hiB lowA next restDirect
    let core:=texActualR6CoreDispatchedRowsMaterial W gr hd hr old full allocatorStop oldA H B ingressEntry direct suffix repaintStart movingEntry
    let lift:=@texActualEpochSentinelOldModeMaterial (q+texActualR6CoreExtraMaterial W) opening closing
    let returned:=lift (texActualR6ReturnedModeMaterial q W)
    let zero:=lift (texActualR6ZeroModeMaterial q W)
    let code:=@texActualLaneGuideCallerCode (TexEpochRecordGuideSize h)
      (TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw b))))) gr
    let prod:=texActualR6StartupSentinelProducerEpochMaterial q opening closing W allocatorStop
    let live:=texActualR6StartupSentinelHomeEpochMaterial q opening closing W 0
    let done:=texActualR6StartupSentinelHomeEpochMaterial q opening closing W 1
    let S:=texActualEpochSentinelTableMaterial core code token T (texActualR6PeekModeMaterial q W)
      rootEntry (texActualR6ZeroModeMaterial q W) prod live done home low
    let L:=2^s
    let e:=texShortExponent s
    let m:=2^e
    reset.state=lift (texActualR6Cue79ReturnModeMaterial q W hLane 0) →
    cue.state=lift firstOrderEntry →
    TexActualSelectedFirstCueLocalBindingMaterial kPos mirrorCodec hg hp h0 hc hb hB hN hw ha hA hd hh hr enc
      reset cue s blocks Bparent →
    TexActualSelectedEnlargedCue79InputReceiptMaterial (K:=K) hg hp h0 hc hb hB hN hw ha hA hd hh hr enc
      (phaseSpliceView (0:Fin 3) reset) s blocks Bparent logical reached ownsA ownsB writesA writesB →
    let Bc:=Bparent+Int.ofNat s+Int.ofNat (4*L+1+(blocks+2)*m)
    let Dp:=Bparent+Int.ofNat s
    let n:=2*(2*m)+1
    let Dleft:=Dp+Int.ofNat (2*L)-Int.ofNat (2*m)
    let Dhigh:=Dleft+Int.ofNat (2*(2*m))
    let capPaid:=2+m+(m+m+2)
    let stagePaid:=(if e=0 then 1 else e)+n+n
    let destPaid:=((2+((Bc-2-Bparent).toNat+1)+s)+((4*L+1)+(4*L+1-2*L)))+(n+n)
    let homePaid:=n+((Dhigh-Bparent).toNat+1)+s
    let cueClock:=capPaid+(1+(stagePaid+(if e=0 then 0 else 1+e)+(destPaid+n+homePaid)))
    cuePaid=cueClock →
    let Aobs:=texActualRootSelectedDeepAReadMaterial ha0 hN hw ha hA hp
    let Bobs:=texActualHeaderDigitObserveMaterial hd hr gr
    run S reset cuePaid=cue ∧
    (∀t≤cuePaid,(∀z,Aobs ((run S reset t).tapeA z)=Aobs (reset.tapeA z)) ∧
        (∀z,Bobs ((run S reset t).tapeB z)=Bobs (reset.tapeB z)) ∧ (run S reset t).state≠returned) ∧
    (∀t<cuePaid,(run S reset t).state≠zero) :=by
  intro ingress W E A D Q rawFull oldFull full allocatorStop home low high oldA gr highB H longLo longHi shortLo shortHi B raw base U token
    old restLater movingEntry T rootEntry blank reset cue cuePaid reached hLane hFirstWidth firstOrder allWidth fallback rest local79 firstOrderEntry restDirect next width C ingressEntry suffix
    resetPut bBits loB hiB aBits lowA highA originA edgeA repaintStart direct core lift returned zero code prod live done S L e m
    resetMode cueMode binding input Bc Dp n Dleft Dhigh capPaid stagePaid destPaid homePaid cueClock clockEq Aobs Bobs
  let c3:=phaseSpliceView (0:Fin 3) reset
  let seed:=phaseSpliceOldCfg 67 (phaseSpliceOldCfg 7 (phaseSpliceOldCfg 2 c3))
  let mode:=fun i:Fin 79=>lift (texActualR6Cue79ReturnModeMaterial q W hLane i)
  let output:=fun i:Fin 79=>lift (texActualR6Cue79ReturnOutputMaterial q W hLane 44 78 firstOrderEntry i)
  have localReceipt:=texActualSelectedEnlargedCue79ReadyCutMaterial kPos mirrorCodec hg hp h0 hc hb hB ha0 hN hw ha hA hd hh hr enc
    c3 rfl s blocks positive Kroom Bparent logical reached ownsA ownsB writesA writesB input
  have nextApart:=texActualR6Cue79FirstOrderEntryApartMaterial q W hLane hFirstWidth
  have actual:=texActualR6EpochSentinelCue79ReturnPaidMaterial W hLane gr hd hr old full allocatorStop oldA H B ingressEntry
    resetPut loB hiB lowA local79 44 78 firstOrderEntry nextApart rest suffix movingEntry token T rootEntry home low seed cueClock
    localReceipt.1 localReceipt.2.2.1 localReceipt.2.2.2
  have seedEq:texActualMovingRetagCfgMaterial mode seed=reset:=
    texActualRetagCfgOfFieldsMaterial mode seed reset resetMode.symm rfl rfl rfl rfl
  have replay:∀t≤cueClock,run S reset t=texActualMovingRetagCfgMaterial output (run local79 seed t):=by
    intro t ht
    have h:=actual.1 t ht
    change run S (texActualMovingRetagCfgMaterial mode seed) t=texActualMovingRetagCfgMaterial output (run local79 seed t) at h
    rw [seedEq] at h
    exact h
  have endMode:(run S reset cueClock).state=lift firstOrderEntry:=by
    have h:=actual.2.2.2
    change (run S (texActualMovingRetagCfgMaterial mode seed) cueClock).state=lift firstOrderEntry at h
    rw [seedEq] at h
    exact h
  have endState:output (run local79 seed cueClock).state=cue.state:=
    (congrArg Configuration.state (replay cueClock le_rfl)).symm.trans (endMode.trans cueMode.symm)
  have endEq:texActualMovingRetagCfgMaterial output (run local79 seed cueClock)=cue:=
    texActualRetagCfgOfFieldsMaterial output (run local79 seed cueClock) cue endState
      binding.2.1.symm binding.1.symm binding.2.2.1.symm binding.2.2.2.symm
  have away:∀i,output i≠returned:=by
    intro i bad
    have eq:=texActualEpochSentinelOldModeInjectiveMaterial opening closing bad
    change texActualR6Cue79ReturnOutputMaterial q W hLane 44 78 firstOrderEntry i=texActualR6ReturnedModeMaterial q W at eq
    unfold texActualR6Cue79ReturnOutputMaterial at eq
    split at eq
    · exact (texActualR6CorePhysicalBankOutsideDispatchMaterial q W 8 (by decide)
        (texActualR6FirstOrderEmbedIndexMaterial W hFirstWidth 0)).2.1 eq
    · exact (texActualR6CorePhysicalBankOutsideDispatchMaterial q W 6 (by decide)
        (texActualR6Cue79ReturnEmbedIndexMaterial W hLane i)).2.1 eq
  have localFields:=texActualSelectedEnlargedCue79OriginalFieldsFromInputReceiptMaterial kPos mirrorCodec hg hp h0 hc hb hB ha0 hN hw ha hA hd hh hr enc
    c3 rfl s blocks positive Kroom Bparent logical reached ownsA ownsB writesA writesB input
  have fields:=texActualMeasuredMountedOriginalFieldsAndProperMaterial S local79 reset seed output returned cueClock Aobs Bobs replay
    localFields.1 localFields.2 away
  rw [clockEq]
  refine ⟨(replay cueClock le_rfl).trans endEq,fields,?_⟩
  intro t ht
  have safe:(run S (texActualMovingRetagCfgMaterial mode seed) t).state≠zero:=actual.2.1 t ht
  rw [seedEq] at safe
  exact safe

end TwoTapes.Physical.Preparation
