module
public import WindowTexActualSelectedEnlargedCompleteControllerRestMaterial
public import WindowTexActualSelectedEnlargedGuidedCueOnlyThroughInitialAllLanesRawEvidenceMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback
open TwoTapes.TrailingInput TwoTapes.StagedDecoder

/-- Literal finite control widths of the distinct enlarged actual
selected recursive controller. Logical lane k and physical reserve
k+10 are separate; all other measured bank widths are fixed. -/
def texActualSelectedEnlargedCompleteControllerWidthsMaterial (k K:Nat) : TexActualR6CoreWidthsMaterial :=
  texActualR6EnlargedSelectedStartupWidthsMaterial (k+10) K k (texOriginalActualMovingFullReturnCount K k+20)
    (texActualDetectorAllFitCount k) (texOriginalActualAllSuccessfulShiftCount k)
    (112+(k+116)*(k-1+1)) (k*(315+2*k)+10) (texActualR6FirstDirectIngressModeCountMaterial k)

/-- One chosen concrete core. This is exactly the current literal
cue-only startup/first-return/all-lane overlay with complete selected
moving and late rest from the outset. No source clock, configuration,
per-frame choice or future trace enters this static parameter list.
The base rows and old legacy table remain explicit fixed arguments. -/
def texActualSelectedEnlargedCompleteCueCoreMaterial {q a b p h g k K:Nat}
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
    (mirrorCodec:(Fin (k+1)→Bool)≃Fin h) (enc:Fin p≃(Fin k→Fin g×Bool)) (kPos:0<k) (blank:Fin g) :
    let W:=texActualSelectedEnlargedCompleteControllerWidthsMaterial k K
    let A:=2*TexSelectedAllocatorFullA p a
    let D:=TexEpochRecordGuideSize h*TexFixedArithFullB p b
    Table q A D→
    (Fin (texActualR6CoreExtraMaterial W)→Fin A→Fin D→Instruction (q+texActualR6CoreExtraMaterial W) A D)→
    Table (q+texActualR6CoreExtraMaterial W) A D :=
  fun old baseRest=>
    let blocks:=k+10
    let movingCopy:=texOriginalActualMovingFullReturnCount K k+20
    let movingFit:=texActualDetectorAllFitCount k
    let movingShift:=texOriginalActualAllSuccessfulShiftCount k
    let movingWrite:=112+(k+116)*(k-1+1)
    let allLanes:=k*(315+2*k)+10
    let ingress:=texActualR6FirstDirectIngressModeCountMaterial k
    let W:=texActualSelectedEnlargedCompleteControllerWidthsMaterial k K
    let A:=2*TexSelectedAllocatorFullA p a
    let D:=TexEpochRecordGuideSize h*TexFixedArithFullB p b
    let rawFull:=texActualSelectedFullStartupRawTable ha0 hN hw ha hA hp h0 hc hb hp hB hd hr hs hinner
      (texFixedActualOriginalPrepared116Material ha hA hp hb hp hB hd hr hs hinner) blocks K
    let full:=texActualR6EnlargedCleanGuidedFullStartupMaterial mirrorCodec hg blocks rawFull
      (fun w : Fin A=>rulerLowBit (unitRulerBits (texFixedSecondARead ha hA hp (stationarySlotOld (by decide : 0<2) w))))
    let allocatorStop:=texActualR6EnlargedSelectedStartupStopMaterial blocks K k movingCopy movingFit movingShift movingWrite allLanes ingress
    let home:=texActualSelectedStartupHomeMaterial ha0 hN hw ha hA hp
    let oldA:=texActualParkedASeekMaterial (b:=D) (fun w : Fin A=>home (stationarySlotOld (by decide : 0<2) w)) .reverse
    let gr:=texEpochRecordGuidePos hg
    let highB:=fun w : Fin D=>rulerHighBit (unitRulerBits (texFixedSecondBRead hb hp hB hd hr (stationarySlotOld gr w)))
    let H:=texRefinedActualPostAllocatorRightCornerTable (a:=A) highB
    let longLo:=fun w : Fin A=>rulerLowBit (unitRulerBits (texPreparedChildRawA hA hp (stationarySlotOld (by decide : 0<2) w)))
    let longHi:=fun w : Fin A=>rulerHighBit (unitRulerBits (texPreparedChildRawA hA hp (stationarySlotOld (by decide : 0<2) w)))
    let shortLo:=fun w : Fin A=>rulerLowBit (unitRulerBits (texFixedSecondARead ha hA hp (stationarySlotOld (by decide : 0<2) w)))
    let shortHi:=fun w : Fin A=>rulerHighBit (unitRulerBits (texFixedSecondARead ha hA hp (stationarySlotOld (by decide : 0<2) w)))
    let B:=texRefinedActualReverseTwoSidedBpBank hg h0 hc hb hp hB hd hr blocks longLo longHi shortLo shortHi
    let restLater:=texActualSelectedEnlargedCompleteControllerRestMaterial kPos ha0 hN hw ha hA h0 hc hb hp hB hd hh hr hg mirrorCodec enc blank
      blocks K allLanes ingress baseRest
    let hLane:0<W.lanes:=kPos
    let hFirstWidth:13≤W.epochAllLaneModes:=texActualFirstOrderAllLaneRoomMaterial k kPos
    let firstOrder:=texActualSelectedFirstOrderTableMaterial kPos mirrorCodec hg hp ha hA hd hh hr enc
    let allWidth:W.epochAllLaneModes=k*(315+2*k)+10:=rfl
    let fallback:=texActualR6SelectedAllLanePhysicalRestMaterial W kPos allWidth ha0 hN hw ha hA hp hb hB hd hh hr mirrorCodec hg enc blank restLater
    let rest:=texActualR6FirstOrderPrefixSuffixMaterial W hFirstWidth firstOrder fallback
    let local79:=texActualFirstReturnSelectedCue79TableMaterial kPos mirrorCodec hg hp h0 hc hb hB hN hw ha hA hd hh hr enc
    let firstOrderEntry:=texActualR6FirstOrderEntryMaterial q W hFirstWidth
    let restDirect:=texActualR6Cue79ReturnDirectMaterial W hLane local79 (44:Fin 79) (78:Fin 79) firstOrderEntry rest
    let next:=texActualR6Cue79ReturnEmbedIndexMaterial W hLane 0
    let width:texActualR6CoreRangeWidthMaterial W 14=texActualR6FirstDirectIngressModeCountMaterial k:=rfl
    let C:=texActualSelectedCleanFirstDirectConcreteBanksMaterial hp hN hw ha hA h0 hc hb hB hd hh hr hg kPos mirrorCodec enc
    let ingressEntry:=texActualR6FirstIngressEntryMaterial W width
    let suffix:=texActualR6FirstIngressSuffixMaterial W width C rest
    let resetPut:=texActualFirstReturnRepaintPutMaterial (r:=p) (a:=a) ha0 hN hw ha hA hp
    let bBits:=texActualFirstReturnSelectedBShortBitsMaterial (p:=p) (b:=b) (g:=h) hb hp hB hd hr hg
    let loB:=fun w : Fin D=>rulerLowBit (bBits w)
    let hiB:=fun w : Fin D=>rulerHighBit (bBits w)
    let aBits:=texActualFirstReturnSelectedANavBitsMaterial (r:=p) (a:=a) hN hw ha hA hp
    let lowA:=fun w : Fin A=>rulerLowBit (aBits w)
    let repaintStart:=texActualR6FirstResetEmbedIndexMaterial W 0
    let direct:=texActualR6FirstResetDirectMaterial W resetPut loB hiB lowA next restDirect
    let movingEntry:Fin W.movingCopy:=⟨0,by change 0<texOriginalActualMovingFullReturnCount K k+20; omega⟩
    texActualR6CoreDispatchedRowsMaterial W gr hd hr old full allocatorStop oldA H B ingressEntry direct suffix repaintStart movingEntry

end TwoTapes.Physical.Preparation
