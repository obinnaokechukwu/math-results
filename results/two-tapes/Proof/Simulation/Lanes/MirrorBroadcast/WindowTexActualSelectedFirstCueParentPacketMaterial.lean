module
public import WindowTexActualFirstCueParentPacketCoreMaterial
public import WindowTexActualSelectedFirstReflectReadyReceiptMaterial
public import WindowTexActualSelectedEnlargedCue79InputReceiptMaterial
public import WindowTexActualRecursiveI4ExplicitDataMaterial
public import WindowTexActualWrappedFrameReturnMaterial
public import WindowTexActualSelectedEnlargedFirstOrderReachMirrorMaterial
public import WindowTexActualFirstSignShortChartCustodyMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback
open TwoTapes.TrailingInput TwoTapes.StagedDecoder TwoTapes.Schedule

/-- Exact selected native physical lenses for the actual cue-only packet; no later physical execution or guessed first-back configuration. -/
abbrev TexActualSelectedFirstCueParentPacketMaterial {q a b p h k g u v : Nat}
    (hp : 0<p) (ha0 : 0<a) (hN : 0<ConsumedPackedB a) (hw : 0<UnitRulerB (ConsumedPackedB a))
    (ha : 0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))
    (hA : 0<ConsumedPackedA (ConsumedPackedA (UnitRulerB (ConsumedPackedB a))))
    (h0 : 0<2*b) (hc : 0<TexFixedArithBase b)
    (hb : 0<ConsumedPackedB (TexFixedArithBase b)) (hB : 0<TexFixedArithRaw b)
    (hd : 0<2*(p*(UnitRulerB (TexFixedArithRaw b))))
    (hh : 0<UnitRulerB (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (hg : 0<h) (D : (Fin (k+1)→Bool)≃Fin h)
    (E : Fin p≃(Fin k→Fin g×Bool)) (_lane : Fin k) (_filler : Fin g)
    (S : Table q (2*TexSelectedAllocatorFullA p a) (TexEpochRecordGuideSize h*TexFixedArithFullB p b))
    (P : OriginalPaperPreWorkProgram 2 k (TexUnitSplitControl q u v k g)
      (TexTwoTapeOriginalWord (2*TexSelectedAllocatorFullA p a) (TexEpochRecordGuideSize h*TexFixedArithFullB p b)) (Fin g))
    (source : CommandSchedule (OriginalPaperParallelAction k (Fin g))) (coins : CoinTable)
    (epochStart price row s K blocks : Nat) (A1 Bp : Int)
    (start : TrailingState 2 (OriginalPaperPreDriverPhase (TexUnitSplitControl q u v k g))
      (TexTwoTapeOriginalWord (2*TexSelectedAllocatorFullA p a) (TexEpochRecordGuideSize h*TexFixedArithFullB p b))
      (OriginalPaperParallelAction k (Fin g)))
    (logical : TexActualVirtualRecordMaterial k g) (ordinal cursor : Nat)
    (read : Fin (TexEpochRecordGuideSize h*TexFixedArithFullB p b)→Fin k→Fin g)
    (marked : Fin (TexEpochRecordGuideSize h*TexFixedArithFullB p b)→Fin k→Bool)
    (recordLeft : Fin (TexEpochRecordGuideSize h*TexFixedArithFullB p b)→Bool)
    (returned cueMode : Fin q)
    (ownsA ownsB writesA writesB : Int→Prop) :=
  TexActualFirstCueParentPacketCoreMaterial S P source coins epochStart price row s K blocks A1 Bp start logical ordinal cursor
    read marked recordLeft returned cueMode ownsA ownsB writesA writesB
    (stationarySlotPayload (by decide : 0<2))
    (texActualRetainedOriginReadMaterial ha0 hN hw ha hA hp)
    (fun w=>rulerHighBit (unitRulerBits (texActualMovingStageNavReadMaterial hN hw ha hA hp w)))
    (fun w=>rulerLowBit (texActualDetectorFixedShortRead hp ha hA w))
    (fun w=>rulerHighBit (texActualDetectorFixedShortRead hp ha hA w))
    (texActualMovingStageNavReadMaterial hN hw ha hA hp)
    (texEpochMirrorHighMarker D hg) (texEpochRecordLeftRead hg) (texEpochLaneGuideRead D hg)
    (fun reset reached=>TexActualSelectedEnlargedCue79InputReceiptMaterial (K:=K) hg hp h0 hc hb hB hN hw ha hA hd hh hr E
      (phaseSpliceView (0:Fin 3) reset) s blocks Bp logical reached.tapeB ownsA ownsB writesA writesB)


end TwoTapes.Physical.Preparation
