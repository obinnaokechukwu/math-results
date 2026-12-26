module
public import WindowTexActualAnyLaneAInvariantTransportMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Actual post-broadcast A chart through the genuine high/advance echo, incoming protected writes, clear echo, trailing protected writes and final read-only back. This is the exact next-lane physical A invariant, no historical short ruler or assumed raw equality. -/
theorem texActualInitialLaneFinalAChartMaterial {a p : Nat}
    (h0 : 0<a) (hN : 0<ConsumedPackedB a) (hw : 0<UnitRulerB (ConsumedPackedB a))
    (ha : 0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a))) (hA : 0<TexActualDetectorDeepRawA a)
    (hp : 0<p)
    (A1 : Int) (K m N : Nat) (before high incoming cleared stage after : Int→Fin (TexActualSuccessShiftA p a))
    (highEcho : high=before)
    (incomingHeld : ∀ z,texEpochIncomingSlotProtected (h:=TexActualDetectorDeepRawA a) hp (incoming z)=texEpochIncomingSlotProtected hp (high z))
    (clearEcho : cleared=incoming)
    (stageHeld : ∀ z,texEpochIncomingSlotProtected (h:=TexActualDetectorDeepRawA a) hp (stage z)=texEpochIncomingSlotProtected hp (cleared z))
    (backEcho : after=stage)
    (short : ∀ i<m,let w:=texActualDetectorFixedShortRead hp ha hA (before (A1+Int.ofNat i))
      rulerLowBit w=decide (i=0) ∧ rulerHighBit w=decide (i+1=m))
    (cap : ∀ i≤6*m,texEpochSlotOneWindowCap (before (A1+Int.ofNat i))=decide (i=6*m))
    (origin : ∀ i≤(N+1)*(K*m),texActualRetainedOriginReadMaterial h0 hN hw ha hA hp
      (before (A1+Int.ofNat i))=decide (i=0))
    (firstHigh : ∀ i<K*m,rulerHighBit (unitRulerBits
      (texActualMovingStageNavReadMaterial hN hw ha hA hp (before (A1+Int.ofNat i))))=decide (i+1=K*m))
    (whole : ∀ j<N,∀ i<K*m,rulerHighBit (unitRulerBits
      (texActualMovingStageNavReadMaterial hN hw ha hA hp
        (before (A1+Int.ofNat (K*m)+Int.ofNat (j*(K*m)+i)))))=decide (i+1=K*m))
    (sentinel : ∀ j≤N,stationarySlotPayload (by decide : 0<2)
      (before (A1+Int.ofNat (K*m)+Int.ofNat (j*(K*m))))=(if j=N then (1:Fin 2) else 0)) :
    (∀ i<m,let w:=texActualDetectorFixedShortRead hp ha hA (after (A1+Int.ofNat i))
      rulerLowBit w=decide (i=0) ∧ rulerHighBit w=decide (i+1=m)) ∧
    (∀ i≤6*m,texEpochSlotOneWindowCap (after (A1+Int.ofNat i))=decide (i=6*m)) ∧
    (∀ i≤(N+1)*(K*m),texActualRetainedOriginReadMaterial h0 hN hw ha hA hp
      (after (A1+Int.ofNat i))=decide (i=0)) ∧
    (∀ i<K*m,rulerHighBit (unitRulerBits
      (texActualMovingStageNavReadMaterial hN hw ha hA hp (after (A1+Int.ofNat i))))=decide (i+1=K*m)) ∧
    (∀ j<N,∀ i<K*m,rulerHighBit (unitRulerBits
      (texActualMovingStageNavReadMaterial hN hw ha hA hp
        (after (A1+Int.ofNat (K*m)+Int.ofNat (j*(K*m)+i)))))=decide (i+1=K*m)) ∧
    (∀ j≤N,stationarySlotPayload (by decide : 0<2)
      (after (A1+Int.ofNat (K*m)+Int.ofNat (j*(K*m))))=(if j=N then (1:Fin 2) else 0)) := by
  have held (z : Int) : texEpochIncomingSlotProtected (h:=TexActualDetectorDeepRawA a) hp (after z)=
      texEpochIncomingSlotProtected hp (before z) := by
    rw [backEcho,stageHeld,clearEcho,incomingHeld,highEcho]
  exact texActualAnyLaneAInvariantTransportMaterial h0 hN hw ha hA hp A1 K m N before after held short cap origin firstHigh whole sentinel

end TwoTapes.Physical.Preparation
