module
public import WindowTexActualMovingStageObserversMaterial
public import WindowTexActualFirstBroadcastNavChartsMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Genuine all-slot A physical invariants pass through the
protected raw field relation exported by measured incoming/clear/
trailing/back. This includes exact first short, inclusive slot1
cap, whole nav origin/high and later sentinel. Earlier lane data
need not be byte-identical; the proof projects actual fields only. -/
theorem texActualAnyLaneAInvariantTransportMaterial {a p : Nat}
    (h0 : 0<a) (hN : 0<ConsumedPackedB a) (hw : 0<UnitRulerB (ConsumedPackedB a))
    (ha : 0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a))) (hA : 0<TexActualDetectorDeepRawA a)
    (hp : 0<p)
    (A1 : Int) (K m N : Nat) (before after : Int→Fin (TexActualSuccessShiftA p a))
    (held : ∀ z,texEpochIncomingSlotProtected (h:=TexActualDetectorDeepRawA a) hp (after z)=
      texEpochIncomingSlotProtected hp (before z))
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
  have fields (z : Int) := texActualMovingStageObserversHeldMaterial hN hw ha hA hp _ _ (held z)
  have outer (z : Int) : stationarySlotPayload (by decide : 0<2) (after z)=
      stationarySlotPayload (by decide : 0<2) (before z) := by
    have field:=congrArg (fun t=>t.2.2) (held z)
    change texOriginalDirectEndpointBit (texOriginalDirectActualAFieldOrder hp (after z))=
      texOriginalDirectEndpointBit (texOriginalDirectActualAFieldOrder hp (before z)) at field
    rw [texOriginalDirectActualAFieldOrderEndpoint,texOriginalDirectActualAFieldOrderEndpoint] at field
    exact field
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · intro i h
    dsimp only
    rw [(fields _).1]
    exact short i h
  · intro i h
    exact (fields _).2.2.trans (cap i h)
  · intro i h
    unfold texActualRetainedOriginReadMaterial
    rw [(fields _).2.1]
    exact origin i h
  · intro i h
    rw [(fields _).2.1]
    exact firstHigh i h
  · intro j hj i hi
    rw [(fields _).2.1]
    exact whole j hj i hi
  · intro j hj
    rw [outer]
    exact sentinel j hj

end TwoTapes.Physical.Preparation
