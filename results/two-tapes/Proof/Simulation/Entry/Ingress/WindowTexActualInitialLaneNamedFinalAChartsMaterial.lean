module
public import WindowTexActualInitialLaneFrontReceiptMaterial
public import WindowTexActualInitialLaneMiddleReceiptMaterial
public import WindowTexActualInitialLaneTailReceiptMaterial
public import WindowTexActualInitialLaneFinalAChartMaterial
public import WindowTexActualInitialLaneFinalNavAndLaterShortMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Given the actual consecutive named front and middle traces (linked by the very
same reached broadcast configuration), construct the actual measured tail. The
only subsequent clocks are genuine existential clear/trailing coordinates. -/
theorem texActualInitialLaneNamedFinalAChartsMaterial {p a b k g r : Nat}
    (h0 : 0<a) (hN : 0<ConsumedPackedB a) (hw : 0<UnitRulerB (ConsumedPackedB a))
    (ha : 0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a))) (hA : 0<TexActualDetectorDeepRawA a)
    (hp : 0<p) (hb : 0<ConsumedPackedB (TexFixedArithBase b)) (hB : 0<TexFixedArithRaw b)
    (hd : 0<2*(p*(UnitRulerB (TexFixedArithRaw b))))
    (hh : 0<UnitRulerB (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (G : (Fin (k+1)→Bool)≃Fin r) (hg : 0<r)
    (E : Fin p≃TexOriginalLogicalRecord k g) (lane : Fin k) (filler : Fin g)
    (negative lastLane : Bool)
    (F0 : TexActualInitialLaneFrontTraceMaterial (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize r*TexFixedArithFullB p b))
    (F : TexActualInitialLaneMiddleTraceMaterial k (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize r*TexFixedArithFullB p b))
    (Q : TexActualInitialLaneTailTraceMaterial (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize r*TexFixedArithFullB p b))
    (same : F.seed=F0.broadcasted) (tailSame : Q.seed=phaseSpliceView (0:Fin 2) F.advanced)
    (A1 Dp Bc B0 mirror sign start trailing W : Int) (K N m L q used j j2 : Nat)
    (ownsA ownsB : Int→Prop)
    (front : TexActualInitialLaneFrontReceiptMaterial h0 hN hw ha hA hp hb hB hd hh hr hg E lane F0
      A1 Dp Bc B0 K N m L q used ownsA ownsB)
    (middle : TexActualInitialLaneMiddleReceiptMaterial G hg negative lastLane F F0.seed.tapeB A1 Dp mirror sign K m L ownsA ownsB)
    (tail : TexActualInitialLaneTailReceiptMaterial hp hd hh hr G hg E lane filler negative Q
      A1 Dp start trailing W K N m L used j j2 ownsA ownsB) :
    (∀ i<m,let w:=texActualDetectorFixedShortRead hp ha hA (Q.returned.tapeA (A1+Int.ofNat i))
      rulerLowBit w=decide (i=0) ∧ rulerHighBit w=decide (i+1=m)) ∧
    (∀ i≤6*m,texEpochSlotOneWindowCap (Q.returned.tapeA (A1+Int.ofNat i))=decide (i=6*m)) ∧
    (∀ i≤(N+1)*(K*m),texActualRetainedOriginReadMaterial h0 hN hw ha hA hp
      (Q.returned.tapeA (A1+Int.ofNat i))=decide (i=0)) ∧
    (∀ i<K*m,rulerHighBit (unitRulerBits
      (texActualMovingStageNavReadMaterial hN hw ha hA hp (Q.returned.tapeA (A1+Int.ofNat i))))=decide (i+1=K*m)) ∧
    (∀ j<N,∀ i<K*m,rulerHighBit (unitRulerBits
      (texActualMovingStageNavReadMaterial hN hw ha hA hp
        (Q.returned.tapeA (A1+Int.ofNat (K*m)+Int.ofNat (j*(K*m)+i)))))=decide (i+1=K*m)) ∧
    (∀ j≤N,stationarySlotPayload (by decide : 0<2)
      (Q.returned.tapeA (A1+Int.ofNat (K*m)+Int.ofNat (j*(K*m))))=(if j=N then (1:Fin 2) else 0)) ∧
    (∀ z,texActualMovingStageNavReadMaterial hN hw ha hA hp (Q.returned.tapeA z)=texActualMovingStageNavReadMaterial hN hw ha hA hp (F0.seed.tapeA z)) ∧
    (∀ j<N,∀ i<m,texActualDetectorFixedShortRead hp ha hA (Q.returned.tapeA
      (A1+Int.ofNat (K*m)+Int.ofNat (j*(K*m)+i)))=rulerTwoBits (decide (i=0)) (decide (i+1=m))) := by
  have highEcho : Q.seed.tapeA=F0.broadcasted.tapeA := by
    rw [tailSame]
    exact middle.highAEcho.trans (congrArg Configuration.tapeA same)
  have finalEcho : Q.returned.tapeA=Q.staged.tapeA := congrArg Configuration.tapeA tail.backPose
  have flags (j : Nat) (h : j≤N) : stationarySlotPayload (by decide : 0<2)
      (F0.broadcasted.tapeA (A1+Int.ofNat (K*m)+Int.ofNat (j*(K*m))))=(if j=N then (1:Fin 2) else 0) := by
    rw [←front.bA]
    exact front.bFlags j h
  have ink (j : Nat) (hj : j<N) (i : Nat) (hi : i<m) : texActualDetectorFixedShortRead hp ha hA
      (F0.broadcasted.tapeA (A1+Int.ofNat (K*m)+Int.ofNat (j*(K*m)+i)))=rulerTwoBits (decide (i=0)) (decide (i+1=m)) := by
    rw [←front.bA]
    exact (front.bInk j hj i hi).2.1
  obtain ⟨aShort,aCap,aOrigin,aFirst,aWhole,aSentinel⟩:=
    texActualInitialLaneFinalAChartMaterial h0 hN hw ha hA hp A1 K m N F0.broadcasted.tapeA Q.seed.tapeA
      Q.incomingOut.tapeA Q.cleared.tapeA Q.staged.tapeA Q.returned.tapeA highEcho tail.incomingHeld tail.clearAEcho
      tail.stageHeld finalEcho front.bShortNow front.bCapNow front.bOrigin front.bFirst front.bWhole flags
  obtain ⟨nav,laterShort⟩:=texActualInitialLaneFinalNavAndLaterShortMaterial hN hw ha hA hp A1 K N m
    F0.seed.tapeA F0.ordered.tapeA F0.reflected.tapeA F0.broadcasted.tapeA Q.seed.tapeA Q.incomingOut.tapeA
    Q.cleared.tapeA Q.staged.tapeA Q.returned.tapeA front.oProtected front.rRaw front.bNav ink highEcho
    tail.incomingHeld tail.clearAEcho tail.stageHeld finalEcho
  exact ⟨aShort,aCap,aOrigin,aFirst,aWhole,aSentinel,nav,laterShort⟩

end TwoTapes.Physical.Preparation
