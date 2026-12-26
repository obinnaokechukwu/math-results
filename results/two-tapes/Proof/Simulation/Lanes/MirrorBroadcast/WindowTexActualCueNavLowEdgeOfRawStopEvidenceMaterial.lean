module
public import WindowTexActualCueRawStopAndResetEvidenceMaterial
public import WindowTexActualCueNavLowEdgeOfCustodyMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Separate small actual cue Nav-low/edge proof. The observed raw
allocator first-stop state and tape equality are supplied by the
same native measured packet; the known-stop callback produces
actual tile low, and the real reset and cue custody transport it.
No existential parent Work is re-elaborated here. -/
theorem texActualCueNavLowEdgeOfRawStopEvidenceMaterial {n a p B : Nat}
    (hN : 0<ConsumedPackedB a) (hw : 0<UnitRulerB (ConsumedPackedB a))
    (ha : 0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a))) (hA : 0<TexActualDetectorDeepRawA a) (hp : 0<p)
    (T : Table n (2*TexSelectedAllocatorFullA p a) B)
    (seed : Configuration n (2*TexSelectedAllocatorFullA p a) B) (stop : Fin n)
    (A1 entry producerHead : Int) (width slots : Nat) (wp : 0<width)
    (startup reset cue : Int→Fin (2*TexSelectedAllocatorFullA p a))
    (home : entry=A1)
    (producerPose : producerHead=A1+Int.ofNat (slots*width-1))
    (flag : ∀ i<slots*width,stationarySlotPayload (by decide : 0<2) (startup (producerHead-Int.ofNat i))=
      if i=width-1 then (1:Fin 2) else 0)
    (evidence : TexActualCueRawStopAndResetEvidenceMaterial hN hw ha hA hp T seed stop A1 width startup reset)
    (lowFact : TexActualFullStartupNavLowAtObservedStopMaterial hN hw ha hA hp T seed stop entry slots width)
    (resetExterior : ∀ z,A1+Int.ofNat width≤z → reset z=startup z)
    (cueFlag : ∀ z,stationarySlotPayload (by decide : 0<2) (cue z)=stationarySlotPayload (by decide : 0<2) (reset z))
    (cueNav : ∀ z,texActualMovingStageNavReadMaterial hN hw ha hA hp (cue z)=texActualMovingStageNavReadMaterial hN hw ha hA hp (reset z)) :
    ∀ j<slots,∀ t<width,let z:=A1+Int.ofNat (j*width+t)
      rulerLowBit (unitRulerBits (texActualMovingStageNavReadMaterial hN hw ha hA hp (cue z)))=decide (t=0) ∧
      stationarySlotPayload (by decide : 0<2) (cue z)=
        (if j=0 then if t+1=width then (1:Fin 2) else 0 else if j+1=slots ∧ t=0 then 1 else 0) :=by
  unfold TexActualCueRawStopAndResetEvidenceMaterial at evidence
  obtain ⟨⟨time,earlier,hit,held⟩,resetLowEdge⟩:=evidence
  unfold TexActualFullStartupNavLowAtObservedStopMaterial at lowFact
  have startupLow (j : Nat) (hj : j<slots) (t : Nat) (ht : t<width) :
      rulerLowBit (unitRulerBits (texActualMovingStageNavReadMaterial hN hw ha hA hp
      (startup (A1+Int.ofNat (j*width+t)))))=decide (t=0):=by
    have f:=lowFact time earlier hit j hj t ht
    rw [home] at f
    change rulerLowBit (unitRulerBits (texSelectedAllocatorNavRead hN hw ha hA hp
      (stationarySlotOld (by decide : 0<2) (startup (A1+Int.ofNat (j*width+t))))))=_
    rw [held]
    exact f
  exact texActualCueNavLowEdgeOfCustodyMaterial hN hw ha hA hp A1 producerHead width slots wp startup reset cue
    producerPose flag startupLow resetLowEdge resetExterior cueFlag cueNav

end TwoTapes.Physical.Preparation
