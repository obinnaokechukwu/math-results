module
public import WindowTexActualCueNavLowEdgeOfCustodyMaterial
public import WindowTexActualSelectedEnlargedCue79MirrorDigitsFromInputReceiptMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Compact physical cue-chart proposition, with literal carrier
types and no dependence on a large global program or a future run. -/
def TexActualCueNavLowEdgeMirrorChartsMaterial {p a b k h : Nat}
    (hN : 0<ConsumedPackedB a) (hw : 0<UnitRulerB (ConsumedPackedB a))
    (ha : 0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a))) (hA : 0<TexActualDetectorDeepRawA a) (hp : 0<p)
    (D : (Fin (k+1)→Bool)≃Fin h) (hg : 0<h)
    (A1 Bc : Int) (width slots : Nat)
    (tapeA : Int→Fin (2*TexSelectedAllocatorFullA p a))
    (tapeB : Int→Fin (TexEpochRecordGuideSize h*TexFixedArithFullB p b)) : Prop :=
  (∀ j<slots,∀ t<width,let z:=A1+Int.ofNat (j*width+t)
    rulerLowBit (unitRulerBits (texActualMovingStageNavReadMaterial hN hw ha hA hp (tapeA z)))=decide (t=0) ∧
    stationarySlotPayload (p:=2) (h:=TexSelectedAllocatorFullA p a) (by decide : 0<2) (tapeA z)=
      (if j=0 then if t+1=width then (1:Fin 2) else 0 else if j+1=slots ∧ t=0 then 1 else 0)) ∧
  (∀ l : Fin (k+1),texEpochLaneGuideRead (b:=TexFixedArithFullB p b) D hg (tapeB (Bc-2)) l=decide (l=Fin.last k))

end TwoTapes.Physical.Preparation
