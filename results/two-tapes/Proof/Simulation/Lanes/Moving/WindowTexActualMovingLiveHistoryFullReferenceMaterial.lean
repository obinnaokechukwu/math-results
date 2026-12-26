module
public import WindowTexActualMovingPhysicalInputMaterial
public import WindowTexActualMovingRetiredPayloadCausalMaterial
public import WindowTexActualMovingStationaryOutsideCoveredMaterial
public import WindowTexActualMovingFutureIncomingAfterMeasuredSuccessMaterial
public import WindowTexActualMovingPostParentLowChartMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback
open TwoTapes.TrailingInput TwoTapes.StagedDecoder TwoTapes.Schedule

/-- Live physical history at the attained saver/incoming decision.
The first completed strict interval fixes the signed coordinate
origin; n is precisely the number of physically retired moving
strips. The reference is the same actual selected allocated tape
and remains an observer, not a second execution. -/
structure TexActualMovingLiveHistoryFullReferenceMaterial {q a b p h k g:Nat}
    (ha0:0<a) (hp:0<p) (hN:0<ConsumedPackedB a) (hw:0<UnitRulerB (ConsumedPackedB a))
    (ha:0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a))) (hA:0<TexActualDetectorDeepRawA a)
    (h0:0<2*b) (hc:0<TexFixedArithBase b) (hb:0<ConsumedPackedB (TexFixedArithBase b)) (hB:0<TexFixedArithRaw b)
    (hd:0<2*(p*(UnitRulerB (TexFixedArithRaw b)))) (hh:0<UnitRulerB (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (hr:0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw b))))) (hg:0<h)
    (D:(Fin (k+1)→Bool)≃Fin h) (E:Fin p≃(Fin k→Fin g×Bool)) (filler:Fin g)
    (mode:Fin q) (A1 Bp D0 W Bc B0 ALo:Int) (K L m u e n:Nat)
    (parent logical:TexActualVirtualRecordMaterial k g) (origin:Fin k→Int)
    (reverse:Fin k→Bool) (used:Fin k→Nat) (trail:Fin k→Int)
    (referenceA:Int→Fin (2*TexSelectedAllocatorFullA p a))
    (referenceB:Int→Fin (TexEpochRecordGuideSize h*TexFixedArithFullB p b))
    (x:Configuration q (2*TexSelectedAllocatorFullA p a) (TexEpochRecordGuideSize h*TexFixedArithFullB p b)):Prop where
  live:1+n<2^u
  inlet:∃ head:Fin k→Nat,
    TexActualMovingPhysicalInputMaterial hp hN hw ha hA h0 hc hb hB hd hh hr hg D E mode (decide (1+n+1<2^u))
      (A1+Int.ofNat ((1+n)*(K*m))) W Bc B0 ALo m u e (1+n) logical head used
      (texActualMovingCenterAtMaterial origin reverse used n) reverse x
  retired:TexActualMovingRetiredPayloadMaterial (texEpochIncomingSlotDatum hp E) A1 K m n origin reverse used logical x.tapeA
  future:TexActualMovingFutureIncomingMaterial hp E A1 K m (2^u) (1+n)
    (texActualMovingCenterAtMaterial origin reverse used n) reverse used filler logical x.tapeA
  outsideStation:TexActualMovingStationaryOutsideCoveredMaterial
    (fun w l=>texActualDetectorRawBLaneWord hp hd hh hr E (stationarySlotOld (texEpochRecordGuidePos hg) w) l)
    D0 L m n parent origin reverse used logical x.tapeB
  referenceLow:∀i<2^u,∀t<K*m,rulerLowBit (unitRulerBits
    (texActualMovingStageNavReadMaterial hN hw ha hA hp (referenceA (A1+Int.ofNat (i*(K*m)+t)))))=decide (t=0)
  navAll:∀z,rulerLowBit (unitRulerBits (texActualMovingStageNavReadMaterial hN hw ha hA hp (x.tapeA z)))=
    rulerLowBit (unitRulerBits (texActualMovingStageNavReadMaterial hN hw ha hA hp (referenceA z)))
  firstShort:∀i<m,let w:=texActualDetectorFixedShortRead hp ha hA (x.tapeA (A1+Int.ofNat i))
    rulerLowBit w=decide (i=0)∧rulerHighBit w=decide (i+1=m)
  firstCap:∀i≤6*m,texEpochSlotOneWindowCap (x.tapeA (A1+Int.ofNat i))=decide (i=6*m)
  home:∀z,A1≤z→z<A1+Int.ofNat (K*L)→
    texActualRetainedOriginReadMaterial ha0 hN hw ha hA hp (x.tapeA z)=decide (z=A1)
  retiredFlags:∀i<n,texEpochSlotOneWindowCap (x.tapeA (A1+Int.ofNat ((1+i)*(K*m))))=false
  retiredShort:∀i<n,∀t<m,rulerHighBit (texActualDetectorFixedShortRead hp ha hA
    (x.tapeA (A1+Int.ofNat ((1+i)*(K*m))+Int.ofNat t)))=decide (t+1=m)
  nextShort:∀i,i+1<2^u→1+n<i→∀t<m,
    let w:=texActualDetectorFixedShortRead hp ha hA (x.tapeA (A1+Int.ofNat (i*(K*m)+t)))
    rulerLowBit w=decide (t=0)∧rulerHighBit w=decide (t+1=m)
  beforeW:∀z,z<W→x.tapeB z=referenceB z
  stationLeft:∀z,D0≤z→z≤D0+Int.ofNat (4*L)→texEpochRecordLeftRead hg (x.tapeB z)=decide (z=D0)
  stationHigh:∀z,D0≤z→z≤D0+Int.ofNat (4*L)→texEpochLaneGuideRead D hg (x.tapeB z) (Fin.last k)=decide (z=D0+Int.ofNat (4*L))
  trailChart:∀l:Fin k,∀z,D0≤z→z≤D0+Int.ofNat (4*L)→texEpochLaneGuideRead D hg (x.tapeB z) l.castSucc=decide (z=trail l)
  trailCoord:∀l,parent.head l+(trail l-D0)-Int.ofNat (2*L)=texActualSignedWindowColumnMaterial origin reverse m 0 l
  wholeLeft:∀z,W≤z→z≤Bc-2→texEpochRecordLeftRead hg (x.tapeB z)=decide (z=W)
  rawHome:∀z,Bp≤z→z≤Bc-2→
    decide (texRefinedActualFullBpRead hg h0 hc hb hp hB hd hr (x.tapeB z)=(1:Fin 2))=decide (z=Bp)
  inclusiveZero:∀l:Fin k,∀z,W+Int.ofNat (6*m)≤z→z≤Bc-2→texEpochLaneGuideRead D hg (x.tapeB z) l.castSucc=false

end TwoTapes.Physical.Preparation
