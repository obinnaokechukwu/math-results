module
public import WindowTexActualSelectedAllocatorNavA
public import WindowTexFixedBFrameSlotsActualRuntimePaintedGuides
public import WindowTexActualSelectedOuterStartupRun
public import WindowTexActualMovingStageObserversMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- The actual selected allocator writer lifted to the literal outer A
tag, preserving that tag byte for byte. -/
def texActualOuterAllocatorNavPutMaterial {r a:Nat} (h0:0<a)
    (hN:0<ConsumedPackedB a) (hw:0<UnitRulerB (ConsumedPackedB a))
    (ha:0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a))) (hA:0<TexActualDetectorDeepRawA a) (hr:0<r)
    (first:Bool) (w:Fin (2*TexSelectedAllocatorFullA r a)) (l h:Bool):Fin (2*TexSelectedAllocatorFullA r a):=
  stationarySlotWord (stationarySlotPayload (by decide:0<2) w)
    (texSelectedAllocatorNavPut h0 hN hw ha hA hr first (stationarySlotOld (by decide:0<2) w) l h)

theorem texActualOuterAllocatorNavPutLowMaterial {r a:Nat} (h0:0<a)
    (hN:0<ConsumedPackedB a) (hw:0<UnitRulerB (ConsumedPackedB a))
    (ha:0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a))) (hA:0<TexActualDetectorDeepRawA a) (hr:0<r)
    (first:Bool) (w:Fin (2*TexSelectedAllocatorFullA r a)) (l h:Bool):
    rulerLowBit (unitRulerBits (texActualMovingStageNavReadMaterial hN hw ha hA hr
      (texActualOuterAllocatorNavPutMaterial h0 hN hw ha hA hr first w l h)))=l :=by
  have field:unitRulerBits (texSelectedAllocatorNavRead hN hw ha hA hr
      (texSelectedAllocatorNavPut h0 hN hw ha hA hr first (stationarySlotOld (by decide:0<2) w) l h))=rulerTwoBits l h:=
    (texSelectedAllocatorNavPutFields h0 hN hw ha hA hr first (stationarySlotOld (by decide:0<2) w) l h).2.1
  unfold texActualOuterAllocatorNavPutMaterial texActualMovingStageNavReadMaterial
  rw [stationarySlotOld_word,field]
  exact (rulerTwoBitsRead l h).1

/-- Lift the exact measured raw paint using the actual raw projection
of both physically attained configurations and actual outer payload
custody. No A tape or ruler is manufactured at the final state. -/
theorem texActualOuterAllocatorPaintedGuidesFromRawMaterial {r a b B q Q:Nat} (h0:0<a)
    (hN:0<ConsumedPackedB a) (hw:0<UnitRulerB (ConsumedPackedB a))
    (ha:0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a))) (hA:0<TexActualDetectorDeepRawA a) (hr:0<r)
    (K m slots:Nat)
    (rawSeed:Configuration 6 (TexSelectedAllocatorFullA r a) b)
    (rawOut:Configuration q (TexSelectedAllocatorFullA r a) b)
    (outerSeed:Configuration 6 (2*TexSelectedAllocatorFullA r a) B)
    (outerOut:Configuration Q (2*TexSelectedAllocatorFullA r a) B)
    (base:outerSeed.headA=rawSeed.headA)
    (seedRaw:∀z,stationarySlotOld (by decide:0<2) (outerSeed.tapeA z)=rawSeed.tapeA z)
    (outRaw:∀z,stationarySlotOld (by decide:0<2) (outerOut.tapeA z)=rawOut.tapeA z)
    (payload:∀z,stationarySlotPayload (by decide:0<2) (outerOut.tapeA z)=stationarySlotPayload (by decide:0<2) (outerSeed.tapeA z))
    (paint:TexFrameSlotsActualPaintedGuides K m
      (texSelectedAllocatorNavPut h0 hN hw ha hA hr true) (texSelectedAllocatorNavPut h0 hN hw ha hA hr false) rawSeed slots rawOut):
    TexFrameSlotsActualPaintedGuides K m
      (texActualOuterAllocatorNavPutMaterial h0 hN hw ha hA hr true)
      (texActualOuterAllocatorNavPutMaterial h0 hN hw ha hA hr false) outerSeed slots outerOut :=by
  intro i hi t ht z
  let addr:=rawSeed.headA+Int.ofNat (i*(K*m)+t)
  have same:z=addr:=by dsimp [z,addr]; rw [base]
  have raw:=paint i hi t ht
  change rawOut.tapeA addr=(if i=0 then texSelectedAllocatorNavPut h0 hN hw ha hA hr true else texSelectedAllocatorNavPut h0 hN hw ha hA hr false)
    (rawSeed.tapeA addr) (decide (t=0)) (decide (t+1=K*m)) at raw
  rw [←same] at raw
  have reconstructed:stationarySlotWord (stationarySlotPayload (by decide:0<2) (outerOut.tapeA z))
    (stationarySlotOld (by decide:0<2) (outerOut.tapeA z))=outerOut.tapeA z:=
    (texEpochActualSlotSplit (by decide:0<2)).symm_apply_apply (outerOut.tapeA z)
  rw [payload z,outRaw z,raw,←seedRaw z] at reconstructed
  by_cases first:i=0
  · rw [ite_eq_left first] at reconstructed
    rw [ite_eq_left first]
    exact reconstructed.symm
  · rw [ite_eq_right first] at reconstructed
    rw [ite_eq_right first]
    exact reconstructed.symm

end TwoTapes.Physical.Preparation
